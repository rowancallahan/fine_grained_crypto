// Menu-kill evaluator + annealer for n=2 sorters (see ../README.md). Numeric search only.
// build: g++ -O2 -march=native -o mk mk.cpp
// usage: mk eval w circfile            -> kills of all menu items
//        mk anneal w s secs seed start(ripple|prefix|mux|rand|FILE) T0 T1 outfile
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static int w, V, R, RW;  // R = 2^V rows, RW words
struct Item { string name; int m, nw; vector<u64> in; u64 lastmask; };  // in: V*nw words (restricted input tables)
static vector<Item> items;
static vector<vector<u64>> targets;  // normalised target tables (full rows), 2w
static vector<u64> tgth;
static mt19937_64 rng;
static inline u64 rnd(u64 n) { return rng() % n; }
static inline double urand() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }

static u64 hashw(const u64* p, int nw) { u64 h = 1469598103934665603ULL; for (int i = 0; i < nw; i++) { h ^= p[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdULL; h ^= h >> 32; } return h; }

static void load_menu(const string& path) {
    ifstream f(path); int v, M; f >> v >> M; assert(v == V); string line; getline(f, line);
    for (int k = 0; k < M; k++) {
        Item it; getline(f, it.name); getline(f, line); istringstream is(line); vector<string> tok; string t; while (is >> t) tok.push_back(t); assert((int)tok.size() == V);
        vector<int> surv; for (int i = 0; i < V; i++) if (tok[i] == "f") surv.push_back(i);
        int m = surv.size(); it.m = m; int Rr = 1 << m; it.nw = (Rr + 63) / 64; it.in.assign((size_t)V * it.nw, 0);
        it.lastmask = (Rr % 64 == 0) ? ~0ULL : ((1ULL << (Rr % 64)) - 1);
        for (int r = 0; r < Rr; r++) {
            vector<int> val(V, 0);
            for (int kk = 0; kk < m; kk++) val[surv[kk]] = (r >> (m - 1 - kk)) & 1;
            for (int i = 0; i < V; i++) { if (tok[i][0] == 'c') val[i] = tok[i][1] - '0'; }
            for (int i = 0; i < V; i++) { if (tok[i][0] == 'v') val[i] = val[stoi(tok[i].substr(1))]; else if (tok[i][0] == 'n') val[i] = 1 ^ val[stoi(tok[i].substr(1))]; }
            for (int i = 0; i < V; i++) if (val[i]) it.in[(size_t)i * it.nw + r / 64] |= 1ULL << (r % 64);
        }
        items.push_back(it);
    }
}
static void init_targets() {
    int RR = R; RW = (RR + 63) / 64;
    for (int j = 0; j < 2 * w; j++) {
        vector<u64> t(RW, 0);
        for (int x = 0; x < RR; x++) {
            int a = 0, b = 0; for (int q = 0; q < w; q++) { a = 2 * a + ((x >> (V - 1 - q)) & 1); b = 2 * b + ((x >> (V - 1 - w - q)) & 1); }
            int v = (j < w) ? min(a, b) : max(a, b);
            if ((v >> (w - 1 - (j % w))) & 1) t[x / 64] |= 1ULL << (x % 64);
        }
        if (t[0] & 1) for (int i = 0; i < RW; i++) t[i] = ~t[i];
        if (R % 64) t[RW - 1] &= (1ULL << (R % 64)) - 1;
        targets.push_back(t); tgth.push_back(hashw(t.data(), RW));
    }
}
struct Circ { vector<int> op, A, B; int size() const { return op.size(); } };

static inline u64 gate(int op, u64 a, u64 b) {
    u64 r = 0; if (op & 8) r |= ~a & ~b; if (op & 4) r |= ~a & b; if (op & 2) r |= a & ~b; if (op & 1) r |= a & b; return r;
}
struct Score { int missing, N0, maxk, cntmax, mink; double mean; vector<int> ks; };

// evaluate on given item (or full when it==nullptr). returns number of distinct non-trivial classes among gates; fills hashes of all wires (normalised)
static vector<u64> tbl;
static void simulate(const Circ& c, const u64* inp, int nw, u64 lastmask, vector<u64>& wh_gates, vector<u64>& wh_in) {
    int s = c.size(); tbl.assign((size_t)(V + s) * nw, 0);
    memcpy(tbl.data(), inp, sizeof(u64) * V * nw);
    for (int g = 0; g < s; g++) {
        const u64* a = &tbl[(size_t)c.A[g] * nw]; const u64* b = &tbl[(size_t)c.B[g] * nw]; u64* o = &tbl[(size_t)(V + g) * nw];
        for (int k = 0; k < nw; k++) o[k] = gate(c.op[g], a[k], b[k]);
        o[nw - 1] &= lastmask;
    }
    wh_gates.resize(s); wh_in.resize(V + 1);
    u64 tmp[32];
    for (int wi = 0; wi < V + s; wi++) {
        const u64* p = &tbl[(size_t)wi * nw]; bool neg = p[0] & 1;
        for (int k = 0; k < nw; k++) tmp[k] = neg ? ~p[k] : p[k];
        tmp[nw - 1] &= lastmask;
        u64 h = hashw(tmp, nw);
        if (wi < V) wh_in[wi] = h; else wh_gates[wi - V] = h;
    }
    u64 z[32] = {0}; wh_in[V] = hashw(z, nw);
}
static int nclasses(vector<u64>& g, const vector<u64>& triv) {
    vector<u64> x; x.reserve(g.size());
    for (u64 h : g) if (find(triv.begin(), triv.end(), h) == triv.end()) x.push_back(h);
    sort(x.begin(), x.end()); return unique(x.begin(), x.end()) - x.begin();
}
static Score score(const Circ& c, bool wantks = true) {
    Score S; vector<u64> g, in;
    // full
    static vector<u64> fullc;
    if (fullc.empty()) { fullc.assign(V * RW, 0); for (int x = 0; x < R; x++) for (int v = 0; v < V; v++) if ((x >> (V - 1 - v)) & 1) fullc[(size_t)v * RW + x / 64] |= 1ULL << (x % 64); }
    u64 lm = (R % 64 == 0) ? ~0ULL : ((1ULL << (R % 64)) - 1);
    simulate(c, fullc.data(), RW, lm, g, in);
    vector<u64> triv(in.begin(), in.end());
    S.N0 = nclasses(g, triv);
    // missing targets
    int miss = 0; for (int j = 0; j < 2 * w; j++) { bool f = false; for (u64 h : in) if (h == tgth[j]) f = true; if (!f) for (u64 h : g) if (h == tgth[j]) { f = true; break; } if (!f) miss++; }
    S.missing = miss; S.maxk = 0; S.cntmax = 0; S.mink = 1 << 30; S.mean = 0;
    if (miss && !wantks) return S;
    S.ks.assign(items.size(), 0);
    for (size_t k = 0; k < items.size(); k++) {
        Item& it = items[k]; simulate(c, it.in.data(), it.nw, it.lastmask, g, in);
        // trivial: zero + surviving variables (substituted ones are equal to a surviving var or const; including all V inputs is the same set)
        vector<u64> tv(in.begin(), in.end());
        int n1 = nclasses(g, tv); S.ks[k] = S.N0 - n1;
    }
    for (int k : S.ks) { S.maxk = max(S.maxk, k); S.mink = min(S.mink, k); S.mean += k; }
    for (int k : S.ks) if (k == S.maxk) S.cntmax++;
    S.mean /= S.ks.size(); return S;
}

// ---------- moves
static void del_gate(Circ& c, int i) {  // users of gate i are rewired to its first input
    int ref = V + i, rep = c.A[i];
    c.op.erase(c.op.begin() + i); c.A.erase(c.A.begin() + i); c.B.erase(c.B.begin() + i);
    for (int g = i; g < c.size(); g++) for (int* p : {&c.A[g], &c.B[g]}) { if (*p == ref) *p = rep; else if (*p > ref) (*p)--; }
}
static void ins_gate(Circ& c, int p, int op, int a, int b) {  // new gate at position p (a,b < V+p); no user yet
    int ref = V + p;
    for (int g = p; g < c.size(); g++) for (int* q : {&c.A[g], &c.B[g]}) if (*q >= ref) (*q)++;
    c.op.insert(c.op.begin() + p, op); c.A.insert(c.A.begin() + p, a); c.B.insert(c.B.begin() + p, b);
}
static void use_gate(Circ& c, int p) {  // rewire a random later gate input to gate p
    int s = c.size(); if (p + 1 >= s) return; int g = p + 1 + rnd(s - p - 1); if (rng() & 1) c.A[g] = V + p; else c.B[g] = V + p;
}
static int randop() { return 1 + rnd(14); }
static bool mutate(Circ& c) {
    int s = c.size(); double r = urand();
    if (r < 0.18) { int i = rnd(s); c.op[i] = randop(); }
    else if (r < 0.55) { int i = rnd(s); if (rng() & 1) c.A[i] = rnd(V + i); else c.B[i] = rnd(V + i); }
    else if (r < 0.60) { int i = rnd(s); c.A[i] = rnd(V + i); c.B[i] = rnd(V + i); c.op[i] = randop(); }
    else if (r < 0.75) {  // random gate replaced: delete one, insert random at random position, use it
        del_gate(c, rnd(c.size())); int p = rnd(c.size() + 1); ins_gate(c, p, randop(), rnd(V + p), rnd(V + p)); use_gate(c, p);
    } else if (r < 0.87) {  // XOR-mask: m = x^y inserted before gate i feeding it; unmask u = g^y after gate i feeding a later user
        int i = rnd(s); int y = rnd(V + i); del_gate(c, rnd(c.size())); del_gate(c, rnd(c.size()));
        i = min(i, c.size() - 1); int x = (rng() & 1) ? c.A[i] : c.B[i];
        ins_gate(c, i, 6, x, y);                       // mask gate at i; the original gate is now i+1
        if (c.A[i + 1] == x) c.A[i + 1] = V + i; else c.B[i + 1] = V + i;
        int pu = i + 2; ins_gate(c, pu, 6, V + i + 1, y); use_gate(c, pu);
        if (pu + 1 < c.size()) { /* also redirect one more user */ }
    } else {  // duplicate class: copy gate j after j and use it
        int j = rnd(s); del_gate(c, rnd(c.size())); j = min(j, c.size() - 1);
        ins_gate(c, j + 1, c.op[j], c.A[j], c.B[j]); use_gate(c, j + 1);
    }
    return true;
}
static void check_valid(const Circ& c) { for (int g = 0; g < c.size(); g++) { assert(c.A[g] >= 0 && c.A[g] < V + g && c.B[g] >= 0 && c.B[g] < V + g); assert(c.op[g] >= 0 && c.op[g] < 16); } }
static Circ read_circ(const string& path) {
    ifstream f(path); int ww, s; f >> ww >> s; assert(ww == w); Circ c; c.op.resize(s); c.A.resize(s); c.B.resize(s);
    for (int i = 0; i < s; i++) f >> c.op[i] >> c.A[i] >> c.B[i];
    check_valid(c); return c;
}
static string json_circ(const Circ& c) {
    ostringstream o; o << "{\"w\":" << w << ",\"s\":" << c.size() << ",\"gates\":[";
    for (int g = 0; g < c.size(); g++) { if (g) o << ","; o << "[" << c.op[g] << "," << c.A[g] << "," << c.B[g] << "]"; }
    o << "]}"; return o.str();
}
static double cost(const Score& S) { return 1000.0 * S.missing + 30.0 * S.maxk + 3.0 * S.cntmax + S.mean; }

int main(int argc, char** argv) {
    string mode = argv[1]; w = atoi(argv[2]); V = 2 * w; R = 1 << V;
    load_menu("menu_" + to_string(w) + ".txt"); init_targets();
    if (mode == "eval") {
        Circ c = read_circ(argv[3]); Score S = score(c);
        printf("w=%d s=%d missing=%d N0=%d maxk=%d (x%d) mink=%d\nks:", w, c.size(), S.missing, S.N0, S.maxk, S.cntmax, S.mink);
        for (size_t k = 0; k < items.size(); k++) printf(" %s=%d", items[k].name.c_str(), S.ks[k]);
        printf("\n"); return 0;
    }
    int s = atoi(argv[3]); double secs = atof(argv[4]); rng.seed(atoll(argv[5])); string start = argv[6]; double T0 = atof(argv[7]), T1 = atof(argv[8]); string out = argv[9];
    Circ c;
    if (start == "rand") { for (int i = 0; i < s; i++) { c.op.push_back(randop()); c.A.push_back(rnd(V + i)); c.B.push_back(rnd(V + i)); } }
    else {
        string path = start == "ripple" ? "start_ripple_" + to_string(w) + ".txt" : start == "prefix" ? "start_prefix_" + to_string(w) + ".txt" : start == "mux" ? "start_mux_" + to_string(w) + ".txt" : start;
        c = read_circ(path); if (c.size() > s) { fprintf(stderr, "start larger than s\n"); return 2; }
        while (c.size() < s) { int i = c.size(); c.op.push_back(randop()); c.A.push_back(rnd(V + i)); c.B.push_back(rnd(V + i)); }
    }
    Score cur = score(c, false); double cc = cost(cur); Circ best = c; Score bs = cur; double bc = cc;
    auto t0 = chrono::steady_clock::now(); long it = 0; int cycles = 4; double done = 0;
    while (true) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (el > secs) break;
        double frac = fmod(el / secs * cycles, 1.0); double T = T0 * pow(T1 / T0, frac);
        if (it % 100000 == 0 && it) { /* restart cycle from best at cycle boundary */ }
        static int lastcyc = 0; int cyc = (int)(el / secs * cycles); if (cyc != lastcyc) { lastcyc = cyc; c = best; cur = bs; cc = bc; }
        Circ n = c; mutate(n); Score ns = score(n, false); double nc = cost(ns);
        if (nc <= cc || urand() < exp(-(nc - cc) / T)) {
            c = n; cur = ns; cc = nc; if (cc < bc && cur.missing == 0) { best = c; bs = cur; bc = cc; }
        }
        it++;
    }
    check_valid(best); bs = score(best);
    ostringstream o; o << "RESULT {\"w\":" << w << ",\"s\":" << s << ",\"seed\":" << argv[5] << ",\"start\":\"" << start << "\",\"iters\":" << it << ",\"missing\":" << bs.missing << ",\"N0\":" << bs.N0 << ",\"maxk\":" << bs.maxk << ",\"cntmax\":" << bs.cntmax << ",\"mink\":" << bs.mink << ",\"maxitems\":[";
    bool first = true; for (size_t k = 0; k < items.size(); k++) if (bs.ks[k] == bs.maxk) { if (!first) o << ","; first = false; o << "\"" << items[k].name << "\""; }
    o << "],\"circ\":" << json_circ(best) << "}";
    ofstream(out, ios::app) << o.str() << "\n"; puts(o.str().c_str());
}
