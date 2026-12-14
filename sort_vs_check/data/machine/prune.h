// prune.h -- reusable pruning library for exhaustive B2 circuit enumeration of sorters / checkers.
// See PRUNE.md for the soundness argument of every rule.  Header only, C++17, tables are u64 (N = n*w <= 6).
//
// Wires 0..N-1 are inputs (bit p = i*w + j: key i, bit j, j = 0 MSB); wires N.. are gates, in
// enumeration order.  Every wire table is a function class normalised to 0 at the all-zero input
// (bit a of the table = value on the assignment a).  A gate is a descriptor (j,k,o): j<k wires, o in 0..4:
//   o=0 u&v   o=1 u&~v   o=2 ~u&v   o=3 ~u&~v (class of OR)   o=4 u^v        (u=tab[j], v=tab[k])
// i.e. the 5 non-trivial classes of a B2 gate on two wire classes (this is the b41/sfix.cpp convention).
//
// Usage (enumerator side):
//     prune::Problem P = prune::Problem::sorter(n,w);   // or ::checker(n,w)
//     prune::Pruner  Q(P, prune::R_ALL, L);             // L = max gate budget (circuit of <= L gates)
//     dfs(): for k in 1..Q.wires()-1, j<k, o<5:  if (Q.push(j,k,o)) { recurse; Q.pop(); }
//     leaf test: Q.complete()  (all target classes present and no unused non-target gate).
// push() returns false (and leaves Q unchanged) iff the extended partial circuit is pruned by an enabled rule.
#pragma once
#include <bits/stdc++.h>
namespace prune {
typedef unsigned long long u64;

enum Rule : unsigned {
  R_NT     = 1,    // 1a  no constant / input-literal / duplicate-class gates
  R_ORD    = 2,    // 1b  canonical order of independent adjacent gates
  R_SYM    = 4,    // 2   input symmetry group (key permutations, complement[+reverse]): lex-min prefix
  R_UNREAD = 8,    // 3   needed inputs not yet read <= 2*remaining
  R_COUNT  = 16,   // 4   missing target classes <= remaining gates (also forces target gates when rem==missing)
  R_SLOT   = 32,   // 3+4 combined slot count:  rem + missing >= unread + unused_nontarget ; no gates after the last target
  R_RESTR  = 64,   // 5   restriction bound with dead-gate count (touch lemma included)
  R_REACH  = 128,  // 4'  when rem==missing: closure test (every missing target creatable in sequence)
  R_ALL    = 255
};

// ---- known lower bounds on the circuit size (number of B2 gates) -------------------------------------------
// Edit these tables as more exact values become known.  All entries must be TRUE lower bounds.
inline int lbSort(int n, int w) {
  if (n <= 1 || w < 1) return 0;
  int b = 0;
  if (w == 1) { b = std::max(b, 3 * n - 4); if (n == 2) b = 2; if (n == 3) b = 6; if (n == 4) b = 10; }
  if (n == 2 && w >= 2) b = std::max(b, 4 * w - 1);   // two keys: valid for w>=2 (SORT(2,1)=2)
  if (n == 2 && w == 2) b = 9;
  b = std::max(b, lbSort(n - 1, w));          // restriction: fix a key to 0...0
  if (w > 1) b = std::max(b, lbSort(n, w - 1)); // restriction: fix a bit column
  return b;
}
inline int lbCheck(int n, int w) {
  if (n <= 1 || w < 1) return 0;
  int b = n * w - 1;
  if (n == 2 && w == 2) b = 5;
  b = std::max(b, lbCheck(n - 1, w));
  if (w > 1) b = std::max(b, lbCheck(n, w - 1));
  return b;
}

struct Restr { std::vector<int> vars; int c; int lb; std::string name; };   // fix all `vars` to constant c
struct Sigma { int pi[8]; int comp; };                                        // wire x_i -> x_{pi[i]} ^ comp

struct Problem {
  int n, w, N; bool isSort; u64 FULL;
  std::vector<u64> var;       // input tables (normalised: bit a = (a>>i)&1)
  std::vector<u64> tgt;       // distinct non-trivial normalised target classes
  std::vector<char> needed;   // input i is in the support of some target
  std::vector<Restr> restr;   // restriction list for R_RESTR
  std::vector<Sigma> sig;     // non-identity symmetries preserving the target class set

  static u64 nrm_(u64 t, u64 F) { return (t & 1) ? (t ^ F) : t; }
  static int keyval(int x, int i, int w) { int v = 0; for (int j = 0; j < w; j++) v = 2 * v + ((x >> (i * w + j)) & 1); return v; }

  static Problem make(bool sorter, int n, int w) {
    Problem P; P.n = n; P.w = w; P.N = n * w; P.isSort = sorter;
    int N = P.N; int R = 1 << N; P.FULL = (R == 64) ? ~0ULL : ((1ULL << R) - 1);
    for (int i = 0; i < N; i++) { u64 t = 0; for (int a = 0; a < R; a++) if ((a >> i) & 1) t |= 1ULL << a; P.var.push_back(t); }
    std::vector<u64> raw;
    if (sorter) {
      raw.assign(N, 0);
      for (int x = 0; x < R; x++) {
        std::vector<int> ks; for (int i = 0; i < n; i++) ks.push_back(keyval(x, i, w));
        std::sort(ks.begin(), ks.end());
        for (int i = 0; i < n; i++) for (int j = 0; j < w; j++) if ((ks[i] >> (w - 1 - j)) & 1) raw[i * w + j] |= 1ULL << x;
      }
    } else {
      u64 t = 0;
      for (int x = 0; x < R; x++) { bool ok = true; for (int i = 0; i + 1 < n; i++) if (keyval(x, i, w) > keyval(x, i + 1, w)) ok = false; if (ok) t |= 1ULL << x; }
      raw.push_back(t);
    }
    for (u64 t : raw) {
      u64 c = nrm_(t, P.FULL);
      bool triv = (c == 0); for (u64 v : P.var) if (v == c) triv = true;
      if (!triv && std::find(P.tgt.begin(), P.tgt.end(), c) == P.tgt.end()) P.tgt.push_back(c);
    }
    P.needed.assign(N, 0);
    for (u64 t : P.tgt) for (int i = 0; i < N; i++) { u64 m = P.var[i]; if (((t & ~m) << (1 << i)) != (t & m) ) P.needed[i] = 1; }
    // restrictions (key fixed to a constant, bit column fixed to a constant)
    for (int c = 0; c < 2; c++) {
      if (sorter) for (int i = 0; i < n; i++) { Restr r; r.c = c; r.lb = lbSort(n - 1, w); r.name = "key" + std::to_string(i) + "=" + std::to_string(c); for (int j = 0; j < w; j++) r.vars.push_back(i * w + j); P.restr.push_back(r); }
      else {
        { Restr r; r.c = 0; r.lb = lbCheck(n - 1, w); r.name = "key0=0"; for (int j = 0; j < w; j++) r.vars.push_back(j); if (c == 0) P.restr.push_back(r); }
        { Restr r; r.c = 1; r.lb = lbCheck(n - 1, w); r.name = "key" + std::to_string(n - 1) + "=1"; for (int j = 0; j < w; j++) r.vars.push_back((n - 1) * w + j); if (c == 0) P.restr.push_back(r); }
      }
      if (w > 1) for (int j = 0; j < w; j++) { Restr r; r.c = c; r.lb = sorter ? lbSort(n, w - 1) : lbCheck(n, w - 1); r.name = "col" + std::to_string(j) + "=" + std::to_string(c); for (int i = 0; i < n; i++) r.vars.push_back(i * w + j); P.restr.push_back(r); }
    }
    // symmetries: key permutation x complement, kept iff the target class set is invariant
    std::vector<int> kp(n); std::iota(kp.begin(), kp.end(), 0);
    do for (int comp = 0; comp < 2; comp++) {
      Sigma s; s.comp = comp; for (int i = 0; i < 8; i++) s.pi[i] = i;
      for (int i = 0; i < n; i++) for (int j = 0; j < w; j++) s.pi[i * w + j] = kp[i] * w + j;
      bool id = (comp == 0); for (int i = 0; i < N; i++) if (s.pi[i] != i) id = false;
      if (id) continue;
      bool ok = true;
      for (u64 t : P.tgt) {
        u64 im = 0; for (int a = 0; a < R; a++) { int b = 0; for (int i = 0; i < N; i++) b |= (((a >> s.pi[i]) & 1) ^ comp) << i; if ((t >> b) & 1) im |= 1ULL << a; }
        im = nrm_(im, P.FULL);
        if (std::find(P.tgt.begin(), P.tgt.end(), im) == P.tgt.end()) ok = false;
      }
      if (ok) P.sig.push_back(s);
    } while (std::next_permutation(kp.begin(), kp.end()));
    return P;
  }
  static Problem sorter(int n, int w) { return make(true, n, w); }
  static Problem checker(int n, int w) { return make(false, n, w); }
};

inline int opMask(int o) { static const int m[5] = {8, 4, 2, 14, 6}; return m[o]; }
// op o on (A,B) transported along a symmetry: A_img = A^fa, B_img = B^fb, optionally the two arguments swapped
inline int transformOp(int o, int fa, int fb, int sw) {
  int mk = opMask(o), t1[4], t3[4];
  for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) t1[2 * u + v] = (mk >> (2 * (u ^ fa) + (v ^ fb))) & 1;
  for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) t3[2 * a + b] = sw ? t1[2 * b + a] : t1[2 * a + b];
  if (t3[0]) for (int i = 0; i < 4; i++) t3[i] ^= 1;
  int m = 0; for (int i = 0; i < 4; i++) m |= t3[i] << i;
  for (int q = 0; q < 5; q++) if (opMask(q) == m) return q;
  return -1;
}

struct Pruner {
  Problem P; unsigned flags; int L; int N; u64 FULL;
  int depth = 0;
  std::vector<u64> tab; std::vector<int> dj, dk, dop;      // wires, gate descriptors
  std::vector<int> used; std::vector<char> gtgt;            // read counts, gate is a target class
  std::vector<int> present;                                 // per target: how many wires carry it
  int m, u0, U;                                             // missing targets, unused non-target gates, unread needed inputs
  std::vector<int> sm, su0, sU;                             // undo snapshots
  // symmetry state: tied[d][s] = 1 if image of the prefix of length d equals the prefix so far
  std::vector<std::vector<char>> tied;
  int OPT[5][2][2][2];
  // restriction state
  std::vector<std::vector<u64>> rtab; std::vector<std::vector<int>> dead;
  // statistics (per rule: number of rejected candidates)
  long long rej[8] = {0};  // indices: 0 NT 1 ORD 2 SYM 3 UNREAD 4 COUNT 5 SLOT 6 RESTR 7 REACH

  Pruner(const Problem &P_, unsigned f, int L_) : P(P_), flags(f), L(L_), N(P_.N), FULL(P_.FULL) {
    int W = N + L + 1;
    tab.assign(W, 0); dj.assign(L + 1, 0); dk.assign(L + 1, 0); dop.assign(L + 1, 0); used.assign(W, 0); gtgt.assign(L + 1, 0);
    present.assign(P.tgt.size(), 0); sm.assign(L + 2, 0); su0 = sm; sU = sm;
    for (int i = 0; i < N; i++) tab[i] = P.var[i];
    m = (int)P.tgt.size(); u0 = 0; U = 0; for (int i = 0; i < N; i++) if (P.needed[i]) U++;
    tied.assign(L + 2, std::vector<char>(P.sig.size(), 1));
    for (int o = 0; o < 5; o++) for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) for (int s = 0; s < 2; s++) OPT[o][a][b][s] = transformOp(o, a, b, s);
    rtab.assign(P.restr.size(), std::vector<u64>(W, 0)); dead.assign(P.restr.size(), std::vector<int>(L + 2, 0));
    for (size_t r = 0; r < P.restr.size(); r++) for (int i = 0; i < N; i++) rtab[r][i] = restrictT(tab[i], P.restr[r]);
  }
  int wires() const { return N + depth; }
  int missing() const { return m; }
  bool complete() const { return m == 0 && u0 == 0; }
  u64 nrm(u64 t) const { return (t & 1) ? (t ^ FULL) : t; }
  u64 restrictT(u64 t, const Restr &r) const {
    for (int p : r.vars) {
      u64 mk = P.var[p]; int s = 1 << p;
      if (r.c) { u64 t1 = t & mk; t = t1 | (t1 >> s); } else { u64 t0 = t & ~mk & FULL; t = t0 | (t0 << s); }
    }
    return nrm(t & FULL);
  }
  u64 apply(int j, int k, int o) const {
    u64 u = tab[j], v = tab[k], r;
    switch (o) { case 0: r = u & v; break; case 1: r = u & ~v; break; case 2: r = ~u & v; break; case 3: r = ~u & ~v; break; default: r = u ^ v; }
    return nrm(r & FULL);
  }
  int tgtIndex(u64 x) const { for (size_t t = 0; t < P.tgt.size(); t++) if (P.tgt[t] == x) return (int)t; return -1; }

  void pop() {
    depth--; int g = depth;
    used[dj[g]]--; used[dk[g]]--;
    int t = tgtIndex(tab[N + g]); if (t >= 0) present[t]--;
    m = sm[g]; u0 = su0[g]; U = sU[g];
  }

  // closure test for the case rem == m: every remaining gate must create a distinct missing target
  bool closureOK() const {
    std::vector<u64> w(tab.begin(), tab.begin() + N + depth);
    std::vector<char> have(P.tgt.size()); for (size_t t = 0; t < have.size(); t++) have[t] = present[t] > 0;
    int left = m; bool prog = true;
    while (left && prog) {
      prog = false;
      for (size_t t = 0; t < have.size() && left; t++) if (!have[t]) {
        bool ok = false; u64 T = P.tgt[t];
        for (size_t k = 1; k < w.size() && !ok; k++) for (size_t j = 0; j < k && !ok; j++) {
          u64 u = w[j], v = w[k]; u64 r[5] = {u & v, u & ~v, ~u & v, ~u & ~v, u ^ v};
          for (int o = 0; o < 5; o++) if (nrm(r[o] & FULL) == T) { ok = true; break; }
        }
        if (ok) { have[t] = 1; w.push_back(T); left--; prog = true; }
      }
    }
    return left == 0;
  }

  bool push(int j, int k, int o) {
    int g = depth, n = N + g;
    u64 x = apply(j, k, o);
    if (flags & R_NT) {
      if (x == 0) { rej[0]++; return false; }
      for (int i = 0; i < n; i++) if (tab[i] == x) { rej[0]++; return false; }
    }
    if ((flags & R_ORD) && g > 0 && k != n - 1) {
      bool lt = (k < dk[g - 1]) || (k == dk[g - 1] && (j < dj[g - 1] || (j == dj[g - 1] && o < dop[g - 1])));
      bool eq = (k == dk[g - 1] && j == dj[g - 1] && o == dop[g - 1]);
      if (lt || (eq && (flags & R_NT))) { rej[1]++; return false; }
    }
    // symmetry: image of the prefix must not be lexicographically smaller
    if ((flags & R_SYM) && !P.sig.empty()) {
      std::vector<char> &tp = tied[g + 1]; const std::vector<char> &tq = tied[g];
      bool bad = false;
      for (size_t s = 0; s < P.sig.size() && !bad; s++) {
        tp[s] = 0; if (!tq[s]) continue;
        const Sigma &sg = P.sig[s]; int top = (1 << N) - 1;
        int j2 = j < N ? sg.pi[j] : j, k2 = k < N ? sg.pi[k] : k;
        int fj = sg.comp ? (j < N ? 1 : (int)((tab[j] >> top) & 1)) : 0;
        int fk = sg.comp ? (k < N ? 1 : (int)((tab[k] >> top) & 1)) : 0;
        int sw = 0; if (j2 > k2) { std::swap(j2, k2); sw = 1; }
        int o2 = OPT[o][fj][fk][sw];
        // compare key (k,j,o) lexicographically
        int cmp = (k2 != k) ? (k2 < k ? -1 : 1) : (j2 != j) ? (j2 < j ? -1 : 1) : (o2 != o) ? (o2 < o ? -1 : 1) : 0;
        if (cmp < 0) bad = true; else if (cmp == 0) tp[s] = 1;
      }
      if (bad) { rej[2]++; return false; }
    }
    // commit
    sm[g] = m; su0[g] = u0; sU[g] = U;
    tab[n] = x; dj[g] = j; dk[g] = k; dop[g] = o;
    for (int q : {j, k}) if (++used[q] == 1) { if (q < N) { if (P.needed[q]) U--; } else if (!gtgt[q - N]) u0--; }
    int t = tgtIndex(x);
    if (t >= 0) { gtgt[g] = 1; if (present[t]++ == 0) m--; } else { gtgt[g] = 0; u0++; }
    depth++;
    int rem = L - depth;
    bool bad = false; int which = 0;
    if (flags & R_UNREAD) { if (U > 2 * rem) { bad = true; which = 3; } }
    if (!bad && (flags & R_COUNT)) {
      if (m > rem) { bad = true; which = 4; }
      
    }
    if (!bad && (flags & R_REACH) && m > 0 && m == rem && !closureOK()) { bad = true; which = 7; }
    if (!bad && (flags & R_SLOT)) {
      if (m == 0 ? (u0 > 0) : (rem + m < U + u0)) { bad = true; which = 5; }
    }
    if (!bad && (flags & R_RESTR)) {
      for (size_t r = 0; r < P.restr.size() && !bad; r++) {
        const Restr &R = P.restr[r];
        u64 rt = restrictT(x, R); bool d = (rt == 0);
        if (!d) for (int i = 0; i < n; i++) if (rtab[r][i] == rt) { d = true; break; }
        rtab[r][n] = rt; dead[r][depth] = dead[r][depth - 1] + (d ? 1 : 0);
        int unread = 0; for (int p : R.vars) if (used[p] == 0) unread++;
        if (R.lb + dead[r][depth] + (unread + 1) / 2 > L) { bad = true; which = 6; }
      }
    }
    if (bad) { rej[which]++; pop(); return false; }
    return true;
  }
};
}  // namespace prune
