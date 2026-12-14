// enum_pruned.cpp -- clean DFS enumerator driving prune.h.  Test driver and reference hook.
// usage: enum_pruned KIND(s|c) n w L [flags=255] [maxnodes=0(no cap)] [all=0]
//   Searches for circuits with <= L gates computing all target classes.  nodes = DFS entries (partial circuits that
//   passed every enabled rule, incl. root); cands = push() calls (candidate gates tested).
//   all=1: do not stop at the first solution; count all (canonical, non-redundant) solutions.
#include "prune.h"
using namespace prune;
static Problem *PP; static Pruner *Q; static int L; static unsigned long long nodes, cands, maxnodes, nsol; static bool found, cap, allmode;
static std::vector<std::array<int,3>> sol;
static void dfs() {
  nodes++;
  if (maxnodes && nodes > maxnodes) { cap = true; return; }
  if (Q->missing() == 0) {
    if (Q->complete()) { nsol++; if (!found) { found = true; sol.clear(); for (int g = 0; g < Q->depth; g++) sol.push_back({Q->dj[g], Q->dk[g], Q->dop[g]}); } }
    return;
  }
  if (Q->depth == L) return;
  int W = Q->wires();
  for (int k = 1; k < W; k++) for (int j = 0; j < k; j++) for (int o = 0; o < 5; o++) {
    if ((found && !allmode) || cap) return;
    cands++;
    if (Q->push(j, k, o)) { dfs(); Q->pop(); }
  }
}
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: %s s|c n w L [flags] [maxnodes] [all]\n", argv[0]); return 1; }
  bool srt = argv[1][0] == 's'; int n = atoi(argv[2]), w = atoi(argv[3]); L = atoi(argv[4]);
  unsigned fl = argc > 5 ? atoi(argv[5]) : R_ALL; maxnodes = argc > 6 ? atoll(argv[6]) : 0; allmode = argc > 7 && atoi(argv[7]);
  Problem P = Problem::make(srt, n, w); PP = &P; Pruner pr(P, fl, L); Q = &pr;
  auto t0 = std::chrono::steady_clock::now();
  dfs();
  double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("%s(%d,%d) L=%d flags=%u |G|=%zu targets=%zu found=%d nsol=%llu nodes=%llu%s cands=%llu time=%.2fs rej[NT,ORD,SYM,UNREAD,COUNT,SLOT,RESTR,REACH]=%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",
         srt ? "sort" : "check", n, w, L, fl, P.sig.size() + 1, P.tgt.size(), (int)found, nsol, nodes, cap ? "(CAPPED)" : "", cands, s,
         pr.rej[0], pr.rej[1], pr.rej[2], pr.rej[3], pr.rej[4], pr.rej[5], pr.rej[6], pr.rej[7]);
  if (found) {
    // verify the solution by re-simulating from descriptors
    std::vector<u64> t(P.var); for (auto &d : sol) { Pruner &z = pr; (void)z; u64 u = t[d[0]], v = t[d[1]], r; switch (d[2]) { case 0: r = u & v; break; case 1: r = u & ~v; break; case 2: r = ~u & v; break; case 3: r = ~u & ~v; break; default: r = u ^ v; } r &= P.FULL; if (r & 1) r ^= P.FULL; t.push_back(r); }
    bool ok = true; for (u64 g : P.tgt) if (std::find(t.begin(), t.end(), g) == t.end()) ok = false;
    printf("verify=%s gates:", ok ? "OK" : "FAIL"); for (auto &d : sol) printf(" [%d,%d,op%d]", d[0], d[1], d[2]); printf("\n");
  }
}
