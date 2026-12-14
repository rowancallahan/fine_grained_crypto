# PRUNE: pruning rules for exhaustive B2 circuit enumeration of sorters / checkers

Files: `prune.h` (header-only C++17 library), `enum_pruned.cpp` (clean DFS enumerator = test driver; copy of the
`data/b41/sfix.cpp` search generalised to sort(n,w)/check(n,w)). Nothing in `data/b41` was edited.

Build / run: `g++ -O2 -std=c++17 -o ep enum_pruned.cpp ; ./ep KIND n w L [flags=255] [maxnodes] [all]`
(KIND `s` sorter, `c` checker; finds circuits of <= L gates; `all=1` enumerates every canonical solution).

## Conventions
Wires 0..N-1 are inputs (bit p = i*w+j), then gates. Wire = function class {f,~f}, stored normalised (0 at all-zero input),
u64 truth table (N = n*w <= 6; widen the typedef/bit ops for N=8). A gate is `(j,k,o)`, j<k, o in 0..4 =
`u&v, u&~v, ~u&v, ~u&~v, u^v` on the stored tables (the 5 non-trivial classes of a B2 gate on two classes; same as sfix.cpp).
Targets = the distinct non-trivial output classes (sorter: n*w output bits; checker: 1). Goal: a circuit of <= L gates
containing every target class as a wire. Let `rem` = L - (#gates so far), `m` = #target classes not yet present,
`U` = #inputs in the support of some target that no gate reads yet, `u0` = #non-target gates not yet read by any gate.
Throughout, "final circuit" means a *non-redundant* one (below); a minimum circuit is non-redundant, so
searching only non-redundant circuits loses nothing.

## Rules (flag bit; predicate on partial circuit; one-line soundness)

| flag | rule | prune when | soundness (one line) |
|---|---|---|---|
| `R_NT`=1 | 1a no trivial / duplicate gates | new class is 0, an input literal, or equals an earlier wire class | the gate can be deleted and its readers rewired to the equal wire (B2 gates absorb the negation), giving a smaller circuit. |
| `R_ORD`=2 | 1b canonical order | gate i+1 does not read gate i and key(k,j,o) < key of gate i | among topological orders of one DAG take the lex-smallest key sequence; swapping an out-of-order independent adjacent pair keeps all input indices of the two gates (neither reads the other) and makes position i smaller, so the minimum has no such pair. |
| `R_SYM`=4 | 2 input symmetry | for some sigma in G the image of the prefix (gate-by-gate keys) is lex-smaller than the prefix | G = {key permutations x complement-of-all-inputs} that map the target class set to itself (computed, not assumed: sorter gets all n!*2; checker only reverse-keys+complement); sigma maps solutions to solutions of equal size and relabels keys; take the global lex-minimum key sequence over all (sigma, order): it is <= every sigma-image prefix at every length and also satisfies 1b, so one representative per orbit survives. Complement of an input only permutes the 5 ops (and tracks normalisation flags `tab[w][all-ones]`), so images are again valid circuits. NOTE the checker is NOT invariant under plain key permutation or plain complement (only the combination), the code finds this by the invariance test. |
| `R_UNREAD`=8 | 3 unread inputs | `U > 2*rem` | each new gate first-reads at most 2 inputs and every target-support input must be read by some gate. |
| `R_COUNT`=16 | 4 missing targets | `m > rem` (this also forces target gates when rem==m) | each new gate creates at most one class, and a target class absent now needs its own new gate. |
| `R_SLOT`=32 | 3+4 combined slot count | `rem + m < U + u0`; and `m==0 && u0>0` | the new gates have 2R input slots (R<=rem). Needed: one slot per unread needed input (U), one per currently unused non-target gate (u0, an unused non-target gate would be deleted), and one per *new non-target* gate (R-m of them, each must be read by a later gate, the last new gate must be a target). These read different wires so the slots are distinct: 2R >= U+u0+(R-m), i.e. R+m >= U+u0, so rem+m >= U+u0. With m==0 no further gate may be added (its last gate would be an unused non-target) so any u0>0 is dead. |
| `R_REACH`=128 | 4' reachability closure | `m == rem` and the missing targets cannot all be created one after another from current wires + earlier-created targets (greedy closure, monotone so greedy is exact) | with rem==m every remaining gate must be a target gate (by 4), hence each is a one-step op of earlier wires; greedy closure decides this exactly. |
| `R_RESTR`=64 | 5 restriction + touch lemma | for some restriction rho: `LB(rho) + dead_rho + ceil(unread_rho/2) > L` | Fix variable set rho to constant c. Every gate's restriction is a constant, an input literal, a repeat of an earlier restricted class (dead), or the first occurrence of a new non-trivial class. The distinct non-trivial classes form a circuit of K gates computing the restricted targets (each first occurrence is one B2 op of two earlier classes/literals), so K >= LB(rho). Gates in the circuit = K + dead. Dead is monotone in the prefix (it depends only on earlier wires), and every future gate that reads a still-unread rho variable is dead (op(c,B) is a constant or B's class: the touch lemma), a gate reading two rho variables counts once, hence the ceil(unread/2). |

Restrictions used (`Problem.restr`): sorter(n,w): fix any one key to all-0 or all-1 -> sort(n-1,w); fix any bit column to all-0
or all-1 -> sort(n,w-1) (equal column drops out of the lexicographic order). Checker(n,w): fix key0=0 or last key=1 -> check(n-1,w);
any bit column constant -> check(n,w-1). The bound LB comes from `lbSort`/`lbCheck` in `prune.h` (SORT(2,1)=2, SORT(3,1)=6, SORT(4,1)=10,
SORT(2,2)=9, CHECK(2,2)=5, 3n-4 for w=1, 4w-1 for n=2 and w>=2 (NOT w=1: that gave a bogus bound 3 and
was a real bug caught by the self-test), nw-1 for checkers, monotone in n and w). Edit these tables as more exact values become known; every
entry must be a true lower bound or the rule becomes unsound. For sort(4,1) only SORT(3,1)=6 enters (not circular).

Sanity of the ordering/symmetry argument was checked by exhaustively counting solutions: with 1a/1b alone and with all of 1a,1b,3,4,4',5 but no symmetry the count of canonical
optimal circuits is identical (sort(3,1): 12 = 12; check(2,2): 65 = 65), so rules 3/4/4'/5 never remove a solution; adding R_SYM leaves >= 1 per orbit (4 resp. 39).

## Node counts (nodes = DFS entries, i.e. partial circuits that passed every enabled rule, root included; cands = candidate gates tested)
Reference: `b41/sfix.cpp 9` = 72,681,179 nodes; `./ep s 4 1 9 19` (R_NT|R_ORD|R_COUNT) reproduces **exactly 72,681,179**.

### sort(4,1), L=9 (refutation: no 9-gate circuit, so SORT(4,1) >= 10). Times on one core.
| enabled rules | nodes | cands | time |
|---|---|---|---|
| NT+ORD+COUNT (= sfix reference) | 72,681,179 | 1.41e10 | 204 s |
| + UNREAD | 72,681,179 | | (no effect) |
| + SLOT | 72,681,179 | | (no effect) |
| + SYM | 3,872,155 | 7.5e8 | 22 s |
| + RESTR | 8,121,479 | 1.44e9 | 25 s |
| + REACH | 1,412,075 | 2.1e8 | 51 s |
| ALL (255) | **33,598** | 4.7e6 | 1.6 s |
| ALL minus NT | 49,126 | | 3.0 s |
| ALL minus ORD | 85,413 | | 7.8 s |
| ALL minus SYM | 568,553 | | 23.8 s |
| ALL minus RESTR | 71,306 | | 3.1 s |
| ALL minus REACH | 479,869 | | 3.1 s |
| ALL minus UNREAD / COUNT / SLOT | 33,598 each | | 1.5 s (subsumed on this instance) |

Positive control: `./ep s 4 1 10 255` finds the 10-gate sorter (verified by re-simulation) after 48,035 nodes; `all=1` gives exactly 1 canonical solution.
`./ep s 3 1 6` and `./ep c 2 2 5` and `./ep s 2 2 9` find 6-, 5- and 9-gate circuits with all rules on (sort(2,2) L=8 refuted: 196,520 nodes, found at 9). Nothing is ever found below the known optimum
(sort(3,1) L=5, check(2,2) L=4, sort(4,1) L=9, sort(2,2) L=8 all refuted with all rules on).

### Small instances: each rule alone / all / leave-one-out (nodes)
| instance | none(0) | NT | NT+ORD | SYM | UNREAD | COUNT | SLOT | RESTR | REACH | ALL | -NT | -ORD | -SYM | -RESTR | -REACH |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| sort(3,1) L=5 (refute) | 178,897,966 | 36,808,333 | 3,656,880 | 15,130,174 | 153,585,466 | 1,252 | 148,576,126 | 2,348,029 | 22 | 5 | 5 | 5 | 22 | 5 | 83 |
| check(2,2) L=4 (refute) | 11,926,531 | 6,417,187 | 1,120,562 | 5,967,643 | 5,851,531 | 114,031 | 260,131 | 1,352,491 | 1,531 | 493 | 571 | 625 | 850 | 493 | 7,605 |
| sort(3,1) L=6 (first solution) | 194,749,661 | 12,744,747 | 2,404,171 | 98,839,007 | 153,405,911 | 1,079 | 113,837,559 | 291,318 | 6,172 | 9 | 12 | 9 | 11 | 9 | 159 |
| check(2,2) L=5 (first solution) | 341,233,345 | 133,383,798 | 18,098,586 | 340,565,819 | 206,111,470 | 2,443,293 | 4,846,420 | 38,519,785 | 23,497 | 8,684 | 12,588 | 13,838 | 8,684 | 8,684 | 163,391 |

(First-solution rows depend on the move order; refutation rows are order independent. SYM alone on sort(3,1) L=5 gives 11.8x = ~|G|=12.)
All-solutions mode (nodes) sort(3,1) L=6: NT+ORD 126,222,650; +SYM 21,299,792; ALL 107. check(2,2) L=5: 49,147,346 / 32,091,522 / 16,723.

Observations: REACH and COUNT dominate the tail (most refuted nodes die at rem==m); SYM gives ~|G|-fold on the top levels and the biggest *relative* gain when
combined with ORD; RESTR is what makes the L=9 sort(4,1) proof cheap without REACH (each fixed input must be read by <= 3 gates, since the restricted sort(3,1) needs 6).
UNREAD and SLOT are valid but weak at these sizes (never binding for sort(4,1); SLOT matters only for check(2,2): 929 cutoffs in the L=5 run); they may matter
more for 2-key/large-w instances where many inputs are unread late in the search.

## How the k2 enumerator can call it
```cpp
#include "prune.h"
prune::Problem P = prune::Problem::sorter(2,3);          // or ::checker(n,w);  N=n*w<=6
prune::Pruner  Q(P, prune::R_ALL, L);                    // L = max #gates (searches <= L)
void dfs(){                                              // wires = Q.wires() = N + Q.depth
  if (Q.missing()==0) { if (Q.complete()) report(Q.dj,Q.dk,Q.dop,Q.depth); return; }
  if (Q.depth==L) return;
  for (int k=1;k<Q.wires();k++) for (int j=0;j<k;j++) for (int o=0;o<5;o++)
    if (Q.push(j,k,o)) { dfs(); Q.pop(); }               // push() leaves Q unchanged when it returns false
}
```
Requirements/caveats: use the same op numbering and normalised-class convention; gate must be pushed with j<k; the enumerator must try *all* (j,k,o) at every
node (R_ORD/R_SYM assume the lex-min circuit is reachable). Do not combine with an enumerator that already applies its own different canonical order
(use one ordering rule only). Searching "<= L" is intended; for an iterative-deepening proof run L = best-1 and expect no solution. For sorters with w>=2 where a
restriction has no known LB (LB=0) R_RESTR is vacuous; add entries to `lbSort/lbCheck` or push extra `Restr{vars,c,lb,name}` onto `P.restr`
(any set of variables fixed to a constant is allowed as long as `lb` is a true lower bound for the nontrivial restricted targets).
Tables are u64, so N<=6 as shipped (sort(2,3), check(2,3), sort(3,2), sort(6,1) ...); N=8 (2 keys x 4 bits) needs a 256-bit table type.

## Status of the lower-bound table entries (rule 5)

Rule 5 is only as sound as its table. Status (per the k2 lead and origin/main):
- Lean-proved: SORT(n,1) >= 3n-3 (n >= 3), SORT(n,w) >= 2nw+n-3 (n >= 3), SORT(2,w) >= 4w-1 (w >= 2, `two_key_lower_bound_4w1`, TwoKeyLift.lean on main), CHECK(2,2) >= 5, CHECK(4,1) >= 5, SORT(2,1) = 2, SORT >= nw.
- Computational only: SORT(4,1) = 10 (C++ enumeration), SORT(2,2) = 9 (SAT). Any search result that uses these inside rule 5 inherits that status. Never use SORT(n,w) itself inside the SORT(n,w) search (the code only uses restricted, strictly smaller instances).
