# "The sorter must do comparisons": what is true, what is data, what fails

Labels used throughout: **provable** (argument given), **data** (computed on the repo's circuits or by exact SAT here, reproducible with the scripts in this directory), **fails** (an idea that does not work, with the reason), **unknown** (timeout or no argument).

## Summary (plain language)

1. At n=3 the sorter does not have to contain a comparison gate: the repo's best sorters have NO wire equal to a full comparison [k_i<k_j] (or <=) for any pair, even as a top-t-bit prefix comparison with t>=2 (B2: (3,2) 27 gates, (3,3) 50 gates, (3,4) 72 gates; NAND: (3,2) 35, (3,3) 73, (3,4) 110). Only "comparison on distinct keys" (a gate that equals [a<b] only where a != b) appears, and only for one pair. So "3 comparisons present" is false as a structural statement (data), and the obstruction is real, not an artefact (provable: the 7w-4 two-key sorter has the same property).
2. The reduction ORDER3 -> SORT loses: reading the three comparison bits off the sorter's outputs costs at most 8w gates (4 equality tests of 2w-1 each plus 4; provable and verified), and at w=2 at least 8 (exact SAT). With CMP(w)=4w-3 (exact at w=1,2) even a perfect "no sharing" theorem ORDER3 >= 3*CMP gives only 4w-9 <  the 8w-4 target (and < the proved 6w). The arithmetic kills the route.
3. Restrictions that make keys differ in many positions do not force a comparison gate; they turn the comparison into a single literal (provable), and on our pools NO gate equals a comparison of the restricted keys on any decided-bit family D(p,q) (0 of 3,717 circuit-family pairs, data). Comparisons only survive on families where the top bits are shared (near-equal keys) or a key is fixed.
4. Inclusion-exclusion over families (fix-a-key, deciding-bit, near-equal) cannot be made provable because the alive sets overlap by 60-90% (data), exactly the failure recorded in data/machine/perkey_alive.md; the D(p,q) families do not escape it (their mutual overlap is the highest, 0.86-0.87).
5. "No sharing" (NoShare2/3) is true at w=1 (exact) and open at w>=2 (SAT times out); nothing in the repo proves it, and the general direct-sum principle is known to FAIL for B2 circuits (Uhlig mass production, Paul), so it can only be proved for the specific comparison functions.

## 0. What is the target 8w-4

* `data/keystep/PROOF.md`: Checker(n,w) = (n-1)(4w-3) + (n-2); for n=3 that is 8w-5, so **8w-4 = Checker(3,w)+1** (the "row 3" of the key-step ledger: a 3-key B2 sorter needs one gate more than the 3-key checker). It is NOT "two comparators": two B2 comparators are 2(4w-3)=8w-6, plus the combining AND gives the checker 8w-5 (the checker is [k0<=k1] and [k1<=k2]).
* Proved in Lean: SORT(2,w) >= 4w (and 4w-1 earlier), SORT(3,w) >= 2nw+n-3 = 6w. Best known upper bounds in this repo: (3,2) 27, (3,3) 50, (3,4) 72 gates. So the proved 6w, the goal 8w-4 and the constructions (about 17-18w at w=3,4) are far apart; all numbers below are measured against 8w-4.

## 1. Which comparisons are present in the known 3-key sorters (Task 1)

Method (data, `cmplib.py`, `survey.py`, `survey2.py`): every sorter of the pools is re-verified exhaustively (all 2^(3w) inputs), the truth table of every live gate is computed, and compared (also up to complement) with LT_t(i,j)=[prefix_t(k_i)<prefix_t(k_j)] and LE_t(i,j), t=1..w, i<j (LT(j,i)=~LE(i,j) so all orientations are covered). Pools: machine/circuits (best B2), machine/population (94+88 B2 sorters at (3,2),(3,3)), twokey/newupper (annealed 50/72), machine/nand, nand/keykill, nand/keystep_adv, nand/width. 223 circuits, `survey.tsv` has one line per circuit (pairs with full comparison, pairs with any prefix comparison, which t). t=1 is a single 2-input gate on the two top bits and is reported separately: it is not a comparison in any meaningful sense.

| cell | kind | #circuits | min size | pairs with a t>=2 prefix comparison: number of circuits | pairs with FULL comparison (t=w>=2) | circuits with no t>=2 comparison wire |
|---|---|---|---|---|---|---|
| (3,2) | B2 | 94 | 27 | 0 pairs: 8, 1 pair: 85, 3 pairs: 1 | same | 8 |
| (3,2) | NAND | 13 | 35 | 0: 12, 1: 1 | same | 12 |
| (3,3) | B2 | 88 | 50 | 0: 2, 1: 85, 3: 1 | same | 2 |
| (3,3) | NAND | 14 | 73 | 0: 13, 1: 1 | same | 13 |
| (3,4) | B2 | 2 | 72 | 0: 2 | same | 2 |
| (3,4) | NAND | 8 | 110 | 0: 7, 1: 1 | same | 7 |
| (3,1) | B2 / NAND | 1 / 3 | 6 / 11 | w=1: the "comparison" is the 2-input gate ~a&b; B2 AND/OR network: none; NAND: one pair in the 11-gate annealed circuit | | |

Smallest examples (data):
* **Fewer than 3 pairs, even as prefixes: yes, everywhere.** Smallest with NO wire equal to any t>=2 prefix comparison: (3,2) B2 27 gates (`machine/best`; it has one t=1 top-bit gate for one pair), (3,2) NAND 35 (`nand/width/3_2__net13.s1`, no prefix comparison of any t, not even t=1), (3,3) B2 **50** (`newupper/circ_3_3_N50_s4` = `NewUpper.sort33` in Lean, generated from that JSON by `genlean.py`; no comparison wire of any t, not even t=1), (3,4) B2 72, (3,1) B2 6.
* The only circuits with all three pairs are the explicit comparator-style ones: population#93 (60 gates at (3,2)) and population#85 (87 gates at (3,3)); the 85 of 94 (and 85 of 88) circuits with exactly one pair have one fully present comparison, for pair (0,1), (1,2) or (0,2) depending on the circuit (I did not classify the network structure).
* Best size per number of pairs (B2): 0 pairs: 27 / 50 / 72 (at the global optimum or best known); 1 pair: 31 / 54 / --; 3 pairs: 60 / 87. So **the cheapest sorters have 0, not 3, comparisons**; every comparison present costs size.
* Distinct-keys comparisons (data, `restrict_cmp.py` part (a)): a gate may equal [prefix_t(a)<prefix_t(b)] only on inputs where the t-prefixes differ ("keys differ" restriction, which is NOT a subcube). The 50-gate sorter has such a gate for pair (0,1), t=2 and t=3 (1 gate each), the pair counts come out the same as for exact comparisons (same circuits, same pairs), and the 27-gate optimum has none at t>=2. Even this weak notion gives 1 pair, not 3.

## 2. Reduction ORDER3 -> SORT and the "no sharing" claims (Task 2 and addendum)

### 2.1 Definitions

ORDER3(a,b,c) = ([a<b],[a<c],[b<c]) (strict; the <= variant is ORDER3LE; ORDER3D is the same function with don't-cares off the pairwise-distinct keys). CMP(w) = exact B2 size of [a<b], a,b w-bit. Exact synthesis is `synth.py` (SAT, cadical, don't-cares allowed); a result "UNSAT at s" proves size > s, "SAT at s" gives a circuit.

### 2.2 Extraction cost E(w): ORDER3 from the sorter's outputs (provable upper bound, data lower bound)

Given inputs a,b,c and the sorter outputs s0<=s1<=s2 on pairwise distinct keys: let E_x0 = [x=s0], E_x2 = [x=s2] (each an XNOR layer plus an AND tree: 2w-1 gates). Then
[a<b] = E_a0 or E_b2, u = E_a2 or E_b2, [a<c] = E_a0 or not u, [b<c] = E_b0 or not u.
Gates: **4(2w-1) + 4 = 8w**. **Provable** (rank argument: [a<b] iff rank(a)<rank(b); ranks are distinct on distinct keys; rank c is determined by a and b) and verified exhaustively for w=1..4 on all distinct triples (`extra_order3.py`: 0 errors). On inputs with ties it is WRONG (28/64 inputs at w=2), so a version valid with ties costs more (>= one more equality test, ~2w; not constructed). Four tests are needed by this scheme: three non-adaptive equality tests against s0/s1/s2 cannot separate the 6 permutations (checked by hand, not a proof for all schemes).

Exact small values (SAT, data): X(w) := min gates to compute ORDER3 from (a,b,c,s0,s1,s2) restricted to valid points: X(1)=3 (equal to ORDER3(1)=3: at w=1 the sorted outputs help nothing); **X(2) >= 8** (UNSAT at s<=7 for all keys; UNSAT at s<=6 for distinct keys only), upper bound 16 (so X(2) in [8,16]).

### 2.3 Arithmetic: can this route reach 8w-4?

SORT(3,w) >= ORDER3(w) - X(w), where X(w) <= 8w is the cost of any valid extraction (use 8w). With the best conceivable input, an exact "no sharing" statement ORDER3(w) >= 3 CMP(w) - c and CMP(w) = 4w-3 (true at w=1,2; open for w>=3, see table; the proved B2 lower bound for one comparison in the repo/literature is only 2w-1 (Wegener exercise) and 3w-1 in U2 (`checker_size_ge_u2`)):

| quantity | value |
|---|---|
| 3 CMP(w) - c (hypothetical NoShare3, CMP=4w-3) | 12w - 9 - c |
| minus extraction 8w | **4w - 9 - c** |
| needed for the 3-key row | 8w - 4 |
| proved in Lean for 3 keys | 6w |
| break-even extraction cost for 8w-4 | X <= 4w - 5 - c, i.e. fewer than two equality tests (each 2w-1) |

* **fails (exactly, at w=2):** ORDER3(2) <= 15 (three comparators of 5 gates) and X(2) >= 8, so ORDER3(2) - X(2) <= 7 < 12 = 8w-4 regardless of any no-sharing theorem. Even the sorter's true size 27 is far from this bound. At w=1: ORDER3(1)=3, X(1)=3 gives 0.
* Using only the proved 2w-1 per comparison: 3(2w-1) - 8w < 0.
* The reduction is lossy because the extraction (reading ranks off with equalities) is itself ~2 comparators' worth; any reduction "sorter => comparisons" pays an equality-test overhead of order the thing being bounded. Verdict: **fails**; it cannot reach 8w-4 and does not even reach 6w. A reduction would have to avoid equality tests (e.g. restrict to inputs where ranks are known), which is the subject of Section 3.

### 2.4 The "no sharing" claims: exact data at w=1,2 (SAT, 2-minute cap per call)

* NoShare3: ORDER3(w) >= 3 CMP(w) - c.
* NoShare2(i) (disjoint keys): size([a<b],[c<d]) >= 2 CMP(w) - c.
* NoShare2(ii) (shared key): size([a<b],[a<c]) >= 2 CMP(w) - c. Also tried: the chain [a<b],[b<c] (SHARE2B).

SAT results (exact, `problems.py`, `sat_results.txt`; "UNSAT at s" = size > s proved, "SAT" = circuit found; all numbers are B2 gate counts; CMP upper bound 4w-3 from the ripple/mux comparator):

| quantity | w=1 | w=2 | w=3 |
|---|---|---|---|
| CMP(w) = [a<b] | **1** (exact) | **5** (exact: UNSAT at 4, SAT at 5; = 4w-3) | <= 9; UNSAT at s=7 and s=8 and SAT at 9 all TIMEOUT (so unknown whether 3w-1=8 or 4w-3=9) |
| [a<=b] | same as CMP (1) | not run | not run |
| NoShare2(i) DISJ2: [a<b],[c<d] | **2** = 2 CMP (exact: true) | in [8, 10]: UNSAT at s=7; s=8, 9, 10 all TIMEOUT (2 CMP = 10 would be the claim) | not run |
| NoShare2(ii) SHARE2: [a<b],[a<c] | **2** = 2 CMP (exact: true) | in [8, 10]: UNSAT at 7; s=8, 9, 10 TIMEOUT | not run |
| SHARE2B chain [a<b],[b<c] | **2** (exact: true) | in [8, 10]: UNSAT at 7; s=8, 9 TIMEOUT | not run |
| NoShare3 ORDER3: ([a<b],[a<c],[b<c]) | **3** = 3 CMP (exact: true, c=0; also for <=: 3) | in [9, 15]: UNSAT at s<=8 (both encodings; s=9 TIMEOUT, s=12..15 TIMEOUT); 3 CMP = 15 | not run |
| X(w): ORDER3 from (a,b,c,s0,s1,s2) | 3 (UNSAT 2, SAT 3) | **>= 8**: UNSAT at s<=7 (distinct keys: UNSAT at s<=6) | not run |

Verdict on the claims (data, all at the 2-minute cap): NoShare2(i), NoShare2(ii), the chain version and NoShare3 are **true at w=1 with c=0** (exact). At w=2 they are **unknown**: the exact value lies strictly above the trivial lower bound 2 CMP - 2 = 8 resp. 3 CMP - 6 = 9 but the matching upper bounds 10 resp. 15 could not be refuted (no circuit below them was found either: SAT calls at s<=14 did not return, the solver is slow on these instances with 256/64 rows). So the data neither supports sharing (no saving found) nor proves NoShare. The smallest nontrivial statement not excluded is "ORDER3(2) = 15" vs the exact lower bound 9.


What our gate-elimination tools prove for these (provable): for NoShare2(i): fix the second group (c,d) to constants: every gate reading one of the 2w variables collapses (>= w gates since a gate reads <=2 variables) and what remains computes [a<b], so size >= (lower bound for one comparator) + w >= (2w-1)+w = 3w-1 (B2 proved bound 2w-1 only), against the target 2 CMP - c = 8w-6. For NoShare2(ii) fixing c gives >= (2w-1) + ceil(w/2). The repo's U2-only elimination (`u2_two_kill`, 3w-1) and the key-step ledger reach 4w, 6w for sorters but contain no statement of the form "second comparison adds a full comparator". Nothing proves NoShare at B2 for w>=2.

How NoShare3 would imply a sorter row: only through 2.3: SORT >= 3 CMP - c - 8w. It would give 4w-9-c at best (below the proved 6w). So **even a true NoShare3 does not help**; a *two*-comparison version helps even less (2 CMP - 8w < 0).

## 3. Restrictions that make keys differ in many positions (Task 3)

Subcubes = fix bits to constants or identify bits (with or without negation). Provable facts:

* **provable:** if on a subcube keys a,b agree (identified) above position p and b_p = not a_p ("decided at p"), then [a<b] restricted = the literal not a_p. Any restriction making the keys differ at a set P of positions turns the comparison into the literal at the first position of P (after the free common prefix): no comparator remains. Restricting to "keys differ in all positions" makes [a<b] = not a_0.
* **provable:** on a subcube the comparison [a<b] restricted is either constant, a literal, or a genuine comparison of the free common prefix (the "near-equal" families, where keys agree on the top bits after identification).
* **data** (`restrict_cmp.py`, part (b), all pool sorters; a circuit-family pair counts if a live gate non-constant/non-literal on the family equals a t>=2 comparison LT/LE of two restricted keys, up to complement):

| cell | kind | fix a key to 0/1 | deciding-bit D(p,q) | near-equal | differ-on-set P (pair 01) |
|---|---|---|---|---|---|
| (3,2) | B2 | 531/564 | **0/846** | 172/188 | 189/282 (only via key 2) |
| (3,2) | NAND | 51/78 | **0/117** | 14/26 | 0/39 |
| (3,3) | B2 | 523/528 | **0/2376** | 352/352 | 464/616 (only via key 2) |
| (3,3) | NAND | 50/84 | **0/378** | 36/56 | 1/98 |

So after any decided-bit restriction NO sorter gate is a comparison of the restricted keys (0 of 3,717 circuit-family pairs); the "forced" gates are muxes selected by the decided literal. After fixing a key the remaining 2-key sorter contains comparisons in most B2 circuits (but not the 7w-4 optimum, see Section 4). So the user's restriction idea makes "a comparison gate is forced" **false** on D(p,q), and the hits on fix/near-equal families are not forced either (the optimal 2-key sorter has none).
* "Distinct keys" is not a subcube; there the optimal 2-key circuit does have a gate equal to the comparison on distinct inputs (Section 4), which is a don't-care statement, not provable as a forced gate.

## 4. Honest obstruction: sorters need not contain comparison gates (Task 4)

* **provable + data (`obstruction.py`)**: the 2-key B2 sorter with 7w-4 gates: d_j = a_j xor b_j (w gates); compare chain s_j = d_j ? a_j : s_{j+1} initialised with the raw wire a_{w-1} (3 gates per bit, 3w-3 total); p_j = s_0 and d_j; min_j = a_j xor p_j, max_j = b_j xor p_j; top bit min_0 = a_0 and b_0, max_0 = a_0 or b_0. It sorts (exhaustive, w=2,3,4) and **no wire equals any prefix/full comparison** of the two keys (including t=1). Reason: the state s_0 is "a's bit at the first differing position" = [a>b] only when a != b (when a=b it is a_{w-1}, arbitrary). Because the swap mask is p_j = s_0 and d_j, the value of s_0 is never needed on ties.
* Three keys: the 50-gate (3,3) circuit and the 72-gate (3,4) circuit and the 35-gate NAND (3,2) circuit contain no comparison wire of any prefix length.
* Other mechanisms (design, not all built here): bucket/counting sorters compute thresholds [k >= v] against constants, not key-vs-key comparisons; bitwise selection with prefix-equality chains (E_t = [prefix_t(a)=prefix_t(b)]) uses equality, whose complement-free "first difference" bit is a mux not a comparison; rank-by-counting outputs use sums of pairwise comparisons only in the explicit rank circuits (population#93/#85, which are 2x larger than the optimum).
* Smallest explicit sorter with no full (and no t>=2 prefix) comparison gate for any pair: B2 (3,1): 6 gates (AND/OR network, w=1 comparison would be ~a&b); (3,2): 27 gates (`machine/best`, only a t=1 top-bit gate); (3,3): 50 gates (no comparison wire of any t).

## 5. Families (Task: second addendum)

Provable form of the adversary idea: families F_1..F_m of subcube restrictions, each forcing >= g_i alive gates, with the forced sets disjoint or with bounded overlap, then |circuit| >= |union| >= sum g_i - sum overlaps (Bonferroni). "Alive in F" = live gate whose function on the family cube is non-constant and not a free literal; alive(F) contains a circuit for the restricted outputs, so |alive(F)| >= size of the restricted problem.

Families (all realised as (affine) subcubes by fixing/identifying bits; `families.py`):
* (i) key k := 0^w or 1^w (6 families): leaves a 2-key sorter, so **provable g_i >= 4w** (Lean: SORT(2,w) >= 4w).
* (ii) D(p,q), p != q: keys i,j agree (identified) above p and b_p = not a_p; third key k agrees with a reference key above q and differs at q (q<p: differs from both i and j at q; q>p: agrees with the reference above q, differs at q, hence differs from the other at p). All are subcubes (identify bits, negated literal at the deciding bit). Both directions of the decision occur in each family (a_p is free). NOT realisable as a subcube (so not in the lists): "the keys are pairwise distinct", "k lies strictly between i and j", and "third key decided at q relative to both others when q>p" unless it is identified with one of them above q (then it is decided against the other at p, which is what is used). Counts: 9 families at w=2, 27 at w=3 (3 pairs x all (p,q) x reference).
* (iii) near-equal: all three keys identified on the top w-t bits (common free prefix, or fixed 0), free on the low t bits, t=1..w-1 (t=w is the whole cube).

Data (`run_families.py`, `report_families.py`, `families_D.py`, `ov_extra.py`; all pool circuits, 8w-4 = 12 at w=2, 20 at w=3). "Bonf(S)" = sum of g_i minus all pairwise overlaps over a subset S of families; |union| >= Bonf(S).

| cell | kind | #circ | g_fix min/med/max | g_D min/med/max | g_near min/med/max | mean overlap/min(g) over family pairs | D-D pairs |
|---|---|---|---|---|---|---|---|
| (3,2) | B2 | 94 | 9/22/53 | 5/18/33 | 12/23/49 | 0.74 | 0.87 |
| (3,2) | NAND | 13 | 14/30/82 | 8/20/57 | 12/27/65 | 0.71 | 0.85 |
| (3,3) | B2 | 88 | 18/39/84 | 5/34/59 | 12/45/81 | 0.80 | 0.86 |
| (3,3) | NAND | 14 | 28/52/140 | 12/53/129 | 13/59/176 | 0.81 | 0.86 |

* g_fix >= 4w holds in the data (min 9 vs 8, 18 vs 12, 14 vs 8, 28 vs 12): provable lower bound 4w, data minimum about 1.1-2.3 times larger.
* Best single family per circuit: min over circuits of the largest g_fix = 22 (w=2 B2), 35 (w=3 B2): above 8w-4 (12, 20); D-only: 13 and 29, also above 8w-4. So in data **a single family already shows more than 8w-4 alive gates in every pool circuit**; but this is not forced (provable g is only 4w for fix, nothing for D).
* Inclusion-exclusion: the best Bonferroni subset over ALL families has size 2 (median over circuits at w=2 B2 of the best Bonferroni by subset size 1/2/3/4: 32/36.5/35/28, so sizes 3 and 4 are worse than 2); the all-family Bonferroni is hugely negative (-810 at w=2, -8159 at w=3). For D-only subsets: best-of-size median 21/22/15/1.5 (w=2 B2), 42/47/39/19 (w=3 B2): 4 D families already lose to overlaps. The median gain from adding a second family to the best single one is only +1 (D-only, w=2) to +10 (all families, w=3). **No circuit has a family subset whose Bonferroni bound reaches the target by combining forced sets**: with only provable g_i = 4w (fix) the bound is max(4w, ...) because the overlap is not controlled (fix-fix overlap fraction 0.69-0.75).
* Best family subset per circuit (JSON field `best`): for the 27-gate optimum at w=2: {fix0=1, fix2=0}: Bonf 26; for N50 at w=3: {fix2=1, D(p=0,q=1)}: 49 of 50.
* Exact search: not done beyond the pools (an adversary search "(3,2) sorter with every family alive <= 11" is a size-27+ circuit SAT with counting constraints, beyond the 2-minute cap).

**Relation to data/machine/perkey_alive.md.** That note measures, per key i, A_i = gates alive when key i is free and the others sit at a fixed base assignment; it finds |A_i| >= c w log n, joint fraction |A_i∩A_j|/|A_i| = 0.3-0.77 (0.38-0.93 for adjacent keys), sum of exclusive counts sum|E_i| = 0.07-0.44 of n w log2 n at the worst base for batcher/insertion/bucket-type families with n=4..32 (the table's per-family minima; up to 16 for bucket circuits at their best base), so the per-key alive counts cannot be charged. Differences here: (1) families restrict two keys structurally (agree above p, decide at p, third decided at q) instead of one free key against fixed distinct values, so every family contains an actual (3-key) decision pattern, not a one-key scan; (2) families are subcubes, hence usable with the repo's restriction/elimination machinery. **Does (ii) escape the failure? No (data):** D-D overlap fraction is 0.85-0.87 on average (min 0.28-0.42), higher than the fix-fix or fix-D pairs (0.61-0.75), i.e. the D families are the MOST redundant. Only about 5-14% of all family pairs overlap in less than half of the smaller set. The "gates of its own" of a D family are few, so the inclusion-exclusion bound is dominated by the single largest family.

## 6. Literature note (direct sum / mass production), status of each statement

* **Repo-verified (second-hand through Wegener 1987, per `data/external/keystep_literature.md` section 4.4 and `LITERATURE.md` rows 1.35/1.36/1.6; I did not re-read the sources):** Uhlig (1974, 1984), [W87] Thm 10.2.3: C(r x f) <= 2^n/n + o(2^n/n) for every f in B_n when log r = o(n/log n): r disjoint copies of a hard function cost about as much as one, so **no direct-sum theorem holds for B2 circuits in general**. Paul 1976 (TCS 2, 383-396, "Realizing Boolean functions on disjoint sets of variables"): the same for OR(r x f) by a different method. Galbiati-Fischer 1981: for MONOTONE circuits C_m(f x g) = C_m(f) + C_m(g) ([W87] Thm 10.2.2); title/venue not recorded in the repo.
* Feder-Kushilevitz-Naor-Nisan, "Amortized communication complexity" (SICOMP 1995): the analogous direct-sum question for deterministic communication complexity; I recall that amortized cost can be asymptotically smaller than the single-copy cost, with only a weaker (square-root type) amortization bound known in general. **From memory, unverified; exact statement not recalled.**
* Consequence for this file: Uhlig's savings need functions of near-maximal complexity (2^n/n gates), so they do not threaten linear-size bounds like CMP(w), but they show NoShare cannot be derived from a general principle; only specific eliminations can prove it. The only "elimination-provable direct sums" the repo knows are special classes ([HN08] lemmas, Blum-Seysen).

## 7. Files

`cmplib.py` (pool loader/exhaustive verifier, comparison detector), `survey.py`/`survey2.py`/`survey.json`/`survey.tsv` (Task 1), `extra_order3.py` (8w extraction, verified), `synth.py`/`synth2.py`/`problems.py`/`sat_batch.sh`/`sat_results.txt` (exact SAT, 2-minute cap per call: `timeout 120`; cadical via pysat), `families.py`/`run_families.py`/`report_families.py`/`families_D.py`/`ov_extra.py`/`families.json` (Section 5), `restrict_cmp.py` (Section 3), `obstruction.py` (Section 4).
