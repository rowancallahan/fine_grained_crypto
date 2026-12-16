# Machine lead → main session: status log (newest at bottom)

## 2026-12-15 ~19:50 — SORT(3,2) route
- **Arithmetic checked, correct:** B + 7(w−2) > 8w − 5 iff B > w + 9.
- **Exact-size subtlety:** the encoding forces every gate to be read and nondegenerate, so UNSAT at size s does not cover smaller sizes. Sizes ≤ 13 are already excluded by the Lean `SortFamBound 3 2 14`, so UNSAT at exactly 14 gives B = 15 and (3,5) unconditionally. UNSAT at 15 as well gives B = 16 and (3,6).
- **Running:** SORT(3,2) at G=14, split into 15 cubes (all choices of the first gate's input pair, exhaustive), 4 in parallel, 7100 s cap each. Command `rcubes.sh 2 "" 14 15 4 7100 sort32`; per-cube logs `rc_sort32_14_K.log`, summary `rc_sort32_14.log`.
- **Calibration:** SORT(3,2) at G=12 did not finish in 600 s unsplit, which is slower than Five, whose size 12 took 3.8 CPU-h split. So 14 may take many hours and some cubes may time out. 15 is likely out of reach without more structure.
- **Symmetry:** key permutation IS a symmetry of the sorter, but combining it with the canonical-order break on gate 0 is not obviously sound, so it is not used. The cubes are exhaustive without it.
- **Near 27 or near 14?** The evidence suggests the minimum is well above 14, though this is not proof:
  - the best known circuit is 27, and window resynthesis never went below it;
  - in the width-3 residual the two controls add 7 on top of SORT(3,1) = 6;
  - the Lean 14 comes from per-bit arguments, which are known to be loose (O3).
  - My guess is 20–25: then UNSAT at 14 and 15 is true but slow to prove.

## SORT(3,2) G=14 cube results (appended automatically)
- 20:00: the 15 pair-only cubes were stopped after about 15 min with none finished; no results were lost.
- **Switched to Astra's 12 first-gate orbit cubes.** I read the argument and agree it is sound. Take any input-only gate. A key permutation and/or complementing all inputs maps it to its orbit representative, and the output set is preserved up to complement. Place that gate first in topological order, then take the lex-least order among those starting with it. So the adjacent-pair ordering clauses hold from g=1 on. Encoder: `sort32_sat.py` (resid_sat.py plus `first_gate.py`, copied from data/astra/sort32 and read before use).
- Running G=14: `PROG=sort32_sat.py rcubes.sh 2 "" 14 12 4 7100 orb`, results appended below as cubes finish. G=15 follows.

## SORT(3,2) G=14 orbit-cube results
- 20:25: **SORT(3,2) G=14 stopped by direction, not timed out.** None of the 4 running orbit cubes (0–3) had finished, after about 25 min. Cubes 4–11 never started. No result.

## Core argument: structural invariant from the Four8 enumeration (in progress)
### 2026-12-15 ~21:00 — results so far (scripts: invariant.py, invariant2.py, invariant3.py)
Setup:
- Four8, V1 relabelled: inputs t, a, b, c; a is the singled low; b, c are the two keys whose tops are already 0; t is the remaining top.
- S = the classes of the circuit. A = classes not depending on t. D = classes depending on t. S0 and S1 = the families restricted to t=0 and t=1.
- Enumerated all 474 optimal circuits (size 8). Sampled 20,000 irredundant circuits at size 9 and 30,000 at size 10 (blocking-clause enumeration, not exhaustive at 9 and 10).

**Invariants of ALL optimal circuits (N = 8):**
1. **Merge structure.** Both "pair classes" b∧c and b∨c (the t=1 outputs) are t-free, i.e. in A: 474/474. The optimal circuits sort the two plain keys first, then merge in the t-key. A = {b∧c, b∨c}, plus at most one more class.
2. **Only two shapes:**
   - (|A|, |D|) = (2, 6): the t:=0 image has 6 or 7 classes.
   - (|A|, |D|) = (3, 5): the t:=0 image has 7 classes.
   - In terms of kill at t:=0: one AND-type reader gives kill 1 with image 7 (464 circuits); two AND-type readers give kill 2 with image 6 (10 circuits).
3. **No XOR-masked reader of t** in any optimal circuit.

**Tested on non-optimal circuits (sizes 9, 10):**
- (1) **FAILS.** Families with A = ∅ (every class depends on t) occur at N = 9 and N = 10, so "pair classes are t-free" is not a lemma about arbitrary families.
- (3) An XOR-only reader of t occurs only at N ≥ 9 in the samples (28 + 132 + 12 + … circuits at N = 9, none at N = 8). So an XOR mask costs at least one extra class here. This is sampled at 9 and 10, exhaustive at 8.
- **SURVIVES in every sampled family, N = 8, 9, 10, about 50k circuits: |D| ≥ 5.** At least 5 nontrivial classes depend on t: the 3 outputs, the first t-reader (which is never an output, proved earlier), and at least one more t-dependent non-output class. Not one sampled family has |D| = 4.
- The bound N ≥ 8 is a trade-off, not a sum of separate bounds: |D| ≥ 8 − |A|. Each class that is not shared t-free between the t=0 and t=1 worlds forces an extra t-dependent class. At N = 9 we see (A, D) = (0, 9), (1, 8), (2, 7), (3, 6), (4, 5).

**Conjectured lemma (arbitrary SL families, general width):**
- **(L1) "two t-dependent non-outputs":** if the remaining top t enters every output class nontrivially, and no output class has the form op(t, u), then at least 2 non-output classes depend on t. At Four8 this is |D| ≥ 5; it holds in all samples.
- **(L2) "trade-off":** |D| + |A| ≥ OPT(t=0 problem) + 2, with the deficit charged as follows. Every t=0 class lacking a t-free source needs its own t-dependent class, plus the two classes of (L1).
- (L2) is what +2 per width needs. Its proof would go: the classes of S0 split into images of A (shared with S1) and images of D. (L1) supplies 2 D-classes that are not images of needed t=0 classes. The first is the reader, which collapses at t=0. The second is the class that carries the t-dependence into the second output it reaches; why it cannot be needed at t=0 is the open part.
- (L1) is a statement about one wire's fan-out structure and looks provable by the kill lemmas already in Lean (first reader + `Mask.drop_one`). (L2) is the crux in another form; my data supports it but does not prove it.

Next: check (L1) at width 3 (the Five residual) on circuits sampled at size 13–14, and try to state (L1) in Lean on SL families.

### 2026-12-15 ~21:40 — the wasted class in the one-loss case (wasted*.py)
Setup:
- Four8, V1: inputs t, a, b, c; a is the singled low; pair keys b, c.
- The six optimal SORT(3,1) class families were recomputed by enumerating all 6-gate circuits (6 families, matching Chain27Four's `Flist`).
- Rows are 4a+2b+c, so a column string lists the values on rows 0–7.

**Critical one-loss case.** k0 = 1 and |S0| = 7 occurs only at N = 8; at N ≥ 9, one loss already means |S0| ≥ 8. Here, every family in the data (464 optimal circuits, plus every N=8 family met while sampling 9- and 10-gate circuits, about 8,700) satisfies:
- S0 contains a **merge class**: op(a, p) with p ∈ {b∧c, b∨c, b⊕c}, other than the outputs and p itself, lying in **no optimal SORT(3,1) family**. These are the classes comparing the singled key with the pair.
- In the 464 optimal circuits, S0 is one of:
  - (optimal family) ∪ {¬a∧(b∨c)}: 312 circuits;
  - (optimal family) ∪ {a⊕(b∨c)}: 28;
  - (optimal family) ∪ {a∧¬b∧¬c}: 16;
  - a 7-family containing no optimal family, of the form {AND3, MAJ, OR3, b∧c, b∨c, ¬a∧(b⊕c), ¬a∧(b∨c)}: 104 (4 more use the ⊕/XOR3 variants).

So "8 = 7 + 1" reads as follows: the t=0 image wastes exactly one class, the merge comparison of a against the pair.

**Tested stronger form, which FAILS:** "the t=0 image of the second dependent non-output (Astra's L1 class) is the wasted class".
- In 52 of 464 optimal circuits, the only dependent non-reader non-output maps INTO an optimal family. There, the wasted merge class is t-free: it comes from A, not from D.
- It also fails in some sampled N = 9 and 10 families (those have slack, so this is harmless there).

So the waste does not always sit on L1's class. It sits on a merge class, which may be t-free.

**Precise conjecture (WASTE), the form the width step needs, stated against OPT:**
- Hypotheses: an SL family S computes the single-control projection (zero slice sort(a,b,c); one slice min/max(a,b), c; any low width), and t := 0 loses exactly one class.
- Conclusion: the t=0 image S0 contains a class lying in no optimal zero-slice sorter family. Hence |S0| ≥ OPT + 1, and N(S) ≥ OPT + 2.

At Four8, WASTE is equivalent to `four8` and holds. The data identify the wasted class as a merge comparison of the singled key with the pair's outputs, from D (412 of 464) or from A (52 of 464). Not tested at Five: SAT at 13 did not find a circuit within 7000 s, so there are no Five circuits to enumerate.

### 2026-12-15 ~22:10 — Astra's L1 in Lean (width two)
- `SortVsCheck/AstraL1.lean`, namespace `AstraL1`. Build: `lake build SortVsCheck.AstraL1` → "Build completed successfully (5450 jobs)". Axioms: standard (`cols` uses only propext). No sorry or native_decide; the finite checks use `decide +kernel`.
- **`cols`:** the two-constant-columns lemma.
- **`reader_nonnew`, `nonnew_unique`:** a raw-control reader is non-new, and one loss allows at most one.
- **`l1_core`:** abstract L1, for any width and outputs, assuming a row condition: each output is unchanged in t with value 0 on one row and 1 on another, and some output toggles on both rows.
- **`l1_width_two` / `l1_width_two_le`:** L1 for the 7-input, 6-output width-2 single-control projection, for every SL family. Under one loss, at least 2 distinct nontrivial t-dependent non-output classes.
- **Astra's argument at width ≥ 2:** checked, no gap. Two implicit steps are made explicit: "no output rereads the control" uses the ≤ 1-loss count, and the two-columns step uses that the partner takes only two values.
- **Not done:**
  - width one: the row condition fails there, so the M/D/X case analysis is needed;
  - general width ≥ 2: only the finite row check is missing;
  - the zero-slice collision step (WASTE / L2), which is the open part.

### 2026-12-15 ~22:50 — overlap of jobs: data/core/OVERLAP.md
- **Exact σ(order, move)** = cost(order) + cost(move) − cost(sort): 2 keys: 1 (w=1), 2 (w=2); 3 keys: 2 (w=1). Exact values at w ≥ 2 for 3 keys and at w=3 for 2 keys are out of SAT reach; that battery was stopped with partial lower bounds.
- **A sorter does not give the comparison bits for free:** ord + sort = sort + 2 (3 keys, w=1); cmp + sort = sort + 1 (2 keys, w=2). Lemma candidate: an optimal sorter contains no comparison-bit wire.
- **Cone sharing on best circuits:** 3 (w=2), 11 / 20 (w=3, two circuits), 28 (w=4).
  - Per bit level: at most 8 shared gates. The comparator network gives 8w − 4.
  - Only one shared gate per level is a pair XOR a_j ⊕ b_j; the rest are multi-level prefix-chain gates.
  - The data support shared ≤ 8w + O(1) over the measured circuits (data only).

### 2026-12-15 ~23:45 — ordering only (data/core/OVERLAP.md §4)
- **w=2, two comparisons sharing a key: cost{[a≤b], [b≤c]} = 10 = 2·CMP(2), exact.** Sizes ≤ 8 are refuted; size 9 is UNSAT in all 15 first-gate cubes (50–964 s each). Sharing 0. SAT only, no certificate.
- **w=1:** zero sharing everywhere: two comparisons cost 2, the checker 3, all three comparisons 3. "a is min / max / median" cost 2 / 2 / 3.
- **The only sharing seen is inside the checker:** CHECK(3,2) ≤ 9 < 2·5 + 1. The two ANDs merge, not the comparisons.
- **The smallest open instance of cost{[a≤b], [b≤c]} ≥ 2·CMP(w) − c** is now w=3: is it 18? Lower bound 8 so far.

## 2026-12-16 — PAUSED by direction
- All solver runs stopped.
- Last task: chain-additivity tests, `data/core/STATUS_chain.md`. No counterexample: the comparison chain costs 4, 8 at L = 1, 2; all decided 3-input gadget chains are additive.
- Next step when resumed: finish the gadget enumeration, run the shared-key pair chain at L = 2, then try 4-input gadgets with 2 state bits.
