# STATUS: bottom peel (R1, R3). k8 lead

## 2026-12-20: steps 1 and 2

### Step 1, Lean (proved). File `SortVsCheck/BottomPeel.lean`
- Build line: `Build completed successfully (5813 jobs).`
- Axioms: all four theorems below depend only on [propext, Classical.choice, Quot.sound].

Theorems:
- `isSort_upperOut`: substitute any functions `c i` for the bottom bits. The upper output bits of a sorter of width w+1 then sort the width-w prefixes. Uses `val b = 2·val(prefix) + bottom`.
- `upper_ne_bottom`: no upper output is a bottom literal.
- `bottomPeel`: substitution by signed wires (x := ±u, as well as constants and literals). Hypotheses:
  - the family splits as S = T ∪ R;
  - T is straight-line, and no member of T depends on the bottom bits;
  - R is straight-line over T (`SLo T R`);
  - each substituted bit is ± an atom or ± a member of T.

  Conclusion: the substituted family is straight-line and carries a width-w sorter. So N(S∘φ) + k ≤ N S gives a peel.
- `BottomKill n w k` (named open step): every sorter family of width w+1 admits such a substitution removing ≥ k classes.
- `sortFamBound_succ_of_bottomKill`, `widthStep_of_bottomKill` : (∀ w ≥ 1, BottomKill n w k) → WidthStep n k.
- `sortFamBound_three_of_bottomKill`: (∀ w ≥ 1, BottomKill 3 w 8) → SortFamBound 3 w (8w−2) for w ≥ 1. With `strictSeparation_of_keyStepStrong` / KeyStep this exceeds the checker's 8w−5.

Remarks:
- The cone condition (the wire u is computed without the substituted bit) is needed for acyclicity. The x := P kill of a masked reader x ⊕ P is covered whenever P's cone avoids the bottom bits.
- A wire P whose cone reads x but which is semantically independent of x is NOT covered.

### Step 2, finite fact (data, SAT): the bottom level with free prefix functions costs ≥ 8
Script: `data/core/bottom_free.py`.

Model:
- Inputs: the bottom bits x, y, z.
- A gate input may also be FREE: an arbitrary function of the prefix weak order. There are 13 weak orders (ties allowed); the solver chooses the functions, at no cost.
- Outputs: the three sorted bottom bits, up to complement.
- Normalisations: op(0,0) = 0, gates are essential in both inputs, the two input slots are ordered, and every gate is used. These are sound for class counting up to complement.

Why the model is a valid lower bound: restrict a real circuit to 13 prefix assignments, one realizing each weak order (needs prefix width ≥ 2). Gates independent of x, y, z on that domain are functions of the order, i.e. FREE.

| case | s | result | solver, wall time |
|---|---|---|---|
| 2 keys | 4 | UNSAT | glucose4, <1 s |
| 2 keys | 5 | SAT | glucose4 |
| 3 keys | 6 | UNSAT | glucose4, <1 s |
| 3 keys | 7 | **UNSAT** | cadical153 10 s; maplechrono 16 s; glucose4 timed out at 120 s |
| 3 keys | 8, 9, 10, 11 | unknown (timeout at 120 s, cadical153) | |

So the R1 kill condition "7 SAT" does NOT occur. The bottom level costs ≥ 8 (exact value unknown; 8 to 11 undecided at the cap). The 2-key value 5 matches the ideas agent.

Caveat: G ≥ 8 bounds only the gates that depend on the bottom bits. The step `BottomKill 3 w 8` also needs those gates to disappear (become trivial or merge) under one substitution, including any that the upper part reuses. That is step 3/4.

## 2026-12-20: step 3, test on stored families (helper; data)
Files: `data/core/BOTTOM_KILL.md`, `bottom_kill.py`, `bottom_kill_results.jsonl`.

What was scanned:
- 139 distinct stored 3-key families (w = 2, 3); 121 of them are full sorters.
- Search was exhaustive for families with ≤ 150 gates (44 families). Larger ones used beam search, so their kill is a lower bound.
- Substitution rules are those of `bottomPeel`, including the cone condition.
- Sanity check: on all 121 sorters the upper outputs ignore the bottom bits and still sort after substitution.

Results:
- **Bottom kill ≥ 15 on every family.** The smallest is the 27-gate `cell33/machine_sort_3_2.json`. Wires beat constants in 30 rows.
- **Top kill (all three tops := 0) ≥ 12 on every family. No stored family is top-tight.**
- Kill condition (tight at both ends): not met. But the R3 test is VACUOUS: there is no top-tight family to test.

The stored circuits are far above the bounds (e.g. 27 gates against SortFamBound 3 2 14). So at w ≤ 3 every peel is loose, and the data cannot discriminate (O8).

Four8 and the chain27 tower are not testable:
- Four8 is a 4-input function with no bottom level.
- The 27→20→13→6 tower is a hypothetical argument, not stored circuits.

## Step 4: where a proof stands (not attempted in Lean)
Let D = the classes of S that depend on the bottom bits. Members of the bottom-independent part T are unchanged by φ. Hence

  N S − N(S∘φ) ≥ |D| − #{new classes: nontrivial images d∘φ, d ∈ D, not equal up to complement to any image of a class outside D}.

Step 2 gives |D| ≥ 8. So `BottomKill 3 w 8` follows from this open statement:

> **BottomAbsorb**: some valid substitution makes every D-class trivial, or equal to a class outside D, except for at most |D| − 8 of them.

The obstruction is exactly the ideas agent's "twisted carriers": D-gates reused by the upper part whose images are new prefix functions. A typical example is a whole-key comparison feeding upper muxes, whose image under substitution is a prefix comparison. At a tight family such an image must already be present (O1-type sharing). No data at w ≤ 3 can test this, because all known circuits are loose. The finite fact itself is SAT data, not Lean (O7).

Status of the rubric rows:
- **R1**: steps 1–2 done.
  - Lean substitution lemma proved.
  - Bottom level ≥ 8 by SAT.
  - Kill condition "7 SAT" refuted (7 is UNSAT).
  - Step 3/4 open, as `BottomKill 3 w 8` ⇐ BottomAbsorb.
- **R3**: no top-tight family exists in the data, so no test was possible and no counterexample was found.

## 2026-12-20: two keys

### (1) `BottomKill 2 1 5`: holds on ALL two-key width-2 sorter families (SAT data; script `data/core/two_bottom.py`)
- The minimum is 9 classes: s = 8 is UNSAT (normalised: op(0,0) = 0, essential, distinct, used).
- Reduction to N = 9: after a bottom substitution the image is a family over the two prefix bits (a1, b1), which has at most 5 nontrivial classes. So any family with N ≥ 10 loses ≥ 5 under every substitution.
  - Families with N = 9 are exactly the 9-gate circuits on their classes. All their gates are used, since 8 is impossible.
  - A family loses ≤ 4 only if, under every substitution, its image contains all five classes {a1∧b1, a1∨b1, a1∧¬b1, ¬a1∧b1, a1⊕b1}.
- Counterexample test as one SAT instance: a 9-gate sorter whose image contains all five classes under each of the 100 substitutions (a0, b0) := (c, c′), with c, c′ ∈ {0, 1, ±a1, ±b1}.
  - Result: **UNSAT** (cadical153, 99 s wall including encoding, under the 2-min cap).
  - Sanity: requiring the two always-present classes, or a1⊕b1 alone, or a1∧¬b1 alone, under (0,0) is SAT (1–3 s).
  - Requiring several extra classes at once under (0,0) is unknown at the cap. That does not affect the UNSAT above, whose constraint is strictly larger.
- Plain enumeration was too slow: 25 families in 59 s, growing. Its first 25 families had kills 5–7, matching the ideas agent's 6–7 on a sample.
- **Conclusion:** every two-key width-2 sorter family admits a constant/literal bottom substitution killing ≥ 5. No counterexample to R1 at this size. This is SAT data, not Lean.
- Caveat: at this size the result is nearly forced by counting (the image has ≤ 5 classes), so it says little about larger w.

### (2) `BottomKill 2 w 5` for all w: NOT proved
Structural check with an LSB-first ripple comparator sorter (paper):
- Gates:
  - x_j = a_j ⊕ b_j;
  - t_bottom = ¬a ∨ b;
  - t_j = t_{j+1} ⊕ (x_j ∧ (b_j ⊕ t_{j+1}));
  - min_j = a_j ⊕ (¬C ∧ x_j) with C = t_top;
  - max_j = min_j ⊕ x_j.
- This has 6w−2 classes, and every mux gate depends on the bottom bits through C.
- With a0 = b0 := 0, the following die:
  - the 5 bottom gates (x, t, the mux AND, min, max);
  - the literal b_{1} ⊕ t at the next level;
  - the merge of t_{next} with its AND gate.

  So 7 die. All other D-gates (the higher t_j and all mux gates) map to NEW prefix classes (comparison with tie := true).
- So kill 7 ≥ 5 here, but the surviving carriers are ~4w classes. The proof must show that the carriers' images never all create new classes while the bottom-level 5 survive. That is BottomAbsorb for two keys: the reused whole-key comparison C and everything it feeds.
- I found no argument that handles arbitrary carriers. The kill counted in `bottomPeel` is N(S) − N(S∘φ), and carriers that map injectively to new classes cost nothing but also give nothing. So the claim is: at least 5 D-classes die or merge. The free-prefix bound (5) counts D-gates, not deaths.

  **Open statement (two keys):** some valid substitution makes ≥ 5 D-classes trivial or equal to an existing class.

### (3) What a proved two-key 5w − c would give
- Two-key separation itself: nothing new. The two-key checker costs 4w−3 (`strictSeparation_of_sortFamBound`, n = 2), and 4w is already proved.
- Three keys via an extra key (`sortFamBound_succ`, +2w): 7w−3−c. This is below the proved 7w−1 and below the checker's 8w−5.
- Astra's double-zero residual (`covered_lower`): N(dz) ≥ L2 + 2m − 1 = 7m − 1 − c.
  - `TightO2` needs N(dz) ≥ B+2 with B ≥ 7m−1 proved, i.e. ≥ 7m+1.
  - Short by 2 + c. It does not close `TightO2`, alone or with the proved interval facts (one slice in [4m, B−m]).
  - It would close the tight case only if B ≤ 7m−3−c, below what is already proved.
- So a two-key 5w is worth having as a test of the bottom-peel method, but it does not move the three-key row.

## 2026-12-20: two keys, width 3 (first non-forced test)
Scripts: `data/core/two_bottom3.py` (SAT), `data/core/kill_file.py` (exact kill of a stored circuit), `data/core/bottom_sa.py` (annealing adversary), `data/core/bottom_sa/` (seeds, check script, logs).

### Minimum size
Not determined.
- Plain SAT for a 2-key width-3 sorter at s = 11, 12, 13, 14 is unknown at the 2-min cap. With the adversarial constraint added, s = 16, 17, 18 are also unknown (`tb3_adv_*.log`).
- Known range: [12 (4w), 17] (stored `machine/circuits/sort_2_3.json`).

### Exact kills of known circuits (`kill_file.py`; wires as in `bottomPeel`)
| circuit | W | N | best kill | best substitution | constants/literals only |
|---|---|---|---|---|---|
| machine sort_2_2 (optimal, 9) | 2 | 9 | 5 | (0,0) | 5 |
| machine sort_2_3 (17) | 3 | 17 | **6** | (0,1) | 6 |
| ripple (LSB-first comparator), 19 | 3 | 19 | 8 | (x1, ¬x1) | 8 |
| prefix (MSB-first comparator), 20 gates | 3 | 19 | 7 | (0,0) | 7 |
| machine sort_2_4 (24) | 4 | 24 | 6 | (0,1) | 6 |
| ripple, 26 | 4 | 26 | 7 | (0,0) | 7 |
| prefix, 28 gates | 4 | 27 | 7 | (0,0) | 7 |

All generated seeds were checked to be sorters (`bottom_sa/check_sort.py`).

### Adversarial search
- **Exact (SAT): infeasible under the cap**, so the requested cube search was not run to completion. The base instance (no adversarial constraint) is itself unknown at 2 min for s ≥ 11. Cubing on the first gates would need thousands of 2-min calls per size.
- **Heuristic (simulated annealing)**, minimising the best constant/literal kill among sorters:
  - 8 runs: W = 3 with s = 17, 18, 19, 20 from the stored 17-gate circuit, s = 19 from ripple, s = 20 from prefix; W = 4 with s = 24 stored and 26 ripple.
  - 100k–300k steps each.
  - **Floor 6 in every W = 3 run and in the W = 4 stored run; 7 in the W = 4 ripple run. No sorter with kill ≤ 4 was visited.**
  - Heuristic only: absence is NOT certified.
- `kill_mono` (TopTie.lean) applies to atom substitutions (constants, literals, ties). It is not used here for wires.
- **R1 is not killed at two keys, width 3. The slack is 1 on every circuit seen (6 vs 5).**

### The two-key step as a named Prop (Lean, `SortVsCheck/BottomTwo.lean`)
- `TwoBottomOpen := ∀ w ≥ 2, BottomKill 2 w 5`.
- `sortFamBound_two_of_bottom : TwoBottomOpen → SortFamBound 2 w (5w − 2)` for w ≥ 2, from the proved base SortFamBound 2 2 8.
- Build: `Build completed successfully (5817 jobs).` Axioms: [propext, Classical.choice, Quot.sound].
- 5w − 2 is one better than the conditional 5w − 3.

### Comparison with `TopTieOpen` (TopTie.lean)
| | TopTieOpen | TwoBottomOpen |
|---|---|---|
| function | comparator LE (one output) | two-key sorter (2w outputs) |
| level peeled | top | bottom |
| substitutions | tie a_top = b_top = c only | constants, prefix literals, signed bottom-independent wires (includes ties) |
| kill needed | 4 | 5 |
| gives | LE ≥ 4w − 3 | SORT(2,w) ≥ 5w − 2 |

Neither implies the other formally: different functions, different levels, different residuals. Both say "the gadget cost of one level dies under one substitution", and both are open for the same reason. What is needed is deaths, not gadget gates. Classes that depend on the substituted level but survive injectively (carriers) cost nothing and give nothing.

Does the wire freedom make the bottom version provable where the top one is not? Partly.
- **What the freedom buys.**
  - Every direct reader of a bottom bit can be made to collapse. An AND-type reader is killed by its controlling constant. An XOR-type reader x_bot ⊕ P is killed by x_bot := P when P avoids the bottom bits.
  - The natural first gate a_bot ⊕ b_bot is killed by a tie (c, c), which is a constant substitution.
  - At the top only the tie is allowed. So a masked reader t ⊕ P with P independent of t survives (O2). The bottom version has no O2.
- **The suggested move.** (a_bot, b_bot) := (0, 1) turns the whole-key comparison C = [a ≤ b] into the prefix comparison [a′ ≤ b′]. But that does not create a death: C's image and the images of all muxes reading C are new prefix classes, matched one-to-one with their preimages. Net zero. The deaths must come from the bottom gadget:
  - x_bot ↦ 1;
  - (¬C ∧ x_bot) ↦ ¬C′, which merges with C's image;
  - min_bot and max_bot become prefix classes, which merge with C′ or become trivial.

  On every circuit seen this gives 6–8.
- **The remaining gap (two keys).** Show that the bottom gadget always yields ≥ 5 collapses for some substitution, even when gadget gates are shared with carriers. The free-prefix count (5, SAT) counts gadget gates, not collapses. I have no argument for arbitrary sharing; this is the same O1 obstruction as at the top, but without the O2 part.

## 2026-12-20: level-separable families (exact theorem + exact obstacle)
Lean file: `SortVsCheck/LevelSep.lean`.
- Build: `Build completed successfully (5819 jobs).`
- Axioms: `sep_step`, `sepFamBound_three`, `sepFamBound_two`, `sortFamBound_succ_of_cancel` and `upper_botIndep` each depend only on [propext, Classical.choice, Quot.sound].

### (1) Proved
Definitions:
- `BotIndep f`: f does not depend on the bottom bits (semantic).
- `BotSep S T D`, separable at the bottom level:
  - S = T ∪ D;
  - T is the bottom-independent members and is straight-line on its own;
  - D is the rest (each member depends on the bottom bits), with `SLo T D`.

  Equivalently: no cancellation gate, i.e. no bottom-independent class computed from a bottom-dependent one.
- `FullSep n w S`: separable at the bottom, and the residual T∘(bottom := 0) is again `FullSep`, at every level.
- `BottomLevelCost n w G` (named hypothesis): any family D derived over any bottom-independent base T, with all bottom output bits as wires of T ∪ D, has N D ≥ G.
- `BottomLevelEight := ∀ w ≥ 2, BottomLevelCost 3 w 8` and `BottomLevelFive := ∀ w ≥ 2, BottomLevelCost 2 w 5`. Both are **OPEN, SAT only**; see below.

Theorems:
- `upper_botIndep`: upper outputs of a sorter are `BotIndep`. Proof via uniqueness of the sorted rearrangement of the prefixes.
- `N_union_of_sep`: N T + N D ≤ N(T ∪ D) when T ⊆ BotIndep and D ⊆ ¬BotIndep (classes are disjoint).
- `sep_step`: SortFamBound n w B and BottomLevelCost n w G give B + G ≤ N S for every sorter family separable at the bottom level. Only the bottom level needs to be separable.
- `sepFamBound_three : BottomLevelEight → SepFamBound 3 w (8w − 2)` (w ≥ 2), from the base SortFamBound 3 2 14.
  - So **sorters separable at every level need ≥ 8w − 2 > 8w − 5 ≥ the checker, conditional only on `BottomLevelEight`.**
- `sepFamBound_two : BottomLevelFive → SepFamBound 2 w (5w − 2)`.

Status of the finite facts:
- From SAT: the three-key free-prefix bottom level has 7 UNSAT, and the two-key one has 4 UNSAT.
- Paper link from SAT to `BottomLevelCost`: restrict to one prefix pattern per weak order. Three keys need prefix width ≥ 2 to realize all 13 weak orders; hence w ≥ 2 in `BottomLevelEight`. On that domain T becomes free functions of the order. D becomes a circuit with ≤ N D counted gates.
- Not done in Lean, in two places:
  - the restriction step (a map from a small domain into the cube that is not atom-wise);
  - the finite enumeration. The two-key search space at 4 gates over 12 points with 8 free functions is ~10^12 circuits, beyond `decide`, and `native_decide` is excluded.

  So `BottomLevelFive` is also OPEN, and the two-key 5w − 2 is not unconditional.

### (2) The exact obstacle for general circuits
- `CancelStepOpen n w G`: the width step restricted to sorter families with NO bottom-level separation (some cancellation gate is unavoidable).
- `sortFamBound_succ_of_cancel` (proved): SortFamBound n w B + BottomLevelCost n w G + CancelStepOpen n w G give SortFamBound n (w+1) (B + G).

So the three-key width step = `BottomLevelEight` (finite, SAT-true) + `CancelStepOpen 3 w 8` (open).

In words: in a non-separable family some upper class is produced by cancellation from bottom-dependent work. For any valid substitution φ,

  N S − B = [deaths and merges of D-classes under φ] + [N(S∘φ) − B].

The second term is the slack of the residual. In the separable case it is ≥ the number of D-classes surviving as new classes, because T alone carries the residual. That is why the two terms add to N D ≥ G there. With cancellation, D-images can be part of a tight residual. The obstacle: some φ must still give (private bottom classes that die) + (merges) + (residual slack) ≥ 8.

**Same as the top-side WASTE conjecture? No, a different statement.**
- WASTE (chain27/STATUS.md): in the double-zero setting, a one-class loss at the last top forces a class in the t = 0 image lying in no optimal zero-slice family, i.e. residual slack ≥ 1 at the TOP end.
- `CancelStepOpen` is at the BOTTOM end. It allows wire substitutions and asks for 8 in total from collapses plus slack, for families with cancellation gates.
- Both have the shape "kill + residual slack ≥ target", but neither implies the other:
  - `CancelStepOpen 3 w 8` is implied by the width step SortFamBound 3 w → SortFamBound 3 (w+1) at +8;
  - WASTE is a structural statement about one-loss families, not implied by the width step.

### (3) Cancellation gates in stored circuits
Script `data/core/cancel_count.py`; output `data/core/cancel_count.out`.
- Level j means the lowest j bits of each key. Counts are circuit-level (gate order as stored). 0 at every level implies `FullSep`. A positive count does not by itself rule out another derivation of the same family.
- 129 circuits counted.
- **Separable (0 at every level): only the width-2 circuits listed below**:
  - all seven 3-key width-2 sorters listed: `cell33/machine_sort_3_2` (27), `hls_3_2_all_s22` (30), `hls_3_2_top_s3` (30), `keystep/adv_compose_3_2` (27), `layermenu/ls_3_2_s0/s1/s2`;
  - the optimal two-key `machine/sort_2_2` (9).
- **Every width-3 and width-4 sorter has cancellation gates.**
  - Typical three-key width 3: [8, 3] at levels 1, 2 (51 circuits); range [3..17, 0..7].
  - Two-key: `machine/sort_2_3` (17, best known) [1, 0]; `sort_2_4` [2, 1, 0]; ripple and prefix sorters [2, 1] / [3, 2, 1].
  - The cancellation gates are the upper mux outputs computed from a whole-key comparison, e.g. min_j = a_j ⊕ (x_j ∧ ¬C) with C depending on the bottom bits.
- So the separable model covers NO known circuit at width ≥ 3, including the best known two-key width-3 sorter. Whether separable minima are strictly costlier is untested. The conditional 8w − 2 is a theorem about a restricted model that the known good circuits do not belong to.

## 2026-12-20: CancelStepOpen as a dichotomy (two keys first)
New scripts: `data/core/cancel_struct.py` → `cancel_struct.out`, `data/core/kill_decomp.py`, `data/core/level_overlap.py`.
New Lean: `SortVsCheck/LevelAll.lean`.
- Build: `Build completed successfully (5821 jobs).`
- Axioms: `slo_filter`, `bottom_classes_ge` and `N_ge_indep_add` each depend only on [propext, Classical.choice, Quot.sound].

### New exact fact (Lean): the bottom-level cost does not need separability
- `slo_filter`: in any straight-line family, the members failing a predicate are derivable over the members satisfying it.
- So for EVERY sorter family, with or without cancellation gates:
  - `bottom_classes_ge`: N(bottom-dependent part) ≥ G, given `BottomLevelCost n w G`;
  - `N_ge_indep_add`: N S ≥ N(bottom-independent part T) + G.
- Hence case B does not lose the +G. It loses the other term: T need not be straight-line, so N T ≥ B(w) is not available. The dichotomy is therefore NOT "fewer private bottom classes". The open part is entirely "does T still cost B(w) when it borrows from D".

### (i) What cancellation parents look like (data, `cancel_struct.out`)
Level j = the lowest j bits of every key.

**Two keys** (6 circuits: machine sort_2_3/2_4, ripple, prefix):
- Every cancellation gate is AND-type, with exactly ONE low-dependent parent.
- Per circuit and level that parent is a single class: the whole-key or suffix comparison C.
- It is a tie-breaker: it depends on the low bits only where the high prefixes tie. 6/6 at level 1, 5/5 at level 2, 2/2 at level 3.
- The gate is g = x_j ∧ ¬C type. Its other parent vanishes on the tie set, because x_j = a_j ⊕ b_j = 0 when the prefixes tie.

**Three keys** (92 circuits): two kinds.
- AND-type with a tie-breaking parent: 155 one-dep + 263 both-dep gates at level 1.
- XOR cancellation of two low-dependent parents carrying the same low dependence (u ⊕ v with u, v = (low part) ⊕ (different high functions)): 249 gates at level 1.
- At level 1 only 84 of 1175 low-dependent parents are tie-breakers; at level 2, 509/509.
- So for three keys the "tie-breaker" description is false at the bottom level. XOR pair cancellation is the main form there.

### (ii) Chains: yes
- Every low-dependent parent of a cancellation gate depends on EVERY level below j:
  - two keys: all;
  - three keys: 1175/1175 at level 1 and 501/509 at level 2.
- So cancellation parents are global controls reaching down to the bottom.

### (iii) The per-level inequality and the numbers
Notation:
- ψ_j sets all bits below level j to 0.
- M_j = classes of S∘ψ_j depending on level j.
- m(f) = the number of levels at which f is counted.

Inequalities:
- Counting (exact): N S ≥ Σ_j φ_j, where φ_j = Σ_{f counted at j} 1/m(f). Equivalently N S ≥ Σ_j |M_j| − Σ_f (m(f) − 1)⁺.
- `bottom_classes_ge` applied to S∘ψ_j (paper: precomp by an atom embedding) gives |M_j| ≥ G at every level where `BottomLevelCost` applies.
- The loss is the overlap: control classes counted at several levels.

Data (`level_overlap.py`; private = counted at one level only):

| circuit | N | M_j bottom→top | overlap | private per level | fair share φ_j |
|---|---|---|---|---|---|
| sort_2_2 | 9 | 5, 4 | 0 | 5, 4 | 5, 4 |
| sort_2_3 (best known) | 17 | 8, 8, 5 | 6 | **4**, 5, 4 | 5.67, 6.67, 4.67 |
| sort_2_4 | 24 | 10, 10, 8, 5 | 12 | **4**, 5, 5, 4 | 6.17, 7.17, 6.17, 4.5 |
| ripple_3 | 19 | 11, 8, 5 | 7 | 6, **4**, 4 | 8.17, 6.17, 4.67 |
| ripple_4 | 26 | 14, 11, 8, 5 | 15 | 6, **4**, **4**, 4 | 9, 7, 5.5, 4.5 |
| prefix_3 / prefix_4 | 19 / 27 | | 4 / 9 | ≥ 6 below the top | ≥ 6.25 below the top |

Three keys, w = 3 (92 circuits):
- Private per level is as low as **3** at levels 1 and 2 (target 8).
- Fair share is at least 22.0 / 18.8 / 11.3 (bottom / middle / top).
- The smallest circuit has N = 54, against the proved bound 20 and the target 8w−2 = 22. These circuits are loose, so the data do not probe tightness.

**Do the numbers reach 5 (two keys) and 8 (three keys)?**
- **Private classes alone: NO.**
  - Two keys: as low as 4 at non-top levels, short by **1**. It happens at exactly the levels served by the shared comparison.
  - Three keys: as low as 3, short by 5.
- **With the fair share of the control chain: yes on every stored circuit.**
  - Two keys: ≥ 5.67 at every non-top level.
  - Three keys: ≥ 18.8, uninformative.
- Overlap grows about 3 per level (6 at w = 3, 12 at w = 4). That is the size of the comparison chain, consistent with the 3w−2 comparison bound.

**Why the comparison bound does not directly supply the share.**
- The chain classes are already inside Σ|M_j|. The cmp bound is a LOWER bound on their number, while the loss is the OVERLAP (their multiplicity).
- What is needed is a lower bound on the number of multi-level classes relative to the deficit levels.
- Two-key form, checked on all 6 stored two-key circuits:
  - (I1) every non-top level has ≥ 4 private classes;
  - (I2) #multi-level classes ≥ #levels with exactly 4 private classes.

  Data: sort_2_3: 2 deficit levels, 4 multi-level classes. sort_2_4: 2, 6. ripple_3: 2, 5. ripple_4: 3, 8. prefix: 0.
- (I1) + (I2) would give N ≥ 5(w−1) + 4 − (deficit) + (multi) ≥ 5w − 1, which beats `TwoBottomOpen`'s 5w − 2.
- Neither (I1) nor (I2) is proved. (I2) is a statement about how many classes a global control must have per level it serves. That is where `cmp_size_ge_three` would have to enter, applied to the control chain rather than to the whole circuit. I have not found a way to extract an LE computation from an arbitrary chain, because the tie-breaker need not equal LE.
- Three keys: no analogue tested, because private counts (3) are far below 8 and no near-tight circuits exist.

**Summary of the gap.**
- Two keys: the per-level count is short by 1 private class at the levels using the shared comparison. The missing term is a lower bound on multi-level control classes per served level.
- Three keys: short by up to 5 private classes. Both kinds of cancellation (tie-breaker AND, XOR pairs) occur, and only loose circuits exist.

## 2026-12-20: two-key inequalities (I1), (I2)
New:
- Scripts: `data/core/i12_sa.py`, `data/core/i12/` (runs, results), `data/core/bottom_free_ctl.py`, `bottom_free_ctl_mixed.py`.
- Lean: `SortVsCheck/LevelCount.lean`.
- Build: `Build completed successfully (5823 jobs).` `priv_multi_le` and `five_of_I12` each depend only on [propext, Classical.choice, Quot.sound].

Definitions (as in `level_overlap.py`):
- A class is counted at level j if, after zeroing all bits below level j, it is nontrivial and depends on level j.
- private_j = classes counted only at j.
- multi = classes counted at ≥ 2 levels.

### (1) Stress test: no violation
- 16 annealing runs: W = 3 with s = 17, 20, 22, 24; W = 4 with s = 24, 28, 30, 32.
- Seeds: stored, ripple, prefix. 60k–150k steps each.
- Objective (I1): drive min non-top private_j down. Objective (I2): drive multi − #deficit levels down.

Results:
- **(I1):** min non-top private = 4 in 6 runs and 5 in 2. Never 3.
- **(I2):** slack multi − deficit ≥ 1 in every run (min 1: W = 3, s = 22, private [10, 6, 4], multi 1).
- No violation. Heuristic, not certified; the annealer stays fairly near its seeds.
- Note: the first launch counted a class at a level even when its image there was trivial. It was stopped and rerun with trivial images excluded, matching `level_overlap.py`. Only the rerun is reported.

### (2) (I1) is NOT a finite fact of the `BottomLevelCost` kind
Model: bottom level (two keys, 3 prefix orders × 4 bottom patterns), with
- free prefix functions, as before;
- free multi-level controls: arbitrary functions of (order, bottom bits) that are non-constant in the order when the bottom bits are 0, i.e. still counted at the next level up.

Results:
- Gates reading both a control and a prefix function excluded: s = 2 UNSAT, s = 3 SAT (`bottom_free_ctl.py`).
- Mixed gates allowed: s = 1 UNSAT, **s = 2 SAT** (`bottom_free_ctl_mixed.py`). Both bottom outputs are control ⊕ prefix function. For example min_bot = c ⊕ [a′ < b′] with the control c := min_bot ⊕ [a′ < b′].

So with controls handed over for free, the bottom level needs only 2 private classes, not 4. **(I1) holds in all data only because controls must be paid for elsewhere.** No finite per-level statement with free controls implies it. A correct finite form would have to charge each control to the levels it is counted at, which is (I2)'s territory. No named Prop is stated for (I1) beyond the hypothesis in `five_of_I12`.

### (3) (I2)
- **Weakest form (paper, conditional on the per-level cost).** If level j has p_j < 5 private classes, then at least 5 − p_j multi-level classes are counted at j.
  - Reason: the per-level count |M_j| ≥ 5 comes from `bottom_classes_ge` applied to the family with bits below j zeroed. That application needs `BottomLevelFive` at prefix width W − 1 − j; the precomp-by-embedding step is paper.
  - So "a level with only 4 private classes ⇒ ≥ 1 multi-level class" holds, given `BottomLevelFive`.
- **"k deficit levels force k multi-level classes": not proved, and the proposed charging fails as stated.** Charging each deficit level to the control class it reads is not injective: the whole-key comparison C is counted at EVERY level (m(C) = W in ripple/prefix/machine circuits), so one class can serve all deficit levels.
- What the data show instead: many multi-level classes, about 2 per level (sort_2_3: 4; sort_2_4: 6; ripple_4: 8). These are suffix comparisons and chain links, each counted at a contiguous range of levels.
- A provable form would need: a chain link serving level j cannot also be the link serving another deficit level j′ ≠ j. A link counted at a level range [j₀, j₁] must change at each level it crosses. That is the per-level cost of a comparison chain, i.e. the `cmp_size_ge_three` content restricted to links. Not done.

### (4) Lean, conditional: `five_of_I12`
- Generic counting rule `cnt`; the intended one is `countedAt`, with `psiLevel` and `DependsLevel` defined.
- `priv_multi_le` (proved): Σ_j |private_j| + |multi| ≤ N S.
- `five_of_I12` (proved): from
  - (I1) |private_j| ≥ 4 for EVERY level, including the top (data: the top has exactly 4 everywhere), and
  - (I2) #{non-top j : |private_j| = 4} ≤ |multi|,

  it follows that N S ≥ 5W − 1.
- (I1) and (I2) are OPEN hypotheses.

### Three keys: same shape?
- The arithmetic generalises: 8 per level, with deficits 8 − p_j compensated by multi-level classes.
- Data: private as low as 3 (deficit 5) on loose circuits (N ≥ 54 at w = 3, against a target of 22). A deficit of 5 must be matched by ≥ 5 multi-level classes per deficit level, and these classes are shared across levels.
- Three-key cancellation is mostly XOR pairs rather than a single tie-breaker, so there is no single-chain picture to charge to.
- I see no evidence that the shape works for three keys, and no near-tight circuits exist to test it. Chance: low.

## LE level count (2026-12-20)

### (1) Finite evidence for `TopTieOpen`: adversarial cubing at w = 3, r = 9, K = 3
Setup:
- Encoder: the placement lead's `data/core/toptie/adv_tie.py`. I added only a `RESUME=<open list>` option to restart from a saved open-cube list.
- Resumed from the previous run's 166 open cubes; 2 h budget, 4 workers, 30 s per leaf.
- Log: `logs/resume_w3_r9_K3.jsonl`, one line per closed cube. Remaining open list: `logs/resume_w3_r9_K3.jsonl.open.json`. Summary line: `logs/resume_w3_r9_K3.out`.

Results:
- **5376 more leaf cubes closed UNSAT, 0 SAT** (previous run: 1102). 265 splits.
- First-gate subtree (0,4) is now completely closed. (0,2) and (0,3) are partly done.
- **67 cubes still open.** The 10 first-gate pairs (1,2) … (4,5), plus (0,5), are untouched (one root cube each); (0,1) has 8 open cubes and (0,2) has 45.
- **Verdict: r = 9 is still UNKNOWN.** No counterexample to `TopTieOpen` was found.
- At this rate, closing r = 9 needs roughly 10+ more hours. r = 10 and r = 11 at K = 3 were not attempted, to stay within the bounded budget.

### (2) Level count on optimal LE circuits: there is NO exact identity
Script `data/core/le_levels.py`: SAT enumeration of optimal LE_W circuits with family blocking, plus the level count of `level_overlap.py`. Output `data/core/le_levels_3_9.out`.
- **LE_2, 5 gates: all 25 optimal families (exhausted; matches CRAZY_TESTS).** Every family has overlap ≥ 1 (1 or 2). Private counts per level (bottom, top) range over (1..4, 0..2).
- **LE_3, 9 gates: 23 optimal families** (20 min, sharing CPU with the cubing; a sample, not exhaustive).
  - **Overlap 5–7 in all 23.**
  - Multi-level classes 3–6.
  - Private per level as low as 0 at the middle level and at the top.
  - Counted per level: 4–9 / 3–7 / 1–5.

  Typical rows (N, M_k bottom→top, counted, private, multi, overlap):
  - (9, (7,3,2), (7,4,3), (3,0,2), 4, 5) ×4
  - (9, (4,5,2), (4,6,4), (1,2,2), 4, 5) ×3
  - (9, (9,6,1), (9,6,1), (3,0,0), 6, 7), the LSB-first ripple shape.

**Why the overlap cannot be zero.** Any running comparison spans the levels it has seen and stays dependent on each of them after zeroing.
- An LSB-first link t_k is counted at all levels 0..k.
- An MSB-first link (gt/eq over the top part down to level L) is counted at all levels L..top.

So LE is NOT the function where the per-level count is exact. Its overlap (5–7 at w = 3) is the same phenomenon as the sorters' overlap, which is about 3 per level and comes from the shared comparison.

**Consequence for the plan.**
- The per-level counting rule plus a finite per-level fact cannot give `TopTieOpen`: on optimal LE_3 circuits Σ_k |M_k| − overlap is well below 9, and private counts reach 0.
- The comparison's per-level cost is carried by multi-level classes. Any proof must count multi-level classes per level they cross, i.e. it must be a chain argument. That is exactly the open (I2)-type statement, and equivalently what `TopTieOpen` asserts directly (a tie at the top kills 4).
- So the two targets (sorter (I2) and `TopTieOpen`) are the same obstacle. Level counting does not make the comparison easier than the sorter.

### The chain form both targets reduce to (2026-12-20)
Data: `data/core/le_levels_2_5.out` (LE_2, all 25 optimal families), `data/core/le_levels_3_9b.out` (LE_3, 19 optimal families; a sample, about 15 min while the cubing ran).

Notation: a class is counted at level k (as before); m(f) = the set of levels counting f.
- Low charge l_k = #{f : min m(f) = k}.
- High charge h_k = #{f : max m(f) = k}.

Identities (no class was counted nowhere in any family): N = Σ_k l_k = Σ_k h_k. Equivalently N = Σ_k counted_k − Σ_f (|m(f)| − 1), where each class is counted once per level it crosses, minus its extra crossings.

Target for LE_w: N ≥ 4w − 3, i.e. 4 per level with base LE_1 = 1 class.

Candidate chain inequalities with a fixed charge, tested:
1. Per level, low charge: l_k ≥ 4 for k ≥ 1. **FALSE.** LE_2 has l = (5, 0) in 11 of 25 families; LE_3 has l = (7, 0, 2), (9, 0, 0).
2. Per level, high charge: h_k ≥ 4 for k ≥ 1. **FALSE.** LE_2 has h = (3, 2) in 9/25; LE_3 has h = (3, 1, 5), (3, 5, 1).
3. Cumulative high charge: Σ_{k≤j} h_k ≥ 4(j+1) − 3 for all j, i.e. the classes not counted above level j number at least the LE_{j+1} bound. Holds on LE_2 (25/25). **FALSE on LE_3: 12 of 19 families** have h_0 + h_1 = 4 < 5 (e.g. h = (3, 1, 5), (1, 3, 5), (2, 2, 5)).
4. Cumulative low charge: Σ_{k≥j} l_k ≥ 4(w − j). **FALSE** (LE_3 l = (7, 0, 2): j = 2 gives 2 < 4).

So **no fixed assignment of classes to levels gives a valid per-level or cumulative chain inequality for LE**, even on optimal circuits. The classes that pay for level j need not be functions of levels ≤ j alone; they cross into level j+1 and survive restriction as new classes.

**Cleanest correct chain form: stated through images, not charges.**

> **(Chain_w)** For every family S over the 2w inputs with LE_w as a wire, some tie of the top pair a_top = b_top = c makes at least 4 classes trivial or merged. The classes that die are counted at the top level.

- This is exactly `TopTieOpen`. Per-level constant 4, base LE_1 = 1, giving 4w − 3 (`cmpLowerOpen_of_topTie`, proved conditional).
- The sorter analogue is (I2), or `TwoBottomOpen` at the bottom end: 5 per level, base SortFamBound 2 2 8, giving 5w − 2.
- What the 19 + 25 optimal families give: every one has kills exactly (4, 4) (CRAZY_TESTS idea 8, 861/861 earlier; the cubing below finds no K = 3 circuit at r = 9 so far). The charge-based forms 1–4 fail on them, so the kill form cannot be weakened to a counting rule.

### Top-tie cubing w=3 r=9 K=3 — segment 2 (2026-12-20 16:34–18:29 UTC)
- Resumed from the 67 open cubes of segment 1. Budget 6900 s, NW=4, tl=30.
- Result: INCOMPLETE. unsat_cubes=5642, splits=266, open_cubes=57. **No SAT cube.**
- Open cubes by first-gate prefix: [0,1,'110'] 27, [0,1,'100'] 20, and one each of [1,2],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5],[3,4],[3,5],[4,5] ('*').
- Open list: `toptie/logs/seg2_w3_r9_K3.jsonl.open.json`. Segment 3 resumes from it.

### Top-tie cubing w=3 r=9 K=3 — segment 3 (2026-12-20 ~18:35–20:30 UTC)
- Resumed from segment 2's 57 open cubes. Budget 6900 s, NW=4, tl=30.
- Result: INCOMPLETE. unsat_cubes=7066, splits=326, open_cubes=50. **No SAT cube.**
- First gate on wires 0,1: every '110' cube is closed; 6 '100' cubes remain open.
- Open now (by first gate): [1,2,'001'] 12, [1,4,'100'] 12, [0,1,'100'] 6.
  - One each: [1,2] with ops 010, 011, 100, 101, 110, 111; [1,3] with ops 010, 011, 100, 101, 110, 111; [1,4,'111'].
  - One each, not yet split: [1,5], [2,3], [2,4], [2,5], [3,4], [3,5], [4,5] ('*').
- Open list: `toptie/logs/seg3_w3_r9_K3.jsonl.open.json`. Segment 4 resumes from it.

### Top-tie cubing w=3 r=9 K=3 — segment 4 (2026-12-20 ~20:35–22:30 UTC)
- Resumed from segment 3's 50 open cubes. Budget 6900 s, NW=4, tl=30.
- Result: INCOMPLETE. unsat_cubes=7002, splits=336, open_cubes=138. **No SAT cube.**
- Now fully closed (first gate): [1,2,'001'], [1,4,*], and [1,3] with ops other than 110.
- Splitting grew the open list:
  - [1,2,'110'] 67, [1,3,'110'] 42, [1,2,'100'] 15, [0,1,'100'] 6, [1,2,'111'] 1.
  - Still one whole cube each: [1,5], [2,3], [2,4], [2,5], [3,4], [3,5], [4,5] ('*').
- Total UNSAT cubes so far, all 4 segments: 5376 + 5642 + 7066 + 7002 = 25086.
- Open list: `toptie/logs/seg4_w3_r9_K3.jsonl.open.json`. Segment 5 resumes from it.

### Top-tie cubing w=3 r=9 K=3 — STOPPED (2026-12-20 ~22:22 UTC, coordinator retarget)
- Segment 5 was stopped after a few minutes. It logged 61 UNSAT sub-cubes, no SAT.
  - The script writes its open list only at exit, so the open list stays segment 5's input.
  - That is `toptie/logs/seg5_input.open.json` = `seg4_w3_r9_K3.jsonl.open.json`, 138 cubes.
  - The 61 UNSAT sub-cubes in `seg5_w3_r9_K3.jsonl` refine it.
- Final state: no counterexample to TopTieOpen at w=3, r=9, K=3. 25086 + 61 cubes UNSAT; 138 cubes open.
- Status: unknown (incomplete).
