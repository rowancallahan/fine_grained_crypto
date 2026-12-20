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
