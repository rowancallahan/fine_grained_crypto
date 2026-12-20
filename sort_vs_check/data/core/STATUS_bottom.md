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
