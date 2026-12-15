# IsolatedMask (Cell33ThinMask.lean): k2 lead notes

## 1. Pure-reader isolation is achievable at the restricted level (s3reach.py)
Setting: the restriction S3 = S | top_i := 0 | t := 0 at w = 2.
- Free variables: t' (top of key b) and the lows i1, a1, b1.
- Sorter outputs:
  - min_low = (i1∧a1)∧(t'∨b1);
  - mid_low = t' ? (i1∨a1) : MAJ;
  - max_low = t' ? b1 : OR3;
  - max_top = t'.
Question: can these be computed by a straight-line family whose only t'-dependent pure readers (functions op(t', H) with H t'-free) form the single class of g' = t' ⊕ P?

BFS over 16-point functions answers yes, for P ∈ {i1∧a1, i1∨a1, b1, i1, i1⊕a1}.
- With t'-dependent members restricted to ±g' or "deep" functions (the pair (f|t'=1, f|t'=0) takes ≥ 3 values), about 64k of the 65k functions are reachable, including all three low outputs.
- Example: min_low = P ∧ (¬g' ∨ b1) with P = i1∧a1. Both t'-dependent intermediates are deep.

Consequence:
- `IsolatedMaskImpossible` cannot be proved from "a sorter forces two pure-reader classes of t'". That statement is false at the S3 level.
- An impossibility proof must use non-reader collapses under t' := 0 (merges, the rest of `TwoKill`), or the S2-level hypotheses (kill(top_i) ≥ 3, thin g, |KSet| = 3).
- Open whether a FULL sorter family S meets all hypotheses. If one does, `IsolatedMaskImpossible` is false, and `IsolatedMaskOpen` would need the five classes from elsewhere.
Next: a search for a full family (local search on 3-key, w = 2 B2 sorters) checked with thinmask.py's exact Lean-hypothesis implementation.

## 2. S3-level TwoKill can fail (s3min.py)
- Local search on 4-variable families (t', i1, a1, b1) containing min_low, mid_low and max_low found 12-gate families in which exactly ONE t'-dependent class collapses under t' := 0 (seed 1, n = 12, 16 and 20).
- So "TwoKill" is not forced by the sorter outputs at the S3 level alone.
- Any impossibility proof must use the S2-level hypotheses: the thin g, |KSet| = 3, and Masked with its Thru clause.

## 3. Full-family attempt (build.py)
- Construction: S = mux(sel, Gen(v ∧ sel), Spec), sel = top0 ∨ top1. This makes S3 = Spec ∪ trivial.
- It sorts, but thinmask finds no instance: the masked Gen' produces extra two-variable (x, y) classes, so |KSet| > 3.
- Next: s2search.py searches directly at the S2 level with the Lean-exact hypotheses.
  - Any S2-level family can be lifted to a full sorter with mux(top0, Gen(v ∧ top0), Spec).
  - That lift makes kill(top0 := 0) large and S|top0:=0 = Spec ∪ trivial.
