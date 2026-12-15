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

## 4. IsolatedMaskImpossible is FALSE (helper H4, verified by the k2 lead)
- H4_iso.json (AND-type mask) and H4_iso_xor.json (XOR-type mask) are 3-key, 2-bit B2 sorters. On thinmask.analyse (Lean-exact hypotheses) each gives:
  - sorts = True;
  - 4 instances, 3 of them with twokill = False;
  - kill(top0) = 54, k1 = 20, k2 = 1, conclusion kill = 21.
- Construction (H4_build.py) has three layers:
  - top layer: mux(top0, Gen(v ∧ top0), ·);
  - middle layer: O1 ∨ (¬x ∧ O0), with O1 built from x-masked inputs, never computing x ∧ ¬y, so |KSet| = 3 with g = x ∧ a1;
  - bottom layer (x := 0): a small block with a single reader of y and one collapse.
- Consequence: the hypotheses are consistent. Any proof of IsolatedMaskOpen (and its And/Xor parts) must get the 5 classes another way.
  In these families step 1 (t := 0) alone kills 20, so a direct count (k1 ≥ 4 in the isolated case?) is the natural route.

## H3: ThinMaskedOpen3 itself refuted
data/isomask_h3/lift_3_3_1_i0.json: mux lift of sorter_3_3_1. It meets every ThinMaskedOpen3 hypothesis
(XOR mask), and the conclusion fails: the kill is 4 (k1=3, k2=1), not 5. kill(top_0)=657, so NoKill4 fails
and the corrected Prop ThinMaskedOpen3S (Cell33ThinFix.lean) is untouched.

## Helpers H1/H2 on the corrected statement (ThinMaskedOpen3S)
- H1 (data/isomask/H1_paper.md, paper only): the conclusion holds when g|t:=0 is constant. Open: g|t:=0 a literal
  (g = x xor l, the H3 shape) and g|t:=0 merging with a symmetric class. Lean lemmas on helper/isomask-h1
  (IsoMaskXorH1.lean, built on k8's eb58c30 definitions): XOR masks make Thru vacuous; a failing conclusion forces
  kills exactly 3 then 1.
- H2 (data/isomask_h2/): no counterexample. The blockzero sorters have top:=1 kills 7..10, and adding gates never
  lowers a kill, so they cannot be repaired. Over all 364 stored 3-key families, only isoadv_3_3_{dce,ordinary} sort
  with all six kills <= 3, and their instances have conclusion kill 10.

## Independent check (data/isomask_h3/indep_check.py, written from the Lean definitions, not thinmask.py)
- H3 lift (w=3, N S = 1293): IsSort ok; instances i=0,t=3 and i=0,t=6 meet every ThinMaskedOpen3 hypothesis
  with conclusion kill 4 -> ThinMaskedOpen3 FALSE confirmed. NoKill4 fails (kill_i 657); N S >> 20 = 8*3-4.
- H4 AND/XOR (w=2, N S 82/83): conclusion kill 21; NoKill4 fails.
- k8 isolated_example_and/xor (w=2, N S 53/57): conclusion kill 29/30; NoKill4 fails.
So every known family is excluded from ThinMaskedOpen3S and ThinMaskedSmall, and none violates the old
conclusion except H3.
