# Isolated XOR mask (IsolatedMaskXorOpen): helper H1 notes

Lean: `SortVsCheck/IsoMaskXorH1.lean`, standard axioms only. Everything else here is on paper.
Status:
* Uncorrected `IsolatedMaskXorOpen` is FALSE: H3's counterexample, `data/isomask_h3/lift_3_3_1_i0.json` on `helper/isomask-h3`.
* For the corrected statement (every single top fixing kills <= 3), there is a partial result: Theorem A below settles the
  case "g|t:=0 is constant". The cases "g|t:=0 is a literal" and "g|t:=0 merges with a symmetric class" remain open.

Notation: `S2 = S|top_i:=0`; `x = top_a`, `y = top_b`; `{t,t'} = {x,y}`, written below with `t = x`, `t' = y` (the other case is
the same after swapping keys a and b). `sigma = (t := 0)`. `A = norm(x and y)`, `O = norm(x or y)`. Both are classes of `S2`,
because they are the restricted outputs mid_top and max_top (`two_data`).

## 1. Generic reductions (Lean, proved)
* `thru_of_xorType`: if `g = op(z t, h z)` with `op` XOR-type and `h` independent of `t`, then `Thru t g f` holds for every `f`.
  So an XOR-type mask carries no information beyond the presence of one gate `t xor h`.
* `maskedOp_xor_of_gate`: one gate `t' xor h` (with `h` a non-constant wire independent of `t'`, and the gate non-Triv) already gives `MaskedOp XorType`.
* `exact_of_fail`: under the hypotheses of `ThinMaskedOpen3With` (any mask type), if the conclusion fails, then
  `N(S2) - N(S2|t:=0) = 3` and `N(S3) - N(S3|t':=0) = 1` exactly. Here `S3 = S2|t:=0`.
  (This uses only lemma_K (>= 3) and Masked.drop_one (>= 1).)

**Fact E (paper, from exactness).** Let `K = KSet = {A, O, norm g}` and let `C'` be the other classes of `S2`.
lemma_K shows that each K-class becomes Triv under sigma or merges with the image of a non-K class. So N(S2|sigma) is at most |C'|,
with equality iff sigma maps `C'` injectively to non-Triv classes. Exactness forces equality. Hence: **distinct C'-classes have distinct,
non-Triv sigma-images.**

## 2. Theorem A (paper, complete): if `g|t:=0` is constant, the conclusion holds
This holds for any mask type, and does not use the extra hypothesis of the corrected statement.

Suppose the conclusion fails. Call `f` *good* if `f|_{y=1}` does not depend on `x`.

**Claim.** Every member of `S2` whose class is in `C'` is good.

Proof. Induct along the SL order of S2 (the image of the SL order of S; atoms map to atoms). Take `f = op(u,v)` with class in C'.
Every earlier member is either trivial (a constant or a literal), or of class in C' (good by induction), or of class in K.
Each K-wire has the following sigma-image and value on the face `y = 1`:
`x`: image 0. `A`: image 0, and `A = x` on `y = 1`. `g`: constant image by assumption. `O`: image `y` (a literal), and `O = 1` on `y = 1`.
* If `u` is in {`x`, `A`, `g`}: then `f|sigma = op(const, v|sigma)` is constant or `+-v|sigma`. It must be non-Triv (Fact E), so `v`
  is a non-Triv member whose image is non-Triv. Then `v` is not a K-class (all K-images are Triv), so `v` is in C'. By Fact E,
  `f` and `v` are in the same class, so `f = +-v`, which is good.
* If `u` is `O`: on `y = 1` we get `f = op(1, v)`, which is constant or `+-v`. Look at `v`:
  * `v` in {`x`, `A`, `O`}: then `f` is a function of `(x,y)` alone, so it is in K. Contradiction.
  * `v = g`: then `f|sigma = op(y, const)` is Triv. Contradiction.
  * Otherwise `v` is good, and hence so is `f`.
* Otherwise both inputs are good (literals other than `+-x`, or earlier C'-members), and so is `f`.  QED

**Sorter step.** Consider the bit-1 outputs of the three ranks. They are non-Triv members of S2, are not functions of `(x,y)`, and are pairwise
different classes, so at least two of them are in C'. None of them is good. On the face `top_i = 0`, `y = 1`, with all other low bits 0:
* max: `x=0` gives `b_1`, and `x=1` gives bit 1 of `max(a,b)`. At `a_1=1, b_1=0` the values are 0 and 1.
* min: `x=0` gives bit 1 of `min(i,a)`, and `x=1` gives `i_1`. At `i_1=1, a_1=0` the values are 0 and 1.
* mid: `x=0` gives bit 1 of `max(i,a)`, and `x=1` gives bit 1 of `min(a,b)`. At `i_1=0, a_1=1, b_1=0` the values are 1 and 0.

This contradicts the Claim. QED

Sanity check: in H3's counterexample, `g = x xor i_1` (`g|t:=c` is a literal for both `c`; `data/isomask/h1_gcheck.py`).
So it lies exactly in the case that Theorem A leaves open.

## 3. What remains (the precise gap)
* (A1) `g|t:=0 = +-l`, with `l` a variable other than `t`. The typical shape is `g = x xor l`. Then `x` reaches the rest of S2 freely: `S2` is
  any family over `(x xor l, y, lows)` plus `A`, `O`, so the information argument says nothing. The remaining content is the joint
  condition that `x := 0` kills only `{A, O, g}` and then `y := 0` kills only the one XOR reader `y xor h` (two independent XOR masks).
  H3's lift realises this with kill(top_i) = 657.
* (A2) `g|t:=0 = +-h0|t:=0`, with `h0` a symmetric non-Triv member. Bad C'-gates can then appear as `op(x or A, g) = +-h0`, or as `op(g, v)`.
  Not analysed further.

**Corrected statement** (all single top fixings kill <= 3). Then kill(top_i := 0) = 3 exactly, so the conclusion is equivalent to
`N(S) - N(S|all three tops := 0) >= 8`, and this total does not depend on the order of the three fixings. Theorem A transfers unchanged.
To close (A1) one must use exactness at the S level. Under `top_i := 0`, AND3 dies plus exactly two more classes, and also
`x := 0` and `y := 0` each kill <= 3 in S. One lead: the top-only classes of S (functions of the three tops) map under `top_i := 0` only onto
`A`, `O` or Triv (|KSet| = 3), and the gates computing AND3, MAJ3, OR3 must not add deaths under any of the three top fixings. I have neither a
proof nor a counterexample for the corrected (A1) case. A natural candidate counterexample is three XOR masks `top xor l` (one per key),
with the top outputs computed so that every single top fixing kills <= 3. Not searched.
