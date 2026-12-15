# Strategy 5: reduction of the n-key top layer to two-key (pair) instances

Scripts: `strat5_lib.py` (loader, class/death engine), `strat5_pairs.py` (+`.out`), `strat5_bz.py`/`strat5_bzall.py`/`strat5_check3.py` (+`.out`, blockzero masked sorters),
`strat5_single.py` (+`.out`).  Notation: S = SL family of an n-key sorter (n keys, w bits), tops t_1..t_n, Z_c = (all tops := c), D_c = classes dying under Z_c (kill = |D_c|),
X = the n top output classes, R = classes whose first gate reads a top literal, E_c = D_c \ (R u X).  Goal: kill_0 + kill_1 >= 2|R u X| + f(n).
Death engine = drop_set semantics (trivial image, or image equal to that of an earlier class in gate order); N(S|rho) recomputed from scratch, and `strat5_check3.py` re-verifies with `kf.loss` only.

## 1. What the reduction is, exactly (proved, trivial)
For a pair P={i,j} put O = other tops, S' = S|(O:=c).  Z_c = (O:=c) then (t_i,t_j:=c), so with a fixed gate order
  D_c = D1(P) (disjoint union) D2(P),  kill_c = kill(O:=c) + [N(S') - N(S'|pair:=c)],
D1 = deaths of O:=c, D2 = deaths of the pair step (checked D1 subset D in all 68 rows).  Within one chain the deaths are disjoint for free.
Step 1 kills >= every reader of an O-top and the n-2 outputs T_k that become constant (reader lemma, numerically B3).  Step 2 is a two-key instance on S' with
AND(t_i,t_j), OR(t_i,t_j) = images of two top outputs (c=0: T_1,T_2 -> OR,AND; c=1: T_{n-1},T_n), valid for BOTH c (as `embc c` in TwoKeyAdaptive).
So the static part reproduces |R u X| with the pair contributing {A',O'} u R'; the two-key lemma adds the +1 (the "5") only when the pair step is thin (|R' u {A',O'}| = 4).

## 2. What the two-key argument needs (checked against Lean: TwoKeyFive.lemma_K/step5_of_K4/step5_of_unmasked, Cell33Eight.last_two5)
(a) AND, OR of the pair are members of S' (ok, both c).  (b) hex/hx/hy: a member depending on both pair tops, non-symmetric (second output bit; k8 supplies them from the rank-(n-1),n second bits).
(c) first non-symmetric gate g, K = C u {g}; |K|>=4, or S'|t_g:=c not Masked at t', gives 5 (PROVED, generic in (m,S,x,y)).  (d) the open core: |K|=3 and masked.
Nothing about S' being a clean sort(2,w+1) is used, but (d) is NOT the same open core as n=2: the other keys' LOW bits are live in S' and supply masks (XOR of lows of other keys), which a clean two-key family lacks.

## 3. Findings (all by brute force over all 2^(nw) inputs)
**F1. The one-sided pair step is FALSE for n>=3 (the masked blockzero sorters).**  `data/blockzero/sorter_4_3_1.json` (n=4,w=3,N=1142), `data/layermenu/bzfam/sorter_3_3_{1,2}.json` (n=3,w=3,N=638,639), c=0:
 kill(Z_0) = 2n = |R u X| exactly (6, 6, 8; E_0 = empty), single-top kills are 2 (one reader + the extreme output), and for EVERY pair P the pair step kills exactly 4
 (n=3: step1 2 + step2 4; n=4: 4+4), and S' has exactly 2 classes that are functions of (t_i,t_j) alone, i.e. it is the thin masked case.  c=1 side: kill(Z_1) = 27, 27, 31, pair step 15-20, single tops 7-9.
 Hence (i) a pair lemma "S'_c thin => pair step >= 5" at a FIXED c is false once other keys are present; the two-key adaptive statement (some c) is the only shape that can survive, and the c-choice must be global (same c for all tops).
 (ii) `ThinMaskedOpen3` (Cell33Eight.lean) as written (no hypothesis on kill(top_i:=0)) is refuted numerically by sorter_3_3_{1,2} for all three choices of i.  Its consumer `peel_eight_of_three` also assumes kill(top_i:=c) >= 3, which bz violates at c=0 (kill 2), so the consumer is not refuted; the Prop should be restated with that hypothesis (not refuted by this data: there c=1 has kill 7-9 and a huge pair step).
 (iii) per-side excess kill_c - |R u X| is 0 on the c=0 side of bz for every n tested; so f(n) must come from the SUM and the c=1 side (there 21-23, mask-undone).
**F2. Pair extras are not additive.**  F_P = E_c \ D1(P) (what the pair lemma at P can charge).  The lemma only gives F_P != empty.  Min hitting set of {F_P}_P is 1 in 68/68 (family,c) rows (strat5_pairs.out; e.g. n=5 natural: |E|=56, hit=1), also on bz at c=1 (|E|=23, |F_P|=11-13, hit 1).  Formal obstruction: if some x* in E survives O:=c for EVERY O of size n-2 (e.g. any member that needs >= 3 tops fixed to die), then E={x*} satisfies every pair constraint.  So no pair-wise lemma, however strong in its own constant, certifies |E| > hit-number; the pair reduction yields f(n)=O(1) (+1 per side, conditional on the open core), never growth.  Choosing disjoint pairs does not help: e_P1 = e_P2 requires only survival of O1 and O2 fixings, which is consistent.
**F3. Sub-cube reduction goes the wrong way.**  Fixing the other keys fully to constants gives a clean two-key instance (others = all-ones sit on top ranks), but D(Z) subset D(Z') for Z' >= Z (further fixing only adds deaths: trivial stays trivial, merges persist), so a kill bound for Z' says nothing about kill(Z).  The reduction must stay a TOP-layer substitution; that is exactly what makes the others' lows live (F1).
**F4. Data on f(n)** (D_0 + D_1 - 2|R u X|; strat5_pairs.out): n=3: 16..24 on annealed/best, 32/26 natural, bz 21; n=4: 42 annealed, 46-56 natural, bz 23; n=5 natural 112.  Pair-step kill min over all non-bz rows = 8 (never <=4 except bz c=0).  Single-top two-sided excess min_i (ex0+ex1) (strat5_single.out): 4-7 on annealed/bz n=3,4, 10-23 natural; no visible growth in n on adversarial families, bz n=4: chain steps c=0 [2,2,4], c=1 [8,8,15].

## 4. Verdict
Claim (what the strategy proves): for each c and pair P, excess_c := kill_c - |R u X| >= 1 whenever S'_c(P) is not thin-masked (|K|>=4 or unmasked, Lean-proved generic lemmas) -- so f(n) >= 2 is provable exactly when, for the same c, the pair residual is not thin masked on both sides, and conditional on the adaptive core otherwise.  Obstruction (precise): (1) F1: the pair lemma at fixed c fails for n>=3, so the "adaptive c" must be proved in the n-key residual S'_c (with live other-key lows), not imported from n=2; (2) F2: pair extras can coincide, the strategy cannot give f(n) -> infinity; growth needs a statement about >= 3 tops at once (e.g. the bz dichotomy: c=0 thin chain (2,..,2,4) forces c=1 chain (8,8,15)): a lemma "all single-top kills at c=0 equal 2 (thin) => single-top kills at c=1 >= 2+g" would give additive growth across the chain steps (deaths of different chain steps are disjoint for free).  That lemma is the recommended next target; its mechanism in bz is that masks x_i^y_i become mere wires at c=0 while thresholds (t v p)^(t v q) lose p,q-structure at c=1; no paper proof yet.
