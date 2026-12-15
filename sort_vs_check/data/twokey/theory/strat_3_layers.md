# Strategy 3: averaging / induction over layers  (verdict: NOT closed; precise failing step in section 4)

Scripts (this directory): `strat3_lib.py` (sequential peel with per-step kill, |R u C|, death kinds), `strat3_run1.py` (all schedules, w<=3),
`strat3_run2.py` (total vs structural counts), `strat3_run3.py` (n=2, the 165 minimal circuits, all four (j,c)), `strat3_run4.py` (bz: who reads the
lower literals), `strat3_run5.py` (sequential vs parallel kills).  Outputs `strat3_run*.out`.  Setting: S = SL family containing sort(n,w) outputs,
Z(j,c) = layer j := c, F_j = F with layers < j (in schedule order) fixed, k_j = N(F_j) - N(F_{j+1}), K_j = R_j u C_j(c) (readers of a layer-j literal, classes
constant on Q_j(c) = {layer j = c}; X_j subset C_j(c)), proved k_j >= |K_j| (readers_drop / contr_drop).

## 1. What induction over layers can and cannot give (rigorous, short)
* (T1, telescoping) For ANY schedule, sum_j k_j = N(F) - N(F_end); for a constant schedule c_j = c it is the kill of the single restriction "all peeled layers := c".
  Hence "total >= (2n+f)w - K" is exactly "N(F) - N(F_end) >= (2n+f)w - K".  In every natural family N(F_end) is the 1-bit sorter family (12 for n=3, 20 for n=4,
  17 for rank sort, `strat3_run2.out`), so the target is the size bound N(F) >= (2n+f)w - K itself: peeling only repackages it.  (Masked families have big N_end:
  bz_4_3_1 285 of N=1142 at c=0, which is why the total is not simply N.)
* (T2, self-similarity) Column j of the sorter output depends on layers <= j only, and in F_j it is the vector of n thresholds of the layer-j bits.  So every F_j is an
  SL family containing sort(n,w-j): an induction hypothesis "kill >= 2n+1+g for the top layer of every family" gives the step bound for F_j for free, but gives
  NOTHING beyond the one-layer constant: the induction can add per-layer minima only, total >= sum_j min_{families} k_j.  The averaging must therefore use that F_j
  is a RESTRICTION of F (not arbitrary).
* (T3, tight steps contract) By NX (notes sec. 12): if k_j = |K_j| then F_{j+1} is isomorphic to F_j with exactly K_j contracted.  If every step is tight,
  N(F) = N(F_end) + sum |K_j| >= N(F_end) + 2n(w-1).  So "tight at many layers" is a statement about F being a K-inflation of F_end; the question is whether sorter
  semantics forbids that, and section 3 shows no layer-local lemma we have does.
* (T4, parallel does not transfer) kill of Z(j2,c2) on F|Z(j1,c1) can be smaller than on F: 28 of 144 (bz_4_3_1: 471 vs 708, 409 vs 646; adv_3_3_0: 304 vs 307) because
  classes die twice (const on both cubes).  So per-layer parallel tables (layermenu, I1..I5) cannot be summed; sequential kills must be bounded in F_j directly, via |R_j(F_j)|.

## 2. Data: where is a family tight?  (kill = |R u C|;  `strat3_run1/3.out`)
| family | tight (j,c) in parallel table | sequential top-down c=0 per-layer kills [|R u C|] |
|---|---|---|
| n=2, w=2, 165 minimal circuits (N=9) | all 165: BOTH constants of the LAST layer (j=1: kill 5=|RuC|); layer 0 slack >= 2 (kill 6) | total 9 = N |
| bz_4_3_1 (n=4,w=3,N=1142) | only (0,0): kill 8 = 2n; (0,1): 31; layers 1,2: 607-708 | [8 [8], 849 [390]] c=1: [31, 766] |
| bz_3_3_{1,2} | only (0,0): 6 = 2n; (0,1): 27 | similar |
| natural n=3,4 (xor/mux/prefix/rank) | none; slack kill-|RuC| >= 8 (n=3), >= 13 (n=4) | e.g. net3_3_xor [21 [16], 24 [16]], N=57, N_end=12 |
| adv_* masked (single-key masks) | none; slack >= 170 | [339 [157], 300 [93]] |
* No family is tight at two layers of the same F_j-chain for n>=3 (exhaustive over all orders/constants at w=3: min total 45 (net3_3_xor) vs 2n(w-1)=12; bz worst
  order 796).  Min over all schedules of total kill: bz_4_3_1 796, adv_3_3_0 638, net3_3 45/45/72, rank3_3 67.  All >> (2n+1)(w-1).
* Both-constants tightness DOES occur, at the bottom layer for n=2 (so any bound must carry a constant K or exempt the last layer) and never at a top/inner layer.
* Blockzero: layer 0 tight at c=0 only; the reason lower layers are NOT tight is mechanical (`strat3_run4.out`): the layer-0 masks are XORs of pool literals of layers 1,2,
  each masked value having its own mask chain, so in F_1 every low variable has 34-85 live readers (3,3: 50-65; 4,3: 59-85) and |R_1 u C_1| = 333-390 >> 2n.
  I.e. the masks of layer j are members, but their death at layer j' is the death of READERS of layer-j' literals, counted in |R_j'(F_j')|, NOT an extra death.

## 3. Charging attempts and why each fails as a proof
(a) "masks are members whose deaths are forced when another layer is peeled": TRUE in bz (mask gates read lower literals, so they lie in R_{j'}), but the inequality needed is
    |R_{j'}(F_j')| >= c * (#masked values of layer j).  The Gray-chain mask X_{j,i} = t_{j,i} ^ t_{j+1,i} (one literal mask per variable) has readers of layer j+1 equal to the n masks
    X_{j+1,i} and nothing else: it satisfies every layer-local counting fact we have (T3 with disjoint K_j, F_{j+1} = F_j/K_j, notes sec. 11 "mask-chain scenario"),
    so no charging that only counts readers/consts can give f(n)>0.  bz avoids it only because it masks EVERY intermediate value, not only the tops (the unmasked tail
    x_i := X_i ^ y_i recomputes a literal wire, which is a semantic reader).
(b) "extra death at a layer adaptively": per layer Lemma O (nkeys.md sec. 3) gives the +1 on the active side c*; the adversary orients all n output gates on one side, the prover picks
    c_j = c*_j at each step.  Sequential data: c*-choice always available (no family caps both c at an inner layer; bz (0,1) = 27, 31).  This yields (2n+1) per layer, f(n)=1, not growing.
(c) potential Phi = N - (support count): total >= |P| (classes supported on peeled layers all die: n(w-1) outputs + their cones) is rigorous (const at the end), but masked values
    depend on lower layers so P can be just the n(w-1) outputs: total >= n(w-1) + n(w-1)(readers) again 2n.  Numerically total >= |U u P| with margin >= 9 (U = classes with a gate reading a peeled
    literal) in all 33 runs of `strat3_run2.out`, but I could not prove it (an earliest-in-fibre argument fails: the reading gate need not be the first member of its class).
(d) averaging over c: E_c kill(c) over the 2^(w-1) constant schedules: no per-class lower bound beyond 'supported on peeled layers dies'; bz: 857 (c=0), 797 (c=1) both >> 2nw.

## 4. Precise failing step
The strategy reduces to (CL): for a family tight at (j,c) (k_j = |K_j|), the live readers of the lower literals needed to build the masks of the layer-j values satisfy
|R_{j'}(F_j')| + extra deaths >= 2n + f(n) for some later j'.  (CL) is false for the Gray-chain scenario at the level of the lemmas we can prove (readers_drop, contr_drop, SL1-SL3, NX),
and true in all data only because bz-type masks mask every internal value (cost ~7 per comparator per layer, layermenu/WHY.md sec. 4c: the true values constant on Q_j(c) collapse
onto their own mask class).  Proving (CL) needs a statement about arbitrary circuits that "each comparison of two keys at layer j computes >= 5 classes constant on Q_j(c) or a reader of
the layer-j literals of BOTH keys" -- i.e. the 7-per-comparator semantic fact, not an averaging/charging fact.  Averaging over layers cannot supply it because the layers are exchangeable:
T2 shows the step bound at layer j only sees F_j, so f(n) > 0 growth in n must come from the one-layer analysis (n comparators' worth of constants on Q_j(c)), which is exactly open.
Also: for n>=3 no tight-at-both-c layer exists in data, but there is NO proof; the only proved two-sided statement is Lemma O's one side.
