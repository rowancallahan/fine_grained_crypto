# Adaptive key step: proof attempt (status: NOT proved; sub-lemma ledger)

Goal: for the best of the 2m fixings (key k := 0^w or 1^w) of an SL family S containing a sorter of m = n+1 keys,
loss >= a*w - K with a >= 4 (strong form a=4, K=2). Known: every fixing loses >= 2w (`sl_key_zero`, KeyZero.lean).

## Lean side (SortVsCheck/KeyStep.lean, all axioms = propext/choice/Quot.sound, no sorry)
* `KeyStepStrong c`, `KeyStepLin a K w0 n0` (open Props). `sortFamBound_of_three_step`, `sortFamBound_of_lin`: iterate.
* `strictSeparation_all_of_strong`: KeyStepStrong (4w-2) + ThinMaskedOpen3 + L8Theta => StrictSeparation n w, n>=3, w>=2.
* `strictSeparation_of_lin_four`: KeyStepLin 4 K 2 3, K <= 2 (+ same two row-3 Props) => same conclusion.
* `sorter_ratio_of_lin_five`: KeyStepLin 5 8 16 3 => for n >= 12, w >= 16 a checker C with 17*|C| <= 16*|S| for every sorter S
  (base is the PROVED 3-key bound 2nw+n-3 = 6w; no row-3 conditional needed).
Arithmetic. Checker(n,w) = (n-1)(4w-3)+(n-2), i.e. per added key 4w-2. Row 3 gives 8w-4 = Checker(3,w)+1.
With step a*w-K from n0=3: margin(n) = 1 + (n-3)((a-4)w + 2 - K). So a=4 closes for all n iff K <= 2 (margin stays exactly 1);
K = 3 loses 1 per key: closes only n = 3; any a=4, K>2 is useless without a row-n0 margin >= (n-n0)(K-2)+1, and the proved
base 2nw+n-3 is ~2nw, far below the checker 4nw, so a=4 cannot start from the proved base at any n0 (needs a > 4: with a=5 the
proved base works, `sorter_ratio_of_lin_five`; in general a>4 closes once (a-4)w(n-n0) > 2w*(n0-?)+..., i.e. n >~ 4n0/(a-4)... for w >= K/(a-4)).
So: c(w) >= 4w-2 is needed exactly (all n, margin-1 row 3); a > 4 tolerates any K and a weaker base.

## Sub-lemma ledger (data: data/keyfix, data/keystep/slope.py, VERIFY.md numbers)
1. Touch lemma (loss(k:=c) >= #classes all of whose gates read a key-k variable; ALLFIX.md Lemma T). Rigorous, but only gives
   T_k >= ceil(w/2), =w for a fan-out-1 masking chain. SURVIVES, insufficient.
2. "Extra 2w-2 for a pre-chosen key via neighbour comparison chain / readers+contraction (claimB, contr_drop, readers_drop)".
   DEAD for a pre-chosen key: adv_3_2_0, adv_3_3_0, adv_4_2_0 lose exactly 2w = 4,6,4 under the designated key := 0^w
   (every reader of c_j collapses onto its fan-out-1 mask; comparison classes are masked, so there is no extra dead class).
   claimB/contraction counts readers; masking makes readers = w. Any 4w-2 argument MUST use the choice of key/value.
3. Choice of 0 vs 1 (two-sided no-cap): the same masked families under the OPPOSITE value lose 41 (3,2), 33 (3,3), 13 (4,2) vs
   4w-2 = 6, 10, 6, i.e. max(loss0,loss1) >= 4w-2 holds on all three, ratios 6.8, 3.3, 2.2 (shrinks with n at w=2: unclear if
   trend or generator artifact). Mechanism (ALLFIX (b), non-rigorous): masking against 0 hides the true values
   a=[k>b], p_j, min_j behind W=a xor m; under k:=1^w the max-side true values are constant so W|rho = m|rho collides with its mask
   -> ~ (comparison chain of k vs each other key) classes die. Needs: every comparison/borrow class of k appears as a
   masked wire in the family. This is NOT forced by sorting (output bits only need to be wires), so a proof must show
   output bits themselves leak: the max output bit y_j depends on k "only through" [k>b]-type data. OPEN; this is the
   shared two-sided no-cap piece. Numerically survives, no proof.
4. Extreme key vs middle key: position is irrelevant for SL families (symmetric), only the VALUE 0^w/1^w matters; middle VALUES
   (adv_3_2_0 key2 := 01,10: 26, 13) lose far more than 2w but do not give a sorter of fewer keys with the zero key at an end,
   so they are not usable by KeyZero. Not a source of extra kills.
5. Averaging over keys (sum_k T_k >= mw/2): gives only ~1.5w. DEAD for 4w-2.

## Measured slope (best of 2m extreme fixings, natural network families, slope.py; 4w-2 in last col)
(3,4): 50-55 (14); (4,4): 50-58 (14); (3,5): 64-72 (18); (3,6): 78-80 (22); (3,8) sel: 106 (30); (2,8): 53-65 (30).
For m >= 3 max-loss/w ~ 12.5-14.5, independent of m (3 vs 4 keys equal) and w: slope a ~ 13 >> 4 for natural families.
Adversarial (masked, designated key) families: max(loss0,loss1) = 41/33/13 at (3,2)/(3,3)/(4,2). Exhaustive optimum (2,2): 7
(= 3.5w, > 4w-2 = 6). No heuristic adversary found max-loss below 3.5w-ish; none built here at w >= 4 (SL masked
builders fail beyond (3,3), cf. ALLFIX). Data supports a >= 4 with K = 2 at tiny w; nothing supports a > 4 for adversaries.
