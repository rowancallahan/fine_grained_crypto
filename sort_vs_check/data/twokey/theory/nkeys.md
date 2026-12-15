# n keys: do readers_drop / contr_drop / top_contr_bound give a per-bit step c(n-1) with c > 2?  (answer: NO for Z(0,0); open for the adaptive menu)

Scripts/data: `nkeys.py` (n = 3,4 families: natural networks, rank sort, best_*, k8 thin/masked builds, blockzero builds, keyfix chain-mask families), output `nkeys.out`.
Notation: n keys, tops t_1..t_n = the n MSBs, Z(0,c) = all tops := c, X = the n top-bit output classes (thresholds thr_1..thr_n of the tops; each depends on all n tops, becomes constant under Z),
R = readers of a top literal, kill = N(S) - N(S|Z).

## 1. What generalises (all PROVED or one-line paper)
* `readers_drop` and `contr_drop` are generic in the substitution e and the fixed set T (they never mention keys): for the n-key top layer they give
      kill(Z(0,c)) >= |R u X| + (second-order deaths, SL3),   |X| = n.
  (X are the classes of the n top outputs: constant under Z, so they are the set E of the lemma.)
* Counting |R u X|: each top has a reader, a reader reads at most two top literals (a gate), a gate reading two tops is a pure 2-top function, never one of X for n >= 3.
  So |R| >= ceil(n/2); k8's (S1)-(S4) (THETA) show that when every |R_t u {a_c}| <= 2 each top has its own singleton XOR first reader, |R u X| = 2n, and the first top output forces one more death: 2n+1.
  That is the best this machinery proves: **per bit 2n + O(1), slope 2 in n** (k8: 7 = 2n+1 for n = 3, "kill >= 2n+1 conj. for n >= 3").
* Per PAIR: readers_drop with T = {t_i, t_j} only: X does not die (thresholds of n tops stay non-constant), so the guaranteed count is |R_{t_i} u R_{t_j}| >= 2, not 5.  The two-key five-kill step
  (TwoKeyCore/AM0) applies only to the LAST two tops (after n-2 tops are fixed, `last_two`: >= 4, 5 if the two-key core holds), because only then do AND2/OR2 of the two free tops appear as images of top outputs.
  Chaining pairs does not work: after fixing tops of the other n-2 keys those keys are still live keys of the residual family, so the residual does not contain a 2-key sorter and the 2-key lemma has no hypotheses.
  Sequential accounting gives stage kills (first n-2 stages >= 1..2 each, last two >= 4-5): total ~ 2(n-2) + 5 = 2n + 1, the same slope 2.

## 2. Data (nkeys.out; n = 3,4, 80+ families)
| family | n,w' | N | \|R u X\| | kill Z(0,0) | kill Z(0,1) | min over tops-orderings of the stage kills (c = 0) |
|---|---|---|---|---|---|---|
| natural networks (xor/mux/prefix), rank sort, best_*, hls_* | (3,2),(3,3),(4,2),(4,3) | 30-176 | 8-32 | 17-80 | 17-78 | stage profiles e.g. [8,6,4] (n=3), [8,10,8,4] (n=4): 7 per comparator, kill >= 2.1 |R u X| everywhere |
| k8 masked thin builds (hunt_top_3_3_*) | (3,3) | 1225-1467 | 6 (3 readers + 3 outputs) | 28-76 | 42-102 | [2,3,12], [2,5,13], ... (first stage kills only 2-4) |
| keyfix chain-mask families adv_* | (3,2),(3,3),(4,2) | 318-759 | 76-187 | 273-605 | 270-547 | first stage 2-4, later 16-64 |
| **blockzero** bz_3_3_1/2, bz_4_3_1 | (3,3),(4,3) | 638, 639, 1142 | **6, 6, 8 = 2n** | **6, 6, 8 = 2n** | **27, 27, 31** | [2,3,1] (n=3), [2,2,3,1] (n=4): the last stage kills 1 |
* kill(Z(0,c)) >= |R u X| holds in ALL families (generic lemma; tight exactly for blockzero at c = 0: slack 0).
* For blockzero Z(0,0) loses exactly 2n and the contraction/second-order deaths are EMPTY (kill = |R u X|): the analogue of AM-0 ("kill >= |R u X| + 1") is FALSE for n >= 3 at c = 0.
  So no argument that uses only Z(0,0) can prove more than 2n: this is the refuted block-zero conjecture, confirmed here with an independent count, and it is exactly tight against readers_drop.
* The refutation does NOT cap the adaptive menu in these families: the same families lose 27 / 31 at Z(0,1) (and >= 400 at the other layers, layermenu/README.md), i.e. 4.5 (n=3) and 3.9... times 2n;
  max over c of the top-layer kill is 27/31 >= 4(n-1) = 8/12.  So the adaptive (choose c) menu is capped only if a family exists that caps BOTH c's.

## 3. Why one side only, and what the dual says (paper)
* Complementing all inputs maps a sorter family S to a family S' = S o (not) containing the same sorter outputs (up to complement and position; classes are counted up to complement), and
  kill_{S'}(Z(0,1)) = kill_S(Z(0,0)).  Hence B o (not) caps Z(0,1) at 2n with Z(0,0) large.  A family capping both would have to avoid the forced deaths on both sides.
* Lemma O (forced death) is one-sided: an AND/OR-type gate computing a top output (or its complement) is constant on the cube Q_c only for the side c where its active value occurs, so its inputs die on THAT side only
  (an XOR-type output gate forces death on both sides).  The blockzero construction computes all top outputs by AND-type gates active on the same side (c = 1, k8 `eight_r2`), leaving c = 0 unforced.
* Two keys, same phenomenon (corrects the way section 10 of notes.md was phrased): the fifth kill I proved when the first of A,O is not a direct reader holds at the SIDE c* where that gate is active, not at both sides.
  If A and O are both active on side s, the other side 1-s is the thin-masked core with only c = 1-s uncovered.  `TwoKeyCoreOpen` / `emb0` fix c = false; the Lemma-O route proves it only when s = false.  Two consequences:
  (i) the adaptive statement "for some c in {false,true}: kill(Z(0,c)) >= 5" is what the Lemma O route can reach (complement symmetry gives the c = true version from the c = false one for the dual family), and
  (ii) the width step only needs SOME c (both leave a sorter of the lower bits), so TwoKeyCoreOpen should be stated/used adaptively; for Z(0,false) alone it is the strictly stronger statement for which blockzero-type masks (all outputs active on side 1) are
  exactly the n >= 3 counterexamples.  For n = 2 the blockzero mask needs A and O computed by AND-type gates from masked tops (not direct readers) - the case my section-10 argument covers on the OTHER side.
## 4. Answer
* readers_drop / contr_drop / top_contr_bound generalise verbatim to n keys (T = n tops, E = X) and give kill >= |R u X| >= 2n under THETA, +1 by Lemma O (one side).  Per bit this is 2n + O(1): slope 2 in n.
* A per-pair (or per-comparator) argument that would give c(n-1) with c > 2 needs five (or more) kills per adjacent pair, but (a) the 2-key lemma applies only to the last two tops, (b) readers_drop per pair counts only readers,
  (c) blockzero shows total top-layer kill exactly 2n at Z(0,0) for n = 3,4 (and the k8 lead's conjecture for 5): the pairs' kills are NOT disjoint/additive there because each key is masked by ONE mask shared by all its comparisons.
* Hence: negative for any argument through Z(0,0) alone (exact obstruction: bz families, kill = |R u X| = 2n).  Open for the adaptive menu: (a) show some c has kill >= 4(n-1) - needs a two-sided no-cap lemma (an analogue of
  Lemma O on BOTH sides, i.e. forcing the top outputs to be active on both sides), or (b) change the restriction (layer j > 0, identifications, functional substitutions x_i := h), which blockzero does not cap (bz layers 1,2: >= 400).
  No family is known that caps all of Z(0,0), Z(0,1) at 2n (builders with per-item accounting fail), and none of the n = 3,4 data comes within a factor 3 of 4(n-1) at max over c.
