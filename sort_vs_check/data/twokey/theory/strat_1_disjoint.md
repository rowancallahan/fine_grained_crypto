# Strategy 1: disjoint death sets for the two-sided no-cap lemma (top layer, n keys)

Scripts (all `strat1_*.py`, run from this directory; extra n=3 families come from `git show origin/lead/k8-column:sort_vs_check/data/cell33/{thin_new/*,hls_*_all_*}.json` into
`$K8FAMS`, default `/tmp/claude-0/s/485910380405/scratchpad/k8fams`): `strat1_an.py` (analysis class + family list), `strat1_phi.py`, `strat1_sig.py`, `strat1_cone.py`, `strat1_forest.py`,
`strat1_summary.py`, `strat1_comb*.py` (abstract model), `strat1_gadget.py`, `strat1_lib.py/run0/out.py` (blockzero-format reader).  98 families (n=2..4, w=2,3; nets xor/mux/pxor, rank sort,
best_*, hls_*, keyfix adv/gen, k8 thin hunts, bz sorters).

## 0. Formulation
S SL family, Q_c = {all tops = c}, D_c = members dying under Z(0,c) (trivial image or image of an earlier member), kill(c) = |D_c|, K = R u X, E_c = D_c \ K.  Goal: E_0 + E_1 >= f(n).
Data: K <= D_c for both c in all 98 families (0 violations).  min(E_0+E_1): n=3: 14 (k8_hls_3_3_all_s25), n=4: 23 (bz_sorter_4_3_1); i.e. >= 4.7n; true f(n) >= 4n is NOT contradicted anywhere.

## 1. Strategy and its tools (what is proved)
Gate of an output o in X (non-reader): AND/OR-type, value forced on the side where the gate's active value occurs; XOR-type: both sides.  Define the forced-death closure
Phi_c, seeded by X: (a) g in Phi_c, gate AND/OR-type with gate value = its single "active" value on Q_c  =>  both member inputs are constant on Q_c, put into Phi_c (and propagate);
(b) g in Phi_c XOR-type: one input a top literal/const  =>  the other member is constant on Q_c (Phi_c); one input a LOW literal  =>  the member input has trivial image (dies, no propagation);
two members  =>  the LATER one dies (merge, no propagation).  Plus Sigma_c = members with a constant-image input or two inputs with equal images (SL1-SL3).
* **Lemma S (soundness; paper, 5 lines).**  Phi_c u Sigma_c subset D_c.  Checked: 0 violations (98 families x 2 sides; an earlier version of the closure that propagated through the "merge" and "low literal" cases
  was unsound, caught by the check, fixed).
* **Lemma F (meet graph is a forest; paper, checked 0 violations).**  For outputs o_i = thr_i whose gate is AND-type active on side 1 write P_i & Q_i = thr_i (oriented literals, both =1 on Q_1).  The graph H_1 with
  these edges has no cycle: take a cycle with distinct labels, W = (second largest label); at a point of weight W all but the largest-label edge force both ends =1, the path closes the largest edge: its meet would be 1 not 0.
  Same for OR-type active on side 0 (join edges P|Q = thr_i, dual) and for XOR edges (the thr_j are GF(2)-independent and 1 is not in their span, so a cycle would give a relation).
* **Lemma N (new endpoint per edge; paper).**  Order the meet edges by label i_1 < ... < i_m.  Edge i_{k+1} has an endpoint outside F_k (endpoints of earlier edges, plus thr_j, j <= i_k), because at weight i_k all of F_k is 1 and the edge
  is 0 there; the only non-U candidate is an X vertex thr_j with i_k < j < i_{k+1} and then the other endpoint cannot be in F_k either (it would be 1 at weight j > i_k).  Two X vertices never form an edge (the gate would re-compute an existing class).
  Hence #(non-X endpoints) >= m, and >= m+1 if thr_1 is a meet output (both endpoints of the first edge are non-X).  A non-X vertex has at most one X-neighbour (checked).  Everything is in Phi_1 (members of C(1)).
  So **if every output is AND/OR-type active on one common side and no output gate reads a reader or top literal, E_c >= n+1 on that side** (bz families: Phi_1 \ K = 12 (n=3), 16 (n=4) = 4n, E_0 = 0, E_1 = 21, 23).
* Pure-top members P (depend on tops only) die on BOTH sides; P \ K is nonempty in the natural nets (2..10) and empty in bz/rank.

## 2. Test of the "disjoint map" claim: Phi-extras  |Phi_0\K| + |Phi_1\K| >= n   -- FALSE
min over families: n=3: **0** (hls_3_3_top_s10, k8_hls_3_3_all_s26/s27: all inputs of the output gates are readers), n=3 pxor nets 1+1 = 2 < 3, n=4 min 6 (net4_xor).  The thin hunts/bz are one-sided
(Phi_0\K = 0, Phi_1\K = 12 / 16), so the two-sided statement is carried by ONE side there; all 40+ k8 thin hunts have all outputs active on side 1 (no mixed-side family exists in the data).
Per-output cones (`strat1_cone.py`): sizes 4,4,4 in bz (disjoint), 1,1,1 with one overlap in xor/pxor nets, 0 in hls: injectivity "output -> private extra" fails.
Forced-union (Sigma u Phi)\K summed over both sides: min 12 (bz n=3), 16 (bz n=4) = **4n exactly**, 14 for n=3 hls; true E exceeds it (bz E_1 = 21/23), so ~half of the real extras are not explained by either rule.

## 3. Abstract model: how small can the Phi-count be?  (`strat1_comb3/4/5.py`, exhaustive for n <= 5)
Pointwise relaxation (for every weight w of the tops some assignment of bits to vertices must satisfy all output edges; X vertices fixed thresholds; U = non-X, non-reader vertices; order of computation respected;
XOR edge charges the later endpoint on both sides; vertices XOR-connected to an X vertex are pure-top and charged on both sides).  Minimum of |U_1| + |U_0| over all structures:
n=3: 2, n=4: 3, n=5: 4 (n=5, B<=3 proved infeasible by exhaustive search, B=4 realised; n=4 B=2 infeasible): **min = n-1**.  Realised by mixed structures (join/meet/xor edges sharing a vertex), e.g. n=3:
o_2 = u0 ^ u1, o_1 = u1 | thr_2, o_3 = u1 & thr_2.  Without XOR edges, with meet edges only: n+1 (Lemma N); mixing sides costs 1 less.  net3_*_pxor has Phi count 2 = n-1, equal to the model minimum.
So the Lemma-O/forest machinery can give f(n) = n-1 at best (conjectural in general n: proved only for the one-sided meet case, n+1), and only if no output gate reads a "free" vertex.

## 4. The precise failing step
(F1) Free vertices.  An inactive OR-type reader e = x_t | v is constant 1 on Q_1 for any v, so it costs nothing as an input of an output gate; a top literal also.  Reader-only unmasking
`strat1_gadget.py`: A = (x1 | (~x2 & h)) & (x2 | (~x1 & ~h)) = x1&x2 for every h; all four inputs are readers, so Phi_c \ K = 0 on both sides (as in the 3 hls families, n=3, 0+0).
The number of readers is invisible against the baseline 2|R u X|, so any "private extra per output" map is broken by free readers; the only remaining mechanism is second-order (Sigma), and there the death
of the SECOND-order gate needs the trigger "inputs with equal/constant images", i.e. exactly the open AM-0 core (notes section 13: first non-affine member f1 with unrelated input images).
(F2) Even with no free vertices the model minimum is n-1, with equality for mixed meet/join/xor structures, and the real-circuit realisability of those structures is not decided (model ignores y-distinctness).
(F3) Real deaths E are ~2x the forced ones in thin one-sided families; no argument for the other half.

## 5. Status
Proved (paper + data): Lemma S, F, N (one-sided no-free-vertex case: E_c >= n+1), XOR/meet/join forest; the two-sided Phi count is >= n-1 in the model for n <= 5 (data min equals n-1 on net3_pxor).
NOT proved: f(n) >= n for arbitrary families; blocked by free readers (F1) -> needs a joint count of Phi-extras and Sigma-triggers.  No counterexample to E_0+E_1 >= 4n found (min ratio 4.7n n=3, 5.75n n=4); a two-sided cap would need
every output gate to read free vertices on both sides, and no such SORTER family is known (gadget exists only for the top outputs themselves).
