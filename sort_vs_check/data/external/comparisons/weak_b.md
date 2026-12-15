# Weak B: two key-fixings of a 3-key sorter (key := 0^w and key := 1^w)

1. PROVED (WeakNoShare.lean): 3 keys need 6w = 4w + 2w gates (w >= 2): two-key bound 4w on the residual plus 2w classes killed by fixing a key. This is NOT better than the already proved 7w - 1 (w >= 3). No improvement from this route is proved.
2. The two residual sorters are NOT forced to be disjoint: for the key that enters last in a network the 0- and 1-residuals compute the same two-key function (only output positions differ), so the alive cones coincide (17/17 at w = 3). For a suitable other key the data show no overlap.
3. OPEN `WeakNoShareOpen K` (overlap of two 4w-gate partial transversals <= K): conditional size >= 8w - K, and K <= 4 gives StrictSeparation 3 w. Data: overlap 0 on every stored circuit and key (see below), but the pool has huge slack (50 gates vs 24 = 8w at w = 3), so this is weak evidence.
4. Unconditional pieces: `rmap_bound` (any key, both sides: >= 4w classes, kills >= 2w), `exists_four_w_transv` (4w gates with distinct non-trivial classes per side), `weakNoShare_trivial` (K w = 4w holds).

## (a) Overlap measurement

Script `weak_b_overlap.py`, output `weak_b_overlap.out` (pool: machine/circuits/sort_3_{2,3,4}, twokey/newupper/circ_3_{3,4}_*, b2kf_out/a_3_*, ripple networks (3,2),(3,3),(3,4); all checked to be sorters).
Gate set G = distinct gate functions (Lean `gateSet`). Fixing key k := c^w, class of g = restricted function up to complement; alive = non-trivial (not constant, not a literal). N_c = number of alive classes = Lean `N (S.image (precomp e_c))`. A transversal picks one gate per class. Overlaps are exact minima (SAT cardinality search).

| measure | what it is | result |
|---|---|---|
| cone overlap | gates of the simplified residual circuit (functional merge, b2kf_lib.kill), alive(k,0) cap alive(k,1) | key 0, key 1: 0 (w = 2,3,4 on machine circuits and ripple nets), 1-2 on annealed N50 (w = 3). Last-entering key (key 2): total overlap, 9/9, 17/17, 24/24 (also N50: 17/17) |
| full overlap | min over full transversals of all N_c classes (all alive gates) | 1-21, not constant: e.g. w = 3 machine sort (51 gates): N_0/N_1 = 21/25, 19/21, 22/17 for keys 0/1/2, overlap 8/6/8, union 38/34/31. ripple net w = 4 (75): key 0 overlap 0, union 50; key 2 overlap 31, union 55 |
| 4w-partial overlap | min over partial transversals with >= 4w gates per side (Lean `WeakNoShareOpen`) | 0 for every circuit and every key |
| best-2-key-partial overlap | same with >= 9/17/24 gates per side (best known 2-key sorter, w = 2/3/4) | min over keys 0 on every circuit; per key <= 1 except key 2 (up to 10 on N50 w = 3, 3-4 on machine w = 3,4) |

Union of full alive sets is 18-58, far above 8w - 5 (11/19/27 at w = 2/3/4) and 7w - 1.

Reading: (1) disjointness is not forced for a fixed key (cone coincides for the last-entering key), so any proof must pick the key adaptively (this is why the Prop quantifies over sigma). (2) The overlap that matters for a lower bound is of the 4w-gate sub-transversals; there the data give 0, but only because every pool circuit has N_c in 1.5-3 times 4w. No tight (near 8w - 5) 3-key sorter exists to test against.

## (b) What is proved

* `sortFamBound_two_4w`: SortFamBound 2 w (4w), w >= 2 (from `sort22_N8`, `twoKeyN_iff`).
* `sortFamBound_three_6w`, `three_key_size_6w`: 3 keys, B2, >= 6w gates (w >= 2) from `sortFamBound_succ` (key zeroing loses 2w classes).
* `three_key_size_best`: 7w - 1 (w >= 3, from `Nand.sortFamBound_three_seven`); `six_le_best`: 6w <= 7w - 1. So 4w + 2w is weaker than the existing bound. 4w + w (or any 4w + O(w) from key zeroing alone) cannot beat 7w - 1.
* `rmap_bound`: key sigma, side c (side true via dual family + complemented others): residual >= 4w classes and N(S) >= N(S|e) + 2w.
* Restriction does not increase size: `restrict_circuit` (Monotone.lean).
* Readers of key-3 bits (`readers_drop`, `top_readers_bound`, TwoKeyCore) are class-level kills already folded into the 2w of `kill_all`; no larger proved kill exists (the 3-key bound 7w - 1 uses top-layer peels, not whole-key fixing). Whole-key fixing: data show kills 2-3x the 4w needed (ATTEMPTS.md "Key-removal lemma"), but only the forced 2w is proved.

## (c) Open statement and conditional

`NoShareOpen a K`: for every B2 sorter C of 3 w-bit keys (w >= 2) there exist a key sigma and gate sets T0, T1 of C, each of size >= a w, with distinct non-trivial classes under key sigma := 0^w (T0), := 1^w (T1), with |T0 cap T1| <= K w.
`WeakNoShareOpen K = NoShareOpen (4w) K`.
Theorems: `size_ge_of_noShare` (2 a w - K w gates), `size_ge_of_weakNoShare` (8w - K w), `strictSeparation_three_of_weakNoShare` (K w <= 4 gives StrictSeparation 3 w), `weakNoShare_beats_best` (K w <= w gives 8w - K w > 7w - 1), `weakNoShare_trivial` (K w = 4w holds), `noShare_mono`.
Caveat: the Prop is essentially the target (overlap 0 at size 4w gives 8w). It is about as hard as the separation itself; it isolates the sharing question to two restrictions of one key.
