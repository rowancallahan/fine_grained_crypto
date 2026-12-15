# Semantic kill kill'(c) = N(S) - M_c  (scripts: semk_lib.py, semk_run.py, semk_all.py, semk_layers.py, semk_n2layers.py)

Definitions. S = SL family (classes up to complement, non-trivial) containing the outputs of an n-key w-bit sorter. Z(j,c): layer j of all keys := c.
Image classes = restricted columns up to complement, trivial = const / free literal. A subfamily C of S|Z is VALID if every class in C has a gate of S whose image is that class and
whose two input images are trivial or in C (well-founded, checked by least fixed point), and C contains the images of the residual outputs (all layers != j).
M_c = min |C| (exact: MaxSAT via pysat RC2 + lazy loop nogoods, `Img.exact`); cone_c = reverse-delete upper bound (`Img.cone`, restarts), so kill' >= N - cone_c.
Since S|Z itself is valid, M_c <= N(S|Z): kill'(c) >= kill(c) always. Checked: syntactic kill from this code equals strat5_lib `Fam.D` on every family.
Observation: in every family below, almost every image class has exactly ONE derivation option (#options = #classes in bz), so cone = M_c exactly there.

## Table (layer j = 0 unless stated; kill = syntactic; |RX| = |R u X| (j=0) or |R_j u C_j(c)|; "best" = small_cases.json upper bound [lower]; exact = M_c proven minimal)
| family | n,w | N(S) | best sorter | kill(0) | kill(1) | kill'(0) | kill'(1) | note |
|---|---|---|---|---|---|---|---|---|
| bz sorter_3_3_1 | 3,3 | 638 | 54 [20] | 6 = RX (tight) | 27 | 99 (exact) | 100 (exact) | masks stay in the residual |
| bz sorter_3_3_2 | 3,3 | 639 | 54 | 6 (tight) | 27 | >=116 (cone) | >=129 (cone) | |
| bz sorter_4_3_1 | 4,3 | 1142 | 90 [25] | 8 = RX (tight) | 31 | 170 (exact) | 192 (exact) | |
| bz complements | | same | | 27 / 31 | 6 / 8 | mirrored (kill'(0)<->kill'(1)) | | duals swap sides |
| k8 hunt_top cap4/cap12/cap16 (n=3,w=3, N 1225-1442) | 3,3 | | 54 | 28..76 (not tight, |RX|=6..12) | 57..63 | >=221..368 | >=194..398 | cone bounds |
| gen_*_1000 chain masks (Gray-chain), n=2,3 | 2,3 / 3,2 | 276-904 | 18 / 27 | 58-782 | 66-780 | >=145..885 | >=147..894 | not tight (|RX|=4..7) |
| keyfix/twokey adv_* | 3,2..4,2 | 318-759 | 27 / 45 | 270-605 | 270-547 | >=295..708 | >=295..711 | not tight |
| k8 hls (LS-minimised kill) | 3,2 / 3,3 | 30 / 61-89 | 27 / 54 | 18-20 | 18-20 | >=18 / >=25..53 | same | not tight (|RX|=9-12) |
| network ripple (natural) | 2,3 / 3,2 / 3,3 / 4,2 / 4,3 | 19/36/57/60/95 | 18/27/54/45/90 | 7/24/21/40/35 | same | 7/27/21/45/35 (exact) | same | kill' = kill except w=2 (3,2: +3, 4,2: +5) |
| plain_2_3 (N=18 = best) | 2,3 | 18 | 18 | 7 | 7 | 7 (exact) | 7 | |
| machine sorter 3_2 (N=27 = best) | 3,2 | 27 | 27 | 18 (j=0) | 18 | 18 | 18 | j=1: kill 15 = RC TIGHT at c=0, kill' = 18 (M=9 < N-kill=12) |
| machine sorter 3_3 (N=54 = best) | 3,3 | 54 | 54 | 18 | 18 | 18 | 18 | |
| 165 minimal n=2,w=2 circuits (N=9 = best) | 2,2 | 9 | 9 | j=0: 6 | 6 | 6 | 6 | j=1 (last layer): kill=RC=5 (tight both c) in 162/165; kill' = 5 (24 circuits), 6 (126+2 circuits), 7 (13) |
All of these are the complete list of data/ families with n*w<=12 that were run (scripts reproduce them; k8 files were read from `lead/k8-column`, not copied).
Lower layers of bz (j=1,2): kill 354-382 (n=3), kill' 425-447; bz_4_3_1 j=1: kill' >= 654-713.

## Answers
(1) YES with huge margin on every family tight at the top layer (only the bz family and its complements are syntactically tight at j=0; no k8/Gray-chain/gadget family in the repo data is tight: their kill is >= 18).
kill'(c) >= 99 (n=3), >= 170 (n=4) for BOTH c, versus targets 8 and 12. For n=2 the (only) tight data is the LAST layer of the 165 minimal w=2 circuits: kill' = 5,6,7, so max_c kill' >= 5 = target, attained with equality on 24 circuits (M_c = 4, tight).
Mechanism for bz: every top-layer mask value is a XOR of lower-layer wires, so the residual sorter's outputs (low layers) still need the mask chain: M_0 = 539 of N = 638. Masking buys 6 syntactically but loses nothing semantically.
(2) Smallest overhead N(S) - best known of a family tight at the TOP layer: 584 (bz 3_3_1: 638-54) for n=3 and 1052 (bz_4_3_1: 1142-90) for n=4; no tight-at-top family with fewer classes is known (the bz builder only works for w=3, n>=3; the LS families reach kill 18 but never 2n; the 165 minimal n=2 circuits have slack >= 2 at j=0).
Tight at a non-top layer costs nothing (overhead 0: n=2,w=2 minimal circuits at j=1; machine 3_2 at j=1, c=0), but there kill' >= kill + 0..3 and kill' >= 5 resp. 18. Not searched: non-minimal n=2 families tight at j=0 (no solver run).
Overhead vs savings: bz saves 6 syntactically and 93 (n=3) / 162 (n=4) semantically at c=0 but pays 584 / 1052 extra classes, i.e. masking costs ~6x (n=3) the semantic saving; kill'(0) - kill(0) = 93 of the overhead 584.
(3) Candidate Prop SemKill(n): for every SL family S containing sort(n,w) outputs and every layer j there is c and an SL subfamily S' of S|Z(j,c) containing sort(n,w-1) outputs with N(S') <= N(S) - a(n).
Proved (paper, via TS-A + kill' >= kill): a(n) = 2n+1 (n>=3; n=2: 5 unless AND,OR both direct readers). Best conjectured a(n) = 4n-3 (5, 9, 13): n=2 attained with equality (last layer), data minima of max_c kill' are 5 (n=2), 18 (n=3, hls/machine), 35 (n=4, ripple w=3), far above 4(n-1). Dichotomy: either some c has syntactic kill(c) >= a(n), or the family is masked at that c, in which case M_c >= N - kill'(c) with kill'(c) >= 99/170 observed (no proof).
Lemmas that transfer to kill' (all are LOWER bounds on kill or sums thereof, and kill' >= kill): readers_drop, contr_drop (kill >= |R u X|), TS-A (kill_c >= |R u X u P_c|, per side and in TS-sum), n=2 B3 bounds. For sequential/inductive use S' is itself an SL family containing sort(n,w-1), so any lemma stated for arbitrary families applies to S' and kill' telescopes: N(S) >= M_{c1} + a >= ... (this is what the width step needs).
Do NOT transfer: equality/structure statements about the restriction S|Z itself (NX/T3: "k_j = |K_j| => F_{j+1} = F_j contracted by K_j", T4 parallel kills, thin/masked classifications, 'dies when image constant' class bookkeeping), because S' is a sub-family of S|Z, not S|Z; tightness of the syntactic count no longer implies a contraction description of S'.
