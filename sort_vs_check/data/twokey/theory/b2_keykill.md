# B2 key-kill: kill'(k,c) for fixing ONE WHOLE KEY k := c^w (n >= 4, 2^w >= n)

Scripts: `b2kk_lib.py` (exact bit-packed truth tables n*w <= 24, or sample-free structural hash-consing with free negation; kill' = N - M, M by reverse-delete cone and exact RC2 MaxSAT with loop nogoods),
`b2kk_run.py n w sem|struct` (all circuits of a cell), `b2kk_readers.py`, `b2kk_test.py` (re-derives b2_keyfix.md values: (3,3) machine 34, (4,3) 34, ripple 36), data `b2kk_data.json`.
N(S) = # nontrivial distinct classes (up to complement) of live gates. Residual outputs: c=0 ranks 1..n-1, c=1 ranks 0..n-2. M exact (`exact`=True) in every row below except (5,4) machine/batcher/masked (cone upper bound, so kill' there is a LOWER bound).
(8,4) = 32 inputs: structural mode only; M is then an upper bound, so kill' is a rigorous LOWER bound (true semantic kill' can only be larger).

## Data: max over (k,c) of kill' (min over (k,c) in brackets); target 4w-1 = 11 (w=3), 15 (w=4)
| (n,w) | machine / Batcher+7w-4 cmp | Batcher ripple | insertion (7w-4) | bucket | masked (xor-chain inputs) | residual M vs best (n-1) | min over circuits of max / (4w-1) |
|---|---|---|---|---|---|---|---|
| (5,3) | 68 [51] (best-9-comp net same) | 72 [54] | 68 [68] | **44 [37]** | 70 [53] | machine/net: M = 85 = s(4,3); ripple 90; insertion 102; bucket 148 | 44 / 11 = 4.0 |
| (5,4) | 96 [72] | 100 [75] | 96 [96] | 104 [89] | 98 [74] | machine/net 120 = s(4,4); bucket 356 | 96 / 15 = 6.4 |
| (6,3) | 51 [51] | 54 [54] | 85 [85] | 58 [37] | 53 [53] | 153 = s(5,3) | 51 / 11 = 4.6 |
| (7,3) | 68 [51] | 72 [54] | 102 [102] | **44 [37]** | 71 [54] | 204 = s(6,3); bucket 257 | 44 / 11 = 4.0 |
| (8,3) | **51 [51]** | 54 [54] | 119 [119] | 65 [37] | 54 [54] | 272 = s(7,3); ripple 288; bucket 301 | 51 / 11 = 4.6 |
| (8,4) struct | 72 [23] | 75 [12] | 168 [24] | 149 [89] | 74 [13] | 384 = s(7,4); bucket 713 | >= 72 / 15 = 4.8 |
(5,2) etc. are outside 2^w >= n.) gate-elimination kill (`kill_syn`, `kill_cone` in the json) equals kill' in every row except by <= 5.
Reading. (i) No circuit comes near 4w-1: smallest max is 44 (bucket) / 51 (Batcher) = 4.0-4.8 x (4w-1). Batcher/machine: kill' = (#comparators touching the key's wire)*(7w-4): 3*17 = 51 at n=8,w=3 (exactly s(8,3)-s(7,3)).
(ii) The residual image is always the (n-1)-key version of the SAME design: = best (n-1) sorter for machine/Batcher-17-cmp/optimal nets, larger (ripple +w*(..), insertion, bucket: 301 vs 272) otherwise; so kill' = N(S) - N(design_{n-1}), never N - s(n-1,w) for non-optimal designs.
(iii) Masked variant (top bit-layer replaced by prefix-XOR chain, my construction, not the lead's bz): +1..+3 kill', no help. Bucket is the lowest in (5,3)/(7,3) but its per-key kill grows (65 at n=8).
(iv) Readers (live gates reading a bit of key k, `b2kk_readers.py`): >= 2w per key in all circuits (ripple exactly 2w; Batcher 8-9 at w=3; bucket 10 / 24 at w=3/4), none of them an output.

## Proved (rigorous, no assumption on S beyond: reduced family, one gate per class, outputs contained)
Notation: Rd = classes whose gate has a direct input literal x_{k,j}; O_c = the w output classes of the rank block that becomes constant (c=0: rank 0, c=1: rank n-1); A = Rd \ O_c; phi = image under key k := c^w.
* L0. kill' >= kill := N - #nontrivial image classes. (S|iota is itself valid: every image class has the image of its gate, inputs trivial or image; residual outputs are images of outputs.) So kill' >= kill.
* L1 (readers die). kill >= |Rd u Z| for any set Z of classes with trivial image. Proof: g = op(l, v), l fixed => phi(g) in {const, +-phi(v)}; follow v through readers (acyclic) until trivial or a non-reader u: phi(g) trivial or +-phi(u), g != u as classes. Hence kill = |T| + sum_y(|fibre(y)|-1) >= |Rd n T| + |Rd \ T| + |Z n T \ Rd| = |Rd u Z|.
* L2 (outputs die). The w classes of O_c are pairwise distinct (bit j and j' of the min differ on key = a with a_j != a_j'), non-literal, non-complementary (both 1 at all-ones for c=0, resp. both 0 at all-zeros for c=1), and have constant image c^w: |O_c| = w, O_c in T.
* L3 (Hall on subcube; the new step). |A| >= w. Fix some other key to c^w (n >= 2). Then every rank-block-c output is constant in x_k. Every gate depends on x_k only through reader outputs, so the outputs equal Psi(z_A(x_k), Y) on this subcube (readers in O_c constant). The sorted outputs determine the multiset {x_k} u Y, so x_k -> outputs is injective, hence x_k -> z_A injective, hence |A| >= w. (Ordinary Hall gives only |Rd| >= w, and O_c could equal Rd: that case is excluded since min/max does not separate x_k above the other keys.)
* THEOREM (B2-keykill, a = 2). For every S, every key k and every c (any n >= 2, any w): kill'(k,c) >= kill(k,c) >= |A| + |O_c| >= 2w. Hence max_{k,c} kill' >= 2w (data: 4-8 x larger). Constant a = 2; NOT > 2 and NOT 4w-1. The per-key averaging trick gives at best (2-2/n)w < 2w (each output class reads <= 2 keys), strictly weaker.
  2^w >= n and n >= 4 are not used.

## Other ideas: verdicts
* Rank blocks / shifting. Under key k := 0^w only block 0 dies; out(r,j) (r >= 1) maps to residual out(r-1,j). A merge needs S to contain a second class equal to residual out(r-1,j) (e.g. the min of all keys but k): not forced, absent in all data except as the (n-1)-sorter sub-circuit of sequential designs. So only the w constants are forced; failing step: no forced class has image equal to another class.
* Selector witnesses. out(r,j) = x_{k,j} on E_{k,r}; every one of the n blocks is sensitive to x_{k,j}, but all dependence goes through the readers A (L3 used exactly this on the n subcubes Y with n-1 distinct constants; the argument only reproduces |A| >= w, because one XOR reader z = x xor v(Y) is enough to feed all n blocks). The k8 file `data/nand/SELECTOR.md` does not exist on origin/lead/k8-column (checked: no selector file on either lead branch), so I could not compare the NAND version.
* Two partners sharing k. Fix all keys except {k,a} to constants: the 2-key image of S kills more than the full-instance image (anything dead under key-k-only fixing is dead there; not conversely). So a 2-key lower bound (e.g. kill'>=4w-1 for n=2, tight at last-layer 165 circuits per semantic_kill.md) transfers in the WRONG direction; in B2 (all 16 gates cost 1) there is no extra freedom over the earlier setting that makes either partner easier (strat 5 failure repeats: pair extras coincide).
* Substitution trick (iso_move). M(iota') <= M(iota) shows fixing the remaining bits of k is free, but it only lets A-classes be REPLACED by images, never counted dead. Used here implicitly: kill' >= kill is all we get.

## Exact failing step toward 4w-1
Need 2w-1 further dead classes beyond A u O_c. Natural candidates: consumers of A (second-level readers h(g,u) with g in A), which are dead iff phi(h)=h(phi g, phi u) coincides with an existing class. For a sole XOR reader g = x xor v: phi(g)=v, and h' = h(v,u) is a fresh class unless the circuit already computes it; masked (thin) circuits are exactly those where it is not. No example with kill < 3w or so is known (all data >= 4(4w-1)), but no proof excludes kill = 2w + O(1) syntactic; and since kill' - kill can be large (M minimal needs only the residual outputs), the missing ingredient is an UPPER bound on M (a small valid subfamily), i.e. N(S) - M >= 4w-1 is equivalent in difficulty to the induction step s(n,w) >= s(n-1,w)+4w-1 for the image.
