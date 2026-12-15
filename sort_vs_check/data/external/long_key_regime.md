# Long-key regime (w >= log2 n): which sorter family is best, and a consistent open lower bound

Setting: n keys of w bits, no payload, basis B2, size = gate count. Checker <= 4nw (Lean: `exists_checker_B2_linear`).
Status tags: VERIFIED-IN-REPO = recomputed from files in this repo (script in the session scratchpad, numbers below);
UNVERIFIED = recalled or extrapolated.

## 1. Families and their cost
1. Comparator networks: COMP(n) * (cost of one two-key sorter). Two-key sorter = 7w-4 gates for w >= 3
   (annealed circuits, verified: 17, 24, 31, 38 for w = 3..6, `data/twokey/newupper/DISSECT.md`; the (2,w) values in
   `data/machine/bounds.json` agree, 9 at w = 2, 2 at w = 1). For w >= 7 the 7w-4 is an extrapolation of that pattern
   (UNVERIFIED); the older ripple box costs 7w-3 and is a proved upper bound for all w.
   COMP(n) best known, n = 2..16: 1, 3, 5, 9, 12, 16, 19, 25, 29, 35, 39, 45, 51, 56, 60 (`data/machine/tricks.py` BEST_KNOWN).
   NOTE: the list in the task text (..., 29, 33, 37, 41, 45, 49, 53, 60 for n = 2..17) does not match the repo or the literature
   (n = 11 is 35, not 33; the 16th entry 60 is n = 16, not 17). The repo list is used. Beyond n = 16 Batcher odd-even merge:
   (p^2-p+4) 2^(p-2) - 1 comparators for n = 2^p: 191 (n=32), 543 (64), 1471 (128), 3839 (256). (Best known are somewhat smaller,
   e.g. 71 at n = 17: recalled, UNVERIFIED; not used.)
   Asymptotically: AKS gives O(n log n) comparators with an astronomical constant, so n w log n up to that constant; any
   comparator network has >= log2 n! ~ n log2 n comparators, so networks give >= ~7 n w log2 n gates with a 7w box.
2. Bucket / counting (machine lead, `data/machine/bucket.md`, `bucket_cost.json`): per key about 10.9 * 2^w - 4w - 11 gates
   (n = 64..128 slope; measured n = 128: 6.7, 24.1, 62.9, 144.5, 311.8, 650.3 per key for w = 1..6 against the formula 6.8, 24.6, 64.2,
   147.4, 317.8, 662.6). Linear in n for fixed w, but exponential in w.
3. Koucky-Kral / Asharov-Lin-Shi / Lin-Shi counting and decompress: O(n w^2) (KK Thm 1, needs w <= log n / 10 for the counting route; ALS/LS
   O(n w^2) polylog*), no constants stated (`data/external/sort_upper_ceiling.md`). For w >= log2 n this is n w^2 >= n w log2 n: never below
   the network shape n w log n.

## 2. Boundary between bucket and comparator networks (VERIFIED-IN-REPO, recomputed)
Recomputed with bucket = 2 n (2^(w+1)-2w-2) + (2^w-1) T(n), T = best 1-bit sorter (bounds.json k=1 up to n = 16; 194, 414, 858 at 32, 64, 128;
linear interpolation in between) against COMP(n) (7w-4); first n where bucket < network:

| w | bucket.md says "bucket beats Batcher at n >=" | recomputed (7w-4 box) | log2 n - w there |
|---|---|---|---|
| 3 | 10 | 9 (n=9; net wins up to 8) | 0.2 |
| 4 | 24 | 23 | 0.5 |
| 5 | 96 | 65..96 (net 16833 vs bucket 19490 at n = 64; bucket 29700 vs net 32736 at n = 96) | 1.0..1.6 |
| 6 | > 128 | 257 (net 55898 vs bucket 83238 at 128; 145882 vs 166426 at 256) | >= 2 |

So the quoted 10, 24, 96 are reproduced to within the non-monotonicity of truncated Batcher counts (n = 65..95 is a Batcher artefact).
Rule of thumb inside n <= 256: bucket wins iff w <~ log2 n - c with c growing from 0.2 (w = 3) to about 2 (w = 6), i.e. w <~ log2 n - 1.6 at
w = 5. Reason: bucket per key ~ 11 * 2^w, Batcher per key ~ (7w/4) log^2 n; equality at 2^w ~ 0.16 w log^2 n, which for huge n against Batcher moves to
w ~ log2 n + 2 log2 log2 n, but against an AKS-type network (n log n comparators) it moves to w ~ log log n + O(1). Either way
bucket loses for w > log2 n + O(log log n) simply because 2^w > n w log n there; KK stops at w <= log n / 10.

## 3. Conclusion
Counting-type sorters (bucket, KK, ALS) win only for w < log2 n + const (in the measured range n <= 256: w <~ log2 n - 0.2 .. 2).
For w >= log2 n the best known sorters are comparator networks: size COMP(n) (7w-4), i.e. Theta(n w log n) (AKS) or Theta(n w log^2 n) (Batcher),
against a checker of 4nw. Known upper bounds therefore put the sorter/checker ratio at O(log n) (AKS) in this regime and no proved lower bound exceeds
~2 nw + n - 3 (Lean, general n).

## 4. Consistency of a fixed kappa (VERIFIED-IN-REPO)
Question: what is the largest kappa with  sorter(n, w) >= kappa * n * w * floor(log2 n)  not contradicted by any stored upper bound, over all
cells with w >= floor(log2 n) and n >= n0?  Upper bounds used: bounds.json (n <= 20, w in {1,2,3,4,8,16,32}), data/twokey/newupper
circuits, COMP(n) (7w-4) for n <= 128 and w <= 69, bucket_cost.json (n = 32, 64, 128). The minimum is always at w = floor(log2 n):

| n0 | min size / (n w floor(log2 n)) | at (n, w), size |
|---|---|---|
| 2 | 1.00 | (2, 1), 2 |
| 3 | 2.00 | (3, 1), 6 |
| 4 | 2.8125 | (4, 2), 45 |
| 8 | 4.486 | (8, 3), 323 |
| 16 | 5.625 | (16, 4), 1440 |
| 32 | 7.401 | (32, 5), 5921 |
| 64 | 8.956 | (64, 6), 20634 |

Large-w limit per n is 7 COMP(n) / (n floor(log2 n)): 3.5 (n=2), 7.0 (3), 4.375 (4), 5.54 (8), 6.56 (16), 8.36 (32), 9.90 (64), 11.49 (128).
Asymptotically (n -> infinity) networks give >= ~7 * (1 - o(1)) (information bound log2 n! on comparators), and O(n w^2) routes are above n w log n for
w >= log2 n; so a fixed kappa <= 7 is not contradicted at large n either by the known families (this is an observation about known circuits, not a proof).
Lean choice: kappa = 2 (kappanum = 2, kappaden = 1), n0 = 4, which is <= 2.8125. `LongKeySortBound 2 1 4` is OPEN: consistent with all known circuits, proved nowhere.

## 5. What the OAIExt theorem does and does not say
`OAIExt/Discharge.lean:128` (n = 2^w', keys of 2w' bits, i.e. w = 2 log2 n: inside the regime w >= log2 n) gives, for each constant C', a checker
with C' |K| <= |S| for all large w'. Its proof yields a growth of the form w^eta (eta > 0 unspecified, `data/external/openai_effective.md`), so it neither proves
nor contradicts a fixed kappa: kappa * w' (here n w log n / (4nw) ~ kappa w' / 4) grows linearly in w' while w^eta, eta small and unknown, may be slower; it is a
different, weaker, asymptotic statement and does not give the explicit `LongKeySortBound`.

## 6. Lean
`SortVsCheck/LongKey.lean`: `LongKeySortBound` (OPEN Prop), CONDITIONAL `longKey_ratio` (checker K, kappanum * log2 n * |K| <= 4 kappaden |S|),
`longKey_ratio_unbounded` (ratio unbounded with n), `Nand.longKey_ratio_nand` (NAND checker <= 5nw, NAND sorter >= B2 sorter; bound 5 kappaden).
