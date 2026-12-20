# Two width regimes for sorting in B2: counting (short keys) vs comparator network (long keys)

**Plain summary**
1. n keys of w bits, B2, key-only sorting. Short keys: count multiplicities, then emit (about n w^2 in the literature, 2^w per key for the plain bucket). Long keys: a comparator network, (comparators) x (7w-4).
2. The crossover for the plain bucket against Batcher is NOT at w = log2 n. It sits at w* = 2 log2 log2 n + O(1): 4 at n = 2^4, 7 at 2^10, 10 at 2^20 (table below). Against a network with only the information-bound count log2 n! it is 1..7. A literature counting sorter (KK/ALS, n w^2) moves it up to at least about (log2 n)/10 (where the KK proof stops), the true place depends on unknown constants.
3. Tags (a ceil(log2 n)-bit rank/destination per key) cost log2 n per key per pass, so they pay for themselves only when w is above log2 n; that is exactly where counting-without-tags (KK) is the only thing that still works. For w < log2 n tags dominate and radix with tags is no cheaper than a network.
4. Nothing here is a lower bound. Optimality of A for short keys and of B for long keys are stated as OPEN named Props (`CountingOptimalOpen`, `NetworkOptimalOpen`, `SortUnifiedOpen`) in `SortVsCheck/Regimes.lean`; the file proves only formula arithmetic (Batcher closed form, checker <= network, three numeric crossovers). The OAI result (n = 2^w, keys of 2w bits) is a non-effective superlinear gain w^eta, from a distinctness/description-length argument, not a "ranking must be computed" argument; it neither decides regime B nor reaches the n w log n shape.
5. n = 3: the regime picture gives nothing beyond constants (see section 5).

Status marks: LIT-V = I (or the cited repo note) read the statement in the paper; LIT-S = secondary, from a repo note; MEM = from memory; DER = derived here; DATA = measured in this repo.

## 1. Explicit upper bounds (B2, n keys of w bits, no payload)

| construction | size | constants | status |
|---|---|---|---|
| checker (adjacent compare, ripple, AND) | (n-1)(4w-3) + (n-2) = 4nw - 2n - 4w + 1 | exact | Lean: `exists_checker_B2`; arithmetic `checkerUB_eq` |
| plain 2^w-bucket (decode, count, emit), n = 2^p | 2n(2^(w+1)-2w-2) + (2^w-1) T(n), T(n) = 1-bit sorter of n bits; model T = 7n (measured 6.9n at n = 32..128), so about 10.9 n 2^w - 4nw - 11n | decode and emit exact, T measured | DATA (`data/machine/bucket.md`); model in Lean `bucketUB` (T = 7n, an upper-bound model, not a built circuit for all n) |
| counting + decompress (Koucky-Kral, ICALP 2021) | O(n w^2), depth O(log n + w log w), needs w <= log2 n / 10; for larger w use AKS | constant not stated anywhere | LIT-V (`data/external/sort_upper_ceiling.md`) |
| Asharov-Lin-Shi | O(n w^2) (log* n - log* w)^(2+eps), w = o(log n) | "enormous", not stated | LIT-V |
| Lin-Shi | O(n w^2)(1 + log* n - log* w), n > 2^(4w+7) | not stated | LIT-V |
| radix, w one-bit stable passes, ceil(log2 n)-bit tags (destination ranks) routed by superconcentrator-type routing | w passes x kappa_R n (w + log2 n) = kappa_R n w (w + log2 n) | kappa_R symbolic (Pippenger superconcentrators, large) | DER from KK Cor 18 (route O(nm + n log n), LIT-V); the pass count and the sum are mine; no explicit constant |
| comparator network, Batcher odd-even merge sort, n = 2^p | S(p) comparators, S(p) = (p^2 - p + 4) 2^(p-2) - 1 (S = 1, 5, 19, 63, 191, 543, 1471, 3839 for p = 1..8), each cmpCost(w) | exact | formula MEM, now DER and proved in Lean: `oemSort_closed`, values by `decide` |
| comparator cost in B2 | w = 1: 2, w = 2: 9, w >= 3: 7w - 4 (verified circuits w = 3..6 give 17, 24, 31, 38; larger w is a pattern, UNVERIFIED); 7w - 3 (ripple box) is the proved bound for all w | | DATA (`data/twokey/newupper/DISSECT.md`), `cmpCost` in Lean |
| network total (Batcher) | S(p) cmpCost(w), about (7/4) n w log2^2 n | exact given the above | Lean `networkUB` |
| AKS network | c_AKS n log2 n comparators x (7w-4) | c_AKS astronomical, symbolic | LIT (KK Cor 13, ALS Sec 1: LIT-V as a shape); constant UNVERIFIED |
| comparator network floor | any network has >= ceil(log2 n!) comparators (~ n log2 n - 1.44 n) | | DER (information bound) |

Lean arithmetic (proved): `checkerUB_le_networkUB`: for every n = 2^p >= 2 and w >= 1 the checker count is below the Batcher-network model; the Batcher count itself is >= n - 1 (`oemSort_ge`).

## 2. Crossover width w*(n)

w*(n) = least w with bucketUB >= networkUB (counting wins for w < w*), both Lean models (T = 7n, 7w-4). Last column: Batcher network model at w = log2 n divided by the checker, to show the gap that regime B would have to explain.

| p | n = 2^p | Batcher S(p) | w* vs Batcher | w* vs floor ceil(log2 n!) | 7 S/n (KK-model crossover at C = 1: w < 7 S / (C n)) | network(w=p) / checker(w=p) |
|---|---|---|---|---|---|---|
| 4 | 16 | 63 | 4 | 1 | 27.6 | 7.2 |
| 5 | 32 | 191 | 4 | 3 | 41.8 | 10.6 |
| 6 | 64 | 543 | 5 | 4 | 59.4 | 14.9 |
| 7 | 128 | 1471 | 6 | 4 | 80.4 | 20.1 |
| 8 | 256 | 3839 | 6 | 5 | 105.0 | 26.1 |
| 9 | 512 | 9727 | 7 | 5 | 133.0 | 33.0 |
| 10 | 1024 | 24063 | 7 | 5 | 164.5 | 40.9 |
| 11 | 2048 | 58367 | 7 | 5 | 199.5 | 49.6 |
| 12 | 4096 | 139263 | 8 | 6 | 238.0 | 59.1 |
| 13 | 8192 | 327679 | 8 | 6 | 280.0 | 69.6 |
| 14 | 16384 | 761855 | 8 | 6 | 325.5 | 80.9 |
| 15 | 32768 | 1753087 | 9 | 6 | 374.5 | 93.2 |
| 16 | 65536 | 3997695 | 9 | 6 | 427.0 | 106.3 |
| 17 | 131072 | 9043967 | 9 | 6 | 483.0 | 120.2 |
| 18 | 262144 | 20316159 | 9 | 6 | 542.5 | 135.1 |
| 19 | 524288 | 45350911 | 9 | 6 | 605.5 | 150.8 |
| 20 | 1048576 | 100663295 | 10 | 7 | 672.0 | 167.4 |

Proved in Lean by `decide`: `crossover_p4` (w* = 4), `crossover_p10` (w* = 7), `crossover_p20` (w* = 10), for the models above.

Reading. (a) Plain bucket: 2^w ~ 0.16 w log2^2 n at equality, so w* = 2 log2 log2 n + log2 w - 2.6 + o(1); the earlier note `long_key_regime.md` ("moves to w ~ log2 n + 2 log2 log2 n for huge n") has the sign of the log2 n term wrong for n beyond the measured range n <= 256: the table shows w* well below log2 n already at n = 2^12 (8 vs 12). The agreement at n <= 128 (w* about log2 n - 1) is a small-n coincidence. (b) Against an AKS-type network (c_AKS n log2 n comparators) the plain bucket crosses at 2^w ~ 0.64 c_AKS w log2 n, i.e. w* = log2 log2 n + log2 c_AKS + O(log w); symbolic. (c) A counting sorter at the literature shape C n w^2 (C unknown, KK/ALS) beats Batcher while w < 7 S/(C n) ~ 1.75 log2^2 n / C (column 6 at C = 1) and beats AKS while w < 7 c_AKS log2 n / C. The proof of KK stops at w = (log2 n)/10, so the proved width of regime A is Theta(log n) with a small constant, and the sharp crossover is a ratio of two unknown constants. (d) So "the boundary is w ~ log2 n" is a statement about the best known ASYMPTOTIC shapes (n w^2 against n w log n, equal at w = log n), not about the plain bucket.

Tags. A tag/rank is ceil(log2 n) bits per key. In a radix pass the key (w bits) plus its tag move together: cost per key per pass ~ w + log2 n. Tags are the smaller part only when w > log2 n; for w < log2 n they are the larger part and total radix cost kappa_R n w (w + log2 n) ~ kappa_R n w log2 n is already the network shape (with kappa_R in place of c_AKS). KK/ALS avoid tags by counting multiplicities (the sorted list is determined by the counts), at the price of 2^w-type or w^2-type counters instead of log n-type tags. This is why tags are "too expensive" exactly for w < log2 n.

## 3. Lean content and the Props

File `SortVsCheck/Regimes.lean` (build `lake build SortVsCheck.Regimes`, not imported by the root):
- Proved: `oemMerge_closed` (q 2^q + 1), `oemSort_closed` (4(S+1) + p 2^p = (p^2+4) 2^p), `checkerUB_eq`, `oemSort_ge`, `cmpCost_ge`, `checkerUB_le_networkUB`, `crossover_p4/p10/p20`. All about formulas; no statement about circuits.
- `CountingOptimalOpen κ c αn αd` (OPEN): for all n >= 2, w >= 1 with (αd) w <= (αn) log2 n, every B2 sorter satisfies κ n w^2 <= c size. Missing: any lower bound beyond linear in n w for key-only sorting with w <= log n. Known conditional bounds (ALS Thm 1.4) need payload > log n - k and assumed the network coding conjecture (see section 6), so they give nothing here.
- `NetworkOptimalOpen c βn βd` (OPEN): for w >= (βn/βd) log2 n, n w log2 n <= c size. Missing: any omega(n w) lower bound for w >= log n. For β = 1 it is the repo's `LongKeySortBound 1 c n0` (`longKeySortBound_of_networkOptimal`).
- `SortUnifiedOpen c` (OPEN): n w min(w, log2 n) <= c size for all n >= 2, w >= 1. Proved: it implies `CountingOptimalOpen 1 c αn αd` for αn <= αd and `NetworkOptimalOpen c βn βd` for βn >= βd (`countingOptimal_of_unified`, `networkOptimal_of_unified`).
- Honest scope: the Props are only about the shapes n w^2 and n w log n with free constant c; they are consistent with every circuit known to me, and none of them follows from anything proved.

## 4. The OAI result and the regimes

Statements: `sort_check_ratio_unbounded_proved`, `sorter_lower_proved` (`OAIExt/Discharge.lean`): n = 2^w keys of k >= 2w bits, size >= c (2w) 2^w w^eta - 4 (2w) 2^w, eta > 0 existential, threshold non-effective (`data/external/logtrack/LOGTRACK.md` s(a3)).
- Which regime. Key width 2w = 2 log2 n >= log2 n, so nominally regime B (and far outside KK's w <= log n / 10, so A's proof does not apply). The proved size is N w^eta with N = n k, i.e. n w^(1+eta) with an unknown tiny eta, below both n w log n and n w^2. It therefore does not show that networks are optimal, and does not contradict an O(n w) sorter (no such sorter is known either).
- Is the argument "ranking must be computed"? No. From `data/external/openai_distinct.md` and LOGTRACK s(a2): sorter -> all-keys-distinct circuit (+4N gates) -> trivalent network with <= 4s + 3N vertices -> `manyList_full`, a description-length/diagonalisation statement for the t-fold tensor power of the distinctness indicator. It bounds a function (element distinctness) that is only a quotient of sorting; no rank wire, counter, or tag is forced (LOGTRACK s(b-lite): decoders x AND [m = r] are not forced members, forcing them would give n^2 w / 2 > Batcher for n >= 1024). A counting-vs-network dichotomy is not visible in it.
- Consequence: the proved superlinear gain is real but orthogonal to the regime boundary; it cannot be used for `NetworkOptimalOpen` or `CountingOptimalOpen` (each needs a bound of the explicit shape; the gain is w^eta with unknown eta).

## 5. n = 3

For n = 3, log2 n = 1.58, so every w >= 2 is regime B and w = 1 is a single 1-bit sort. The regime picture says only that a 3-key sorter is at most 3 comparators x (7w-4) = 21w - 12 (the repo's best 21w - 12, matching), and that the bucket is exponential in w; nothing beyond constants. The live question (3 keys: slope between the proved 7w - 1 and 21w - 12) is a constant-factor question that the regimes do not address.

## 6. What remains for regime B (the network coding conjecture is not a foundation)

Per `data/core/NETCODING_STATUS.md` (SECONDARY: from that note; not checked by us): the Li-Li undirected network coding conjecture is reported DISPROVED in October 2026 by three unrefereed arXiv preprints (2610.10108 Braverman-He; 2610.09367 Zhang-Li-Li, with a Lean development; 2610.20079 Li-Li-Liu), with a coding-over-routing gap reported between (log n)^eps and O(log n). Therefore this note does NOT rest optimality of networks for long keys on that conjecture, nor on the conditional bounds derived from it (Asharov-Lin-Shi Thm 1.4, Afshani-Freksen-Kamma-Larsen, Farhadi-Hajiaghayi-Larsen-Shi): those are now unproved, and the same note reports that 2610.20079 claims an external-memory integer-sorting upper bound that beats the conditional lower bound, i.e. coded sharing can beat routing by a factor reported as (log n)^eps up to log n. Optimality of regime B is simply OPEN here (`NetworkOptimalOpen`).
What stays unaffected (same note, secondary): lower bounds in the indivisible model (Omega(nk) selector gates, Lin-Shi-Xie) and for comparator networks (log2 n! comparators, so Omega(n log n) comparators; the 7w factor per comparator is only an upper-bound box). What the repo has unconditionally for general circuits: the ported OpenAI result (`OAIExt`), a non-effective n w^(1+eta) gain at n = 2^w, k = 2w (section 4); and the linear bounds (3nw - w - 1 type, 2nw + n - 3 in the long-key note).
Also note: the coded-sharing phenomenon is precisely the kind of wire sharing a sorter-versus-checker lower bound must survive; a proof of `NetworkOptimalOpen` cannot be a pure flow/cut argument.
