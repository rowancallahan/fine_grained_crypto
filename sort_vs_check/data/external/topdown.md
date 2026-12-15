# Top-down: is there anything between per-fixing counting and the diagonalisation?

Tags: VERIFIED (source read) / UNVERIFIED (memory or search snippet) / OWN (derived here, hand arithmetic, not machine-checked).
Sources read in this session: `openai_backwards.md` (commit 7dc8c68, not on lead/two-key; read via git show), `openai_techniques.md`,
`data/literature_sorting_bounds.md`, `ATTEMPTS.md`, `SortVsCheck/Nand/*.lean` (statement list only). Web: two search snippets only (no paper text read).
N = n*w input bits. Checker: B2 (n-1)(4w-3)+(n-2) ~ 4N; NAND <= (n-1)(5w-3)+2(n-2) ~ 5N (ATTEMPTS, VERIFIED in repo).

## 1. Table: technique -> explicit bound -> cells -> basis

| # | Technique | Explicit bound for sorting (or what it gives) | Cells (n,w) | Basis | Status |
|---|---|---|---|---|---|
| T1 | Class counting / gate elimination per fixed bit (project) | sorter >= 2nw+n-4 (general); n=2: 4w (w>=2, sort22_N8); w=2: 5n-3; n=3: 7w-1 | all n,w (first); n=2 w>=2; w=2 all n; n=3 all w | B2 (NAND by transfer: same numbers) | VERIFIED (repo) |
| T2 | Same, NAND transfer | NAND sorter >= B2 sorter bound; NAND checker 5N-ish | as T1 | NAND | VERIFIED (Transfer.lean statements) |
| T3 | Published single-output gate elimination (affine dispersers) | 3.1N / 3.5N / (4N rev. 1?) for a disperser | not applicable to sorters | B2 | VERIFIED-2ND (lit file; MS26 revision unclear) |
| T4 | Mixed-function method (Zwick, Lachish-Raz, Iwama-Morizumi) | 5N - o(N) for an explicit (N-o(N))-mixed function | none (no sorter reduction, see 3) | U2 (hence NAND, since NAND circuits are U2 circuits) | UNVERIFIED (search snippet; Amano-Tarui 5n+o(n) shows barrier) |
| T5 | Multi-output with o(N) outputs (Demenkov et al.) | 5N - o(N), simpler proof of T4 for such functions | none | U2 | UNVERIFIED (snippet) |
| T6 | Red'kin / adder | ADD_n: 5n-3 exact on 2n inputs = 2.5 per input | not a sorter | B2 | VERIFIED-2ND |
| T7 | Nechiporuk (distinct subfunctions) | formulas only: Omega(N * 2^w / w^2)-type superlinear when n ~ 2^w (OWN, sec 2); checker formula is O(N). For circuits: nothing above ~N/2 (OWN, sec 2) | n ~ 2^w, formulas | formulas (not circuits) | OWN |
| T8 | Monotone: Wegener Thm 6.4.1 | monotone sorting of n bits >= log2(n!) ~ n log n; MIN/MAX monotone | w=1, growing n | monotone | VERIFIED ([W87]) but checker not monotone: no sort-vs-check statement |
| T9 | Bounded depth (AC0): sorting n bits computes majority, so depth-d AC0 size is 2^{n^{Omega(1/d)}}; checker is AC0 of size O(N) | exponential separation | w=1 any n >= 2 | unbounded fan-in constant depth | UNVERIFIED (standard Hastad/Smolensky; not a statement about fan-in 2 gate counts) |
| T10 | OpenAI diagonalisation | N w^sigma (sigma existential) for distinctness hence sorting, w >= 2^(2^(10^8)) scale; two-scale form only | n=2^w, 2w-bit keys, huge w | B2 (circuit -> network m <= 3s+2N+2) | VERIFIED (repo notes, read) |
| T11 | Single-scale restriction of T10 | none (no step skippable) | -- | -- | VERIFIED (openai_backwards.md) |

## 2. (a) and (b) in detail

**(a) Diagonalisation vs weaker verifier.** The hypothesis driving Descent is a cheap *tag/permutation verifier* of size N w^(1+eps). A
constant-ratio verifier (c' <= w^(a/16)) is absorbed into the loss factor, so the proof runs verbatim but the round count J = 10896*B+1
depends on k = 1361 and alpha, not on c' (openai_backwards.md sec 1). So a weaker verifier changes nothing, and the sortedness checker
(linear, the project's checker) is not the object that is hard: what is hard there is *permutation verification* (output is a
rearrangement of input), which is already ω(N). Note the project's separation compares a sorter with the cheaper *sortedness* checker; T10
shows sorter vs checker only through "sorter => permutation verifier at +O(N)" (the tag reduction), and is nowhere explicit. No single scale.

**(b) Nechiporuk.** OWN derivation, hand arithmetic.
* Circuit version of "distinct subfunctions of a block B of m bits" (functions of the rest obtained by fixing B): fixing B kills each of the e_B
  wire-edges leaving B, and each affected gate becomes const/identity/negation of its other input, so D_B <= 4^{e_B}. Also D_B <= 2^m. Edges
  total <= 2s. Hence s >= (1/4) * sum_B log2 D_B <= N/4, and trivially s >= N/2 from "every input has an edge". So in circuits the counting
  version is at most a trivial linear bound, constant <= 1/2 per input bit, because fan-out lets downstream gates be reused. This is the
  same obstruction as in the project (class counting caps at ~2 per fixed bit even with the kill-successor refinement).
* Formula version (where Nechiporuk works): block = one key of w bits. Fixing the other n-1 keys, the outputs as functions of the block are
  determined by the multiset of the others, so D_B >= C(2^w + n - 2, n - 1) distinct subfunctions. For n = 2^w this is ~4^n, log2 D_B ~ 2n.
  Nechiporuk gives leaves >= c * log D_B / log log D_B per block, i.e. total formula size >= c * n * (2n/ log n) = Omega(N * 2^w / w^2) up to a
  constant c of Alon-Zwick type (not computed here). The checker has formula size ~4N (comparator formula: g_i = (a_i & ~b_i) | (~(a_i^b_i) & g_{i-1}) uses a_i,b_i
  twice, linear). Formula separation grows without bound but concerns leaves of formulas, not gates of circuits, and not the project's cells at small n.
  Majority-type subfunctions are the weak case (few subfunctions); sorting avoids it only because outputs are N-ary.
* Conclusion: (b) gives nothing for circuits in B2 or NAND, constants <= 1/2 per bit.

## 3. (c) Literature: explicit linear constants

| Function | Basis | Bound | Per input bit | Status |
|---|---|---|---|---|
| affine disperser | B2 | 3n, 3.1n, 3.5n(-4n?) | 3 to 4 | VERIFIED-2ND / VERIFIED some version |
| (n-o(n))-mixed function | U2 | 5n - o(n) (Iwama-Morizumi 2002; Amano-Tarui: tight, 5n+o(n)) | 5 | UNVERIFIED (snippets: arXiv 2602.17942 still says ~5n best for De Morgan/U2) |
| function with o(n) outputs | U2 | 5n - o(n) (Demenkov-Kulikov et al., Theory Comput. Syst.) | 5 | UNVERIFIED |
| ADD_n (n+1 outputs) | B2 | 5n-3 | 2.5 | VERIFIED-2ND |
| SUM_n (log n outputs) | B2 | 2.5n | 2.5 | VERIFIED |
| MUX | B2 | 2n-2 | 2 | VERIFIED |
| sorters | B2 | 3n-3 (n bits, project), 2nw+n-4 (project) | 2 | project |

Nothing explicit in the literature with slope above 5 in any basis; I found none with multiple outputs that exceeds the single-output 5.
The N outputs of a sorter give only "+1 per distinct output" additively in the simplest counting, which is what 2nw already uses.
Key fact for NAND: a NAND circuit is a U2 circuit of equal size, so U2 bounds transfer unchanged. The NAND checker is ~5N, equal to the best
known U2 lower bound 5N - o(N) for *any* explicit function. In U2 the checker (4N) is below that bound, so the 5N number is not a barrier
for a U2/B2 separation in principle, but all of it hinges on getting a sorter to carry a mixed function.

## 4. (d) Other bases: does some step work?

* **Monotone / dual-rail:** sorting bits needs n log n (T8), but a sortedness checker is not monotone; comparing needs a fixed encoding. With
  inputs available in both polarities (dual-rail), sorting bits is still >= n log n (Wegener's argument needs monotone gates; with NOT it does not
  apply). No published separation of the project's kind.
* **Bounded depth (fan-in unbounded):** strong separation (T9), UNVERIFIED, and it is a different model (gate count not comparable to B2 size).
* **Bounded depth, fan-in 2:** both are O(log N) deep (checker depth ~ log w + log n); no separation found.
* **NAND+XOR / AND-OR-NOT:** no step of T10 uses the basis; NAND+XOR sits between B2 and NAND with constants unchanged. XOR is the obstruction in
  B2 (ATTEMPTS: AND-count separation cannot give B2). In U2 (XOR-free) the two-key checker is >= 3w-1 (project); no sorter analogue.
* **Bounded fan-out:** fan-out 1 is formulas: the Nechiporuk separation of sec 2 applies, superlinear in n for n ~ 2^w. Bounded constant fan-out
  >= 2 is equivalent to circuits up to constants; no separation known.

## 5. The seam

Top-down, largest explicit statements:
* Unconditional circuit statement: none above the project's own bottom-up bounds. T10 yields only the two-scale disjunction "not both scales y and w >= W(y) have
  a c-cheap sorter" with n0 >~ 2^(7.6e8), log log W(y) >= y (OWN/openai_backwards, non-numeric).
* Formulas: superlinear separation (sec 2), outside the circuit statement.
* If one could embed a (N-o(N))-mixed function into a sorter at o(N) extra gates: U2 sorter >= 5N - o(N) > checker 4N in U2, and for NAND
  5N - o(N) vs checker 5N - 3n - 5w + ...: with o(N) slack the NAND comparison would need o(N) < ~3n = 3N/w, so explicit sub-linear overhead control. No such embedding
  exists: sorter output bits are not mixed (fixing most variables makes them constant), and a mixed function is not g(sort(x)) with |g| small.

Bottom-up (project): two keys B2 sorter >= 4w (w >= 2, two_key_lower_bound_4w) vs checker 4w-3, i.e. margin 3 (n=2); NAND: sorter >= 4w (via transfer) vs checker <= 5w-3 (n=2), **no
separation** since 4w < 5w-3 for w > 3. Per key-bit: sorter 2 vs checker 4 (B2)/5 (NAND), top-down 5 at best (U2, unreached).

What it would take to meet:
1. NAND two-key sorter >= 5w-2: i.e. a class-count base lifted at slope 5 per bit (ATTEMPTS: slope-5 step `TwoKeyFive`, conditional on `TwoKeyThinMaskedOpen`, gives 5w-3, one short).
2. Or a sorter-to-mixed reduction (new mathematics) plus the 5N-o(N) theorem with explicit o(N) written down (Iwama-Morizumi paper not read here).
3. Or a size-decreasing transformation sorter -> checker at different width (Relative.lean route), which avoids absolute bounds.
Nothing in T7, T10, T11 meets them.

## Summary (<= 25 lines)
1. No technique between per-fixing counting and diagonalisation yields a growing ratio; none yields a linear constant above the checker's (B2 > 4, NAND > 5) for sorters.
2. (a) Weaker verifier: constant-ratio verifier is absorbed in loss factor w^(a/16); J rounds depend on k=1361; no single-scale statement (openai_backwards, VERIFIED).
3. (b) Nechiporuk for circuits: s >= (1/4) sum log2 D_B <= N/4 (OWN); trivial s >= N/2; fan-out kills it. For formulas it works: Omega(N 2^w / w^2) at n ~ 2^w (OWN, constant not computed) vs checker formula ~4N.
4. (c) Best explicit linear constants: 5 in U2 (Iwama-Morizumi, 5N-o(N); UNVERIFIED snippet), 3.5-4 in B2, adder 2.5/input, multi-output gives nothing above 5.
5. NAND circuits are U2 circuits, so 5N-o(N) transfers to NAND for that function; NAND checker ~5N sits exactly at that barrier.
6. (d) monotone and bounded-depth separations exist (n log n bit sorting; AC0) but are different models; formula (fan-out 1) separation exists via Nechiporuk.
7. Seam: top-down circuit statement = two-scale disjunction at astronomical scale; bottom-up = B2 two keys 4w vs checker 4w-3 (margin 3), NAND no separation for w > 3 (4w < 5w-3).
8. To meet: NAND two-key slope-5 base with 5w-2 (TwoKeyFive conditional gives 5w-3), or a sorter -> mixed-function reduction (does not exist; sorter outputs are not mixed).
9. Caveats: no paper full text read for Iwama-Morizumi, Demenkov et al., Amano-Tarui; sec 2 arithmetic is by hand.
