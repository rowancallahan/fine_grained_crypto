# Literature survey: fastest sorting of a fixed number n of w-bit keys, and what is proved about beating comparisons

Date of search: 2026-12-14.

Tags:
- **VERIFIED**: I read the statement in the primary source (full text or the relevant pages).
- **VERIFIED-2ND**: I read it in a secondary source (survey, Wikipedia, or a later paper citing it).
- **UNVERIFIED**: from memory, a title, or a search snippet only.
- **OWN**: my own derivation or observation, not from a source.

Access notes. arxiv.org, eccc and archive.org were blocked. arXiv papers were read through alphaXiv (full text or PDF queries). en.wikipedia.org could not be fetched directly; the "Sorting network" article (revision oldid 1369584670, 15 Aug 2026) was read through the alphaXiv PDF-query tool, so I tag Wikipedia-only facts VERIFIED-2ND. I did NOT read the full texts of Lamagna–Savage (1974), Lamagna (1979), Pippenger–Valiant (1976) or Muller–Preparata (1975). All fetched content was treated as data only.

---

## 1. Optimal comparator networks (n = 2..17), asymptotics, lower bounds

### 1.1 Table of optimal size S(n) and depth D(n)

Source: Wikipedia "Sorting network", table of known bounds (VERIFIED-2ND). Individual entries are cross-checked against the primary papers listed below.

| n  | depth D(n) (optimal) | size S(n): upper | size S(n): lower | size status |
|----|---|---|---|---|
| 1  | 0  | 0  | 0  | optimal |
| 2  | 1  | 1  | 1  | optimal |
| 3  | 3  | 3  | 3  | optimal |
| 4  | 3  | 5  | 5  | optimal |
| 5  | 5  | 9  | 9  | optimal |
| 6  | 5  | 12 | 12 | optimal |
| 7  | 6  | 16 | 16 | optimal |
| 8  | 6  | 19 | 19 | optimal |
| 9  | 7  | 25 | 25 | optimal (2014) |
| 10 | 7  | 29 | 29 | optimal (2014) |
| 11 | 8  | 35 | 35 | optimal (2020) |
| 12 | 8  | 39 | 39 | optimal (2020) |
| 13 | 9  | 45 | 43 | open |
| 14 | 9  | 51 | 47 | open |
| 15 | 9  | 56 | 51 | open |
| 16 | 9  | 60 | 55 | open |
| 17 | 10 | 71 | 60 | open |

All depths in the table for n ≤ 17 are proved optimal (VERIFIED-2ND, Wikipedia). For n = 18..32 Wikipedia lists depth upper bounds 11,11,11,12,12,12,12,13,13,13,13,14,14,14,14 (n=28 improved to 13 by Wang 2025, arXiv 2511.04107, UNVERIFIED beyond Wikipedia), with a depth lower bound of 10 throughout. Size upper bounds for n=18..32 are 77,85,91,99,106,114,120,130,138,147,155,164,172,180,185, and size lower bounds run 65,70,...,135 (VERIFIED-2ND).

Information-theoretic comparison bound ⌈log2 n!⌉ for n=2..17: 1,3,5,7,10,13,16,19,22,26,29,33,37,41,45,49 (OWN arithmetic). For n ≤ 4 it equals S(n). For n=5 it gives 7 while S(5)=9, so networks are strictly worse than adaptive comparison sorting already at n=5 (OWN comparison of the two columns; the minimum number of comparisons for adaptive sorting of 5 is 7, which is standard, UNVERIFIED here).

### 1.2 Who proved what

- **n ≤ 8, size**: Floyd and Knuth (1966; n=7 needed a computer search). VERIFIED-2ND (stated in Codish et al. 2014 and in Harder 2020).
- **n = 9, size 25; n = 10, size 29**: Codish, Cruz-Filipe, Frank, Schneider-Kamp, "Twenty-Five Comparators is Optimal when Sorting Nine Inputs (and Twenty-Nine for Ten)", ICTAI 2014, arXiv 1405.5754. VERIFIED. Method: generate-and-prune plus SAT. The logs were checked by an independent verifier. Floyd's 25-comparator network (1964) for n=9 is optimal, and S(10)=29 (Waksman 1969 network) then follows from the Van Voorhis inequality.
- **n = 11, size 35; n = 12, size 39**: Jannis Harder, "An Answer to the Bose–Nelson Sorting Problem for 11 and 12 Channels", arXiv 2012.04400 (2020). VERIFIED. The optimal networks are those of Shapiro and Green. The proof uses a generalised (Huffman-type) Van Voorhis bound and dynamic programming over output sets. The certificate is checked by a checker formally verified in Isabelle/HOL.
- **Van Voorhis bound**: S(n) ≥ S(n−1) + ⌈log2 n⌉ (VERIFIED-2ND, Harder 2020 and Wikipedia). Summed, this gives S(n) ≥ Σ_{k=2}^{n} ⌈log2 k⌉ (OWN). The lower bounds 43,47,51,55,60 for n=13..17 come from S(11)=35 plus Van Voorhis (VERIFIED-2ND, Wikipedia).
- **Depth n = 9, 10 (7)**: Parberry 1991, "A computer-assisted optimal depth lower bound for nine-input sorting networks", Math. Systems Theory 24:101–116. VERIFIED-2ND (cited in Bundala–Závodný and in Kahale et al.).
- **Depth n = 11..16**: Bundala and Závodný, "Optimal Sorting Networks", LATA 2014, arXiv 1310.6271. VERIFIED: depth 8 for n=11,12 and depth 9 for n=13..16, via SAT. n=17 was left open there.
- **Depth n = 17 (10)**: Ehlers and Müller 2015, "New Bounds on Optimal Sorting Networks" (arXiv 1501.06946), and Codish, Cruz-Filipe, Ehlers, Müller, Schneider-Kamp 2015 (arXiv 1507.01428). VERIFIED-2ND (Wikipedia attribution).
- **Complexity of verification**: deciding whether a comparator network sorts is co-NP-complete (Parberry 1991). VERIFIED-2ND. The 0-1 principle reduces testing to 2^n binary inputs (standard, Knuth vol. 3; VERIFIED-2ND via several of the papers above).

### 1.3 Asymptotics

- **Batcher 1968**: odd-even merge sort and bitonic sort, size O(n log² n), depth O(log² n). VERIFIED-2ND (Kahale et al. 1995, Sec. 1.1).
- **AKS 1983** (Ajtai–Komlós–Szemerédi, Combinatorica 3:1–19): size O(n log n), depth O(log n). This disproved Knuth's conjecture (Exercise 5.3.4-51) that O(n log n) size is impossible. Constants are impractically large. VERIFIED-2ND (Kahale et al. 1995).
- **Paterson 1990** (Algorithmica 5:75–92): simplified AKS with better constants. AKS 1992 "Halvers and expanders": a further improvement. VERIFIED-2ND (Kahale et al.).
- **Goodrich, "Zig-zag sort", STOC 2014**: a deterministic data-oblivious sorting network of size O(n log n) with far smaller constants than AKS, but depth O(n log n) per Wikipedia (i.e., not shallow). VERIFIED-2ND.
- **Leighton–Plaxton 1990**: size ≈3.22 n lg n, depth ≈7.44 lg n, sorts all but a superpolynomially small fraction of inputs. VERIFIED-2ND (Kahale et al.).

### 1.4 Lower bounds on network size and depth

- **Information bound**: S(n) ≥ ⌈log2 n!⌉ ≈ n log n − n log e. VERIFIED (Kahale et al. 1995, Sec. 1.1). It holds for any comparison-based algorithm, adaptive or not.
- **Van Voorhis 1972**: S(n) ≥ n log n (IEEE TC 21:612–613), and S(n) ≥ n log n + (n/2) log log n + Θ(n) (in "Complexity of Computer Computations", 1972). VERIFIED-2ND (stated in Kahale et al.).
- **Kahale, Leighton, Ma, Plaxton, Suel, Szemerédi, "Lower Bounds for Sorting Networks", STOC 1995** (PDF at research.engineering.nyu.edu/~suel/papers/size.pdf). VERIFIED (read pages 1–3 and 6–10):
  - S(n) ≥ (1.12 − o(1)) n log n. This is "the first lower bound that improves upon the trivial information-theoretic bound by more than a lower order term", and it separates networks from adaptive comparison sorting.
  - The technique counts "0–1 collisions" (comparators that see a 0 and a 1 under some 0-1 input), with a potential function g2 and constant 28/25.
  - A conjectured potential would give ≈1.266 n log n.
  - Depth ≥ (3.27 − o(1)) log n, improving Yao's 1980 bound of ≈2.41 log n.
  - Correction to my earlier note: this result is often cited as "Plaxton–Suel–Szemerédi", but the STOC'95 paper has the six authors above.

---

## 2. AlphaDev (Mankowitz et al., Nature 618:257–263, 2023)

Source: the paper PDF (VERIFIED unless tagged otherwise).

### 2.1 Model
- The cost model is the length of programs in a restricted x86 (AT&T syntax) instruction set: mov, cmp, cmovX (conditional move) and jX (conditional jump) over registers and memory. Latency was measured separately on real hardware. VERIFIED.
- This is a word-RAM / straight-line-program model: one cmp or cmov acts on a whole register at unit cost.

### 2.2 Results (Table 1a, program length; human baseline = libc++ before the change)

| Routine | AlphaDev | Human |
|---|---|---|
| Sort3 | 17 | 18 |
| Sort4 | 28 | 28 |
| Sort5 | 42 | 46 |
| VarSort3 | 21 | 33 |
| VarSort4 | 37 | 66 |
| VarSort5 | 63 | 115 |
| VarInt (deserialisation) | 27 | 31 |

- They also report saving 3, 2 and 1 instructions on sort6, sort7 and sort8. VERIFIED.
- **"AlphaDev swap move"**: inside sort3, B ≤ C is already guaranteed at that point, so min(A,B,C) can be replaced by min(A,B). Saves 1 instruction. VERIFIED.
- **"AlphaDev copy move"**: inside sort8, D ≥ min(A,C) is known, so max(B, min(A,C,D)) becomes max(B, min(A,C)). Saves 1 instruction. VERIFIED.
- The code was merged into LLVM libc++ (review D118029). Speedups: up to 70% for sequences of length 5 and about 1.7% for sequences over 250k elements. VERIFIED. The merged sort5 used a 43-instruction variant (VERIFIED in the paper).

### 2.3 Optimality claims
- The paper claims brute-force enumeration of about 10^32 programs (over 3+ days) shows no program shorter than 17 instructions exists for sort3 in its instruction set. VERIFIED-2ND (quoted in Neri 2023; consistent with the Nature text I read). No optimality claim was made for sort4/sort5.
- **Neri, "Shorter and faster than Sort3AlphaDev", arXiv 2307.14503 (2023)**. VERIFIED. Gives a 14-instruction sort3 (with a loop) and a 15-instruction branchless sort3 using sbb/adc/movsb and a table lookup. This shows the 17-instruction "optimality" depends on the restricted instruction set. Also gives a plain C sort3 that runs 1.06–1.29× faster than AlphaDev's.
- **Ullrich and Hack, "Synthesis of Sorting Kernels"** (Saarland University, 2024/25 preprint, compilers.cs.uni-saarland.de/papers/ullrich_sorting_kernels.pdf). VERIFIED.
  - A* / enumerative synthesis over mov, cmp, cmovl, cmovg on registers only (loads and stores excluded, so their counts are not directly comparable to AlphaDev's 17/28/42).
  - Optimal kernel lengths: 11 (n=3), 20 (n=4), about 33 (n=5) and about 45 (n=6). n=5 and n=6 are not proved optimal.
  - All 5602 optimal n=3 kernels were enumerated (23 distinct instruction combinations). The n=3 cmov sorting network takes 12 instructions, so the synthesized kernel beats the network by one.
  - n=4: length 20 proved optimal by exhaustively ruling out length 19 (about two weeks of search). There are 2,233,360 optimal solutions. Length 20 equals 5 compare-exchanges at 4 instructions each.
  - With SSE min/max instructions: 8, 15, 26 instructions for n=3,4,5, versus 9, 15, 27 for network-based kernels. n=3 and n=4 proved minimal.
  - Their search agrees with AlphaDev's sort3 claim within the equivalent instruction set.
  - Since cmp and cmov are separate instructions, the 0-1 principle does not apply, so they test all n! permutations.
- Other follow-ups seen only as titles: arXiv 2503.05934 (using AlphaDev-style networks as base cases), and SIMD blog posts. UNVERIFIED.

### 2.4 Relation to Boolean circuit size (OWN)
- AlphaDev and Ullrich–Hack count word-level instructions. A single cmp+cmov pair moves w bits at cost 2, regardless of w, so these numbers are not B2 gate counts.
- In B2, one compare-exchange of two w-bit keys costs Θ(w) gates: CMP_w ≤ 4w−3 and MAX_w ≤ 6w−3 (Sergeev 2026, VERIFIED; see Sec. 3.3). Computing both min and max costs about 7w−3 (OWN, from adding w multiplexers to the comparator output; Sergeev states MAX ≤ 6n−3 and that min comes at about n extra gates, VERIFIED for MAX).
- The AlphaDev savings are of the "skip a redundant comparison using a known invariant" type (swap/copy moves). In circuit terms, these correspond to removing comparators that are redundant given earlier ones, which a minimal network already does. They are not non-comparison tricks (OWN).

---

## 3. Non-comparison sorting circuits

### 3.1 Short keys (k-bit key, payload)
- **Asharov, Lin, Shi, "Sorting Short Keys in Circuits of Size o(n log n)", SODA 2021, arXiv 2010.09884**. VERIFIED.
  - Sorts n elements, each with a k-bit key and a w-bit payload, using (k+w)·O(nk)·max(1, (log*n − log*(w+k))^{2+ε}) Boolean gates of constant fan-in. So for k = o(log n) this is o(n log n)·(k+w).
  - Linear-size compaction (k=1): O(nw)·poly(log*) gates.
  - The construction is in the "indivisible" model, where payloads are moved only by selector gates.
  - Notes in the paper: comparator-based circuits need Ω(n log n) comparators even for 1-bit keys (0-1 principle / Knuth). Stable 1-bit sorting is impossible in o(n log n) in the indivisible model.
- **Lin, Shi, "Optimal Sorting Circuits for Short Keys", arXiv 2102.11489** (later SODA 2022, UNVERIFIED venue). VERIFIED.
  - Size O(nk(w+k))·poly(log*) and depth O(log n + log w), for n > 2^{4k+7}. Appendix C tightens the extra factor to (1 + log*n − log*(w+k)).
  - Formalises the **indivisible model**: payloads may only be moved by "w-selector" gates (select one of two w-bit strings according to a control bit); arbitrary Boolean gates may act on keys and metadata. Lemma 6.1: n generalised gates plus n′ w-selectors give a B2 circuit of size O(n + n′w).
- **Koucký, Král, "Sorting Short Integers", ICALP 2021, arXiv 2102.10027**. VERIFIED.
  - n integers of m bits (key = whole word, no payload) sorted by circuits of size O(nm²) and depth O(log n + m log m). The technique is counting plus compress/decompress, with AKS applied to small blocks.
  - Their comment: "pending some unexpected breakthrough this size seems optimal".
  - Partial sort by the top k bits: size O(nmk(1 + log*n − log*m)), depth O(log³ n).
  - Baselines they cite: AKS gives O(nm log n); Pippenger's superconcentrator-based sort by one bit costs O(nm + n log n); Kospanov 1994 has depth O(log n + log m) and size O(mn²).
- The two 2021 papers were concurrent. VERIFIED (both say so).

### 3.2 Best known circuit size as a function of n and w (summary)
Keys only, n keys of w bits:

| Regime | Best known B2 size | Source | Tag |
|---|---|---|---|
| any w | O(n w log n) via AKS + O(w)-gate comparators | AKS; Koucký–Král | VERIFIED-2ND |
| small n, any w | S(n)·(≈7w) gates using optimal networks (e.g. n=3: 3 comparators) | OWN composition with Sec. 1.1 and Sergeev | OWN |
| w ≤ log n (short keys) | O(n w²) | Koucký–Král | VERIFIED |
| k-bit key, w-bit payload, n > 2^{4k+7} | O(n k (w+k))·(1 + log*n − log*(w+k)) | Lin–Shi | VERIFIED |
| w = 1 | 6.5n + O(√n) | Sergeev 2026 (Sec. 3.3) | VERIFIED |

For w ≥ log n there is no known circuit of size o(n w log n) (OWN: none found in any source above; Koucký–Král's O(nw²) is worse there, and ALS/Lin–Shi need k < log n for a gain).

### 3.3 One-bit keys (SORT_n = sorting n bits; out_i = THR_{n,i})
- **Sergeev, "Complexity of basic Boolean operators for digital circuit design", arXiv 2603.24319 (2026)**. VERIFIED.
  - C(SORT_n) ≤ 6.5n + O(√n), built as UN ∘ SUM (count the ones, then convert to unary). Also the depth-optimal C_log version ≤ 6.5n + o(n).
  - Lower bound listed: C(SORT_n) ≥ 3n − 6, from the Kloss–Malyshev 1965 bound 2n−3 for each nonlinear symmetric component plus the Lamagna–Savage 1973 system bound C(f_1,...,f_k) ≥ min_i C(f_i) + k − 1.
  - Other values from the same table, all VERIFIED:

    | Function | Bound |
    |---|---|
    | SUM_n (binary count) | ≤ 4.5n − Θ(log n) [Demenkov–Kojevnikov–Kulikov–Yaroslavtsev, IPL 2010]; ≥ 2.5n + Θ(log n) [Stockmeyer 1977] |
    | UN_n (binary to unary) | ≤ 2n + O(√n) |
    | CMP_n (A > B, n-bit) | ≤ 4n − 3 |
    | MAX_n | ≤ 6n − 3 |
    | ADD_n | = 5n − 3 [Red'kin 1981] |
    | MUX_n | ≥ 2n − 2 [Paul] |
    | THR_n^k | ≥ 2n + min(k−2, n−k−1) − 3 [Stockmeyer] |

- **Goncharov, Kulikov, Levtsov, arXiv 2509.13966**. VERIFIED: bit adders of size ≤ 4.5n − 2m; full adder = 5 gates, half adder = 2. The SUM_n gap remains 4.5n vs 2.5n.
- Comparator networks need Ω(n log n) comparators even for 1-bit inputs (VERIFIED in ALS), so counting beats any network by a log factor for w = 1 (OWN restatement).
- **Relevance to the Lean results (OWN)**: the project's machine-checked lower bound of 3n − 3 for the one-bit sorter is slightly stronger than the 3n − 6 listed by Sergeev. The upper bound is 6.5n. Both are linear, so the gap is a constant factor.

### 3.4 Range where n·w·log n is believed optimal
- ALS, Lin–Shi and FHLS give matching evidence: for keys of k ≥ log n bits (and payload w > log n), Θ(n w log n) is optimal under the Li–Li conjecture plus the indivisibility restriction (ALS Thm 1.4 for constant fan-in circuits; FHLS for oblivious word-RAM). For k = o(log n), O(nk(w+k)) beats n w log n. VERIFIED in the cited papers (conditions as stated in Sec. 4.2).
- Koucký–Král's O(nw²) for w = m-bit integers is better than n w log n exactly when w < log n (OWN arithmetic).
- So the "believed optimal" range is w ≥ Ω(log n). Below log n, non-comparison counting circuits are provably (by construction) smaller (OWN summary).

---

## 4. Lower bounds beyond comparator networks

### 4.1 General B2 circuits (unconditional)
- Only linear lower bounds are known for sorting in unrestricted B2 (OWN summary; ALS state that "proving super-linear circuit lower bounds is beyond reach" of current techniques, VERIFIED). The best explicit general-circuit lower bounds for any function are about 3.1n (UNVERIFIED, from memory; Find–Golovnev–Hirsch–Kulikov 2016 and Li–Yang 2022).
- For sorting specifically, the obvious bounds are output-count bounds like Ω(nw) (OWN). The project's 2nw + n − 3 bound is of this kind.

### 4.2 Conditional on the Li–Li network coding conjecture
- **Farhadi, Hajiaghayi, Larsen, Shi, "Lower Bounds for External Memory Integer Sorting via Network Coding", STOC 2019, arXiv 1811.01313**. VERIFIED.
  - Assuming Li–Li (in undirected graphs, network coding gives no advantage over multicommodity flow for multiple unicast), external-memory sorting of n integers of w = Ω(lg n) bits needs Ω(min{n, (n/B) lg_{2M/B}(n/B)}) I/Os. This matches the bound previously known only under the indivisibility assumption.
  - The same method gives Ω(n lg n) for oblivious word-RAM sorting of Θ(lg n)-bit keys.
  - ALS later note that these techniques imply a matching bound for Boolean circuits. VERIFIED (in ALS).
- **Asharov–Lin–Shi Thm 1.4 / 10.2**. VERIFIED: if Li–Li holds, w > log2 n − k and k ≤ log2 n, any circuit of constant fan-in and fan-out sorting k-bit keys with w-bit payloads has size Ω(nk·(w − log2 n + k)). So Lin–Shi's upper bound is optimal in that range, up to poly(log*).
- **Afshani, Freksen, Kamma, Larsen, "Lower Bounds for Multiplication via Network Coding", ICALP 2019, arXiv 1902.10935**. VERIFIED: under Li–Li, bounded-degree circuits for multiplication and for shifting need Ω(n lg n) gates (Thms 1, 2), plus a related statement about a depth-3 variant of a Valiant conjecture (Thm 3). Via ALS, these methods also give Ω(n w log n) for stable sorting under Li–Li (VERIFIED-2ND, as stated in ALS).

### 4.3 Status of Li–Li (as of 2026-12-14): refuted
Both arXiv IDs asked about exist. Content read via alphaXiv (VERIFIED for the claims as stated by the authors; I did not check the proofs).
- **arXiv 2610.09367**: Zhang, B. Li, Z. Li, "Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A Formally Verified Counterexample to the Li–Li Conjecture" (7 Oct 2026).
  - A finite subcubic network with a binary linear code whose rate is strictly above the fractional routing rate.
  - Amplified families where routing achieves at most K_β/(log n)^c of the coding rate.
  - Formalised in Lean (github.com/iqua/li-li-conjecture). The authors say GPT-6 assisted.
- **arXiv 2610.10108**: Braverman and He, "The Multiple Unicast Conjecture is False" (7 Oct 2026).
  - A causal linear code over F_9 on a 182-vertex subgraph of the PG(2,9) incidence graph (735 edges, 157 sessions). Coding rate ≥ 1 versus flow ≤ 147/157.
  - Through a BGS17-type amplification, the gap grows to Ω((log n)^ε).
  - Mentions an OpenAI note, "Finite tensor savings and exact Fourier circuits" (25 Sep 2026), with a sub-(n log n) circuit result that also implies a refutation (VERIFIED-2ND, as described there; not read).
- **arXiv 2610.20079**: B. Li, Z. Li, S. Liu, "Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer Sorting" (v4, 25 Nov 2026). VERIFIED (claims as stated).
  - Another counterexample, with routing rate ≤ 1 − 33/338432.
  - A deterministic external-memory sort of Θ(log N)-bit integers in O((N/B)[1 + log N / ((log(M/B))^{1−ε} (log M)^ε)]) I/Os, with ε = 1.5×10⁻⁵ (and any ε < 1/2 using OpenAI's interchange lemma). This beats the indivisible/comparison bound in some parameter ranges, e.g. M = 2B, N = B²: O(B (log B)^{1−ε}) vs Θ(B log B).
  - Lean-verified (github.com/rtyu-1/coded-sorting-lean).
  - The paper says explicitly that FHLS no longer gives a lower bound (its hypothesis is false).
- Related, VERIFIED-2ND (cited in 2610.20079 and news reports; not read): OpenAI, "Integer multiplication below n log n" (23 Sep 2026), O(n (lg n)^{1−κ}) with κ = 2^{−182} on multitape Turing machines; and "The logarithmic exponent of integer multiplication on tapes" (24 Nov 2026), n (log n)^{1/2+o(1)}.
- **Consequence (OWN)**: every Li–Li-conditional lower bound above (FHLS, ALS Thm 1.4, AFKL Thms 1–2) has lost its hypothesis. Their conclusions are not known to be false for Boolean sorting circuits; they are just unproved. I found no source giving o(n w log n) Boolean circuits for sorting long keys (w ≥ log n). That question is open. The external-memory result shows that coding tricks can beat indivisible sorting in at least one model.

### 4.4 Unconditional bounds in restricted classes
- **Comparator networks**: Ω(n log n) comparators even for 1-bit keys; best constant 1.12 (Kahale et al. 1995). VERIFIED.
- **Monotone circuits**: Lamagna and Savage, "Combinational complexity of some monotone functions", 15th SWAT (1974), pp. 140–144, show monotone {AND, OR} circuits for binary sorting need Ω(n log n) gates. Lamagna 1979, "The complexity of monotone networks for certain bilinear forms, routing problems, sorting, and merging", IEEE TC 28(10):773–782, gives monotone Ω(n log n) for sorting and merging. VERIFIED-2ND (search snippets; the 1979 paper is also cited as ref. [11] in Kahale et al., VERIFIED for the citation). Full texts not read. Note: in the monotone model even 1-bit sorting costs Ω(n log n), while the non-monotone circuit costs 6.5n. So monotonicity alone already forbids counting (OWN).
- **Shifting graphs**: Pippenger and Valiant, "Shifting Graphs and Their Applications", JACM 23 (1976) 423–432. Graphs realising all cyclic shifts by vertex-disjoint paths need Ω(n log n) edges; constructions with 3n log_3 n edges. This gives Ω(n log n) for shifting and merging in models where data travels along disjoint paths (routing / "conservative" circuits). VERIFIED-2ND (abstract only). Network coding counterexamples show that such path-counting arguments do not directly carry over to general circuits (OWN).
- **Muller–Preparata**: their 1975 work on bounds for the complexity of networks for sorting and switching (JACM) was not checked. UNVERIFIED.
- **Indivisible model with selector gates**: Lin, Shi, Xie (SODA 2019, "Can We Overcome the n log n Barrier for Oblivious Sorting?"): sorting k-bit keys needs Ω(nk) selector gates; stable compaction needs Ω(n log n) selector gates. In the "balls-and-bins" model, sorting Ω(log n)-bit keys needs Ω(n log n). VERIFIED-2ND (stated in ALS).

---

## 5. Combining a comparison lower bound with per-comparator circuit cost; name of the assumption

### 5.1 Is "comparator-count × comparator-cost" in the literature?
- I found no paper that states, as a theorem, that a B2 circuit built only from w-bit compare-exchange blocks needs at least S(n)·C(CE_w) gates. Search on combinations of "sorting network", "Boolean circuit", "gate count", "comparator cost" found only implementation papers that multiply comparator counts by a per-comparator cost as a design estimate (UNVERIFIED as a negative result: absence in my search is not proof of absence).
- The statement follows directly (OWN): if every comparator is implemented by a separate subcircuit computing (min, max) of two w-bit keys, then total size ≥ S(n)·C(CE_w) ≥ ⌈log2 n!⌉·(4w − 1), using the project's 2-key bound 4w − 1. The upper bound is S(n)·(≈7w − 3).
- The checking side in the project (≤ (n−1)(4w−3) + (n−2) gates) matches n−1 comparisons of 4w−3 gates each (CMP_w ≤ 4w − 3, Sergeev) plus an AND tree (OWN observation).

### 5.2 Standard names for the restriction
- **"Comparator network" / "sorting network"**: the data-oblivious comparison model (Knuth vol. 3, Sec. 5.3.4). This is the standard name when blocks are opaque compare-exchanges. VERIFIED-2ND.
- **"Comparison-based" or "decision tree" model**: the adaptive version (⌈log2 n!⌉). VERIFIED-2ND.
- **"Indivisibility assumption"**: keys/records are "indivisible atoms" that can be copied and moved but not split or combined by bit tricks. Introduced in this form by Aggarwal and Vitter (1988) for external memory and named as such in FHLS 2019. VERIFIED (FHLS text).
- **"Indivisible model"** for circuits: payloads are moved only by w-selector gates, and arbitrary gates are allowed on keys and metadata (Lin–Shi–Xie 2019; ALS 2021; Lin–Shi 2021). VERIFIED in ALS and Lin–Shi.
- **"Balls-and-bins model"**: a related name used in Lin–Shi–Xie. VERIFIED-2ND.
- Suggested phrasing (OWN): "circuits in the comparator-network model, where each comparator is a B2 subcircuit computing min and max of two w-bit words (indivisible keys)". The plain comparator-network model is stronger than the indivisible model: indivisible circuits may use arbitrary Boolean logic to compute routing decisions from keys, which is exactly what ALS/Lin–Shi exploit.

---

## 6. Implications for the Lean project (OWN unless tagged)

1. **Already in the literature**:
   - Optimal network sizes and depths for n ≤ 12 (size) and n ≤ 17 (depth); Van Voorhis; ⌈log2 n!⌉; Kahale et al. 1.12 n log n.
   - Harder's n=11,12 certificate was already checked in Isabelle/HOL (VERIFIED). A Lean proof of S(n) values would not be the first formal verification of that kind.
   - Linear lower bounds for one-bit sorting (3n − 6, Sergeev table, from Kloss–Malyshev + Lamagna–Savage).
   - Gate counts for comparators (CMP ≤ 4n−3, MAX ≤ 6n−3).
2. **Apparently new**: the specific machine-checked B2 bounds:
   - 3n − 3 for the one-bit sorter (slightly better than the 3n − 6 listed);
   - 4w − 1 for sorting two w-bit keys (no exact published value found; I found no source stating C(CE_w) exactly or a lower bound for it, UNVERIFIED as negative);
   - 2nw + n − 3 for n keys;
   - the checker upper bound.
   - Note that the checker beats any sorter only by the comparison-model gap (n − 1 vs ⌈log2 n!⌉). In B2 the proved sorter lower bound (2nw + n − 3) is below the checker's upper bound ((n−1)(4w−3)+(n−2) ≈ 4nw), so no unconditional separation between sorting and checking circuits follows from these numbers.
3. **Tricks a general-circuit lower bound for sorting would need to rule out**:
   - (a) **Counting / compress–decompress**: Koucký–Král O(nw²); one-bit 6.5n via SUM + UN. These beat networks whenever w < log n.
   - (b) **Computing routing decisions with arbitrary logic on keys, then moving payloads with selectors**: ALS/Lin–Shi in the indivisible model, using superconcentrator / expander self-routing.
   - (c) **XOR network coding of payloads**: the 2026 Li–Li counterexamples, and the faster external-memory sorting of 2610.20079. This defeats flow/path-counting arguments (Pippenger–Valiant style).
   - (d) **Arithmetic re-encoding of keys** (e.g. packing several keys into one word, or the sub-n log n multiplication techniques). In circuits, this blurs the key boundaries that the indivisibility assumption relies on.
   - (e) **Invariant-based comparator elimination** (AlphaDev swap/copy moves). This is harmless for lower bounds since it stays inside the comparison model.
4. For small fixed n (e.g. n = 3, 4) and large w, the best known B2 circuit is the optimal network with O(w)-gate comparators. Counting does not help when w ≫ log n. Whether one can beat S(n)·C(CE_w) for fixed n and large w is, as far as I found, not addressed in the literature (UNVERIFIED as negative).

## Sources (accessed via alphaXiv unless noted)
- Codish, Cruz-Filipe, Frank, Schneider-Kamp, arXiv 1405.5754.
- Harder, arXiv 2012.04400.
- Bundala, Závodný, arXiv 1310.6271.
- Kahale, Leighton, Ma, Plaxton, Suel, Szemerédi, STOC 1995 (NYU PDF).
- Wikipedia "Sorting network", oldid 1369584670 (via alphaXiv proxy).
- Mankowitz et al., Nature 618 (2023) (PDF copy).
- Neri, arXiv 2307.14503.
- Ullrich, Hack, Saarland preprint (PDF).
- Asharov, Lin, Shi, arXiv 2010.09884.
- Lin, Shi, arXiv 2102.11489.
- Koucký, Král, arXiv 2102.10027.
- Sergeev, arXiv 2603.24319.
- Goncharov, Kulikov, Levtsov, arXiv 2509.13966.
- Farhadi, Hajiaghayi, Larsen, Shi, arXiv 1811.01313.
- Afshani, Freksen, Kamma, Larsen, arXiv 1902.10935.
- Zhang, Li, Li, arXiv 2610.09367.
- Braverman, He, arXiv 2610.10108.
- Li, Li, Liu, arXiv 2610.20079.
- Search snippets only: Lamagna–Savage 1974; Lamagna 1979; Pippenger–Valiant 1976.
- Not checked: Muller–Preparata 1975.
