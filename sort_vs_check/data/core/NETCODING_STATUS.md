# Li–Li network coding conjecture: status and consequences (checked 2026-12-15)

Marking: **VERIFIED** = I read the paper text itself (via alphaXiv full text). **VERIFIED-S** = confirmed
only from a search-result abstract/summary. **UNVERIFIED** = secondary sources only, or not checkable here.
arxiv.org, mathworld.wolfram.com and the GitHub API for third-party repos were not reachable from this
session, so repository contents and Lean builds were NOT inspected. Nothing below was re-proved by me.

## Q1. Status: DISPROVED (preprints, Oct 2026; not yet peer reviewed)

The conjecture (Li–Li 2004; independently Harvey–Kleinberg–Lehman 2004): in undirected graphs, for
multiple unicast, coding rate = fractional multicommodity-flow rate. It was open until Oct 2026.

Refutations (all arXiv preprints, none refereed as far as I could find):
- **Braverman, He, "The Multiple Unicast Conjecture is False"**, arXiv:2610.10108 (7 Oct 2026).
  https://arxiv.org/abs/2610.10108 — VERIFIED. F_9-linear causal code on a 182-vertex, 735-edge bipartite
  subgraph of the PG(2,9) incidence graph; 157 sessions; coding rate >= 1, flow rate <= 147/157 (gap >=
  157/147). With BGS17 amplification: gap Omega((log n)^eps) for some eps > 0. Upper bound stays O(log n).
- **Zhang, B. Li, Z. Li, "Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A
  Formally Verified Counterexample to the Li–Li Conjecture"**, arXiv:2610.09367 (v1 7 Oct, v2 12 Dec 2026).
  https://arxiv.org/abs/2610.09367 — VERIFIED (text); Lean build UNVERIFIED by me. Two of the authors are
  the conjecture's originators. Binary-linear code; unit capacities, max degree 3. Explicit: 574 vertices,
  42 sessions, coding capacity 1 vs exact routing rate 537/538; 174 vertices, 603/604. Family with routing
  rate <= K_beta/(log n)^c at coding capacity 1. Formalized in Lean 4 + Mathlib; authors report the general
  development uses only standard axioms, the finite certificates use `native_decide`.
- **B. Li, Z. Li, Liu, "Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer
  Sorting"**, arXiv:2610.20079 (v4 25 Nov 2026). https://arxiv.org/abs/2610.20079 — VERIFIED (text).
  Third counterexample: R_route <= 1 − 33/338432 < 1 = R_code. See Q3 for the sorting consequence.
- Braverman–He also state that OpenAI's "Finite tensor savings and exact Fourier circuits" (25 Sep 2026)
  implies a refutation via the AFKL cyclic-shift argument; Li–Li–Liu say the same of OpenAI's "Integer
  multiplication below n log n" (23 Sep 2026). VERIFIED that both papers say this; the implication itself
  UNVERIFIED.

Still true / partial results:
- **Braverman, Garg, Schvartzman, ITCS 2017** (peer reviewed), LIPIcs 67, 18:1–18:18.
  https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2017.18 — VERIFIED-S. Dichotomy: any
  instance with gap (1+eps) can be tensored into a family with gap (log |G|)^c. Now applies: gap is polylog.
- **Haeupler, Wajc, Zuzic, FOCS 2020** (peer reviewed), arXiv:1905.02805. https://arxiv.org/abs/1905.02805
  — VERIFIED-S. For completion time (makespan), not throughput: coding gap for k unicasts is at most
  polylog(k), and instances with polylog(k) gap exist.
- **Braverman, He, FOCS 2025**, "Undirected Multicast Network Coding Gaps via Locally Decodable Codes",
  arXiv:2510.18737 — VERIFIED-S. Omega(log k) coding advantage for multi-source multicast (not unicast).
- **Cai, Han, Yang, Zang, "Proof of the Langberg–Médard Multiple Unicast Conjecture"**, arXiv:2610.33497
  (24 Oct 2026, preprint) — VERIFIED (text). Weaker statement proved for all k: if each receiver has k
  arc-disjoint directed paths (one from each sender), the undirected network routes rate (1,...,1).
  Earlier: Langberg–Médard 2009 gave 1/3; Cai–Han 8/9.
- Special cases where coding = routing (as listed in 2610.09367's introduction; individual papers
  UNVERIFIED by me): two sessions (Hu 1963); planar, terminals on one face (Okamura–Seymour 1981); the
  Okamura–Seymour instance and bipartite generalizations (Harvey–Kleinberg–Lehman, Jain–Vazirani–Yuval,
  Kramer–Savari, all 2006); partition-bound classes (Qureshi–Thakor 2022); <= 6 coding nodes (Yin et al. 2018).
- Coding rate <= sparsest cut <= O(log k) × flow, so the gap is between (log n)^eps and O(log n).

## Q2. AI labs / AI-assisted work

No AI lab has PROVED the conjecture; it is false. The refutations are AI-assisted, all with OpenAI models:
- Braverman–He: "We thank ChatGPT for coming up with the counterexample and drafting the proofs"; abstract
  says GPT-6 found the nondeterministic counterexample; authors checked the proof. They note direct prompts
  to prove the conjecture made no progress. VERIFIED (paper text). Preprint.
- Zhang–Li–Li: footnote "OpenAI's GPT-6 Astra assisted in developing the proofs and the Lean code"; repo
  https://github.com/iqua/li-li-conjecture (exists per GitHub search; contents UNVERIFIED). Preprint.
- Li–Li–Liu: ChatGPT incl. Codex "materially affected the constructions"; Lean 4 repo
  https://github.com/rtyu-1/coded-sorting-lean (UNVERIFIED). Preprint.
- OpenAI math releases (company preprints, not refereed): "Integer multiplication below n log n" (23 Sep
  2026; multitape TM, O(n (log n)^(1−kappa))); "The logarithmic exponent of integer multiplication on
  tapes" (24 Nov 2026; n (log n)^(1/2+o(1)) per Li–Li–Liu) — titles/claims VERIFIED only as cited in
  2610.20079; papers themselves UNVERIFIED. "Finite tensor savings and exact Fourier circuits" (25 Sep
  2026) — VERIFIED (text): exact complex linear circuits for DFT of size o(n log n) on an infinite
  sequence of lengths; nonuniform; says nothing about Boolean circuits.
- Other GitHub hits (listing only, UNVERIFIED): chris1234555/ncc-certificate (Lean certificate that the
  conjecture is false); breadslightlystale/network-coding-gap ("near-logarithmic" gap, unreviewed). Repo
  searches for "network coding conjecture lean" and "sorting circuit lower bound lean" returned nothing.
- Anthropic/Claude, Google DeepMind (AlphaProof/AlphaEvolve), Harmonic, Epoch/FrontierMath: FOUND NOTHING
  on the Li–Li conjecture or on sorting/multiplication circuit lower bounds. (One search summary mentions a
  DeepMind–CMU sub-n-log-n multiplication algorithm with Lean proof — an upper bound; UNVERIFIED.)

Unconditional superlinear Boolean circuit lower bound for sorting / integer sorting / multiplication:
FOUND NOTHING, from any lab or repository. The 2026 results go the other way (upper bounds below n log n).
One adjacent UNVERIFIED claim: news/aggregator pages (Nov–Dec 2026) report that Or Zamir and Ryan Williams
observed that an OpenAI preprint "The matrix multiplication exponent is nine fourths" implies an
n (log n)^c Boolean circuit lower bound for element distinctness; a later arXiv paper (2611.38525)
reportedly credits "Weis". No Lean check, no peer review, no primary source read; not sorting. Do not rely on it.

## Q3. Conditional bounds (all assume the EXACT conjecture, now false)

All three papers assume the same form, "Conjecture 1 (Undirected k-pairs Conjecture): the coding rate is
equal to the multicommodity-flow rate in undirected graphs", applied as: coding rate r of a DAG network
<= flow rate r' of its undirected version. No constant-factor slack is built into the statements.

- **Farhadi, Hajiaghayi, Larsen, Shi, STOC 2019** (CACM 2020), arXiv:1811.01313 — VERIFIED (text).
  Thm 2: sorting n integers of w = Omega(lg n) bits in external memory (block B words, memory M words),
  randomized, error <= 1/3, needs Omega(min{ n, (n/B) lg_{2M/B}(n/B) }) expected I/Os.
  Cor 3: word-RAM with word size b >= w: Omega(min{ n, (nw/b) lg(nw/b) }) time (trivial when b,w = Theta(lg n)).
  Thm 4: oblivious word-RAM, Theta(lg n)-bit keys and words: Omega(n lg n).
  Thm 5: n×n matrix transpose: Omega(min{ n^2 lg_{2M/B} B / B, n^2 w / lg(n^2 w) }) I/Os.
  ALS read it as: no (k+w)·o(n log n) sorting circuits for unrestricted key length k.
  Now: Li–Li–Liu claim O((N/B)[1 + log N / ((log(M/B))^(1−eps) (log M)^eps)]) I/Os, eps = 1.5e-5 (any
  eps < 1/2 via OpenAI's later construction); at M = 2B, N = B^2 that is O(B (log B)^(1−eps)) against the
  conditional Omega(B log B). So the CONCLUSION of Thm 2, not only its hypothesis, is claimed false there.
- **Afshani, Freksen, Kamma, Larsen, ICALP 2019**, arXiv:1902.10935 — VERIFIED (text).
  Thm 1/2: any Boolean circuit with arbitrary gates and bounded in/out degree computing n-bit
  multiplication, or the shift problem (n-bit x, lg n-bit offset), has size Omega(n lg n).
  Thm 3: depth-3 circuit for multiplication/shift with <= n/300 middle gates needs direct input–output
  degree c = Omega(lg n / lg lg n) (a case of Valiant's conjecture). ALS footnote: Thm 2 implies
  Omega(n w log n) for stable sorting circuits even with 1-bit keys.
- **Asharov, Lin, Shi, SODA 2021**, arXiv:2010.09884 — VERIFIED (text).
  Thm 1.4/10.2: if k <= log n and w > log n − k, any constant fan-in/fan-out Boolean circuit sorting n
  elements with k-bit keys and w-bit payloads has size Omega(n k (w − log n + k)).
  Unconditional parts: upper bound (k+w)·O(nk)·poly(log* n − log*(w+k)) (Thm 1.1); Omega(nk) selector
  gates in the indivisible model (Lin–Shi–Xie 2019); Omega(n log n) for comparator networks.
  No refutation of the Omega(nk(w − log n + k)) conclusion was found; it is simply unproved now.

## What this means for sort_vs_check (my inference, not from a source)

- "Prove the network coding conjecture" is closed as a route: it is false. A weakened hypothesis "gap <= g(n)" would scale each bound above by 1/g. The gap is at least
  (log n)^eps and at most O(log n); with g = log n every bound above collapses to the trivial linear one,
  so the unconditional flow-cut bound alone gives nothing.
- The counterexamples are exactly "operations sharing wires": coded streams carry several payloads over
  one edge. Any argument of the form "moving payloads must cost distance × volume, hence a sorting network
  is forced" must survive these instances, and in external memory it reportedly does not.
- Indivisible-model and comparator-model lower bounds are unaffected.
- To check next (blocked here): allow arxiv.org and GitHub repo access, then build the Lean repos.
