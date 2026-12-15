# How much can gates be shared? Literature notes for sort-vs-check

Scope: Boolean circuits with fan-in-2 gates (full basis B2 unless stated), plus monotone and comparator-network models. Question: what is known about lower bounds of the form C(f, g) >= C(f) + C(g) - sharing, and which techniques bound the sharing.

## How to read the status tags

Direct page fetches were blocked in this session (arxiv.org, eccc.weizmann.ac.il, publisher and university hosts all failed to resolve). Verification therefore used two channels only:

- **VERIFIED-FULLTEXT**: I read the paper text through the alphaXiv reader and the bound is quoted from it.
- **VERIFIED-SNIPPET**: a web search returned the abstract or an indexed page that states the bound. I did not open the page myself.
- **UNVERIFIED**: from memory or from a secondary mention only. Treat as a lead, not a fact.

URLs were returned by search or are standard arXiv/DOI forms. None was opened from here, so check them once before citing.

---

## 1. Direct sum and "mass production" (sharing between independent copies)

**Uhlig 1974 / 1992.** D. Uhlig, "On the synthesis of self-correcting schemes from functional elements with a small number of reliable elements", Math. Notes 15 (1974); and "Networks computing Boolean functions for multiple input values", in Boolean Function Complexity, LMS Lecture Notes 169 (1992). No URL found for the originals. Result as restated by Kretschmer, "Quantum Mass Production Theorems", https://arxiv.org/abs/2212.14399 : for every f on n bits and every r = 2^{o(n/log n)}, r copies of f on r independent inputs can be computed with O(2^n / n) gates, and the leading constant does not grow with r. Since a worst-case f alone needs about 2^n / n gates, the extra copies are almost free. Status: VERIFIED-SNIPPET for the restatement; original papers UNVERIFIED (title of the 1992 paper from memory). Meaning for us: there is no general theorem "independent sub-jobs cannot share". Direct sum for circuit size is false for random functions.

**Paul 1976.** W. J. Paul, "Realizing Boolean functions on disjoint sets of variables", Theoretical Computer Science 2(3):383-396. https://doi.org/10.1016/0304-3975(76)90089-X (TR version: Cornell CS TR 75-215, https://ecommons.cornell.edu/entities/publication/14ba4103-6a43-406d-bb75-b56589d784a7 ) Result (TR abstract): for every eps > 0 there are arbitrarily complex functions f with C(f x f) <= (1 + eps) C(f), where f x f is two copies on disjoint variables; a similar statement holds for the single-output combination OR(f x f). Status: VERIFIED-SNIPPET (TR abstract; journal abstract not available). Meaning: even with disjoint inputs, two copies can share almost everything. Any no-sharing proof must use specific structure of the functions.

**Galbiati and Fischer 1981.** G. Galbiati, M. J. Fischer, "On the complexity of 2-output Boolean networks", Theoretical Computer Science 16(2):177-185. https://doi.org/10.1016/0304-3975(81)90074-8 Citation and keywords (2-output networks, monotone networks, optimal realizations) are VERIFIED-SNIPPET. Content UNVERIFIED: my recollection (via Wegener's book) is that it proves a positive direct-sum statement in a restricted setting, namely that for monotone networks two functions on disjoint variable sets cannot share (C_m(f, g) = C_m(f) + C_m(g)). I could not confirm the exact statement; read the paper before relying on it.

**Blum and Seysen 1984.** N. Blum, M. Seysen, "Characterization of all optimal networks for a simultaneous computation of AND and NOR", Acta Informatica 21:171-181. https://doi.org/10.1007/BF00289238 Result: over the basis of all 16 binary operators, the optimal circuits computing both AND and NOR of the same n variables are exactly the disjoint unions of an optimal AND circuit and an optimal NOR circuit. So C(AND, NOR) = 2n - 2 and sharing is exactly zero, even though the inputs are the same. Status: VERIFIED-SNIPPET (abstract). Meaning: this is the cleanest known theorem of the exact form we want (C(f,g) = C(f) + C(g)), but for two trivially simple functions and by full structural characterisation of optimal circuits. Kulikov's 2018 slides list "C(AND, OR) = 2n - 2 by circuit reconstruction" as one of the few non-gate-elimination methods and ask whether such methods can ever exceed 2n (VERIFIED-SNIPPET, https://simons.berkeley.edu/talks/lower-bounds-unrestricted-boolean-circuits-open-problems ).

**Wegener's book.** I. Wegener, "The Complexity of Boolean Functions", Wiley-Teubner 1987. Free copy: https://eccc.weizmann.ac.il/static/books/The_Complexity_of_Boolean_Functions/ Chapter 9 is titled "Hierarchies, mass production and reductions" (VERIFIED-SNIPPET, chapter listing). That it presents the Uhlig and Paul results there, and the Galbiati-Fischer result in the monotone chapter, is UNVERIFIED (memory).

**Counter-examples from algebra (lecture-note level).** Ryan Williams' lecture notes ( https://people.csail.mit.edu/rrw/week2.pdf ) pose direct sum for circuits and give inner product: one copy needs Omega(n) but n copies can be done faster through fast matrix multiplication. A Meir-Tal note is reported to say "a direct-sum theorem does not hold for a random function [Uhlig]". Both VERIFIED-SNIPPET only.

---

## 2. Lower bounds for explicit and multi-output functions

**Lamagna and Savage 1974.** E. A. Lamagna, J. E. Savage, "Combinational complexity of some monotone functions", 15th IEEE Symp. on Switching and Automata Theory, 140-144. https://doi.org/10.1109/SWAT.1974.9 Result: in monotone circuits (AND/OR only), sorting n bits needs Omega(n log n) gates; also a set of n Boolean sums on n variables needing Omega(n^{3/2}) gates. Status: VERIFIED-SNIPPET (abstract).

**Lamagna 1979.** E. A. Lamagna, "The complexity of monotone networks for certain bilinear forms, routing problems, sorting, and merging", IEEE Trans. Computers C-28(10):773-782. https://doi.org/10.1109/TC.1979.1675245 ; abstract at https://digitalcommons.uri.edu/cs_facpubs/112 Result: Omega(n log n) monotone lower bounds for Boolean convolution-type bilinear forms, certain routing networks, sorting and merging. Status: VERIFIED-SNIPPET (abstract). Caveat for both: these are monotone bounds. With negation, sorting n bits is just counting ones and re-expanding, which costs O(n) gates (standard; Muller and Preparata, JACM 22(2) 1975, https://doi.org/10.1145/321879.321882 , content UNVERIFIED). So the monotone n log n does not survive in B2.

**Explicit single-output B2 bounds.**
- Paul 1977, "A 2.5n-lower bound on the combinational complexity of Boolean functions", SIAM J. Comput. 6(3):427-443, https://doi.org/10.1137/0206030 . VERIFIED-SNIPPET (title, venue).
- Stockmeyer 1977, "On the combinational complexity of certain symmetric Boolean functions", Math. Systems Theory 10:323-336, https://doi.org/10.1007/BF01683282 : 2.5n - O(1) for "number of ones divisible by m", m >= 3, tight for m = 4. VERIFIED-SNIPPET. A 2026 paper states majority is only known to lie between 2.5n - o(n) and 4.5n + o(n) (VERIFIED-SNIPPET, secondary). This matters because selection and median contain such symmetric functions.
- Blum 1984: 3n - o(n) for a modified storage-access-type function. VERIFIED-SNIPPET (as cited by Li-Yang).
- Find, Golovnev, Hirsch, Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", FOCS 2016, https://eccc.weizmann.ac.il/report/2015/166/ : (3 + 1/86)n - o(n) for affine dispersers of sublinear dimension (this is the "3.011n"); and a simpler 3.11n for quadratic dispersers (not known to be explicit in NP in the same sense). VERIFIED-SNIPPET.
- Li and Yang, "3.1n - o(n) circuit lower bounds for explicit functions", STOC 2022, https://eccc.weizmann.ac.il/report/2021/023/ : 3.1n - o(n) for the same affine dispersers, by a finer gate-elimination case analysis. VERIFIED-SNIPPET.
- Reported but not confirmed: a 2026 preprint by Mishra and Santhanam (ECCC TR26-260). One citing paper says 3.5n - o(n), another gives the title "An explicit 4n - O(log n) size lower bound against general Boolean circuits". The two citations disagree and I could not open the report. UNVERIFIED.

**Multi-output.** Kulikov's 2018 survey/slides ("Lower bounds for unrestricted Boolean circuits: open problems", CSR 2018, https://doi.org/10.1007/978-3-319-90530-3_2 ): for n-output functions the best bound is about 4n and it follows from the 3n single-output bounds; proving 5n for an n-to-n function is posed as open. VERIFIED-SNIPPET. So having many outputs has so far bought about +n, nothing more.

**Limits of the method.** Golovnev, Hirsch, Knop, Kulikov, "On the limits of gate elimination", MFCS 2016 / JCSS 96 (2018). https://eccc.weizmann.ac.il/report/2016/119/ and https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.46 Result: gate elimination, in the form used by all known proofs, cannot prove c*n for c beyond a constant that depends only on how many substitutions one induction step makes. VERIFIED-SNIPPET. A 2026 paper adds that one formalisation of gate elimination cannot exceed 5n (VERIFIED-SNIPPET, secondary, https://arxiv.org/abs/2604.23958 ). Related: Golovnev, Kulikov, Williams, "Circuit depth reductions", https://arxiv.org/abs/1811.04828 : abstract says the best bounds have stayed near 3n for decades and gate elimination is the only known technique. VERIFIED-SNIPPET.

---

## 3. Sorting in circuits

**Asharov, Lin, Shi, "Sorting short keys in circuits of size o(n log n)", SODA 2021.** https://arxiv.org/abs/2010.09884 . VERIFIED-FULLTEXT.
- Upper bound: n elements with k-bit keys and w-bit payloads are sorted by (k + w) * O(n k) * poly(log* n - log*(w + k)) gates. For k = o(log n) this beats AKS.
- Necessarily not comparator-based (0-1 principle: comparator networks need Omega(n log n) comparators even for 1-bit keys) and necessarily not stable.
- Conditional lower bound (Thm 1.4): if the Li-Li network coding conjecture holds, k <= log n and w > log n - k, then any constant fan-in/fan-out sorting circuit has size Omega(n k (w - log n + k)).
- The paper states plainly: "no unconditional lower bound is known (in fact proving super-linear circuit lower bounds in general is out of the reach of existing techniques)".
- Compaction (1-bit keys) and selection of the m-th smallest are done in O(n w) gates up to poly log* factors. So selection/median is linear; it gives no superlinear handle.

**Lin, Shi, Xie, "Can we overcome the n log n barrier for oblivious sorting?", SODA 2019.** https://eprint.iacr.org/2018/227 . As described inside ALS (read in full text): in the *indivisible* model, where payloads are only moved by selector gates and never computed on, sorting k-bit keys needs Omega(n k) selector gates, and *stable* compaction needs Omega(n log n) selector gates. Status: VERIFIED-FULLTEXT for the description in ALS; the LSX paper itself was not read.

**Farhadi, Hajiaghayi, Larsen, Shi, "Lower bounds for external memory integer sorting via network coding", STOC 2019.** https://arxiv.org/abs/1811.01313 . VERIFIED-FULLTEXT. Assuming the Li-Li conjecture: external-memory sorting of w = Omega(log n)-bit integers needs Omega(min{n, (n/B) log_{2M/B}(n/B)}) I/Os; oblivious word-RAM sorting of Theta(log n)-bit integers needs Omega(n log n) time. The paper does not state a circuit theorem; ALS say its technique implies the w * Omega(n log n) circuit bound for unrestricted key length. Method: reduce to permuting, turn the computation into a graph, show most data must travel distance Omega(log n) in the undirected graph, then invoke "coding rate = multicommodity flow rate".

**Afshani, Freksen, Kamma, Larsen, "Lower bounds for multiplication via network coding", ICALP 2019.** https://arxiv.org/abs/1902.10935 . VERIFIED-FULLTEXT. Assuming Li-Li: any bounded-degree circuit for multiplying two n-bit numbers, and already for the *shift* function (output x shifted by a binary index j), has size Omega(n log n). ALS note this implies Omega(n w log n) for stable sorting even with 1-bit keys.

**Koucky and Kral, "Sorting short integers", ICALP 2021.** https://arxiv.org/abs/2102.10027 . VERIFIED-FULLTEXT. Sorting n integers of m bits (no payload): size O(n m^2), depth O(log n + m log m). Partial sort by the first k of m bits: O(n m k (1 + log* n - log* m)), depth O(log^3 n). Key point for us: the O(n m^2) sorter does not compare-and-move at all. It counts how many times each of the 2^m values occurs (compress), then regenerates the sorted list from the counts (decompress). The authors say that "pending some unexpected breakthrough" O(n m^2) seems optimal.

**Lin and Shi, "Optimal sorting circuits for short keys", ITCS 2022.** https://arxiv.org/abs/2102.11489 . VERIFIED-FULLTEXT. For n > 2^{4k+7}: size O(n k (w + k)) * (1 + log* n - log*(w + k)) (appendix C) and depth O(log n + log w). Uses the first 6k layers of AKS as a "nearly orderly segmenter", then fixes the few misplaced elements. Lower bounds are again only indivisible-model or Li-Li-conditional.

**Unconditional circuit lower bounds for sorting w-bit keys, selection, median, or order type.** I found none beyond linear in B2. Every paper above says superlinear bounds are out of reach. The only unconditional n log n bounds are in restricted models: comparator networks (0-1 principle), monotone circuits (Lamagna-Savage), and the indivisible/selector model (Lin-Shi-Xie).

---

## 4. Comparing two w-bit numbers, equality, min/max

I did not find a paper giving the exact B2 complexity of the comparator [a <= b] on two w-bit numbers, or of min/max. What can be said:
- Lower bound 2w - 1 for both equality and comparison: each depends on all 2w input bits, and a function with m essential variables needs m - 1 fan-in-2 gates. Standard; UNVERIFIED as a citation. Equality meets it exactly (w XNORs plus w - 1 ANDs).
- Upper bound for comparison is linear with a small constant (a carry-chain / "if bits differ take b_i else keep previous" recurrence). I could not find a published tight constant, and I could not find any proof that comparison needs more than 2w + O(1). UNVERIFIED and open as far as I can tell.
- min and max together (a compare-exchange) are a 2w-output function; Koucky-Kral and Lin-Shi use an O(w)-size, O(log w)-depth comparator as a black box (VERIFIED-FULLTEXT that they use it; no exact constant given).
- Related exact result: the storage access function (next section) is pinned at 2n +- lower-order terms. That is the closest "exact constant" theorem for a compare/select-type primitive. The project's own SAT-derived small-case values are likely sharper than anything published here.

---

## 5. Multiplexers, routing, permutation networks ("placement")

**Storage access (multiplexer).** Paul 1977 (same paper as above) is cited as giving a 2n - O(1) (some sources: 2n - o(n)) lower bound for the storage access function SA(a, x) = x_a with n data bits; Klein and Paterson, "Asymptotically optimal circuit for a storage access function", IEEE Trans. Computers 1980, give 2n + O(sqrt n) gates. VERIFIED-SNIPPET for both, through secondary descriptions; the exact "2n - 2" form I remembered is UNVERIFIED. Meaning: selecting one of n data bits under control bits costs 2 gates per data bit, and that is tight. It is a proven "moving costs something per data bit" statement, but only with constant 2.

**Valiant 1977.** L. G. Valiant, "Graph-theoretic arguments in low-level complexity", MFCS 1977, LNCS 53. https://doi.org/10.1007/3-540-08353-7_135 The abstract says the superconcentrator approach "fails to provide any lower bounds although it does give counter-examples". Reason: circuits for shifts, permutations, convolution etc. must be superconcentrator-like graphs, but superconcentrators with O(n) edges exist (Valiant; Pippenger, "Superconcentrators", 1976/77). So pure connectivity of the graph cannot force more than linear size. VERIFIED-SNIPPET (abstract plus the AFKL full text, which retells this history). The same paper introduces depth reduction: a size-O(n), depth-O(log n) circuit can be turned into a depth-3 arbitrary-gate circuit with eps*n middle nodes and outputs each seeing O(n^eps) inputs directly; lower bounds on that form (rigidity, Valiant's shift conjectures) would give "not both linear size and log depth". Still open. AFKL prove one of Valiant's conjectures for eps <= 1/300 conditional on Li-Li (VERIFIED-FULLTEXT).

**Pippenger and Valiant 1976.** "Shifting graphs and their applications", JACM 23:423-432. https://doi.org/10.1145/321958.321962 Bounds on the number of edges of graphs that can realise all shifts by vertex-disjoint paths give nonlinear (n log n-type) lower bounds for shifting, merging and matching in *oblivious/path-routing* models, matched by O(n log n) constructions. VERIFIED-SNIPPET (abstract); the exact model restriction is from memory.

**Indivisible / selector model.** See Lin-Shi-Xie in section 3: when data may only be routed, not computed on, Omega(n k) selectors for k-bit-key sorting. This is the modern form of the routing argument, and it is the only place where "control computation" and "data movement" are provably separated - by assumption.

---

## 6. Is limited sharing "the" difficulty, and what barriers apply?

- I did not find a survey sentence that says in so many words "bounding sharing is the core difficulty of circuit lower bounds". The nearest documented facts are: direct sum fails for random functions (Uhlig), it can fail for arbitrarily complex functions on disjoint variables (Paul 1976), and the only exact no-sharing theorem is for AND/NOR (Blum-Seysen). The circuit-versus-formula gap is the textbook measure of what reuse of gates buys. (A 2026 arXiv note "The Unit Gap: How Sharing Works in Boolean Circuits", https://arxiv.org/abs/2603.08033 , claimed sharing saves at most one gate over formulas in the AIG basis. It was WITHDRAWN by its author: the main theorem is false, parity of 3 variables saves 3. Do not cite it as a result.)
- Natural proofs (Razborov-Rudich, JCSS 1997). The barrier says: a "natural" property (constructive and large) that is useful against circuits of size s yields a distinguisher for any pseudorandom function family computable in size s. It is usually quoted for superpolynomial bounds, but it is not formally limited to them. Fan, Li, Yang (STOC 2022, https://eccc.weizmann.ac.il/report/2021/125/ ) show that if PRFs exist at all then PRFs exist in B2 circuits of size 2n + o(n), and that any PRF needs 2n - O(1) gates. VERIFIED-SNIPPET. So, conditionally, the barrier already bites at about 2n gates: a natural argument cannot prove much more than 2n for a single-output function. My inference (not a quoted statement): the existing 3.1n gate-elimination proofs get past this only because their property (being an affine disperser) is not efficiently checkable from the truth table, i.e. they are not "natural". What is accurate to say for sort-vs-check: the barrier does not forbid a proof that uses properties special to sorting, and a statement "sorting needs more gates than checking" is not of the natural form. But a proof strategy of the shape "any function with property P needs many gates", with P easy to test and true of most functions, is ruled out (conditionally) above ~2n.
- Method limits rather than barriers: gate elimination is capped at small constants (Golovnev-Hirsch-Knop-Kulikov), and no other technique is known to exceed 2n (Kulikov's slides).
- Network-coding link: FHLS point out that proving the Li-Li conjecture would itself give superlinear lower bounds in very general models, "a barrier far beyond current lower bound techniques" (VERIFIED-FULLTEXT). So the n log n sorting bound is tied to an open conjecture in both directions of difficulty.
- Precedent for provable constant-factor gaps between two related tasks: Hiltgen's "feebly one-way" functions (1992) are provably harder to invert than to compute in B2 circuits, by a factor approaching 2; Hirsch, Melanich, Nikolenko extend this to feebly secure trapdoor functions ( https://m.mathnet.ru/eng/znsl5220 ). VERIFIED-SNIPPET (secondary description). These are gate-elimination proofs on linear functions; they are the closest existing analogue of "task A provably costs a constant factor more than task B".

---

## What this means for the size of the claim

- Checking sortedness is n - 1 comparators plus an AND, so O(n w) gates: linear in the input length N = n w.
- Therefore "sorting needs asymptotically more than checking" is the same as a superlinear lower bound for an explicit multi-output function in B2. No such bound exists for any function, and the best upper bounds (O(n w^2) for w <= log n, Koucky-Kral) show the true gap is at most a factor min(w, log n).
- A constant-factor gap (sort >= c * check with c > 1 for all n, w) is in gate-elimination territory, but the known ceiling there is about 3.1 N single-output and about 4 N for N-output functions, while check already costs a few gates per input bit. So even this is at or beyond the frontier for general n, w.
- Exact results for fixed small (n, w) by exhaustive/SAT search are outside all these limits and are legitimately new data; Blum-Seysen shows exact no-sharing statements can sometimes be extended from small cases to all n by characterising optimal circuits.

---

## What could transfer to sort-vs-check

1. **Characterise all optimal circuits (Blum-Seysen style).** Show that in every optimal circuit for {compare, move} the two parts are gate-disjoint except for a named, bounded set of shared gates (for example the w gates a_i XOR b_i). Gives an exact formula with an explicit sharing term. Why it might fail: it has only ever worked for AND/NOR, where optimal circuits are trees; comparators and selectors have many non-isomorphic optimal circuits and real shared subexpressions, and the case analysis explodes with n.

2. **Gate elimination with a two-part measure.** Substitute constants (or a_i = b_i, or a linear relation) so that one job becomes trivial while the other stays as hard as before, and count the gates that die. This is how every bound from 2n to 3.1n is proved, and how Paul gets 2 gates per data bit for the multiplexer. Why it might fail: in a sorter the key bits are both control and data, so most substitutions kill both jobs at once; and the method is provably capped at a small constant per input bit (Golovnev-Hirsch-Knop-Kulikov), so it can give at best "sort >= check + c * n w" with small c, never n log n.

3. **Indivisible / selector counting (Lin-Shi-Xie, Asharov-Lin-Shi).** Restrict to circuits where keys or payloads are moved only by selector gates whose control bits are computed separately. Then overlap between "deciding" and "moving" is zero by construction, and counting arguments give Omega(n k) selectors of width w. Why it might fail: it is a restricted model. The Koucky-Kral sorter breaks it completely for payload-free keys - it never moves a key, it counts values and regenerates them. So "compare / order type / move" is not a decomposition every sorter must follow; a proof has to cover circuits that do none of the three.

4. **Information flow / network coding (Farhadi et al., Afshani et al., Asharov-Lin-Shi Thm 1.4).** View the circuit as a graph; show that for some input order most data bits must reach outputs at undirected distance Omega(k); conclude Omega(n k (w - log n + k)) wires. This is the only known route to n log n. Why it might fail: it needs the unproved Li-Li conjecture; it needs long payloads (w > log n - k), and gives nothing for short payload-free keys; and Valiant's superconcentrator history shows unconditional graph arguments stop at linear size.

5. **Monotone or comparator restriction (Lamagna-Savage; 0-1 principle).** In those models sorting provably costs Omega(n log n) while merging/checking-type tasks are cheaper, so a genuine sort-vs-check separation can be proved there and the overlap arguments (each comparator can resolve only one unit of disorder) are fully rigorous. Why it might fail: the bound dies with negation (sorting n bits is O(n) by counting), and sortedness-checking is not a monotone function, so the two sides are not even in the same model without care.

6. **Feebly-one-way template (Hiltgen; Hirsch-Melanich-Nikolenko).** Treat "sort" as the hard direction and "check" as the easy direction of one relation and aim for a provable constant ratio, as was done for inverting versus computing certain linear maps (ratio approaching 2). Why it might fail: those proofs rely on the functions being linear with carefully designed matrices; sorting is far from linear, and the achieved ratios are below 2.

General warning from section 1: Uhlig and Paul show that sharing between sub-jobs can be nearly total even when the sub-jobs have disjoint inputs. Any overlap bound for compare-versus-move must therefore use what is special about these functions; no general subadditivity-reversal principle is available.
