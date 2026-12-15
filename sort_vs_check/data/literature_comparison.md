# Literature on circuit complexity of comparison, equality, and two-number sorting

Research date: 2026-12-15. Tools: web search, alphaXiv full-text. Direct fetches of arxiv.org, math-net.ru and similar hosts were blocked, so primary sources in Russian or in print (Red'kin, Wegener, Zwick, Kloss-Malyshev) were NOT read directly.

## Summary (10 lines)

1. No exact value of C_B2(CMP_n) / C_B2(GT_n) for all n was found in the literature I could reach. The most recent survey (Sergeev 2026, Table 1) lists CMP_n with lower bound "-" (none) and upper bound 4n-3. [verified from source: full text read]
2. That survey's 4n-3 construction is the same ripple construction as ours (c_{i+1} = x_i XOR y_i c_i with x_i = a_i AND b_i, y_i = a_i EQUIV b_i; the y_0 gate is not needed). [verified from source]
3. So the known state of the art matches our data: upper bound 4n-3, and our SAT minima 1, 5, 9 for n = 1, 2, 3 equal 4n-3. The matching lower bound for general n appears to be open (or at least unpublished in anything I could find). Our n = 1..3 values are not contradicted by any source.
4. Red'kin's exact-minimality result (1981) is for the ADDER: C_B2(ADD_n) = 5n-3. It is not for comparison. [verified: stated in two independent 2025/2026 papers; the original was not read]
5. Generic lower bounds apply only: CMP_n depends on all 2n inputs, so C >= 2n-1. The best known B2 lower bound for any explicit function is about 3.1n (Find-Golovnev-Hirsch-Kulikov, 2016 / STOC 2022 line), so no linear bound beyond that is known from general theory. [secondary]
6. De Morgan / U2 / NAND bases: I found NO published exact or lower bound specifically for comparison. Only general results exist (Schnorr 3(n-1) for parity over U2, Red'kin 4(n-1) for parity over {AND, OR, NOT}, Zwick 4n-O(1) for certain symmetric functions over U2). [secondary]
7. EQ_n: upper bound 2n-1 over B2 is trivial. Red'kin (2025) has a tuple-matching paper with a reported 8n-1 in the basis {x&y, NOT}. [secondary: one search snippet, unverified]
8. Two-number sorting (MinMax): upper bound MAX_n <= 6n-3, and MIN together with MAX <= 7n-3 (Sergeev 2026). No lower bound is given. Our constructed 7n-4 is one gate better than this, and our proved lower bound 4n-1 for n >= 2 appears to be new relative to this literature. [verified from source for the survey claims]
9. "Checking sortedness" of two numbers is exactly the comparator [a <= b] (negation of GT), which costs the same over B2 as CMP_n (a free NOT in B2).
10. Honest conclusion: do not cite any "exact C(CMP_n) = 4n-3" theorem. Cite it as an upper bound with our SAT-verified small cases, and describe the general lower bound as open or unpublished.

## 1. Comparison function CMP_n / GT_n / [a <= b]

### 1.1 Upper bound 4n-3 over B2 (verified from source)
- Statement: "The upper bound C(CMP_n) <= 4n-3 is obtained straightforwardly" via carry chain. CMP_n : [[2^n]]^2 -> B evaluates A > B. Non-strict comparison is the negation of B > A, so the same complexity.
- Basis: B2, all binary Boolean functions, size = number of gates (inputs excluded).
- Citation: I. S. Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv:2603.24319 (March 2026); Russian original in Intellektual'nye sistemy. Teoriya i prilozheniya 30(1), 2026, 164-186. Section "Comparator" and Table 1.
- Table 1 of that survey: CMP_n lower bound = "-", upper bound C = 4n-3, upper bound C_log (logarithmic depth) = 5n - Theta(log n). The survey says the table gives "complexity bounds", and the comparator row has no lower bound entry.
- Related claims from the same survey (all verified from source):
  - The extended operator CMP*_n (computes both A > B and A = B) has C_log <= 5n-3 (parallel version).
  - C(CAR_n) = 2n-2 exactly (carry system, immediate from the definition).
  - C(INC_n) = 2n-2 (lower bound by gate elimination).
- Verification status: verified from source (full text via alphaXiv).

### 1.2 No matching exact lower bound found
- I found no theorem of the form C_B2(CMP_n) = 4n-3, nor 2n+O(1), nor any bound between 2n-1 and 4n-3 stated for the comparator, in: Sergeev 2026 survey, Goncharov-Kulikov-Levtsov 2025 (adder paper), or web searches including Wegener-oriented queries.
- It is plausible that something exists in the Russian literature (Red'kin, Kloss, Chashkin, Andreev, Sergeev). I could not check Red'kin's 1970 paper "Proof of minimality of some circuits of functional elements" (Problemy Kibernetiki 23, 83-101), whose contents I could not see. Treat as "not found", NOT "does not exist".
- The generic lower bound is C >= 2n-1 (2n essential variables, a connected circuit of fan-in-2 gates). [my own derivation, trivial]
- Best known general B2 lower bound for explicit functions: 3n - o(n) (Blum 1984), improved to (3 + 1/86)n - o(n) (Find, Golovnev, Hirsch, Kulikov, FOCS 2016), and 3.1n - o(n) (Li and Yang, STOC 2022). [secondary: seen in search snippets of arXiv:2602.17942 and MPI lecture notes, unverified here]. Hence no general theorem can yield a bound like 4n-3 for CMP_n without a function-specific argument.

### 1.3 De Morgan {AND, OR, NOT}, U2 and NAND bases
- No comparison-specific result found. General context only (all secondary, from search snippets):
  - Schnorr 1974: C_U2(parity_n) = 3(n-1). Also in Wegener's book Thm 3.1: C_B2(parity) = n-1, C_U2(parity) = 3(n-1).
  - Red'kin: C_{AND,OR,NOT}(parity_n) = 4(n-1) (Wegener cites; a secondary source phrases it as "4n-4 for circuits over {AND, OR, NOT}"). The exact original citation (Red'kin, 1973, Problemy Kibernetiki 23?) was not verified.
  - Zwick 1991, "A 4n lower bound on the combinational complexity of certain symmetric Boolean functions over the basis of unate dyadic Boolean functions", SIAM J. Comput. 20(3), 499-505, doi 10.1137/0220032. Statement (from abstract, secondary): a checkable property of a symmetric Boolean function gives a 4n - O(1) lower bound over U2 (all binary functions except XOR and XNOR); covers MOD_k; 5n upper bound for MOD_4. Not about comparison.
  - Wegener (1987), per a search snippet: for a threshold function f_n^{>=n} style statement "B2-complexity is at least 2n-1 and U2-complexity at least 4n-3" (secondary, unverified; I could not identify precisely which function and theorem number, and it is a symmetric threshold function, not the comparator). Do not cite as a comparison result.
- NAND basis: nothing found specific to comparison. Red'kin 1973 (Springer translation, "Proof of minimality of circuits consisting of functional elements") treats minimality over the Sheffer stroke, but I did not confirm any comparison result there.
- A note for our project: our data are B2. Over {AND, OR, NOT} or NAND, a conversion from B2 loses a constant factor, so no B2 exact value transfers directly.

### 1.4 Monotone / formula bounds
- The searches did not surface a direct statement for the GT_n function (e.g. via Khrapchenko or monotone methods). GT_n is not monotone in (a, b) jointly (monotone in a, anti-monotone in b), so monotone-circuit results do not apply as stated. Found nothing; do not cite.

## 2. Equality function EQ_n

- Upper bound over B2: 2n-1 (n XNORs plus an n-1 gate AND tree). [folklore / my derivation, not found stated with a citation in sources I could read]
- Lower bound 2n-1 over B2: presumably follows by a simple gate elimination argument (each input pair must be combined, and every gate removes at most ... ) but I did NOT find a source stating C_B2(EQ_n) = 2n-1. Mark as unverified; it is plausible and easy but I cannot cite it.
- Red'kin (2025), "On the minimal implementation of the Boolean tuple matching operator" (Diskretnaya Matematika, per search snippet, links mathnet.ru dm1847 or similar): reports a minimal circuit with 8n-1 gates in the basis {x&y, NOT x} for the equality-of-tuples operator. [secondary, from a search snippet; not verified; it may concern a different operator than plain EQ_n, and the cost 8n-1 would reflect the restricted basis]
- Sergeev's survey mentions equality only as a by-product: A = B is the product y_0 ... y_{n-1} of the XNORs computed inside the comparator, giving CMP*_n C_log <= 5n-3. [verified from source]

## 3. Adder (the one genuinely exact result in this area)

- Statement: C_B2(ADD_n) = 5n-3, where ADD_n adds two n-bit integers (n+1 outputs). Upper bound: ripple carry with one half adder (2 gates) and n-1 full adders (5 gates each).
- Citation: N. P. Red'kin, "On the minimal implementation of a binary adder" (Russian: "O minimal'noy realizatsii dvoichnogo summatora"), Problemy Kibernetiki, vol. 38, Nauka, Moscow, 1981, pp. 181-216.
- Verification: the original was not read. Confirmed independently in (a) Goncharov, Kulikov, Levtsov, "Smaller Circuits for Bit Addition", STACS 2026 (arXiv:2509.13966): "Red'kin [10] proved that there is no smaller circuit for this function" and "5n-3 is provably optimal"; (b) Sergeev 2026 survey: "N. P. Red'kin [19] showed that the former of the two bounds is tight: in fact C(ADD_n) = 5n-3". Both read in full. Status: secondary but consistent in two sources.
- Relevance: our ripple comparator 4n-3 is a sub-circuit of an adder-like carry chain (carry only, no sum bits). An analogous exact theorem for the comparator would be natural, but I did not find it published.

## 4. Sorting two numbers (MinMax) and checking sortedness

### 4.1 Checking sortedness of two numbers
- "a <= b" is the negation of CMP_n(a, b) with swapped arguments (a > b), and negation is free in B2. So C_B2([a <= b]) = C_B2(CMP_n). Same status as section 1: upper bound 4n-3, lower bound unknown in the literature I found. Our SAT data (1, 5, 9 for n = 1, 2, 3) agree with 4n-3.

### 4.2 Two-key sorter / MinMax of two n-bit numbers
- Statement (verified from source): C(MAX_n) <= 6n-3 for the maximum of two n-bit numbers (comparator, then a layer of 2n gates: max(A,B) = ((A ~ B) AND [c]^n) XOR B, where A ~ B except its lowest bit is already computed by the comparator; the top bit of the max is a_{n-1} OR b_{n-1}). Computing the minimum as well adds n gates: min(A,B) = ((A ~ B) AND [c]^n) XOR A. So MinMax (both outputs) <= 7n-3 by the stated construction. Parallel version: C_log(MAX_n) <= 7n - Theta(log n).
- Table 1 of the survey: MAX_n lower bound "-", upper bound 6n-3.
- Citation: Sergeev, arXiv:2603.24319, section "Maximum of two numbers".
- Comparison with our project: our constructed two-key sorter 7n-4 is one gate better than 7n-3 as derived from the survey (the saving presumably comes from using the cheaper top-bit handling for both outputs). I did not find any published lower bound for MinMax of two numbers, so our proved lower bound 4n-1 (n >= 2) is not matched or contradicted by anything found. Absence of a published bound is not evidence that none exists.
- Sorting n bits (not two numbers): the survey gives C(SORT_n) >= 3n-6 (Kloss 1965 combined with Lamagna-Savage 1973 relation C(f_1..f_k) >= min C(f_i) + k - 1) and <= 6.5n + O(sqrt n). Not directly relevant to two n-bit keys.

## 5. Other references surfaced (not read in detail)
- I. Wegener, "The Complexity of Boolean Functions", Wiley-Teubner, 1987 (full PDF is hosted at eccc.weizmann.ac.il/resources/pdf/cobf.pdf; I could not open it in this session). Candidate places to look manually: chapters on symmetric functions and on lower bounds by gate elimination (Chapter 5?), and any exercise on "comparison" / "x > y". Cited by Sergeev as general background ([28], §3.1, §3.2).
- J. Savage, "Models of Computation", Chapter 9 (circuit complexity, includes comparison of two numbers as a standard example, probably in depth/size form without exact minimal size). Not verified.
- Lamagna and Savage 1973, "On the logical complexity of symmetric switching functions in monotone and complete bases", Brown Univ. tech report (cited by Sergeev [13]). Relates to symmetric functions, not comparison.
- Chashkin 1994 ("On the complexity of Boolean matrices, graphs and their corresponding Boolean functions", Discrete Math. Appl. 4(3), 229-257): the encoder bound 2(n - ceil(log n) - 1) (verified via survey), not comparison.

## 6. What to say in a paper (recommended wording)
- "The best known upper bound for the comparison of two n-bit numbers over the full binary basis is 4n-3 (carry-chain; see Sergeev 2026 for a modern statement). To our knowledge no matching lower bound has been published; the exact optimum is known only for small n (n <= 3 by SAT: 1, 5, 9 gates)."
- Cite Red'kin 1981 only for the adder (5n-3), as the example of an exact minimality theorem for arithmetic on two n-bit numbers.
- Flag the claims marked "secondary/unverified" above (EQ_n lower bound, Red'kin 2025 8n-1, Wegener threshold bounds, Red'kin 4(n-1) parity) before citing; check against the primary texts (Wegener book PDF, mathnet.ru).
