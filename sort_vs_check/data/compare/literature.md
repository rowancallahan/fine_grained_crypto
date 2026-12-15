# Literature survey: exact Boolean circuit complexity of COMP_n(a,b) = [a > b] (equiv. [a<=b], [a<b], [a>=b])

Status: VERIFIED = read in a source this session (quote/URL given). FROM MEMORY = not checked here.
Note: negating output or swapping a,b is free in B2/U2, so all variants have equal complexity (B2: gates; U2/DeMorgan: negations free). Verified fact (Sergeev survey): "Non-strict comparison is implemented similarly, since the predicate A >= B is the negation of B > A."

## Table of bounds

| Claim | Basis | Value | Status / source |
|---|---|---|---|
| Upper bound | B2 | C(CMP_n) <= 4n-3 | VERIFIED. I. S. Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv:2603.24319 (Mar 2026; Russian orig. Intellektualnye sistemy 30(1), 2026), Sec. "Comparator" and Table 1: "The upper bound C(CMP_n) <= 4n-3 is obtained straightforwardly" via carries c_{i+1}=x_i xor y_i c_i, x_i=a_i&b_i, y_i = a_i~b_i, "C(CMP_n) <= 2n-1 + C(CAR_n)" (no need for y_0). Table 1 lower-bound column for CMP_n is "—" (none). Described as folklore-simple; no author attributed. |
| Upper bound, depth O(log n) | B2 | C_log(CMP_n) <= 5n - Theta(log n) | VERIFIED (same survey). |
| Lower bound | B2 | Trivial 2n-1 (all 2n inputs essential, connected circuit) | FROM MEMORY (standard). Survey gives no lower bound at all for CMP_n. |
| Lower bound | B2 | 2n-3 via Schnorr's class Q^n_{2,3} (Wegener Thm 5.2.1: C(f) >= 2n-3 if f in Q^n_{2,3}) | Theorem VERIFIED (Wegener, "The Complexity of Boolean Functions", Ch.5 Thm 2.1, UCSD copy https://cseweb.ucsd.edu/classes/fa23/cse248-a/papers/logic/cobf.pdf); that COMP_n is in Q is FROM MEMORY / unchecked (weaker than the trivial bound anyway). |
| Related: carry operator CAR_n (all n carries, many outputs) | B2 | C(CAR_n)=2n-2 (definition-level, trivial) | VERIFIED (Sergeev survey). Multi-output, not CMP. |
| Related: adder ADD_n | B2 | C(ADD_n)=5n-3 exactly (Red'kin 1981, Probl. Kibern. 38, 181-216) | VERIFIED (Sergeev survey; also Goncharov-Kulikov-Levtsov arXiv:2509.13966: "Red'kin [10] proved that there is no smaller circuit for this function"). Does NOT transfer to CMP (comparison = top carry only). |
| Related: best B2 gate-elimination lower bound, any explicit function | B2 | (3+1/86)n - o(n) Find-Golovnev-Hirsch-Kulikov FOCS'16; 3.1n - o(n) Li-Yang STOC'22 (affine dispersers etc.) | VERIFIED (Carmosino-Dang-Jackman arXiv:2602.17942: "Li and Yang proved lower bounds of 3.1n - o(1) in the basis B2"; Kulikov-Pechenev-Slezkin arXiv:2102.12579 cites (3+1/86)n). These are for special (disperser-type) functions, NOT COMP_n. |
| Related: best De Morgan / U2 lower bound, any explicit function | U2 / DeMorgan | 5n - o(n) Iwama-Morizumi MFCS'02 (4.5n Lachish-Raz STOC'01; 4n Zwick'91 for certain symmetric functions) | VERIFIED (arXiv:2602.17942 abstract + refs). Not for COMP_n. Zwick's functions are symmetric (MOD_4-type), not comparison. |
| Related: symmetric functions B2 | B2 | 2.5n - O(1) Stockmeyer'77 (Paul'77 for specific ones); "no stronger lower bound is known for any other symmetric function" | VERIFIED (arXiv:2102.12579). COMP_n is not symmetric. |
| Related: multiplexer, priority/first-one | B2 | MUX_n >= 2n-2 (Paul); FOI_n = 2n-2 | VERIFIED (Sergeev survey) |
| Exact small values | B2 | n=1: 1; n=2: 5 (=4n-3, matches the upper bound; I hand-built a 5-gate circuit: x=a0>b0, e=(a1==b1), g=a1>b1, y=e&x, out=g|y) | n=2 upper bound by hand: FROM MEMORY/own derivation; optimality of 5 not verified against a source (plausible: 4 inputs, needs >=3 gates, small SAT instance). n=3: 4n-3=9 is the upper bound; exact value NOT found in any source. |
| Knuth TAOCP exact tables | B2 | Knuth 4A 7.1.2 gives exact optimal costs of all functions of <=5 variables (so COMP_2 (4 vars) and the 5-var subfunctions are covered); 6-var COMP_3 is beyond his table | VERIFIED indirectly (arXiv:2102.12579: "Knuth [10] found the exact circuit size of all functions from B4 and B5"). No explicit comparator entry seen. n=3 (6 inputs) is "still a difficult computational task for modern computers" for generic B6 per the same paper, but a 9-gate instance is at the edge of SAT (they say s<=6 seconds, 7<=s<=12 days, s>=13 out of reach). |
| SAT tools (Kojevnikov-Kulikov-Yaroslavtsev SAT'09; Kulikov-Pechenev-Slezkin MFCS'22 "SAT-based circuit local improvement", arXiv:2102.12579; Cirbo AAAI'25) | B2 | Papers treat SUM_n, MOD3, THR_k_n; tables of exact sizes are for SUM (n<=5 exact: 2,5,9,11), MOD3 (n=3..5). No comparison-function table. | VERIFIED: I read arXiv:2102.12579 in full; no COMP/comparator entry. |
| Monotone / U2 / DeMorgan | U2, DeMorgan | U2 = DeMorgan size with free NOT (folklore lemma); so C_U2(COMP_n) <= 4n-3 + O(1) conversion; exact U2 value not found | Equivalence VERIFIED (arXiv:2602.17942 App. B, Lemma 20). The U2 size of COMP_n itself: no source found. COMP_n is not a monotone function (monotone in b, antimonotone in a), so "monotone" only makes sense with dual-rail/negated inputs; no source found. |
| Wegener's book, comparison | - | Wegener's Horner formula f_n(x,y)=y_n&(x_n | (y_{n-1}&...)) is stated with L(f_n)=Theta(n) (Ch.11, Thm 4.1) | VERIFIED text (UCSD copy, p.227) but I could NOT confirm this f_n is the comparison function; the extraction lacks its definition. Treat as UNCERTAIN. |
| Red'kin on comparison | - | No Red'kin result on comparison found. Red'kin's known tight results: adder 5n-3 (1981). Gar/Kuznetsov "O minimalnoi realizatsii operatora sravneniya skhemami s ogranichennoi pamyatyu" (Veroyatnostnye metody i kibernetika 25, 24-52) concerns bounded-memory circuits, not standard B2. | Title only (eudml.org/doc/69284, host blocked for fetch); not read. Red'kin/Sergeev/Kombarov/Lozhkin/Chashkin/Blum/Paul/Zwick specific COMP results: NONE FOUND; FROM MEMORY: none exist to my knowledge. Chashkin: ENC lower bound only (VERIFIED in survey). |

## Bottom line
- Best known upper bound in B2: 4n-3 (Sergeev survey 2026, presented as folklore/straightforward; carry-chain construction).
- Best known lower bound in B2: essentially trivial, 2n-1 (about 2n); the 2026 survey leaves the lower-bound cell empty. No gate-elimination result of 3n-O(1) or higher specifically for COMP_n found. The 3.1n results are for affine-disperser-type functions.
- Gap: about 2n vs 4n.
- Nothing known (found) gives >= 2.67n for COMP_n in B2. Any such bound would be a new result (but is unlikely to be out of reach: gate elimination could plausibly give 3n, not checked).
- Could not verify: n=3 exact value; Wegener's treatment of comparison; any Red'kin/Kombarov/Lozhkin comparator result; U2 exact value.

## Sources read
- https://arxiv.org/pdf/2603.24319 (Sergeev survey, read: sections Carry, Adder, Comparator, Table 1)
- https://arxiv.org/pdf/2509.13966 (Goncharov-Kulikov-Levtsov, Smaller circuits for bit addition)
- https://arxiv.org/pdf/2102.12579v3 (Kulikov-Pechenev-Slezkin)
- https://arxiv.org/pdf/2602.17942 (Carmosino-Dang-Jackman; state of the art lower bounds)
- Wegener book via https://cseweb.ucsd.edu/classes/fa23/cse248-a/papers/logic/cobf.pdf (only partial pages returned by tool; no comparator section retrieved)
