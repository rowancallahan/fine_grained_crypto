# Literature: explicit circuit lower bounds for sorting and related functions

Compiled 2026-12-14. Scope: B2 (all 2-input gates), U2 (= B2 minus XOR/XNOR, i.e. De Morgan up to free
negations), monotone. Size = number of 2-input gates.

Tags:
- **VERIFIED**: I read the statement (and, where stated, the proof) in the source text.
- **VERIFIED-2ND**: I read it in a secondary source (named), not in the original.
- **UNVERIFIED**: from memory, an abstract or a search snippet.
- **OWN**: my own derivation or computation in this session. Not published, not refereed. Check before use.

Sources actually read (full text or large parts, via the alphaXiv fetcher):
- [W87] I. Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner 1987 (the free "blue book"
  PDF, Jukna's mirror). Read: Ch. 5.1 to 5.5, exercises of Ch. 5, Ch. 6.3 to 6.4 (parts), Ch. 3.4 (definitions).
- [S26] I. S. Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv 2603.24319 (2026),
  B2 survey, translated from *Intellektual'nye sistemy* 30(1), 2026.
- [KK10] A. Kojevnikov, A. S. Kulikov, "Circuit complexity and multiplicative complexity of Boolean
  functions", CiE 2010, LNCS 6158 (author PDF).
- [CDJ26] M. Carmosino, N. Dang, T. Jackman, "Constructive separations from gate elimination", arXiv 2604.23958.
- [MS26] O. S. Mishra, R. Santhanam, ECCC TR26-260. **The PDF the fetcher returned is titled "An explicit
  3.5n − o(n) size lower bound against general Boolean circuits".** Two other papers cite "revision 1,
  3 Nov 2026" as 4n − O(log n). I could not see which revision I got. Treat 3.5n as VERIFIED (some version)
  and 4n as VERIFIED-2ND only.
- [YA26] T. Yianni, S. Allahyar, "A (17/7 − o(1))n circuit lower bound for binary-encoded 3-SAT", arXiv 2611.30887
  (with Lean).
- [KPS21] A. S. Kulikov, D. Pechenev, N. Slezkin, "SAT-based circuit local improvement", arXiv 2102.12579.
- [G26] S. Gegenschatz, "Two of Schnorr's gate elimination bounds, machine-checked in Lean 4", alphaXiv
  2611.schnorr-gate-elimination-lean (AI-written, not peer reviewed). Code: github.com/santy-gegenschatz/gate-elimination-lean.

Could NOT access (network blocked or paywalled, no mirror found): Kloss–Malyshev 1965 (Russian),
Lamagna–Savage 1973/74, Stockmeyer 1977 original, Paul 1977 original, Schnorr 1974 original, Red'kin 1981
(adder), Zwick 1991, Lachish–Raz 2001, Iwama–Morizumi 2002, Demenkov–Kulikov 2011, Find–Golovnev–Hirsch–Kulikov
2016/2023, Golovnev–Kulikov 2016, Golovnev–Hirsch–Knop–Kulikov 2018, Li–Yang 2022, Boyar–Peralta 2008.
For Stockmeyer, Paul, Schnorr and Blum, Wegener's book reproduces the proofs; those are VERIFIED via [W87].

---

## Summary table

| Function | Basis | Lower bound | Source / status | Upper bound | Source / status |
|---|---|---|---|---|---|
| SORT_n (n bits) | B2 | 3n − 6 | [S26] table and text, from Kloss–Malyshev 2n−3 per middle output + (8). VERIFIED in [S26]; original unread | 6.5n + O(√n) | [S26] (UN∘SUM). VERIFIED |
| SORT_n | B2 | **3n − 3 (your Lean result)** beats the published 3n − 6 | — | exact 2, 6, 10 (n=2,3,4), ≤ 16 (n=5) | your solver data; no published table found |
| THR^n_k | B2 | 2n + min{k−2, n−k−1} − 3 | Stockmeyer 1977 via [W87] Cor. 4.1. VERIFIED. ([S26]'s table prints 2n + min{k, n−k} − 5, the same bound) | 4.5n + O(log n); (4.5 − 2^{2−⌈log k⌉})n + o(n) for constant k ≥ 4; ≤ kn + o(n) for k ≤ 4 | [S26], [KPS21]. VERIFIED |
| THR^n_{n/2} (majority) | B2 | 2.5n − 5 | [W87] Cor. 4.1. VERIFIED | 4.5n + o(n) | [KPS21]. VERIFIED |
| SUM_n (binary weight) | B2 | 2.5n + Θ(log n) | [S26] (Stockmeyer + (8)). VERIFIED in [S26] | 4.5n − Θ(log n) (Demenkov–Kojevnikov–Kulikov–Yaroslavtsev 2010) | [S26], [KPS21]. VERIFIED-2ND |
| SUM_n exact | B2 | 2, 5, 9, 11 (n = 2..5) | [KPS21] Table 3. VERIFIED | | |
| MOD_3 | B2 | 2.5n − O(1) | [KPS21], [KK10]. VERIFIED-2ND | 3n − 5 − [n+r ≡ 0 mod 3] | [KPS21] Thm 1. VERIFIED |
| SORT_n | monotone | log(n!) ≥ n log n − O(n) | [W87] Thm 6.4.1 (Lamagna, Lamagna–Savage, Pippenger–Valiant, van Voorhis). VERIFIED | O(n log n) (AKS) | [W87]. VERIFIED-2ND |
| Merging | monotone | ½ n log n − O(n) | [W87] Thm 6.4.2 (Lamagna 79). VERIFIED | Batcher | |
| CMP_w (A > B or A ≥ B, w-bit) | B2 | **2w − 1** | [W87] Ch. 5, Exercise 14 (stated, no proof). VERIFIED (statement only) | 4w − 3 | [S26]. VERIFIED |
| CMP_w | U2 | **4w − 3** | [W87] Ch. 5, Exercise 14. VERIFIED (statement only) | 4w − 3 (OWN: c_{i+1} = MAJ(a_i, ¬b_i, c_i), 4 U2 gates per step, 1 at the bottom) | OWN |
| CMP_w | B2 | none in [S26] (lower-bound column empty) | [S26]. VERIFIED | | |
| MAX of two w-bit numbers | B2 | none in [S26] | VERIFIED | 6w − 3 | [S26]. VERIFIED |
| MIN + MAX (two-key sorter) | B2 | none published found | — | 7w − 3 ([S26]: "attach another n gates") | VERIFIED. Your exact sort(2,2) = 9 < 11 already beats it |
| ADD_n | B2 | 5n − 3 exact | Red'kin 1981, via [S26] and [W87] p. 124. VERIFIED-2ND (proof unread) | 5n − 3 | |
| INC_n | B2 | 2n − 2 exact | [S26] (fix x_{n−1} = 0 kills 2). VERIFIED | | |
| MUX / storage access SA_n | B2 | 2n − 2 | Paul 1977; proof in [W87] Thm 5.2.2. VERIFIED | 2n + O(√n) (Klein–Paterson) | [S26]. VERIFIED |
| MUX | De Morgan | 2N + log N − 2 | [CDJ26] Lemma 1. VERIFIED | | |
| Blum's SA variant | B2 | 3n − 3 | [W87] Thm 5.5.1 (Blum 1984). VERIFIED | | |
| Parity | U2 | 3(n − 1) exact | [W87] Thm 5.3.1 (Schnorr 74). VERIFIED. Lean: [G26] | | |
| Q^n_{2,3} (Schnorr class) | B2 | 2n − 3 | [W87] Thm 5.2.1. VERIFIED. Lean: [G26] (threshold-2 instance) | | |
| "Degree-n" S^k_n functions | B2 | 7n/3 − c | [KK10] Lemma 3. VERIFIED | | |
| Certain symmetric fns (MOD_4) | U2 | 4n − O(1) | Zwick 1991. VERIFIED-2ND ([KK10], [MS26]) | 5n + c (MOD_4, U2) | [KK10]. VERIFIED-2ND |
| (n−o(n))-mixed functions | U2 | 4.5n − o(n) (Lachish–Raz 01); 5n − o(n) (Iwama–Morizumi 02) | VERIFIED-2ND ([MS26], [KK10]) | Amano–Tarui: such a function with 5n + o(n) | VERIFIED-2ND [MS26] |
| Affine dispersers (dim o(n)) | B2 | 3n − o(n) (Demenkov–Kulikov 11); (3 + 1/86)n − o(n) (FGHK 16); 3.1n − o(n) (Li–Yang 22); 3.5n − O(log n) (Mishra–Santhanam 26, preprint) | DK proof sketch VERIFIED in [CDJ26] and [MS26]; FGHK, LY VERIFIED-2ND; MS26 abstract VERIFIED | | |
| Binary-encoded 3-SAT | B2 | (17/7)n − o(n) | [YA26]. VERIFIED (abstract and proof outline) | | |

Answer to the team's question (1): **I found no published lower bound with slope above 3 for one-bit sorting,
and none above 2 per input bit for multi-bit sorting, comparison, MIN/MAX or two-key sorting in B2.** The only
published B2 bounds for these functions are SORT_n ≥ 3n − 6 ([S26]) and CMP_w ≥ 2w − 1 ([W87] exercise).
Your machine-checked 3n − 3, 4w − 1 (two-key sorter) and 2nw + n − 3 are at or above everything published that
I found. In U2 the comparator is already settled at 4w − 3: Wegener's exercise gives the lower bound, and the
upper bound is OWN.

---

## 1. One-bit sorting (SORT_n, all thresholds, weight)

### 1.1 Published lower bounds
- **Kloss–Malyshev 1965** (*Vestnik MGU* Ser. 1, no. 4, 44–51): the first 2n − O(1) bound in B2 ([W87] §5.2,
  VERIFIED-2ND). [S26] says it holds "for any component of SORT_n except the lowest and highest", value 2n − 3
  (VERIFIED in [S26]). [MS26] says the Kloss–Malyshev function is Σ_{i<j} x_i x_j over F2 (VERIFIED-2ND). These
  descriptions fit together if the paper proves a class theorem. Original NOT accessed.
- **The multi-output step (8) in [S26], attributed to Lamagna–Savage 1973 (Brown tech report):**
  C(f_1..f_k) ≥ min_i C(f_i) + k − 1 for pairwise distinct non-input outputs (VERIFIED in [S26]). OWN proof, so
  it can be formalised: let g be the topologically first output gate. All gates up to g form a circuit for that
  output, so there are ≥ min C(f_i) of them. The other k − 1 output gates come after g and are distinct.
  For SORT_n, [S26] uses only the n − 2 middle components: (2n − 3) + (n − 3) = 3n − 6.
- **Stockmeyer 1977** (*Math. Systems Theory* 10, 323–336), proof reproduced in [W87] §5.4, VERIFIED:
  Thm 4.1: if the value vector v(f) of a symmetric f is w′ w w″ with w ∈ W = {0100, 0010, 0011, 0110, 1001,
  1100, 1011, 1101} (the 4-letter words with three distinct 2-letter subwords) and |w′|, |w″| ≥ k, then
  C(f) ≥ 2n + k − 3. Cor. 4.1: C(T^n_k) ≥ 2n + min{k−2, n−k−1} − 3; C(T^n_{n/2}) ≥ 2.5n − 5. Cor. 4.2:
  C(C^n_{k,m}) ≥ 2.5n − 0.5m − 4 for m ≥ 3.
- **Monotone:** C_m(S_n) ≥ log(n!) ([W87] Thm 6.4.1, VERIFIED). Proof: fixing x_i = 0 makes T^n_n = 0. Backtrack a
  path of 0-gates from x_i to that output. Some x_i has such a path of length ≥ log n (fan-in 2). Fix it to 0;
  the remaining circuit computes S_{n−1}. Monotone threshold: [W87] Thm 6.3.4, C_m(T^n_{n/2}) ≥ C_m(T^l_3) +
  4(n − l) − 1 (VERIFIED), giving ≈ 3.25n − 11 for majority. Tiekenheinrich: 4n − 12 for a one-output monotone
  function (VERIFIED in [W87] Thm 6.3.5).
- No published exact values for SORT_n in B2 found (also noted in ATTEMPTS.md). Knuth TAOCP 4A/4B have exact SUM_n
  and MOD_3 values ([KPS21], VERIFIED-2ND), not sorting.

### 1.2 Upper bounds (B2)
- C(SORT_n) ≤ 6.5n + O(√n): SUM_n (4.5n, Demenkov et al. 2010) followed by binary-to-unary UN_n (2n + O(√n)).
  [S26], VERIFIED. I found no better published constant.
- Components: T^n_k ≤ 4.5n + O(log n) in general; ≤ kn + o(n) for 2 ≤ k ≤ 4 (Dunne: T_2 ≤ 2n + o(n));
  (4.5 − 2^{2−⌈log2 k⌉})n + o(n) for constant k ≥ 4 ([KPS21] Thm 2, VERIFIED). Monotone T_2 = 2n + Θ(√n)
  (Sergeev 2020, VERIFIED-2ND).
- Gap for sorting: 3n − 3 (yours) ≤ C(SORT_n) ≤ 6.5n + O(√n).

---

## 2. Multi-bit comparison and two-key sorting

- **CMP_w in B2:** lower bound 2w − 1; **in U2:** 4w − 3. Both from [W87] Ch. 5, Exercise 14: "f^≥_n ∈ B_{2n},
  f^≥_n(x, y) = 1 iff |x| ≥ |y|. The B2-complexity of f^≥_n is at least 2n − 1, its U2-complexity is at least
  4n − 3." Here |x| is the integer value (Wegener's notation). VERIFIED (statement only; it is an exercise).
  The intended proofs are presumably Schnorr-style elimination (2 gates per fixed bit in B2, 4 per fixed
  pair in U2). Note 2w − 1 gates on 2w inputs is about 1 gate per input bit, so it is weak.
- **Upper bound CMP_w ≤ 4w − 3** ([S26], VERIFIED): x_i = a_i ∧ ¬b_i, y_i = a_i ≡ b_i, carry c_{i+1} =
  x_i ⊕ y_i c_i. That is 2w − 1 gates for the x, y layer (y_0 is not needed) plus 2w − 2 for the carries.
  Parallel version 5w − Θ(log w). Extended comparator (> and =) C_log ≤ 5w − 3.
- **MAX_w ≤ 6w − 3; MIN and MAX ≤ 7w − 3** ([S26], VERIFIED): max = ((A ≡ B)·[c]) ⊕ B bitwise; the top bit is
  a_{w−1} ∨ b_{w−1}; min adds w gates. Your sort(2,2) = 9 < 7·2 − 3 = 11, so this construction is not optimal.
  Your identity "min_i ⊕ max_i = a_i ⊕ b_i" (ATTEMPTS P5) is the reason.
- **Red'kin** proved exact B2 complexity 5n − 3 for the adder (*Problemy Kibernetiki* 38, 1981, 181–216)
  (VERIFIED-2ND via [S26] and [W87] p. 124). I found no Red'kin result on comparators: searches in English and
  Russian returned nothing. Red'kin 1973 "Proof of minimality of circuits consisting of functional elements"
  (*Systems Theory Research*) exists (UNVERIFIED content).
- **I found no published lower bound for MIN, MAX, compare-exchange or two-key sorting in any basis**, apart
  from what follows from CMP or monotone arguments. MIN and MAX of w-bit numbers are monotone functions (OWN
  observation), so monotone methods apply in principle. I found no paper doing this.
- Comparison: your two-key sorter ≥ 4w − 1 is stronger than anything published that I found. CMP_w in B2
  between 2w − 1 and 4w − 3 is open in the literature I could reach.

## 3. n keys of w bits

- **Nothing published found** for B2/U2 lower bounds on sorting n w-bit keys, MAX of n numbers, selection or
  median of w-bit numbers.
- Asymptotic and conditional work (FHLS 2019, Asharov–Lin–Shi) is already in ATTEMPTS.md: conditional on the
  Li–Li network-coding conjecture, so not explicit constants.
- Related multi-output results with full proofs available:
  - MUX/SA (Paul 2n − 2, [W87] Thm 5.2.2): the "irrelevant variable gets an arbitrary function" trick (§4.2).
  - Encoder ENC_n = 2(n − ⌈log n⌉ − 1) exact (Chashkin), via [S26], VERIFIED-2ND.
  - First-one indicator FOI_n = 2n − 2 and INC_n = 2n − 2 exact ([S26], VERIFIED): one substitution x_{n−1} = 0
    kills 2 gates and leaves the same operator on n − 1 bits.
  - Multi-selection SEL^k_n: linear size for k ≤ n/log³n (Holmgren–Rothblum, CCC 2024), VERIFIED-2ND via [S26].

---

## 4. Transferable techniques, with proof skeletons

### 4.1 Schnorr's class Q^n_{2,3} (2n − 3) — basis of your T1
[W87] Thm 5.2.1, VERIFIED. Class: for all i ≠ j, fixing x_i, x_j gives ≥ 3 subfunctions, and some x_i := c_i
stays in the class. Skeleton: take the first gate G with inputs x_i, x_j. If both have fan-out 1, f depends on
(x_i, x_j) only through G, so there are ≤ 2 subfunctions, a contradiction. So some x_i has fan-out ≥ 2. Fixing
it kills its 2 successors. Induct. Lean: [G26] (`hard_needs_two_per_input`; overwrite-in-place, never renumber).

### 4.2 Functional substitution for an irrelevant variable (Paul's SA proof): partial answer to the XOR mask
[W87] Thm 5.2.2, VERIFIED. Class F_s: functions equal to x_{|a|} whenever |a| ∈ S, |S| = s.
- Case 1: some x_i (i ∈ S) has fan-out ≥ 2. Fix it to a constant; S → S − {i}; 2 gates die.
- Case 2: fan-out 1 into an AND-type gate. Fix x_i to the blocking value; G and its successor die (G is not
  the output).
- **Case 3 (the masked case): fan-out 1 into G = x_i ⊕ g ⊕ b.** On the remaining set S − {i} the output does
  not depend on x_i. So **replace x_i by the function g** (any function computed in the circuit). G becomes the
  constant b, and G plus its successor die. The new function is in F_{s−1}.
- Why it works: after restricting the promise set, x_i is irrelevant, so ANY substitution keeps the class.
  Transfer to sorting: this works only if the variable you want to substitute is irrelevant on the remaining
  promise. For a sorter it never is. For a **checker or partial function** it can be: after other restrictions
  have fixed the order of some keys, some bits no longer matter. That fits your relative route.

### 4.3 Stockmeyer's pair substitution for symmetric functions: **the main tool for the XOR mask, one-bit case**
[W87] §5.4, VERIFIED in detail (pp. 128–132):
1. Easy cases: some x_i has fan-out ≥ 3, or fan-out 2 with an AND-type successor. Fix x_i to kill 3 gates.
2. Otherwise take the first gate A = x_i ⊕ x_j ⊕ c. x_j has fan-out 2 (Schnorr argument); B_1, C_1 are the
   second successors of x_i and x_j, all XOR-type. Follow the maximal chain C_1..C_q of XOR gates, each the only
   successor of the previous one, with side inputs E_1..E_q. W.l.o.g. no path from the B-chain into the C-chain.
   **Rebuild** the chain as E = e_1 ⊕ … ⊕ e_q ⊕ a (one gate per old chain gate) and C = x_j ⊕ res_E. Neither
   the gate count nor the edges leaving variables increase.
3. **Substitute x_i := res_E ⊕ e and x_j := ¬x_i** for a constant e chosen later. This is legitimate even though
   res_E is a function, because: (a) res_E can depend on x_i, x_j only via A, and A = c̄ under any assignment
   with x_i ≠ x_j, so first replace A by c̄; (b) **for a symmetric f, any assignment with x_i + x_j = 1 gives the
   same subfunction f′ ∈ S_{n−2}** (value vector shifted by one), whatever function decides which of them is 1.
4. Then A and C become constant. Count successors of A and C (Cases 1, 2.1, 2.2a/b, 3.1, 3.2) to get A, C plus 3
   more = 5 gates per 2 variables. That is 2.5 per variable. Case 3.1 (E is a variable x_m) is excluded by an
   explicit algebraic identity: res_G = (x_i ⊕ x_j ⊕ a)(x_j ⊕ x_m ⊕ b) ⊕ c, then fix x_i = 0, x_m = 1 ⊕ a ⊕ b,
   and f′ would not depend on x_j. Case 3.2 rebuilds the circuit again, reducing edges leaving variables, so
   the induction is on (gates, edges from variables).

**OWN transfer to SORT_n:** SORT_n is closed under the pair substitution (x_i, x_j) := (h, ¬h) for ANY function h
not depending on x_i, x_j. Under it T^n_1 ≡ 1, T^n_n ≡ 0, and T^n_k becomes T^{n−2}_{k−1} for 2 ≤ k ≤ n − 1. So
the output family becomes "SORT_{n−2} plus two constant outputs". This is the one substitution class that is
both **functional** (it can kill a masking XOR gate x_j ⊕ h) and **closed for sorters**. It handles your blocker
exactly when the mask partner h is computed without x_j (and without x_i except through x_i ⊕ x_j). Stockmeyer's
chain-rebuilding step is what reaches that situation. Caveats (OWN):
- Two variables are spent per step, so you need ≥ 6 dead classes per pair to beat 3n.
- The two outputs that become constant may be output gates, which is the usual multi-output issue. Your T2
  disjointness argument covers it, since those gates are exactly the extreme outputs (AND/OR of all inputs).
- Stockmeyer only gets 2.5 per variable for a single output. For the multi-output sorter you would add the
  per-output "+1" bookkeeping.
- Symmetry is used essentially. For w ≥ 2 the analogue fails: setting only the top bits of two keys to (h, ¬h)
  leaves a MUX, not a sorter. OWN idea, not checked: key_j := bitwise complement of key_i keeps
  "sorter of n − 2 keys + a complementary pair {(0, m), (1, ¬m)}" with m = low bits ⊕ top bit, an affine
  reparametrisation as in [MS26]. That class might be closed under further steps.

### 4.4 Affine substitutions and the measure gates + inputs (Demenkov–Kulikov 2011), as described in [CDJ26] Thm 16 and [MS26] §1.4 (VERIFIED-2ND)
Measure μ = σ (gates) + η (inputs with fan-out ≥ 1). Any gate computing an affine function may be renamed an
input. Take a topologically minimal AND-type gate α. Its inputs are affine functions, renamed inputs x, y.
- If x, y both have fan-out 1: fix x to block α. α and its successor die, and y becomes useless: μ drops by 4.
- Else x has fan-out ≥ 2: fix x (affine substitution x_j ← ⊕_{I∖j} x_i ⊕ b). α, the other reader and a
  successor of α die: μ drops by 4.
- Fan-out-≥2 XOR gate: substitute so that it is constant; ≥ 3 gates and 1 input die.
- Result: s + n ≥ 4(n − d), so s ≥ 3n − 4d.
**XOR masking disappears** because XOR networks are absorbed into the affine renaming. **The catch for you
(OWN):** the hard function must stay non-trivial under affine restrictions (an affine disperser). Thresholds and
sorters are not: on {x_1 = ¬x_2, x_3 = ¬x_4, …} (dimension n/2) the weight is constant, so every T_k is
constant. A direct DK-style proof for sorters therefore cannot run for n/2 steps. It might run for about n/2
steps if you only use substitutions that keep some weight freedom; I found no published attempt.

### 4.5 FGHK / Li–Yang / Mishra–Santhanam refinements (VERIFIED-2ND via [MS26] §1.4)
Cyclic "fair semi-circuits" for the XOR part. "Troubled gates" (AND, fan-out 1, inputs of fan-out 2) enter the
potential. Restricted quadratic substitutions z := q(x, y) on disjoint pairs to break bottleneck configurations.
[MS26]: substitute on a dynamic parameter space with affine and quadratic **reparametrisation**, potential
W = 2s + 3q + Σ w(x), w = 6 or 7. All of these need an affine disperser, so they do not apply to sorting directly.
Golovnev–Hirsch–Knop–Kulikov (JCSS 2018): a natural formalisation of gate elimination cannot beat 5n ([CDJ26],
VERIFIED-2ND). So slope > 5 for sorting needs ideas beyond gate elimination.

### 4.6 Weighted gates plus multiplicative complexity (Kojevnikov–Kulikov 2010) — **XOR-insensitive, easy to formalise**
[KK10], VERIFIED (full text):
- Lemma 1 (Schnorr 1989): any B2 circuit for f has ≥ deg_{F2}(f) − 1 AND-type gates (proof also in [YA26]
  Lemma 5.4, with Lean).
- Lemma 2: for f ∈ S^k_n (Schnorr-type class: any two variables give ≥ 3 subfunctions, closed under fixing one
  variable), μ = 3X + 2A ≥ 6(n − k − 1). Proof: take a top gate Q with variable inputs x_i, x_j; some x_i also
  feeds P ≠ Q. If P, Q are both XOR: fix x_i, μ drops by 6. Else fix x_i to block the AND-type one: P, Q and a
  successor die (3 gates ≥ 6). **No masking problem, because the argument starts at a top gate.**
- Lemma 3: if also deg f = n, then C ≥ X + A ≥ 7n/3 − c.
- **OWN computation (data from deg.py in the scratchpad):** maximum F2-degree over sorter outputs is n for
  one-bit SORT_n (n = 2..8; T_1 = OR has degree n). For n keys of w bits it is (n − 1)w + 1 in all computed
  cases ((3,2) → 5, (4,2) → 7, (3,3) → 7), but only w + 1 for n = 2. So "weighted elimination +
  degree" would give C ≥ 2N + (deg − 1)/3 − O(1) with N = nw, i.e. ≈ (7/3)nw − w/3. **This would beat
  2nw + n − 3 for n ≥ 3 and w ≥ 4 or so**, but only IF the typed elimination step (drop of 3X + 2A ≥ 6 per fixed
  bit, outputs staying non-constant) can be proved for sorters. That is not published and not checked. For
  one-bit sorting it gives only 7n/3, below your 3n − 3.

### 4.7 Weighted elimination with credits ([YA26], VERIFIED outline; Lean on Zenodo)
Parity gates weigh 7, AND gates 4, minus up to 2 credits per input whose only successor is AND (and whose
successor's only successor is AND). Each step drops the potential by ≥ 14. Add the degree bound (A ≥ L − 1) to get
17/7. It uses strong two-dependence (S4: the four cofactors of any pair are distinct after many fixings), from
Lachish–Raz. Relevant as a Lean-checked template for a credit potential.

### 4.8 Exact small cases by SAT/LRAT
[KPS21] (SAT local improvement; exact SUM_n for n ≤ 5, MOD_3 blocks proven minimal). ATTEMPTS T7/T11 already
cover the Lean side.

---

## 5. Apparently open or unpublished (as far as I could see)
1. Any B2 lower bound for SORT_n with slope > 3 (published: 3n − 6; yours: 3n − 3).
2. Any B2 lower bound for CMP_w above 2w − 1, or for MAX_w, MIN + MAX, or n-key w-bit sorting at all. Your 4w − 1
   and 2nw + n − 3 appear new.
3. Exact B2 sizes of SORT_n (2, 6, 10) and sort(2,2) = 9: no published table found.
4. Upper bounds: C(SORT_n) ≤ 6.5n + O(√n) has not been improved in print as far as I can see. The 7w − 3
   two-key sorter is beaten by your data.
5. Multiplicative complexity of SORT_n, CMP_w and multi-bit sorters: not found. Boyar–Peralta (TCS 2008) give
   MC(SUM_n) = n − H(n) exactly (VERIFIED-2ND via search snippets, NIST pages). OWN: SUM_n is an XOR-only
   function of SORT_n (UN^{-1} in [S26] uses only XOR), so MC(SORT_n) ≥ MC(SUM_n) = n − H(n), slightly
   better than the degree bound for some n.

## 6. Recommended techniques to port to Lean, in priority order
1. **Stockmeyer's pair substitution (§4.3), specialised to SORT_n.** The (h, ¬h) substitution keeps the sorter
   family closed (OWN, easy to prove in Lean: weight is preserved up to +1). It is the only published
   substitution that is both functional, so it kills x ⊕ h masks, and closed for sorters. Port Stockmeyer's
   chain-rebuilding normal form ([W87] pp. 129–132) to reach the configuration where the mask partner is
   independent of the pair. Target: a cleaner 3n − O(1) without the `MaskedTarget` hypothesis, then try
   2.5 + 1 per pair counted with your T2 output bookkeeping.
2. **Kojevnikov–Kulikov typed measure 3X + 2A plus Schnorr's degree lemma (§4.6).** XOR-insensitive (it starts
   from a top gate, so no masking). The degree lemma is already formalised elsewhere ([YA26]). For multi-bit
   sorters the degree is ≈ (n − 1)w + 1 (OWN computation), so this is the most plausible route to slope > 2 per
   input bit. The open step is the typed elimination for sorters.
3. **Paul's irrelevant-variable functional substitution (§4.2)** for checker or partial-function variants (your
   relative route, `MaskedTarget`): once a restriction makes a bit irrelevant on the promise set, substitute
   the mask partner itself for it. Use the [G26] overwrite-in-place style (never renumber gates; restrict
   the promise cube instead of rewriting the circuit), which already matches your "classes on a cube" setup.

Lower priority: Demenkov–Kulikov affine renaming (§4.4). It needs affine-disperser hardness, which sorters lack.
It may still be useful locally, for a bounded number of affine steps that keep the weight unconstrained.
