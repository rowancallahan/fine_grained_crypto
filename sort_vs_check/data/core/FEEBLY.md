# Feebly one-way functions: do their lower-bound lemmas help with the two-key lemma? (2026-12-20)

Short answer: **no lemma from this literature gives more than 2 gates per input bit, and the project already has 2 (the proved 4m).**
The lemma needs 3 per input bit (6m − 4 on 2m inputs). One bookkeeping idea is worth a try (section 4).
Section 5 answers "does something already do what we want?": **no**, not in the general circuit model.

Terms. B2 = circuits with arbitrary 2-input gates; C(f) = least number of gates. Sorter S_m = two-key sorter of width m
(inputs a, b of m bits; 2m outputs min_i, max_i). "Tie" = set a_top := c and b_top := c for one constant c. A gate is
"degenerate" after a substitution if it is constant or equals one of its own inputs up to negation.

## Sources and how they were read

| Tag | Source | Status |
|---|---|---|
| N12 | Nikolenko, "Provably Secure Cryptographic Constructions", chapter in *Cryptography and Security in Computing* (InTech 2012) | READ (pages 1, 3, 8–16, 18–19 of the PDF). Restates Hiltgen, Hirsch–Nikolenko, Davydow–Nikolenko, Melanich |
| HN08 | Hirsch–Nikolenko, "A feebly trapdoor function", PDMI preprint 16/2008 (CSR 2009 version not read) | READ (pages 1–2, 4, 6–17) |
| DN11 | Davydow–Nikolenko, "Gate elimination for linear functions and new feebly secure constructions", CSR 2011 | READ (whole paper, author copy) |
| HMN | Hirsch–Melanich–Nikolenko, "Feebly secure cryptographic primitives", Zap. POMI 399 (2012) | abstract only (full text host not reachable) |
| Mel09 | Melanich, PDMI preprint 12/2009 | NOT read; function and bound quoted from N12 §4.3 |
| Hil92 | Hiltgen, AsiaCrypt 1992 | NOT read; quoted through HN08 and N12 |
| BM | Barak–Mahmoody, arXiv 0801.3669 | READ (abstract, intro, Thm 1.2 / 3.1) |
| DVV, LLW, BRSV | fine-grained crypto papers | search-result abstracts only (eprint and Springer not reachable) |

Hosts blocked in this session: publications.hse.ru, link.springer.com, mathnet.ru, eprint.iacr.org (direct). Papers were read through the alphaXiv PDF reader.

## 1. The lower-bound lemmas

**L1. Lamagna–Savage (N12 Prop. 6 = HN08 Prop. 1 = Hiltgen Thms 3, 4).**
(1) If one output f depends on all n variables, C(f) ≥ n − 1. (2) If f has k pairwise different outputs, each of complexity ≥ c ≥ 1, then C(f) ≥ c + k − 1.
Proof idea. (1) Count wires: every input and every non-output gate has a successor, so 2s ≥ s + n − 1. (2) The first c − 1 gates in topological order compute nothing of complexity ≥ c, and each output then needs its own gate.
Best constant: about 2 per input bit, and only when every output depends on almost all inputs (n − 1 for one output, plus n − 1 further outputs).
This is the whole proof of Hiltgen's results: the forward matrix is sparse (n + 1 gates), every row of the inverse is dense, so the inverse costs ≥ 3n/2 − 2 (his first matrix; exact value 3n/2 − 1, HN08 Lemma 7) or (2 − ε)n (later matrices, N12 §4.2).

**L2. "One gate per variable" (DN11 Thm 1 = N12 Thm 8).** Predicates P_n on matrices with P_n(A) ⇒ P_{n−1}(A with column i deleted) and P_1 ⇒ C ≥ 1. Then C(A) ≥ n.
Proof idea: fix a variable feeding the first gate; one gate dies. Constant: 1 per input bit.

**L3. "Two gates per variable unless it is an output" (DN11 Thm 2 = N12 Thm 10).** Same, but deleting column i may lower the index by 2 when column i has no "unique" entry (an entry that is the only 1 in its row), and by 1 otherwise. Needs all columns different. Conclusion C(A) ≥ n, also for circuits correct on > 3/4 of inputs.
Proof idea. Take the first gate g(x_i, x_j). Case 1: x_i is itself an output, kill 1. Case 2: x_i feeds a second gate, kill 2. Case 3: neither feeds anything else, so the function depends on x_i, x_j only through g; impossible because the two columns differ.
Corollaries:
- **L3a (HN08 Lemma 3 = DN11 Cor. 2 = N12 Cor. 12).** All columns different, every row has ≥ u ones, and after deleting any t columns some row still has ≥ 2 ones. Then C ≥ u + t. (2 gates for u − 1 steps, then 1 gate per step.)
- **L3b (DN11 Cor. 3 = N12 Cor. 13).** u rows (outputs), t columns (inputs), columns different, each column has ≥ 2 ones. Then C ≥ 2t − u. Potential used: 2·(live inputs) − (live outputs).
Best constant: 2 per input bit minus 1 per output. DN11 state the ceiling themselves (their Fig. 1 and the text after Cor. 3): a variable with three outgoing wires can be rewired to two, so "simple local gate elimination does not suffice" beyond this for linear functions.

**L4. Direct sums (HN08 Lemmas 4, 5; DN11 Thm 3 = N12 Thm 14).** For a block-diagonal matrix the L3 bounds of the blocks add up.
Proof idea: a deleted column touches one block only, so the potentials add. Constant: unchanged.

**L5. Nonlinear function (Melanich; N12 eq. (16)–(18), Lemma 17, Thm 18).** y_1 = (x_1⊕x_2)x_n ⊕ x_{n−1}, y_2 = (x_1⊕x_2)x_n ⊕ x_2, y_k = x_{k−1}⊕x_k style chain, y_n = x_n. Forward ≤ n + 1 gates. Inverse: n − 1 outputs each depend on all n inputs, so by L1 it needs ≥ 2n − 3; upper bound 2n − 2. Thm 18 (proof not read): C_{3/4}(inverse) ≥ 2n − 4.
So the nonlinear case uses the same L1 counting. The one AND gate only makes the ratio exactly 2 instead of 2 − ε. Constant: 2 per input bit. Trapdoor versions: 25/22 (HN08 Thm 1), 5/4 linear (DN11 Thm 4), 7/5 nonlinear (stated in DN11 intro).

No lemma in these papers kills 3 gates per variable. None uses the Blum / Demenkov–Kulikov step "make an AND-type gate constant and kill its successors"; HN08 Lemma 3 case 2 mentions it once and only to get 2.

## 2. Applied to our functions (own calculations, not machine-checked)

**(a) Two-key sorter, target 6m − 4, proved 4m.**
- L1. The level-i outputs depend on the 2(m − i) input bits at levels ≥ i, so each costs ≥ 2(m − i) − 1 alone. There are 2(i + 1) outputs at levels ≤ i. L1 gives max_i [2(m − i) − 1 + 2(i + 1) − 1] = **2m** for every i. One per input bit.
  Even with perfect single-output bounds L1 is capped: min_i = (a ≤ b on levels ≥ i) ? a_i : b_i, so C(min_i) ≤ C(LE_{m−i}) + 3 ≤ 4(m − i) with the project's 4w − 3 comparison circuits. Then L1 gives at most max_i [4(m − i) − 1 + 2(i + 1)] = **4m + 1**. So L1 can never reach 6m − 4. Dead.
  Reason in one line: Hiltgen's hard matrices have every row dense. The sorter's dependency pattern is triangular, like the matrix U_n (all ones above the diagonal), which DN11 Lemma 1 shows costs only n − 1 because outputs chain.
- L3b form (2·inputs − outputs): 2·2m − 2m = **2m**. The project's 4m is already better, because it also counts the two top outputs (AND, OR) dying. L3 at full strength (2 per variable, no output penalty) is exactly 4m. Dead as a source of anything new.
- Do the linear lemmas transfer? Their proofs use linearity in two places: "columns differ ⇒ not a function of g(x_i, x_j) alone", which holds for the sorter (AND and OR of the top pair are two different functions of that pair), and "no nonlinear gates to worry about", which fails.
  Linear sub-functions of the sorter: every output is monotone in every input, and stays monotone after fixing inputs to constants. A monotone affine function is a constant or a single variable. So **under constant restrictions (for example b = 100…0 or b = 011…1) the sorter has no linear sub-function with a row of weight ≥ 2**, and L3a/L3b have empty hypotheses.
  Under the substitution b_top := ¬a_top the sorter becomes a controlled swap of m − 1 pairs (min_j = a_top ? b_j : a_j). That costs ≤ 4 per pair (d = a_j⊕b_j, e = a_top∧d, a_j⊕e, b_j⊕e), i.e. 2 per input bit, so it cannot certify 3.
  The only linear relation is min_i ⊕ max_i = a_i ⊕ b_i. It helps upper bounds (one output from the other), not lower bounds.

**(b) The tie step (need ≥ 6 degenerate gates, proved 4).**
- What the feebly accounting gives for free: every gate with a top bit as a direct input is degenerate after the tie, and so is every successor of a gate that became constant. L3 guarantees 2 direct readers per variable only when the variable is not itself an output. After a_top := c the other top bit IS an output (max_top = b_top for c = 0), so L3 gives 2 + 1 = 3; the project's 4 adds the constant top output. This is the same (3, 1) split as `step4_split`.
- A top bit can have a single reader (for example g = a_top ⊕ b_top, from which a_top is recoverable). So "the two top bits feed ≥ 6 gates" is false as a general statement, and reader counting alone guarantees only 2. The fifth and sixth gate must come from successors of dead gates, which is the Blum-type step these papers do not contain.
- L4 (additivity over blocks) is the statement one would like ("the 6-gate top block adds to the rest"). Its proof needs each variable to touch one block only. In the sorter the comparison result crosses every level, so the hypothesis fails. This is the project's known stopping point (shared control), seen from the linear side.

**(c) Three keys vs checker directly.** L1: outputs at level i depend on 3(w − i) bits, giving max_i [3(w − i) − 1 + 3(i + 1) − 1] = **3w + 1**. L3b: 2·3w − 3w = **3w**. The checker costs about 8w. Both are far below the checker, so no direct separation. Dead.

## 3. Is "sort vs check" the same shape as "invert vs compute"?

Only loosely. In the feebly papers the hard side wins for one reason: it has n outputs, each depending on (almost) all n inputs, so L1 gives (n − 1) + (n − 1), while the easy side has one sparse row per output.
The sorter has many outputs, but they are triangular (level i ignores levels below i), and the checker is a single output. The inverse-matrix density argument has nothing to bite on.
The checker is also not the inverse of the sorter; no step in these proofs uses the pair (f, f⁻¹) beyond computing each side's bound separately.

Can "each output needs its own gate + each input feeds ≥ k gates" give 3 per input for a 2m-output function? The exact identity (count wires, as in L1) is
  s ≥ F + E − 2m, where F = total fan-out of the inputs and E = Σ over gates of (fan-out − 1), outputs counted with fan-out + 1.
So 6m − 4 is equivalent to F + E ≥ 8m − 4: four fan-out units per input bit. Input fan-out gives 2 each when L3 applies (4m in total). **The missing 4m − 4 units must be fan-out excess of internal gates**: two extra uses per level of wires that are not inputs. These are the swap-control wires. L1–L5 never count gate fan-out, only input fan-out and outputs.
Best true statement of the feebly form for S_m (true because it is implied by the proved 4m argument): "2m distinct output gates, and each of the 2m substitutions kills 2 gates" ⇒ 4m. With the output penalty of L3b it is only 2m. Nothing of this form yields more.

## 4. Verdict

1. Dead: L1 (capped at 4m + 1 for the sorter even with ideal inputs), L2, L3a/L3b (2m; ceiling 4m, already proved), L4 (needs independent blocks), L5 (same counting as L1). All are 2-per-input methods by design, and DN11 say so.
2. Dead: looking for linear sub-functions under constant restrictions (monotonicity forbids them).
3. Worth one try, bookkeeping only (the DN11 Thm 2 format: a predicate family on *functions*, re-optimising the circuit at each step). Use the intermediate function T_m = S_m with a_top := 0, i.e. "b_top, then sort the low parts only if b_top = 0". Statements to try first:
   **(H1) C(S_m) ≥ C(T_m) + 5 for m ≥ 3** and (H2) C(T_m) ≥ C(S_{m−1}) + 1 (H2 is the proved ℓ2 ≥ 1). All weight goes on the first top bit, because T_m is one OR gate away from a sorter with an explicit swap control, so the second bit is worth only 1.
   First test (finite): SAT-compute N(T_2), N(T_3) and check N(S_3) − N(T_3) ≥ 5; and on the 1915 optimal 3-bit families take the best *single first step* over (which top bit, which constant), not the best tie. STATUS reports ℓ1 ≤ 4 in 691 of 1774 families under best-tie pairing; if that survives the best-first-step choice, H1 cannot be proved by elimination on the given circuit and is killed as a route.
4. The real missing ingredient is outside this literature: charge fan-out excess of control wires (section 3), i.e. a Blum / Demenkov–Kulikov style "constant gate kills its successors" count. The feebly papers confirm the diagnosis and add no tool.

## 5. Does something already do what we want?

**Direct answer: no.** There is no known function with a proved large compute-vs-invert gap in the general circuit model without assumptions. The largest proved gap there is a **constant factor of 2** (Hiltgen; exactly 2 for his nonlinear function, per DN11 intro). No unconditional gap with exponent > 1 exists in B2, and none can exist with current knowledge: "inverting costs ≥ n^{1+ε}" would be a superlinear lower bound for an explicit function, while the best explicit B2 lower bounds are about 3n (Blum 3n − o(n), read in N12/DN11; 3.011n Find–Golovnev–Hirsch–Kulikov and about 3.1n Li–Yang, from project notes / memory). A 2^400-scale or super-polynomial unconditional gap against general circuits would imply P ≠ NP (N12 §1.1). So we cannot stop; a small constant-factor separation is where the provable frontier is.

| Result | Gap (honest vs adversary) | Model / adversary | Assumption | Read? |
|---|---|---|---|---|
| Hiltgen 1992 linear permutations | 3/2, then 2 − ε | B2 circuit size, worst case (and > 1/2 or 3/4 of inputs) | none | via HN08, N12 |
| Hiltgen thesis / Melanich nonlinear | exactly 2 (n + 1 vs ≥ 2n − 3) | same | none | N12 Lemma 17 |
| Hirsch–Nikolenko trapdoor | 25/22 | same; adversary without trapdoor | none | HN08 Thm 1 |
| Davydow–Nikolenko linear trapdoor | 5/4 − ε | same | none | DN11 Thm 4 |
| Hirsch–Melanich–Nikolenko nonlinear trapdoor | 7/5 | same | none | DN11 intro only |
| HN08 Thm 2 / DN11 Thm 5 amplification | success probability 2^{−δ√n} for adversaries below the same constant-factor size | same | none | read |
| Best explicit B2 lower bounds | 3n − o(n); ≈ 3.01n; ≈ 3.1n | B2 size, any explicit function | none | memory / project notes |
| Merkle puzzles | n vs Θ(n²) oracle queries; optimal: every n-query key agreement is broken with O(n²) queries | random-oracle model, counts queries only | none inside the model; a random oracle is not a real function | BM Thm 1.2, read |
| Biham–Goren–Ishai | n vs n^{2 − 10δ} time | general adversaries | exponentially hard one-way functions | as described in BM intro |
| Degwekar–Vaikuntanathan–Vasudevan (CRYPTO 2016) | honest in AC0, secure against AC0 adversaries: PRGs with polynomial stretch, weak PRFs, secret-key encryption, collision-resistant hashing | **constant-depth circuits only** | **none** for the AC0 part | abstract snippet |
| same, NC1 part | one-way functions, PRGs, hashing, public-key encryption in NC1 vs NC1 adversaries | log-depth circuits only | NC1 ≠ ⊕L/poly | abstract snippet |
| Ball–Rosen–Sabin–Vasudevan | proofs of work; polynomial gap between solving and verifying | general algorithms | worst-case fine-grained conjectures (OV, 3SUM, APSP); no fine-grained one-way function obtained, with a barrier for their approach | secondary description; details from memory |
| LaVigne–Lincoln–Vassilevska Williams (CRYPTO 2019) | fine-grained one-way functions and key exchange with a polynomial (roughly Merkle-like, sub-quadratic) gap | general algorithms | average-case Zero-k-Clique hypothesis | abstract snippet; exponents from memory |
| Bounded-storage model (Cachin–Maurer and later) | honest storage n vs adversary storage about n² | space-bounded adversaries | none | memory only |

Strongest unconditional statements, by model:
- General circuits (our model): factor 2. Nothing better.
- Query model with a random oracle: quadratic, and provably no better for key agreement.
- Constant-depth (AC0) adversaries: full primitives with super-polynomial security, unconditional, because strong lower bounds against AC0 are known. This does not transfer to general circuits; the adversary is not allowed even to compute parity.
- Everything with a polynomial gap of exponent > 1 against general algorithms is conditional on a hardness conjecture.
