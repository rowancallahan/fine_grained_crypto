# Key step literature: techniques for "one more key costs ≥ a·w − K gates, a > 4"

Compiled 2026-12-15. Read-only research; this is the only file written. Complements
`data/literature_sorting_bounds.md` (2026-12-14), which already covers Schnorr, Paul, Stockmeyer, Demenkov–Kulikov,
Kojevnikov–Kulikov and the published bounds for SORT_n / CMP / MAX. Items already there are only summarised here.

Tags (same convention as the earlier note):
- **VERIFIED**: I read the statement in the source text in this session (source named).
- **VERIFIED-2ND**: read in a secondary source (named), not in the original.
- **UNVERIFIED**: from memory or from a search snippet only.
- **OWN**: my own derivation in this session. Not published, not checked by anyone. Check before use.

Sources read in this session (full text or the relevant pages):
- [GHKK] Golovnev, Hirsch, Knop, Kulikov, "On the limits of gate elimination", MFCS 2016; JCSS 96 (2018) 107–119;
  ECCC TR16-119 (read: ECCC version, whole paper).
- [FGHK] Find, Golovnev, Hirsch, Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit
  function", FOCS 2016; ECCC TR15-166 (read: intro, §2, §3.1–3.5 sketch and part of the full proof).
- [GKW] Golovnev, Kulikov, Williams, "Circuit depth reductions", ITCS 2018 / arXiv 1811.04828v4 (read: §1, §4.2, §5).
- [HN08] Hirsch, Nikolenko, "A feebly trapdoor function", PDMI preprint 16/2008 (conference version: "A feebly
  secure trapdoor function", CSR 2009, LNCS 5675) (read: whole preprint).
- [Sav] J. E. Savage, *Models of Computation* (1998), Chapter 9 (read: §9.3, §9.6.1–9.6.2, chapter notes).
- [W87] Wegener, *The Complexity of Boolean Functions* (1987): §5.1, Ch. 5 exercises, §6.6, §6.8, §10.2.
- [S26] Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv 2603.24319 (whole survey).
- [CDJ26a] Carmosino, Dang, Jackman, "Convergent gate elimination and constructive circuit lower bounds",
  arXiv 2602.17942 (read: §1, §3, §4, §5).
- [WW26] Wu, Wang, "Circuit lower bounds for extended gate bases from subexponential counting", arXiv 2611.02560.
- Project files: `ATTEMPTS.md`, `README.md`, `data/literature_*.md`, `data/external/openai_*.md` (for context only).

Could NOT access: `link.springer.com` and `digitalcommons.uri.edu` do not resolve from this session (they are outside
the session's allowed network domains). So the Springer abstract page of Demenkov–Kulikov–Melanich–Mihajlin and the
abstract page of Lamagna 1979 were not read. Originals of Lamagna–Savage 1973/74, Lamagna 1979, Hiltgen 1992,
Chashkin 1994, Red'kin 1973/1981, Blum 1984, Blum–Seysen 1984, Galbiati–Fischer 1981, Uhlig 1974/1992,
Pippenger–Valiant 1976, Valiant 1976/77, Li–Yang 2022, Golovnev–Kulikov 2016 were not read either. Where I quote
them it is through the secondary source named.

---

## 0. Bottom line

1. **I found no published technique that gives more than about 3 gates per input bit plus 1 per output for a
   multi-output function in B2.** Every published B2 multi-output bound I could verify is "single-output bound +
   (number of outputs − 1)" (Lamagna–Savage) or a 2-per-variable elimination with output bookkeeping
   (Hirsch–Nikolenko, Red'kin, Chashkin). Your 2nw + n − 3, 4w (two keys) and 7w − 1 (three keys) are of this type
   and are at the published frontier.
2. **A key step growing like w·log n is a superlinear lower bound** (n·w·log n gates on n·w inputs). No such
   unconditional bound is known for any explicit function in an unrestricted Boolean circuit model, single- or
   multi-output, linear maps included ([GKW] §1, VERIFIED). The only arguments that produce the log n factor
   (monotone path elimination, shifting graphs, indivisible/routing models, network-coding-conditional bounds) all
   use an assumption that B2 circuits violate. See §4. A realistic target is a constant a.
3. **What you actually need is small.** The README says the checker costs 4w − 2 per key and 4(n − 1) per bit, so
   the key step has to reach 4w − 2 (plus anything), not 7w·log n.
4. **The masking obstruction has a standard cure in the literature: substitute a function, not a constant** (Paul
   1977, Stockmeyer 1977, Blum 1984, Demenkov–Kulikov 2011, FGHK 2016). Your FUNCSUB data already show it works
   numerically (7 to 17.5 classes per variable on the masked families). What was missing is a **closed class**. Two
   closed classes are proposed in §3.5 (OWN): (a) *isolation*, which makes all low bits of one key irrelevant so
   that Paul's "replace an irrelevant variable by any function" applies; (b) a *complementary pair on one column*,
   the w-bit analogue of Stockmeyer's (h, ¬h) substitution, closed up to a reparametrisation of two keys.
5. **Any step lemma must be stated for cone-reduced (or optimal) families.** [GHKK]-style padding and your own
   "doubling" counterexamples show that family-level inequalities fail on padded families. All published
   elimination proofs take an optimal circuit, and only need the residual circuit to *contain* a circuit for the
   restricted function.

---

## 1. Multi-output lower bounds in B2 / U2 beyond the single-output barrier

### 1.1 Lamagna–Savage: "+ (m − 1)" (the only general multi-output tool)
- **Statement** ([HN08] Proposition 1, attributed to Lamagna–Savage 1973 (Brown tech report "On the logical
  complexity of symmetric switching functions in monotone and complete bases") and Savage 1976, and to Hiltgen 1992
  Thms 3–4; VERIFIED in [HN08]; the same inequality is formula (8) of [S26], VERIFIED):
  1. If f : B^n → B depends non-idly on all n variables, then C(f) ≥ n − 1.
  2. If f = (f^(1), …, f^(m)) has pairwise different components and C(f^(i)) ≥ c ≥ 1 for all i, then
     C(f) ≥ c + m − 1.
- **Proof of 2** ([HN08], VERIFIED): the first c − 1 gates in topological order compute functions of complexity
  ≤ c − 1, so none of them is an output; each output needs its own later gate.
- **Measure:** plain gate count. **Per-input / per-output:** whatever the weakest output gives, plus 1 per output.
- **OWN sharpening (trivial, not found in print):** sort the outputs by complexity c_1 ≤ … ≤ c_m. Then
  C(f) ≥ max_i (c_i + m − i). For the sorter with column-j outputs of complexity ≥ 2n(j+1) − 3 this is maximised at
  the last column and gives 2nw + n − 4, one below your 2nw + n − 3. So the Lamagna–Savage route is exhausted.
- **Application to the key step:** none directly. It is bookkeeping for output gates and is what your T2
  disjointness argument already does. **Block:** it never adds more than 1 per output.

### 1.2 Hirsch–Nikolenko gate elimination for linear multi-output maps (feebly secure primitives)
- **Lemma 3 of [HN08]** (VERIFIED, quoted): let t, u ≥ 1 and χ : B^v → B^n be linear with matrix X over GF(2) such
  that (i) all columns of X are different, (ii) every row has at least u nonzero entries, (iii) after removing any
  t columns the matrix still has a row with at least two nonzero entries. Then C(χ) ≥ u + t, and no circuit with
  fewer gates computes χ on more than 1/2 of the inputs.
- **Counting** (VERIFIED): take the topologically first gate g with input variables x, y. Three cases: some input
  feeds another gate (fix it: 2 gates); g non-linear and both inputs have fan-out 1 (fix x to the blocking value: g
  and its successors, 2 gates); g linear and both inputs fan-out 1 (impossible: X would have two equal columns).
  While every row has ≥ 2 variables no variable or first gate can be an output, so 2 gates per variable for the
  first u − 1 variables ("good"), then 1 gate per variable for the next t + 1 − (u − 1) ("bad"). Total u + t.
- **Lemmas 4, 5** (VERIFIED): for block-diagonal X = diag(X_1, …, X_m), C ≥ Σ_j (u_j + t_j) − m + 1. This is a
  **direct-sum theorem proved by elimination**. It works because the argument only ever looks at one top gate and
  its two variables, which come from at most two blocks.
- **Lemma 6** (VERIFIED): for Hiltgen's matrices, C(A⁻¹) ≥ 3n/2 − 2 and C((A⁻¹ A⁻²)) ≥ 13n/4 − 5 on 2n inputs.
  That is about 1.6 gates per input bit. **Measure:** plain gates.
- **Results:** Hiltgen (AsiaCrypt 1992) gets inversion/evaluation ratio approaching 2 using only Lamagna–Savage
  (VERIFIED-2ND, [HN08] abstract and §4). [HN08] Theorem 2: a trapdoor candidate with "order of security" 25/22
  (VERIFIED). Later: Davydow–Nikolenko, "Gate elimination for linear functions and new feebly secure constructions",
  CSR 2011, LNCS 6651, 148–161, reported as 5/4 (UNVERIFIED, snippet only); Hirsch–Melanich–Nikolenko, "Feebly
  secure cryptographic primitives", Zap. Nauchn. Sem. POMI 399 (2012) 32–64 = J. Math. Sci. 188 (2013) 17–34, a
  linear and a "better" nonlinear construction (VERIFIED-2ND for existence; constants UNVERIFIED).
- **Application to the key step:** the "good/bad variable" induction is the same shape as yours (2 per bit while
  the function is still rich, 1 afterwards). The reusable piece is Lemma 4/5: additivity over independent blocks.
  A split top-layer pattern leaves two sorters on disjoint variables; a family-level additivity lemma would let you
  recurse on both halves. **Block:** additivity alone gives T(n, w) ≥ T(m, w−1) + T(n−m, w−1) + L(n), which solves
  to about c·n·min(w, log n). It cannot beat the linear recursion when w ≥ log n (the coordinator note in
  `ATTEMPTS.md` says the same). Also the "two equal columns" contradiction is exactly what an XOR mask evades when
  the partner is a gate rather than a variable.

### 1.3 Chashkin 1994: counting gates of fan-out ≥ 2 (not elimination)
- A. V. Chashkin, "On the complexity of Boolean matrices, graphs and their corresponding Boolean functions",
  Discrete Math. Appl. 4(3) (1994) 229–257.
- [GKW] §1 (VERIFIED-2ND): for explicit matrices the strongest known lower bound for **linear circuits** is
  3n − o(n); the proof "is not based on gate elimination": every circuit for the Hamming parity-check matrix H
  (log n × n) has n − o(n) gates of out-degree ≥ 2, giving 2n − o(n); padding H to n × n adds n − o(n). For
  log n ≤ m < o(n²) outputs the bound is 2n + m − o(n).
- [S26] (VERIFIED-2ND): C(ENC_n) = 2(n − ⌈log n⌉ − 1) exactly over the full binary basis, lower bound by Chashkin;
  the partial version ENC*_n (defined only on weight-1 inputs) still needs 2n − Θ(log n).
- **Measure:** number of gates plus number of gates with fan-out ≥ 2 (edge counting: 2·gates = Σ out-degrees).
  Blum's 3n proof uses the same count in its second phase ([GHKK] §2, VERIFIED-2ND).
- **Application:** an alternative to elimination that masking does not directly defeat. A masked variable has
  fan-out 1, but then the dependence on it must branch later: bit j of key k influences at least (n+1)(w − j)
  outputs, so the gates depending on it must contain branching worth that many sinks. **Block:** the branching of
  different variables overlaps, and one tree of n·w fan-out gates serves all variables, so the count is linear with
  constant 1 per output. Chashkin's gain comes from a code-distance property of H (any few columns are independent),
  which has no obvious analogue for sorters. Possibly useful for one extra n·w term, not for a factor.

### 1.4 Demenkov–Kulikov–Melanich–Mihajlin 2015 (U2 only)
- "New lower bounds on circuit size of multi-output functions", Theory Comput. Syst. 56(4) (2015) 630–642.
- From the abstract as shown in search snippets (UNVERIFIED beyond that; Springer not reachable): over
  U2 = B2 ∖ {⊕, ≡}: C_U2(f) ≥ 5n − o(n) for a linear f ∈ B_{n−1, log n}, and C_U2(f) ≥ 7n − o(n) for some
  f ∈ B_{n,n}. The 5n bound comes from a general theorem about matrices with distinct nonzero columns into which a
  5n-hard single-output function is plugged.
- **Per-input count:** 7 per input in U2 for an n-output function. In U2 an XOR costs 3 gates, so this does not
  transfer to B2. **Application:** for a U2 version of the project (sorter vs checker over De Morgan gates) this is
  the model to copy; masking is not available to the adversary in U2 at unit cost.

### 1.5 Exact multi-output results (Red'kin, Blum–Seysen, Sattler)
- Red'kin, "On the minimal implementation of a binary adder", Problemy Kibernetiki 38 (1981) 181–216:
  C(ADD_n) = 5n − 3 over B2 (VERIFIED-2ND, [S26]; [Sav] chapter notes say Red'kin "used the gate-elimination method
  to show that the size of the ripple-adder circuit cannot be improved"). That is 2.5 gates per input bit with n + 1
  outputs: **the best per-input constant I found for a natural multi-output function in B2.**
- [Sav] notes (VERIFIED): Red'kin obtained lower bounds "with coefficients as high as 7" for certain functions over
  the bases {∧, ¬} and {∨, ¬} (restricted bases, not B2).
- Blum–Seysen, "Characterization of all optimal networks for a simultaneous computation of AND and NOR", Acta
  Informatica 21 (1984) 171–181: over all 16 operators the optimal networks are exactly the disjoint unions of an
  optimal AND network and an optimal NOR network (VERIFIED-2ND, bibliographic abstracts). A rare **exact
  no-sharing theorem** for two outputs on the same variables.
- [W87] §5.1 (VERIFIED): "Even simple functions may have a large number of structurally different optimal
  circuits (see Sattler (81) and Blum and Seysen (84))".
- **Application:** Red'kin's adder proof is the closest published model for "per bit layer, c gates, with carries
  shared between layers". I could not read it (Russian, not online). If someone can obtain it, the question is how
  it rules out XOR-masked carries; the adder has the same carry-chain structure as CMP_w and the two-key sorter.

### 1.6 Single-output records and what measures they use
From [GHKK] §2 table (VERIFIED):

| Bound | Class | Measure | Substitutions |
|---|---|---|---|
| 2n (Schnorr) | Q^n_{2,3} | gates | x_i ← c |
| 2.5n (Stockmeyer) | symmetric | gates | x_i ← c; {x_i ← f, x_j ← f ⊕ 1} |
| 3n (Blum) | artificial (universal) | gates | arbitrary x_i ← f |
| 3n (Demenkov–Kulikov) | affine dispersers | gates + inputs | affine |
| 3.01n (FGHK) | affine dispersers | gates + α·inputs + … | quadratic |
| 3.1n (Golovnev–Kulikov; Li–Yang STOC 2022) | quadratic dispersers / affine dispersers | gates + α·inputs | quadratic |

- Golovnev–Kulikov, "Weighted gate elimination: Boolean dispersers for quadratic varieties resist 3.11n", ITCS
  2016: 3.1n for (non-explicit) quadratic dispersers ([GHKK], [FGHK] open questions; VERIFIED-2ND). Li–Yang 3.1n − o(n)
  for affine dispersers, STOC 2022 (VERIFIED-2ND via [CDJ26a] abstract). The earlier project note records a 2026
  preprint (Mishra–Santhanam, ECCC TR26-260) at 3.5n or 4n; I did not re-read it.
- **Consequence for the target (OWN):** "sorter > checker ≈ 4(n−1)w" asks for about 4 gates per input bit. With
  n·w outputs, "3 per input bit + 1 per output" suffices. So the target is: a Stockmeyer/Blum-quality
  3-per-variable elimination on the sorter, combined with your output bookkeeping. That is at the level of the
  single-output record but not beyond it, because the outputs contribute a full unit per input bit.

---

## 2. Comparators, two-key sorters, merging, selection, one-bit sorting

Mostly unchanged from `literature_sorting_bounds.md` §1–3. Re-verified or new in this session:

- **CMP_w:** B2 lower bound 2w − 1 and U2 lower bound 4w − 3 ([W87] Ch. 5 Exercise 14, VERIFIED again: "The
  B2-complexity of f^≥_n is at least 2n − 1, its U2-complexity is at least 4n − 3"). Upper bound 4w − 3 ([S26],
  VERIFIED). [S26] Table 1 has "—" in the lower-bound column for CMP_n and MAX_n (VERIFIED).
- **MAX_w ≤ 6w − 3; MIN and MAX together ≤ 7w − 3** ([S26], VERIFIED). **No published lower bound for MIN/MAX of
  two w-bit integers above 2w-type bounds was found; in particular nothing above 4w.** Your 4w (two keys) is the
  best I know of.
- **One-bit sorting:** SORT_n ≥ 3n − 6 ([S26]: Kloss–Malyshev 2n − 3 for middle components plus (8)), upper bound
  6.5n + O(√n) ([S26], VERIFIED). Stockmeyer T^n_k ≥ 2n + min{k − 2, n − k − 1} − 3 ([W87] Cor. 4.1, VERIFIED;
  [S26] prints 2n + min{k, n−k} − 5).
- **Selection / multi-selection:** SEL^k_n has linear size for k ≤ n / log³ n (Holmgren–Rothblum, CCC 2024; [S26],
  VERIFIED-2ND). SEL²_n ≤ 3n + O(n^{2/3}) by Uhlig's method ([S26], VERIFIED): two multiplexers share work. This is a
  warning for any "each key must be routed separately" intuition: **routing k payload bits out of n by Boolean
  circuits costs O(n) in total, not k·n**, because XOR-coding shares the work.
- **Monotone:** sorting n⌈log n⌉-type bound ([Sav] Thm 9.6.1, VERIFIED, see §4.1); merging Ω(n log n)
  (Pippenger–Valiant, Lamagna; [Sav] notes, VERIFIED-2ND); majority 3.5n (Dunne), one-output 4n (Tiekenheinrich)
  ([Sav] notes, VERIFIED-2ND).
- **Median / "exactly-k":** nothing beyond Stockmeyer's 2.5n-type bounds found.

**Application to the key step:** none of these gives a per-key constant. The useful facts are negative: (i) the
published comparator bound in B2 is 2w − 1, so a key step of 4w − 2 is already a new comparator-strength result;
(ii) multi-selection is linear, so payload-routing arguments cannot give log n in B2.

---

## 3. Measures and substitutions that are robust to masking

### 3.1 What the literature does about a variable read only by an XOR gate
Five cures appear (all VERIFIED in the sources named):
1. **Functional substitution for an irrelevant variable** (Paul 1977; [Sav] Thm 9.3.3 case (c)): if x_i has fan-out
   1 into G = x_i ⊕ g ⊕ c and, on the remaining promise set, the target does not depend on x_i, replace x_i by g.
   G becomes constant; G and a successor die. 2 per variable, class F_s (agreeing with the target on a promise set).
2. **Complementary pair** (Stockmeyer 1977; [GHKK] §2): x_i ← f, x_j ← f ⊕ 1 for an arbitrary f not depending on
   x_i, x_j. Valid when the class is closed under "x_i + x_j = 1". 5 gates per 2 variables.
3. **Universality** (Blum 1984; [GHKK] §2): the hard function is built so that any x_i ← f keeps it in the class;
   if some substitution kills 3, do it; otherwise count gates of out-degree ≥ 2.
4. **Affine renaming + measure gates + inputs** (Demenkov–Kulikov 2011; [GHKK] §2): take the topologically first
   non-linear gate; its inputs are affine forms; make one constant by an affine substitution. μ drops by 4 per
   step, hence gates ≥ 3n − o(n). XOR masks vanish because the whole XOR layer is an affine form. [GHKK] §4 notes
   (Vadhan–Williams) that gates + inputs ≥ 4(n − o(n)) is tight for inner product, so this measure stops at 3n.
5. **Amortised potentials with bottleneck counters** ([FGHK] §3.2–3.5): μ = g + α_Q·q + α_T·t + α_I·i with
   g gates, q quadratic substitutions, t **troubled gates** (an AND-type gate of fan-out 1 whose two inputs are
   variables of fan-out exactly 2), i influential inputs; α_T = 1/43, α_Q = 65/43, α_I = 6 2/43; every step lowers μ
   by δ = 9 3/43; removing a gate by normalisation creates at most 4 troubled gates, so each removed gate is worth
   β = 1 − 4α_T = 39/43. XOR parts are handled as **fair cyclic xor-circuits** so that an affine substitution can be
   implemented by rewiring without adding gates (xor-reconstruction, their Lemma 2). [FGHK] §1 cites the precedents:
   Zwick 1991 (gates minus inputs of out-degree 1), Lachish–Raz, Iwama–Morizumi, Kojevnikov–Kulikov (different
   weights for linear and non-linear gates). [GHKK] §1: "either a substitution that eliminates 3 gates or a pair of
   consecutive substitutions, the first eliminating 2 and the next 4".

### 3.2 Limits ([GHKK], VERIFIED)
- Theorem 1: for a subadditive measure μ, any f, a weakly m-stable gadget g and h = f ∘ g, every m-substitution ρ
  (variables replaced by arbitrary functions) satisfies μ(h) − μ(h|ρ) ≤ m·μ(g). Proof: repair the m damaged gadgets
  with m fresh copies of g.
- Lemma 1: with g = MAJ_{2m+1}, gates(f) − gates(f|ρ) ≤ 4.5(2m + 1)m. Corollary 3: a 1-stable 5-input gadget with
  11 gates; with measure gates + α·inputs and 1-substitutions the gain per step is ≤ 11 + α. [GKW] summarises this
  as "gate elimination is inherently limited to proving lower bounds of less than 5n" (VERIFIED as their wording; the
  precise statements are the ones above).
- §5 open directions: the barrier applies to proofs "that do not use specific properties of the functions while
  analysing how their circuits degrade"; local measures that count patterns may escape subadditivity; descending to
  varieties other than substitutions (e.g. xy = zt) is not covered.
- **OWN reading for the key step:** (i) the repair inequality is a sanity test: C(SORT(n+1,w)) − C(SORT(n,w)) ≤
  C(INSERT(n,w)) = O(n·w), so the key step is not bounded by a constant times w by this argument, and nothing here
  forbids a > 4. (ii) The same repair idea explains your padded-family counterexamples: a family-level step lemma
  has to fail whenever junk can be added at no loss. State step lemmas for cone-reduced families.

### 3.3 Circuit normal forms ([CDJ26a], VERIFIED)
- Circuit simplification is a convergent term-graph rewriting system over the De Morgan basis and over {∧, ⊕, ¬}
  (their Theorem 13), and **is not confluent over U2 or B2, even restricted to optimal circuits** (Observation 16),
  because absorbed negations can be pushed up or down. They suggest formalising in {∧, ⊕, ¬}.
- **Application:** if the "semantic" count is formalised as "normal form after restriction", do it over {∧, ⊕, ¬}
  with free negations (your classes modulo complement already do this), so that the normal form is unique and the
  count is well defined. **Block:** convergence gives uniqueness of the simplified circuit, not a lower bound on how
  much it shrinks.

### 3.4 Branching on an internal gate ([GKW] §1.3, §4.2, VERIFIED)
- Lemma 1.3 and Theorem 4.4: pick an internal gate G and consider the two sub-domains {G = 0}, {G = 1}. On each, G
  and its successors disappear; if G is AND-type, one value forces both inputs. This turns a circuit of size s into
  an OR of 2^{s/3.9} 16-CNFs. "Since in this approach we can branch on internal gates (inside the circuit), we can
  avoid a massive case analysis."
- **Application:** a mask m is an internal wire. Restricting to the affine domain {m = c} makes x ⊕ m equal to
  x ⊕ c. This is cure 4 above seen as a domain restriction. **Block:** the domain is no longer a cube, so "contains
  a sorter of fewer keys" has to be re-defined on affine sub-domains (see 3.5(c)).

### 3.5 Closed classes for functional substitutions on sorters (OWN; none of this is published)
Your FUNCSUB experiment found that x := h ⊕ c kills many classes on masked families but leaves no closed class.
Three ways to get one:

**(a) Isolation, then Paul.** Fix the top bit of key k to 0 and the top bits of all other keys to 1 (a split
top-layer pattern). Then key k is the minimum whatever its low bits are. Outputs of ranks 1..n restricted to low
bits are the sorter of the other n keys on w − 1 bits, and they **do not depend on the low bits of key k at all**.
So for arbitrary functions h_j of the remaining variables, x_{k,j} := h_j keeps "contains SORT(n, w−1)". This is
Paul's situation exactly (top column = address, low bits of key k = data that became irrelevant). Legal moves on an
irrelevant variable x:
- x read by G = x ⊕ g: substitute x := g (Paul) — or, better, **re-parametrise**: u := x ⊕ g is again a free
  variable on which no needed output depends, so G is removed *without consuming the variable* (this is the "cut"
  lead in `ATTEMPTS.md`, and it is sound here because of irrelevance). Every gate of an XOR chain hanging off x dies.
- x (or u) read by AND-type gates: set it to the blocking constant; each such gate and its successors die
  (≥ 2 per gate when the gate is not itself needed).
- [FGHK] Proposition 2 gives the soundness condition for x := g: g must not be reachable from x.
What the step must deliver (OWN arithmetic from the README's checker (n−1)(4w−3) + (n−2)): the peel
(n, w) → (n−1, w−1) must lose at least 4w + 4n − 10 classes to keep pace with the checker, i.e. a key step 4w − 2
plus a layer step 4(n − 2). For (3,8): N ≥ N(2,7) + P with N(2,7) ≥ 28 proved, checker 59, so P ≥ 32 is needed.
**Blocks:** (i) the split-layer loss is unproved (your width step is for uniform patterns); (ii) the "thin" case —
x read once by an AND-type gate with one successor — gives only 2, as in Paul; (iii) in natural networks almost all
the loss happens at the split itself (the comparators touching key k become constant) and the low bits of key k are
then read by junk only, so the proof has to count junk leaving the cone, which is exactly the semantic count.

**(b) Complementary pair on one column (w-bit Stockmeyer).** Substitute the top bits of two keys k, k′ by (h, ¬h)
for any function h that does not depend on the bits of k, k′. Then one of them has top bit 0 and the other 1. Let
lo = (the low bits of whichever has top bit 0), hi = the other. For each setting of the remaining variables
(k_low, k′_low) ↦ (lo, hi) is a bijection (identity or swap). The outputs equal the sorter applied to the other
keys together with (0, lo) and (1, hi). So the restricted family contains "SORT(n+1, w) with two top bits fixed to
0 and 1" **up to a reparametrisation of two keys** (the device of Mishra–Santhanam as described in the earlier
note). The top column behaves exactly as in Stockmeyer: T_1 ≡ 1, T_{n+1} ≡ 0, T_k ↦ T_{k−1}. This substitution can
kill a gate top_k ⊕ m by choosing h := m ⊕ c, even when m depends on other keys. **Blocks:** two variables are
spent per step and Stockmeyer only gets 5 per pair; the induction class has to be closed under "sorter composed
with data-dependent swaps of two keys", which needs a careful definition; m must not depend on k, k′ except through
top_k ⊕ top_{k′} (Stockmeyer's chain-rebuilding handles this for symmetric functions).

**(c) Affine sub-domains.** Define the class as "families whose restriction to an affine subspace of codimension ≤ d
contains a sorter", with bound B(n, w) − c·d, and run Demenkov–Kulikov. Sorters of w-bit keys are not constant on
subspaces such as {a_1 = ¬a_2} (unlike thresholds), but I have no closed form of which affine constraints keep a
sorter. Low priority.

### 3.6 A potential for the key step (suggestion, OWN)
Model on [FGHK]: Φ = N + α·(number of relevant variables) + β·(number of masked readers), where a *masked reader*
is the analogue of a troubled gate: a class x ⊕ m that is the only reader of the variable x, with m not a variable.
Prove "every menu item lowers Φ by ≥ δ" where the menu contains constants on a key, layer items, and the functional
items of 3.5. A constant fixing that only achieves 2 per bit turns masked readers into junk (β is released), and a
functional item collects it. **Block:** [FGHK] needs "at most 4 new troubled gates per removed gate"; the analogue
(how many new masked readers a collapse can create) is unknown for class families.

---

## 4. Subfunction counting, mass production, and where an n·log n could come from

### 4.1 The one clean log n argument: monotone path elimination
- **[Sav] Theorem 9.6.1** (VERIFIED; due to Lamagna–Savage 1974, "patterned after Van Voorhis" for comparator
  networks): the monotone circuit size of binary sorting satisfies C_mon(f_sort^(n)) ≥ C_mon(f_sort^(n−1)) + ⌈log₂ n⌉,
  hence n⌈log₂ n⌉ − 2^{⌈log₂ n⌉}-type lower bound (the ceilings are lost in my text extraction), and O(n log n) by AKS.
- **Proof** (VERIFIED): with all other inputs 0, every gate computes 0, 1 or x_i and τ_1 = x_i, so there is a path
  from x_i to τ_1 on which every gate computes x_i. The shortest paths from the n inputs to τ_1 form a binary tree,
  so **some input x_r has distance ≥ ⌈log₂ n⌉**. Set x_r = 1: by monotonicity all gates on its path are constant 1
  whatever the other inputs do. The rest computes f_sort^(n−1).
- Lamagna, "The complexity of monotone networks for certain bilinear forms, routing problems, sorting, and
  merging", IEEE Trans. Comput. C-28(10) (1979) 773–782, and Pippenger–Valiant give Ω(n log n) for monotone merging
  ([Sav] notes, VERIFIED-2ND). [W87] Thm 10.2.2 (Galbiati–Fischer 1981), VERIFIED: C_m(f × g) = C_m(f) + C_m(g).
- **Why it gives log n:** (1) the adversary cannot hide which input is far from the output — a Kraft/tree argument
  picks it; (2) monotonicity turns "the output is forced" into "every gate on the path is forced".
- **Application to the key step:** step (1) transfers and answers the *designated key* problem: for each bit level j
  the shortest-path tree from the n + 1 variables x_{·,j} to the MIN (or MAX) output of column j has Σ_k depth ≥
  (n+1)·log₂(n+1), so some key has total depth ≥ w·log₂(n+1) over all levels (OWN, immediate from Kraft). Step (2)
  **fails in B2**: fixing key k to 0^w makes MIN constant, but a path gate x ⊕ h just becomes h. Only the gates that
  read key k directly degenerate (your touch lemma). To use path length one would have to show that path gates are
  *exclusive* to the dying outputs, which is false in general (they are shared with other ranks). **Verdict:** use
  the tree argument only to choose the key adaptively; do not expect the log n factor from it.

### 4.2 Graph-theoretic arguments
- [W87] §5.1 (VERIFIED): "The hope to prove nonlinear lower bounds by graph theoretical arguments only (described
  e.g. by Valiant (76 a)) has been destroyed. Though it is astonishing, graphs like superconcentrators may have
  linear size (Bassalygo, Gabber–Galil, Margulis, Pippenger)."
- Pippenger–Valiant, "Shifting graphs and their applications", JACM 23 (1976) 423–432: graphs that realise every
  cyclic shift by vertex-disjoint paths *respecting the pairing* i ↦ i + a need Ω(n log n) edges (VERIFIED-2ND,
  earlier project note; abstract only).
- [GKW] §1.1 (VERIFIED): Valiant 1977 depth reduction and rigidity give superlinear bounds only for log-depth
  (linear) circuits and only from rigidity/depth-3 bounds far beyond what is known; Schnitger–Klawe show the
  graph-theoretic depth reduction is optimal, so pure graph arguments say nothing for unrestricted depth.
- **Why sorting circuits need not be shifting graphs / superconcentrators (OWN):** fix the high ⌈log n⌉ bits of the
  keys to an arbitrary permutation π. The low bits (payload) of key i must then appear at rank π(i). An
  information-theoretic cut argument gives n·w′ vertex-disjoint paths from payload inputs to payload outputs **as
  sets**, for every π — a concentrator-type property, satisfiable with O(n·w′) edges. It does not give paths that
  respect the pairing i ↦ π(i): payloads may be XOR-coded and decoded (network coding). Pairing-respecting paths are
  what the shifting-graph bound needs. This is precisely the gap that the Li–Li conjecture was meant to close, and
  `data/literature_fast_sorting.md` §4.3 records that the conjecture is reported refuted in 2026. The linear-size
  multi-selection circuit (§2) is a concrete instance of coding beating routing.

### 4.3 Subfunction counting
- Nechiporuk's method counts subfunctions on blocks of variables and applies to formulas and branching programs
  ([GHKK] §4, VERIFIED: n^{2−o(1)} for formulas, provably not beyond quadratic). I know of no version for circuit
  size of multi-output functions (UNVERIFIED, memory).
- In circuit lower bounds, subfunction counts enter only locally: Schnorr's Q_{2,3} (three subfunctions on any pair),
  "strongly two-dependent" functions of Lachish–Raz / Iwama–Morizumi (four distinct cofactors on any pair, after
  many fixings; 4.5n and 5n in U2), used in B2 by the 17/7 proof recorded in the earlier note. They force fan-out
  ≥ 2 or exclude "both variables read only by one gate".
- **Application (OWN, unchecked):** for two different keys, the pair (x_{k,j}, x_{k′,j}) should give four distinct
  cofactor *families* for the sorter whenever the other bits can separate the two keys. That excludes a top gate
  x_{k,j} ⊕ x_{k′,j} being the only reader of both. **Block:** it says nothing when the mask partner is a gate.

### 4.4 Mass production and direct sums
- [W87] Theorem 10.2.3 (Uhlig 1974, 1984), VERIFIED: C(r × f) ≤ 2^n/n + o(2^n/n) for every f ∈ B_n when
  log r = o(n / log n). So r copies of a hard function cost about as much as one: **no direct-sum theorem holds for
  B2 circuits in general.** Paul 1976 ("Realizing Boolean functions on disjoint sets of variables", TCS 2, 383–396)
  proved the same for ∨(r × f) by a different method ([W87], VERIFIED-2ND).
- Monotone direct sum holds ([W87] Thm 10.2.2). Elimination-provable direct sums exist for special classes ([HN08]
  Lemmas 4–5; Blum–Seysen).
- **Application:** warns that "n keys ⇒ n times the per-key cost" has no general justification; a key step must be
  proved by elimination on the specific function. Uhlig's savings need functions of near-maximal complexity, so
  they do not threaten linear-size bounds for sorters.

---

## 5. Explicit superlinear lower bounds in unrestricted models

- **Classical status** ([GKW] §1, [FGHK] §1, [CDJ26a] §1; all VERIFIED): no function in NP (or E^NP) is known to
  need more than about 3.1n binary gates; superlinear bounds are unknown even for linear circuits computing explicit
  linear maps (best 3n − o(n), Chashkin) and for log-depth circuits. [W87] §5.1: the elimination method "analyses
  only the top of the circuit … This leads to the prediction that nonlinear lower bounds will not be proved by the
  elimination method".
- **2026 preprints (claims as stated by the authors; I did not check proofs):** [WW26] (VERIFIED for its own
  statements) cites an OpenAI preprint "The Exponential Time Hypothesis is False" (25 Oct 2026) for an E^NP language
  needing Ω(m·√(log m)) binary gates at infinitely many lengths, and extends it to Ω(m·√(log m)/log log m) for
  unbounded AND/OR with binary XOR. These are algorithm-to-lower-bound (Williams-style) results: **infinitely
  often, asymptotic, for a diagonal-type E^NP language, with no numerical constants.** They say nothing about
  sorting.
- **The project's own audit** (`data/external/openai_effective.md` §0, read): the `manyList_full` route to a growing
  sorter/checker ratio is not effective; extracted constants would be of the order η ≤ 10^(−10^52), w0 ≥ 2^2^2^175.
- **So:** I found no explicit, numerical, superlinear lower bound for any natural function in an unrestricted
  Boolean circuit model, and none giving constants at small sizes for sorting versus verifying. Exact small-size
  results in the literature are SAT-based (Kulikov et al., earlier note §4.8) or exhaustive, as in this project.
- **Restricted models with explicit n log n for sorting:** comparator networks; monotone circuits (§4.1); the
  indivisible / selector-gate models of Lin–Shi–Xie (earlier note §4.4).

---

## 6. Fine-grained compute-versus-verify gaps with proved constants

- **Feebly one-way functions** are the only family of proved constant-factor gaps in B2 circuit size that I found.
  Hiltgen 1992: a linear permutation with C(f) = n + 1 and C(f⁻¹) = ⌊3(n−1)/2⌋, and other families with ratio
  approaching 2 ([HN08] §1, §3, §6; Massey's EUROCRYPT '96 lecture as summarised in a search result; VERIFIED-2ND).
  [HN08] Theorem 2: trapdoor candidate with C(Key) = n + 1, C(Eval), C(Inv) ≤ 11n/2 + O(1), and every adversary
  circuit with fewer than 25n/4 − (5/2)δ√n gates fails on all but a 2^{−δ√n+o(√n)} fraction of inputs; ratio 25/22
  (VERIFIED). Toy instance n = 8: evaluation 29, inversion with trapdoor 30, adversary ≥ 31 (VERIFIED).
  [HN08] §9 (VERIFIED): "it is clear that the gate elimination technique will not lift us above linear bounds".
- These are **compute f versus compute f⁻¹**, not compute versus verify, and all proofs are for linear maps, where
  the lower bound is "dense rows + many outputs" (Lamagna–Savage or Lemma 3). Verifying y = f⁻¹(x) costs
  C(f) + about 2n − 1 (apply f, compare), which is *more* than computing f⁻¹ in Hiltgen's examples (OWN remark).
- **Sorting versus checking, multiplication versus verification, matrix product versus Freivalds:** two targeted
  searches returned nothing with proved constants in B2 circuit size. For matrix product and integer multiplication
  no superlinear circuit lower bound is known at all, and the conditional ones (Afshani et al., ICALP 2019) relied on
  Li–Li (earlier note). Freivalds' check is randomised; I know of no deterministic verification circuit provably
  smaller than the best multiplication circuit (UNVERIFIED, memory).
- **So the project's separations (w = 1, 2 for all n; n = 2 for all w; cell (3,3)) appear to be the only proved
  compute-versus-verify gaps of this kind**, as far as I could find.
- **Technique transfer:** Hiltgen's gaps come from choosing f so that the upper bound for the easy side is tight
  and the hard side has dense outputs. For sort versus check the easy side (the checker) has one output and a tight
  4-per-bit structure; the hard side has n·w outputs. The gap must come from "+1 per output" on top of matching the
  checker's per-input cost, which is the 3 + 1 accounting of §1.6.

---

## Top 5 ideas to try, ranked

1. **Isolation + functional substitution on an irrelevant key (Paul 1977 / Blum 1984 pattern; §3.5(a)).** Split
   the top layer (key k gets 0, the others 1). All low bits of key k become irrelevant for the remaining sorter of
   n keys on w − 1 bits, so any substitution x_{k,j} := h and any XOR re-parametrisation u := x ⊕ g is sound. This
   gives the closed class that FUNCSUB lacked, and XOR-mask chains die for free. *Measure:* classes of the
   cone-reduced family. *Induction:* (n, w) → (n−1, w−1), needing a loss of 4w + 4n − 10 per peel. *Likely block:*
   the split-layer loss and the thin AND case (2 per variable).
2. **State every step for cone-reduced families and add a potential with a "masked reader" counter (FGHK troubled
   gates, Zwick; §3.1(5), §3.6).** Amortise: a constant fixing that kills only 2 per bit must release masked
   readers, which a later functional item collects ("2 now, 4 next"). *Block:* bounding how many new masked readers
   a collapse can create; [GHKK] shows subadditive measures alone cannot exceed a constant, so the counter must be
   local.
3. **Choose the key adaptively by the Van Voorhis / Lamagna–Savage tree argument, and prove a max-over-keys step
   (§4.1).** The adversary can mask one designated key; your data say it cannot cap all 2n extreme fixings. Kraft
   gives a key far from MIN/MAX at every level. *Induct on* max over the 2n fixings. *Block:* in B2 path gates do
   not die, so the tree only selects the key; the count still needs idea 1 or 2. No log n factor should be expected.
4. **Complementary-pair substitution on a column, closed up to reparametrisation (Stockmeyer 1977 +
   Mishra–Santhanam; §3.5(b)).** Tops of two keys := (h, ¬h) with h the mask partner. *Measure:* classes plus
   edges leaving variables, as in Stockmeyer. *Block:* two variables per step, 2.5 per variable in the original;
   the reparametrised class needs a careful definition in Lean.
5. **Typed counting that ignores XOR structure: first AND-type gate over affine forms, gates + inputs
   (Demenkov–Kulikov), or 3X + 2A with the degree bound (Kojevnikov–Kulikov); plus fan-out counting (Chashkin,
   Blum phase 2; §1.3, §3.1(4)).** *Block:* sorters are not affine dispersers, so the affine steps must stay inside
   a class of affine sub-domains that still contain a sorter (§3.5(c)), which is undefined so far; the degree bound
   gives only (n − 1)w AND-type gates.

Not recommended: looking for the w·log n factor (§4: every known source of log n uses monotonicity, indivisibility
or pairing-respecting paths), and family-level direct-sum recursions over split patterns (§1.2: they solve to
c·n·min(w, log n)).
