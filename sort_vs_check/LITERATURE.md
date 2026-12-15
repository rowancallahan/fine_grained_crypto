# Literature consulted (sort_vs_check)

This list is compiled from the project notes only (files listed under "Sources swept"); no citation was completed or corrected from outside the notes, and the status flags reflect what the notes say.
Entries flagged "cited from memory / unverified", "abstract/snippet only" or "could not access" must be checked against the primary source before being cited in any write-up.

## Conventions

**Status flags** (one per entry) and how the notes' own tags were mapped to them:

| Flag | Used when the notes say |
|---|---|
| read (full text) | the primary text, or named parts of it, was read (notes' tags VERIFIED / VERIFIED-FROM-SOURCE / "read in full"). Partial reads are marked "parts:" in the detail column. |
| abstract/snippet only | only an abstract, abstract page, search snippet or bibliographic record was seen. |
| cited from memory / unverified | the notes tag it UNVERIFIED / "memory" / "not checked", or the work is quoted only through another source that was read (notes' tags VERIFIED-2ND / SECONDARY) and no access attempt on the original is recorded. |
| could not access | the notes list the original as not accessible, blocked, or unread for lack of access. A secondary source may still have been read; it is named in the detail column. |

Where two notes disagree about the same item, the flag follows the note that records the more specific reading, and the disagreement is stated in the detail column.
"not recorded" means the field is absent from the notes. Wording such as titles, venues, page numbers and identifiers is copied as written in the notes, including transliteration variants.

**File abbreviations** (paths relative to `sort_vs_check/`):

| Abbr. | File |
|---|---|
| ATT | `ATTEMPTS.md` |
| README | `README.md` |
| PORT | `OAI_PORT_CHANGES.md` |
| LC | `data/literature_comparison.md` |
| LSB | `data/literature_sorting_bounds.md` |
| LFS | `data/literature_fast_sorting.md` |
| KL | `data/external/keystep_literature.md` |
| RS | `data/external/russian_school.md` |
| TD | `data/external/topdown.md` |
| SUC | `data/external/sort_upper_ceiling.md` |
| LKR | `data/external/long_key_regime.md` |
| TM | `data/external/technique_map.md` |
| OAIx | `data/external/openai_{backwards,distinct,effective,explicit,techniques}.md`, `data/external/explicit_ratio.md` |

**Sources swept:** `data/external/*.md`, `data/literature_*.md`, all other `data/**/*.md` (pattern search), `ATTEMPTS.md`, `README.md`, `OAI_PORT_CHANGES.md`, `OAI/NOTICE`, `OAIMin/TRIM.md`, `lakefile.toml`, `lake-manifest.json`, `../external_openai/README.md`.
Branches `origin/lead/k2-column`, `origin/lead/k8-column`, `origin/lead/two-key`, `origin/lead/machine-motif` were compared with `main` by `git diff`: their `.md` files are subsets of those on `main`, and the few added lines (README status lines, `data/fam14/MANIFEST.md`, `data/machine/perkey_scope.md`) contain no bibliographic references. No entry below comes only from a branch.

---

## 1. Circuit lower bounds, general

### 1a. Books, surveys of technique, gate elimination

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 1.1 | I. Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner 1987 (free "blue book" PDF, Jukna's mirror; also given as eccc.weizmann.ac.il/resources/pdf/cobf.pdf) | Source of the proofs of Schnorr, Paul, Stockmeyer, Blum; Ch. 5 Exercise 14 (CMP lower bounds 2n−1 in B2, 4n−3 in U2); monotone sorting bound | read (full text) | parts: Ch. 5.1–5.5, Ch. 5 exercises, Ch. 6.3–6.4 (parts), Ch. 3.4, §6.6, §6.8, §10.2 (LSB, KL). LC records it could not open the PDF in its session; ATT (Dec 14) lists it as unread | LSB, KL, LC, TD, ATT |
| 1.2 | J. E. Savage, *Models of Computation* (1998), Chapter 9 | Monotone sorting path argument (Thm 9.6.1), Paul case (c), chapter notes on Red'kin | read (full text) | parts: §9.3, §9.6.1–9.6.2, chapter notes (KL). LC: "Not verified" | KL, LC, RS |
| 1.3 | Schnorr 1974 (title and venue not recorded) | C_U2(parity_n) = 3(n−1); class Q^n_{2,3}, 2n−3; basis of project technique T1 | could not access | original listed as not accessible (LSB); proofs read in Wegener Thm 5.2.1, 5.3.1 and sketch in Carmosino–Dang–Jackman | LSB, LC, RS, KL, ATT |
| 1.4 | Schnorr 1989 (title and venue not recorded) | Lemma: any B2 circuit for f has ≥ deg(f) − 1 AND-type gates | cited from memory / unverified | quoted via Kojevnikov–Kulikov Lemma 1 and Yianni–Allahyar Lemma 5.4; original not recorded as opened | LSB, `data/keyfix/LEMMAK_DEG.md`, `data/keyfix/PHIK2_PROOF.md` |
| 1.5 | Paul 1977 (title and venue not recorded; ATT writes "Paul 1975" in one place) | MUX / storage access ≥ 2n−2; functional substitution for an irrelevant variable | could not access | original listed as not accessible (LSB); proof read in Wegener Thm 5.2.2 and Savage Thm 9.3.3 | LSB, KL, RS, ATT, `data/keyfix/ISOLATION.md` |
| 1.6 | Paul 1976, "Realizing Boolean functions on disjoint sets of variables", TCS 2, 383–396 | No direct-sum theorem for B2 circuits | cited from memory / unverified | VERIFIED-2ND via Wegener | KL |
| 1.7 | Stockmeyer 1977, *Math. Systems Theory* 10, 323–336 (title not recorded) | Threshold / symmetric-function bound 2n + min{k−2, n−k−1} − 3; pair substitution | could not access | original listed as not accessible (LSB); proof read in Wegener §5.4. RS notes the Sergeev survey prints the bound in two inconsistent forms | LSB, KL, RS, LFS, ATT |
| 1.8 | Blum 1984 (title and venue not recorded) | 3n − o(n) / 3n − 3 bound; universality substitution | could not access | KL lists the original as not read; proof read in Wegener Thm 5.5.1; LC: snippet only | LSB, KL, LC |
| 1.9 | B. M. Kloss, V. A. Malyshev, "Otsenki slozhnosti nekotorykh klassov funktsii", *Vestnik Mosk. Univ. Ser. 1* 1965 (4), 44–51 | 2n−3 per middle component of SORT_n, hence published SORT_n ≥ 3n−6 | could not access | quoted via Sergeev survey and Wegener §5.2; "Original NOT accessed" | LSB, RS, LC, LFS, ATT |
| 1.10 | Lamagna and Savage 1973, "On the logical complexity of symmetric switching functions in monotone and complete bases", Brown Univ. tech report | Multi-output bound C(f_1..f_k) ≥ min C(f_i) + k − 1 | could not access | quoted via Sergeev eq. (8) and Hirsch–Nikolenko Prop. 1 | LSB, KL, LC, RS, ATT |
| 1.11 | Savage 1976 (title and venue not recorded) | Co-attribution of the "+ (m − 1)" multi-output bound | cited from memory / unverified | attribution inside Hirsch–Nikolenko Prop. 1 | KL |
| 1.12 | Lamagna and Savage, "Combinational complexity of some monotone functions", 15th SWAT (1974), pp. 140–144 | Monotone Ω(n log n) for binary sorting | abstract/snippet only | search snippets (LFS); proof read in Savage Thm 9.6.1 (KL) | LFS, KL |
| 1.13 | Lamagna 1979, "The complexity of monotone networks for certain bilinear forms, routing problems, sorting, and merging", IEEE Trans. Comput. C-28(10):773–782 | Monotone Ω(n log n) for sorting and merging | abstract/snippet only | search snippets; citation confirmed as ref. [11] in Kahale et al.; abstract page not reachable (KL) | LFS, KL, LSB |
| 1.14 | Zwick 1991, "A 4n lower bound on the combinational complexity of certain symmetric Boolean functions over the basis of unate dyadic Boolean functions", SIAM J. Comput. 20(3), 499–505, doi 10.1137/0220032 | 4n − O(1) over U2 for certain symmetric functions; precedent for weighted measures | abstract/snippet only | LC: "from abstract, secondary"; LSB lists it as not accessible, quoted via Kojevnikov–Kulikov and Mishra–Santhanam | LC, LSB, KL, TD |
| 1.15 | Lachish–Raz 2001 (title and venue not recorded) | 4.5n − o(n) in U2 for mixed functions; strong two-dependence | could not access | VERIFIED-2ND via Mishra–Santhanam, Kojevnikov–Kulikov | LSB, KL, TD |
| 1.16 | Iwama–Morizumi 2002 (title and venue not recorded) | 5n − o(n) in U2 for (n−o(n))-mixed functions | could not access | VERIFIED-2ND (LSB); TD: search snippet, "paper not read here" | LSB, KL, TD, RS |
| 1.17 | Amano–Tarui (year, title, venue not recorded) | A mixed function with 5n + o(n) upper bound in U2 | cited from memory / unverified | VERIFIED-2ND via Mishra–Santhanam (LSB); TD: no full text read | LSB, TD |
| 1.18 | Demenkov–Kulikov 2011 (title and venue not recorded) | 3n − o(n) for affine dispersers; measure gates + inputs, affine substitutions | could not access | proof sketch read in Carmosino–Dang–Jackman and Mishra–Santhanam | LSB, KL, ATT |
| 1.19 | Find, Golovnev, Hirsch, Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", FOCS 2016; ECCC TR15-166 (LSB also writes "2016/2023") | (3 + 1/86)n bound; troubled-gate potential; cyclic xor-circuits | read (full text) | parts: intro, §2, §3.1–3.5 sketch and part of the full proof (KL). LSB lists it as not accessible; LFS and LC cite it from memory / snippets | KL, LSB, LFS, LC, SUC, ATT |
| 1.20 | Golovnev, Kulikov, "Weighted gate elimination: Boolean dispersers for quadratic varieties resist 3.11n", ITCS 2016 | 3.1n for quadratic dispersers | could not access | VERIFIED-2ND via GHKK and FGHK | KL, LSB |
| 1.21 | Golovnev, Hirsch, Knop, Kulikov, "On the limits of gate elimination", MFCS 2016; JCSS 96 (2018) 107–119; ECCC TR16-119 | Limits of gate elimination (< 5n); table of measures and substitutions | read (full text) | ECCC version, whole paper (KL). LSB lists it as not accessible | KL, LSB, SUC |
| 1.22 | Li–Yang 2022, STOC 2022 (title not recorded) | 3.1n − o(n) for affine dispersers | could not access | VERIFIED-2ND via Carmosino–Dang–Jackman abstract; LFS: from memory | LSB, KL, LC, LFS, RS, ATT |
| 1.23 | O. S. Mishra, R. Santhanam, ECCC TR26-260 (fetched PDF titled "An explicit 3.5n − o(n) size lower bound against general Boolean circuits") | 3.5n bound (4n − O(log n) in a later revision, per other papers); reparametrisation device | read (full text) | revision read is unclear; 3.5n VERIFIED, 4n VERIFIED-2ND only (LSB). ATT earlier lists it as an unread, unrefereed lead; KL did not re-read | LSB, KL, TD, ATT |
| 1.24 | A. Kojevnikov, A. S. Kulikov, "Circuit complexity and multiplicative complexity of Boolean functions", CiE 2010, LNCS 6158 (author PDF) | Typed measure 3X + 2A; 7n/3 − c bound | read (full text) | — | LSB, KL |
| 1.25 | M. Carmosino, N. Dang, T. Jackman, "Constructive separations from gate elimination", arXiv 2604.23958 | MUX De Morgan bound; description of Demenkov–Kulikov | read (full text) | — | LSB, ATT |
| 1.26 | Carmosino, Dang, Jackman, "Convergent gate elimination and constructive circuit lower bounds", arXiv 2602.17942 | Non-confluence of simplification over U2/B2; Schnorr 3(n−1) sketch | read (full text) | parts: §1, §3, §4, §5 (KL); intro and Appendix C (RS). LC saw it only in search snippets | KL, RS, LC, TD, ATT |
| 1.27 | T. Yianni, S. Allahyar, "A (17/7 − o(1))n circuit lower bound for binary-encoded 3-SAT", arXiv 2611.30887 (with Lean; Lean on Zenodo) | Credit potential template; degree lemma with Lean | read (full text) | listed among sources read; "VERIFIED (abstract and proof outline)" | LSB, KL |
| 1.28 | A. S. Kulikov, D. Pechenev, N. Slezkin, "SAT-based circuit local improvement", arXiv 2102.12579 | Exact SUM_n for n ≤ 5, MOD_3 and threshold upper bounds | read (full text) | — | LSB, ATT |
| 1.29 | S. Gegenschatz, "Two of Schnorr's gate elimination bounds, machine-checked in Lean 4", alphaXiv 2611.schnorr-gate-elimination-lean; code: github.com/santy-gegenschatz/gate-elimination-lean | Lean formalisation style (overwrite in place) | read (full text) | notes: "AI-written, not peer reviewed". ATT earlier lists it as an unread lead. Licence of the code: not recorded | LSB, ATT |
| 1.30 | Golovnev, Kulikov, Williams, "Circuit depth reductions", ITCS 2018 / arXiv 1811.04828v4 | Status of superlinear bounds; branching on internal gates; Valiant depth reduction | read (full text) | parts: §1, §4.2, §5 (KL); Thm 2.1, Sec. 1, 5.3 (SUC) | KL, SUC |
| 1.31 | Wu, Wang, "Circuit lower bounds for extended gate bases from subexponential counting", arXiv 2611.02560 | Status of 2026 superlinear claims (cites OpenAI ETH preprint) | read (full text) | "VERIFIED for its own statements"; proofs not checked | KL |
| 1.32 | A. V. Chashkin, "On the complexity of Boolean matrices, graphs and their corresponding Boolean functions", Discrete Math. Appl. 4(3) (1994) 229–257 | Encoder exact bound; 3n − o(n) for linear circuits; fan-out counting | could not access | quoted via Sergeev survey and GKW | KL, LC, LSB, RS, SUC |
| 1.33 | Demenkov, Kulikov, Melanich, Mihajlin, "New lower bounds on circuit size of multi-output functions", Theory Comput. Syst. 56(4) (2015) 630–642 | 5n − o(n), 7n − o(n) multi-output bounds in U2 | abstract/snippet only | abstract as shown in search snippets; Springer not reachable | KL, TD |
| 1.34 | Blum, Seysen, "Characterization of all optimal networks for a simultaneous computation of AND and NOR", Acta Informatica 21 (1984) 171–181 | Exact no-sharing theorem for two outputs | could not access | VERIFIED-2ND from bibliographic abstracts; original not read | KL |
| 1.35 | Galbiati–Fischer 1981 (title and venue not recorded) | Monotone direct sum C_m(f × g) = C_m(f) + C_m(g) | could not access | read as Wegener Thm 10.2.2 | KL |
| 1.36 | Uhlig 1974, 1984 (KL also writes "1974/1992"; titles and venues not recorded) | Mass production: no direct-sum theorem in B2 | could not access | read as Wegener Thm 10.2.3 | KL |
| 1.37 | Nechiporuk's method (no citation recorded) | Subfunction counting; formula-only bound, no circuit version | cited from memory / unverified | mentioned via GHKK §4; circuit claim tagged "UNVERIFIED, memory"; TD's formula bound is the note author's own derivation | KL, TD |
| 1.38 | Boyar–Peralta, TCS 2008 (title not recorded) | MC(SUM_n) = n − H(n) | could not access | "VERIFIED-2ND via search snippets, NIST pages" | LSB |
| 1.39 | Mirwald–Schnorr (year, title, venue not recorded) | Multiplicative complexity of quadratic forms; gives only O(w) per key | cited from memory / unverified | named without source | `data/twokey/theory/rank_c_fooling.md`, `data/ideas/counting.md` |
| 1.40 | Knuth, TAOCP 4A/4B (no further data recorded) | Exact SUM_n and MOD_3 values | cited from memory / unverified | VERIFIED-2ND via Kulikov–Pechenev–Slezkin | LSB, ATT |
| 1.41 | Sergeev 2020 (RS: "Sergeev 2021"; title and venue not recorded) | Monotone T_2 = 2n + Θ(√n) | cited from memory / unverified | VERIFIED-2ND; year differs between LSB and RS | LSB, RS |
| 1.42 | Gashkov, Sergeev, "O slozhnosti lineinykh bulevykh operatorov s redkimi matritsami", Diskr. Anal. Issled. Oper. 17(3), 2010 | Reference list and Nechiporuk / Grinchuk attributions only | read (full text) | whole text; concerns linear operators over {xor} | RS |

### 1b. Exact values for parity / linear functions in restricted bases (Russian school)

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 1.43 | N. P. Red'kin, "Proof of minimality of some circuits of functional elements" / "Proof of minimality of circuits consisting of functional elements", *Problemy Kibernetiki* 23 (1970), 83–101; English in Lyapunov (ed.), *Systems Theory Research* (Consultants Bureau/Springer), 1973 | Possible origin of exact parity values (4(n−1) over {AND, OR, NOT}); minimality over the Sheffer stroke | could not access | bibliographic data from reference lists; content from a search snippet of the Springer chapter abstract only. The attribution "Red'kin, 1973, Problemy Kibernetiki 23?" for parity 4(n−1) is marked not verified | LC, LSB, RS, KL |
| 1.44 | Red'kin 1971, "O minimal'noi realizatsii lineinoi funktsii skhemoi iz funktsional'nykh elementov", *Kibernetika* 1971 no. 6, 31–38 | Background on linear functions | abstract/snippet only | bibliographic record only; content UNVERIFIED | RS |
| 1.45 | Red'kin 2018, "The generalized complexity of linear Boolean functions", *Diskretnaya Matematika* 30(4) (2018), 88–96, DOI 10.4213/dm1513 | L*(n) = 7(n−1) formula | abstract/snippet only | abstract read in a mis-encoded copy; basis and definition UNVERIFIED | RS |
| 1.46 | Red'kin 2010, "On bounds for complexity of circuits of multi-input functional elements", *Diskr. Mat.* 22(1) (2010), 50–57; Discrete Math. Appl. 20(1) (2010), 85–93 | Basis-reduction device (NAND to B2/U2) | abstract/snippet only | abstract only | RS |
| 1.47 | Red'kin 2004, *Diskr. Mat.* 16(4) (2004), 20–31 (title not recorded) | Functions with few ones over B2 minus {xor, xnor} | abstract/snippet only | abstract only | RS |
| 1.48 | Red'kin 2020, *Diskr. Mat.* 32(2) (2020), 32–43 (title not recorded) | Shannon function for functions with few ones in {x&y, not x} | abstract/snippet only | abstract only | RS |
| 1.49 | I. S. Shkrebela, *Diskr. Mat.* 15(4) (2003), 100–112; Discrete Math. Appl. 13(5) (2003), 483–496 (title not recorded) | Linear function over {x → y, not x}: 4n − 4 | abstract/snippet only | abstract only | RS |
| 1.50 | Kombarov, "The minimal circuits for linear Boolean functions", *Vestnik MGU, Ser. 1* 2011 no. 6, 41–44 | Structure of minimal circuits over {&, v, not} | abstract/snippet only | abstract only; proofs unread | RS |
| 1.51 | Kombarov, "On minimal circuits for linear functions over some bases", *Diskr. Mat.* 25(1) (2013), 33–44 (Discrete Math. Appl. 23(1), 39–51) | Parity in several bases | abstract/snippet only | abstract not legible in the copy seen | RS |
| 1.52 | Kombarov, "Complexity of realization of a linear Boolean function in Sheffer's basis", *Vestnik MGU, Ser. 1* 2013 no. 2, 49–53 (Moscow Univ. Math. Bull. 68(2), 114–117) | Exact NAND value for negated parity (number not in abstract) | abstract/snippet only | abstract only | RS |
| 1.53 | Kombarov, "On minimal circuits in Sheffer basis for linear Boolean functions", *Diskretn. Anal. Issled. Oper.* 20(4) (2013), 65–87 | Same basis; structure of minimal parity circuits | abstract/snippet only | abstract only | RS |
| 1.54 | Kombarov, *Diskr. Mat.* 27(1) (2015), 73–97 (title not recorded) | Parity over {x → y, not x} | abstract/snippet only | abstract only | RS |
| 1.55 | Kombarov, "Complexity and structure of circuits for parity functions", *Fundam. Prikl. Mat.* 20(6) (2015), 147–153 (J. Math. Sci. 233(1), 95–99) | Review of all known exact parity values | abstract/snippet only | abstract only; a garbled Gale record gave snippet-level values ("{x\|y}(l_n) = 4n − 4", UNVERIFIED) | RS |
| 1.56 | Kombarov, *Vestnik MGU* 2015 no. 5, 47–50 (title not recorded) | Parity over U_inf: floor((7n−4)/3) | abstract/snippet only | abstract only | RS |
| 1.57 | Kombarov, *Vestnik MGU* 2021 (title and pages not recorded) | Lower bound 2 1/9 n + Θ(1) over U_inf | abstract/snippet only | snippet only; UNVERIFIED | RS |

## 2. Comparison / max / adder circuits

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 2.1 | I. S. Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv:2603.24319 (March 2026); Russian original in *Intellektual'nye sistemy. Teoriya i prilozheniya* 30(1), 2026, 164–186 | CMP_n ≤ 4n−3 (no lower bound listed), MAX_n ≤ 6n−3, MIN+MAX ≤ 7n−3, SORT_n bounds 3n−6 and 6.5n + O(√n), INC, FOI, MUX, encoder | read (full text) | whole survey incl. Table 1 and reference list | LC, LSB, LFS, KL, RS, SUC, ATT, `data/max/MAX.md`, `data/machine/checker_lowering.md` |
| 2.2 | N. P. Red'kin, "On the minimal implementation of a binary adder" ("O minimal'noi realizatsii dvoichnogo summatora"), *Problemy Kibernetiki*, vol. 38, Nauka, Moscow, 1981, pp. 181–216 | C_B2(ADD_n) = 5n − 3 exact; model for a per-layer step | could not access | original unread; stated in Sergeev survey, Goncharov–Kulikov–Levtsov, Wegener p. 124, Savage chapter notes | LC, LSB, LFS, KL, RS, TD, ATT |
| 2.3 | Goncharov, Kulikov, Levtsov, "Smaller Circuits for Bit Addition", STACS 2026 (arXiv:2509.13966, v2) | Bit adders ≤ 4.5n − 2m; full proof of INC_n ≥ 2n − 2; confirms Red'kin 5n − 3 | read (full text) | — | LC, LFS, RS |
| 2.4 | Demenkov–Kojevnikov–Kulikov–Yaroslavtsev, IPL 2010 (title not recorded) | SUM_n ≤ 4.5n − Θ(log n); "pairing" encoding candidate | cited from memory / unverified | VERIFIED-2ND via Sergeev survey and Kulikov–Pechenev–Slezkin | LSB, LFS, RS, ATT |
| 2.5 | Red'kin (2025), "On the minimal implementation of the Boolean tuple matching operator" (*Diskretnaya Matematika*, per search snippet; "mathnet.ru dm1847 or similar") | Reported 8n − 1 in the basis {x&y, NOT} for tuple matching | abstract/snippet only | one search snippet; may concern a different operator than EQ_n | LC |

## 3. Sorting circuits and networks (upper bounds, and optimality of networks)

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 3.1 | Batcher 1968 (title and venue not recorded) | Odd-even merge sort and bitonic sort, O(n log² n); baseline constructions in `data/machine/` | cited from memory / unverified | VERIFIED-2ND via Kahale et al.; comparator-count formula (p²−p+4)2^(p−2)−1 "recalled", UNVERIFIED (SUC) | LFS, SUC, LKR, LSB, `data/machine/tricks.md` |
| 3.2 | Ajtai–Komlós–Szemerédi 1983, *Combinatorica* 3:1–19 (title not recorded) | O(n log n) size, O(log n) depth network | cited from memory / unverified | VERIFIED-2ND via Kahale et al. and Koucký–Král; constant UNVERIFIED | LFS, SUC, LKR, LSB |
| 3.3 | Paterson 1990, *Algorithmica* 5:75–92 (title not recorded) | Simplified AKS | cited from memory / unverified | VERIFIED-2ND via Kahale et al. | LFS |
| 3.4 | AKS 1992, "Halvers and expanders" (venue not recorded) | Further AKS improvement | cited from memory / unverified | VERIFIED-2ND via Kahale et al. | LFS |
| 3.5 | Goodrich, "Zig-zag sort", STOC 2014 | O(n log n) size with smaller constants | cited from memory / unverified | VERIFIED-2ND via Wikipedia | LFS |
| 3.6 | Leighton–Plaxton 1990 (title and venue not recorded) | ≈3.22 n lg n network sorting almost all inputs | cited from memory / unverified | VERIFIED-2ND via Kahale et al. | LFS |
| 3.7 | Kahale, Leighton, Ma, Plaxton, Suel, Szemerédi, "Lower Bounds for Sorting Networks", STOC 1995 (PDF at research.engineering.nyu.edu/~suel/papers/size.pdf) | (1.12 − o(1)) n log n comparator lower bound; depth bound | read (full text) | parts: pages 1–3 and 6–10 | LFS |
| 3.8 | Van Voorhis 1972, IEEE TC 21:612–613; and in "Complexity of Computer Computations", 1972 (titles not recorded) | S(n) ≥ S(n−1) + ⌈log2 n⌉; n log n bounds | cited from memory / unverified | VERIFIED-2ND via Harder, Kahale et al., Wikipedia | LFS, KL |
| 3.9 | Floyd and Knuth (1966) (title and venue not recorded) | Optimal network sizes for n ≤ 8 | cited from memory / unverified | VERIFIED-2ND via Codish et al. and Harder | LFS |
| 3.10 | Codish, Cruz-Filipe, Frank, Schneider-Kamp, "Twenty-Five Comparators is Optimal when Sorting Nine Inputs (and Twenty-Nine for Ten)", ICTAI 2014, arXiv 1405.5754 | S(9) = 25, S(10) = 29 | read (full text) | — | LFS |
| 3.11 | Jannis Harder, "An Answer to the Bose–Nelson Sorting Problem for 11 and 12 Channels", arXiv 2012.04400 (2020) | S(11) = 35, S(12) = 39; Isabelle/HOL-checked certificate | read (full text) | — | LFS |
| 3.12 | Parberry 1991, "A computer-assisted optimal depth lower bound for nine-input sorting networks", Math. Systems Theory 24:101–116 | Depth 7 for n = 9, 10; (also "Parberry 1991" for co-NP-completeness of verification, no separate citation recorded) | cited from memory / unverified | VERIFIED-2ND via Bundala–Závodný and Kahale et al. | LFS |
| 3.13 | Bundala and Závodný, "Optimal Sorting Networks", LATA 2014, arXiv 1310.6271 | Optimal depth for n = 11..16 | read (full text) | — | LFS |
| 3.14 | Ehlers and Müller 2015, "New Bounds on Optimal Sorting Networks" (arXiv 1501.06946) | Depth 10 for n = 17 | cited from memory / unverified | VERIFIED-2ND (Wikipedia attribution) | LFS |
| 3.15 | Codish, Cruz-Filipe, Ehlers, Müller, Schneider-Kamp 2015 (arXiv 1507.01428; title not recorded) | Depth 10 for n = 17 | cited from memory / unverified | VERIFIED-2ND (Wikipedia attribution) | LFS |
| 3.16 | Wang 2025, arXiv 2511.04107 (title not recorded) | Depth 13 for n = 28 | cited from memory / unverified | "UNVERIFIED beyond Wikipedia" | LFS |
| 3.17 | Wikipedia, "Sorting network", revision oldid 1369584670 (15 Aug 2026) | Table of optimal sizes and depths n ≤ 32 | read (full text) | read through the alphaXiv PDF-query tool; facts taken only from it are tagged VERIFIED-2ND | LFS |
| 3.18 | Knuth, vol. 3, Sec. 5.3.4 (Exercise 5.3.4-51) (no further data recorded) | 0-1 principle; comparator-network model; conjecture disproved by AKS | cited from memory / unverified | VERIFIED-2ND via several papers | LFS |
| 3.19 | Asharov, Lin, Shi, "Sorting Short Keys in Circuits of Size o(n log n)", SODA 2021, arXiv 2010.09884 | Short-key sorting circuits; conditional lower bound Thm 1.4 / 10.2 (needs payload) | read (full text) | — | LFS, SUC, LKR, LSB, ATT |
| 3.20 | Lin, Shi, "Optimal Sorting Circuits for Short Keys", arXiv 2102.11489 (later SODA 2022, venue UNVERIFIED) | O(nk(w+k))·poly(log*) circuits; indivisible model; Lemma 6.1 | read (full text) | — | LFS, SUC, LKR, ATT |
| 3.21 | Koucký, Král, "Sorting Short Integers", ICALP 2021, arXiv 2102.10027 | O(nm²) key-only sorting; counting + decompress | read (full text) | — | LFS, SUC, LKR |
| 3.22 | Lin, Shi, Xie, "Can We Overcome the n log n Barrier for Oblivious Sorting?", SODA 2019 | Ω(nk) selector gates in the indivisible model; balls-and-bins model | cited from memory / unverified | VERIFIED-2ND, as stated in Asharov–Lin–Shi | LFS, SUC, KL |
| 3.23 | Muller–Preparata 1975 (JACM; title not recorded) | Linear-size sorting of bits (count, then decode); bounds for sorting and switching networks | cited from memory / unverified | ATT: "(memory)"; LFS: "not checked. UNVERIFIED" | ATT, LFS |
| 3.24 | Holmgren–Rothblum, CCC 2024 (title not recorded) | Multi-selection in linear size for k ≤ n/log³ n | cited from memory / unverified | VERIFIED-2ND via Sergeev survey | LSB, KL |

## 4. Routing, superconcentrators, network coding

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 4.1 | Farhadi, Hajiaghayi, Larsen, Shi, "Lower Bounds for External Memory Integer Sorting via Network Coding", STOC 2019, arXiv 1811.01313 | Conditional (Li–Li) sorting lower bounds; statement 5 background | read (full text) | ATT (Dec 14, first pass) had it from snippets; later read via alphaXiv | LFS, SUC, LSB, ATT |
| 4.2 | Afshani, Freksen, Kamma, Larsen, "Lower Bounds for Multiplication via Network Coding", ICALP 2019, arXiv 1902.10935 | Conditional Ω(n lg n) for shift / multiplication; account of Valiant's programme | read (full text) | — | LFS, SUC, KL |
| 4.3 | Zhang, B. Li, Z. Li, "Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A Formally Verified Counterexample to the Li–Li Conjecture", arXiv 2610.09367 (7 Oct 2026); Lean: github.com/iqua/li-li-conjecture | Claimed refutation of Li–Li; status of conditional bounds | abstract/snippet only | SUC: "READ (abstract/intro)"; LFS: "content read via alphaXiv", claims as stated, proofs not checked; ATT: "Not verified". Licence of the code: not recorded | LFS, SUC, ATT |
| 4.4 | Braverman and He, "The Multiple Unicast Conjecture is False", arXiv 2610.10108 (7 Oct 2026) | Second claimed refutation of Li–Li | read (full text) | LFS: content read via alphaXiv, claims as stated by the authors, proofs not checked; ATT: "Not verified" | LFS, ATT |
| 4.5 | B. Li, Z. Li, S. Liu, "Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer Sorting", arXiv 2610.20079 (v4, 25 Nov 2026); Lean: github.com/rtyu-1/coded-sorting-lean | Coded external-memory sorting; states FHLS no longer gives a lower bound | abstract/snippet only | SUC: "READ (abstract/intro)"; LFS: VERIFIED for claims as stated; correctness UNVERIFIED. Licence of the code: not recorded | LFS, SUC |
| 4.6 | Pippenger and Valiant, "Shifting Graphs and Their Applications", JACM 23 (1976) 423–432 | Ω(n log n) edges for shifting graphs (disjoint-path model) | abstract/snippet only | abstract only; KL lists the original as not read | LFS, KL, SUC |
| 4.7 | Valiant, "Graph-theoretic arguments in low-level complexity" [Val77] (also cited as Valiant (76 a), Valiant 1975, Valiant 1976/77; venue not recorded) | Graph-theoretic programme; depth reduction and rigidity | could not access | secondary accounts in Afshani et al., GKW and Wegener §5.1; "I could not read: UNVERIFIED" | SUC, KL |
| 4.8 | Kolmogorov–Rolínek, arXiv 1405.7828 (title not recorded) | Superconcentrator densities (lower 5, upper 25.3, explicit 44) | read (full text) | Sec. 1 | SUC |
| 4.9 | Lev–Valiant 1983 (title and venue not recorded) | Superconcentrator density lower bound 5 | cited from memory / unverified | via Kolmogorov–Rolínek; original statements "not read" | SUC |

## 5. Feebly one-way functions

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 5.1 | Hiltgen 1992 (AsiaCrypt 1992; ATT also writes "Hiltgen 1992/1998"; title not recorded) | Feebly one-way linear permutation, inversion/evaluation ratio approaching 2; model for `SortVsCheck/Feebly.lean` | could not access | original not read (KL); results VERIFIED-2ND via Hirsch–Nikolenko; ATT: "from memory / user-supplied, unverified" | KL, ATT, TM |
| 5.2 | Hirsch, Nikolenko, "A feebly trapdoor function", PDMI preprint 16/2008 (conference version: "A feebly secure trapdoor function", CSR 2009, LNCS 5675) | Lemmas 3–6 (gate elimination for linear multi-output maps); 25/22 trapdoor candidate | read (full text) | whole preprint (KL). ATT (earlier) lists "Hirsch–Nikolenko 25/22" as not verified | KL, ATT |
| 5.3 | Davydow–Nikolenko, "Gate elimination for linear functions and new feebly secure constructions", CSR 2011, LNCS 6651, 148–161 | Reported ratio 5/4 | abstract/snippet only | snippet only; UNVERIFIED | KL |
| 5.4 | Hirsch–Melanich–Nikolenko, "Feebly secure cryptographic primitives", Zap. Nauchn. Sem. POMI 399 (2012) 32–64 = J. Math. Sci. 188 (2013) 17–34 | Linear and nonlinear feebly secure constructions | cited from memory / unverified | "VERIFIED-2ND for existence; constants UNVERIFIED" | KL |
| 5.5 | Massey, EUROCRYPT '96 lecture (title not recorded) | Summary of Hiltgen's results | abstract/snippet only | "as summarised in a search result" | KL |
| 5.6 | Degwekar–Vaikuntanathan–Vasudevan 2016 (title and venue not recorded) | Fine-grained cryptography definitions | cited from memory / unverified | ATT: "from memory / user-supplied, unverified" | ATT |
| 5.7 | Ball–Rosen–Sabin–Vasudevan (year, title, venue not recorded) | Fine-grained cryptography background | cited from memory / unverified | ATT: "from memory / user-supplied, unverified" | ATT |

## 6. The OpenAI Lean result and other external code

### 6a. OpenAI

| # | Citation as recorded | Used for | Status | Licence as recorded | Detail from the notes | Files |
|---|---|---|---|---|---|---|
| 6.1 | Repository https://github.com/openai/math, directory `lean/`, commit 0a7d702ba ("Merge pull request #8 from openai/codex/update-12-12"). Named in `OAI_PORT_CHANGES.md` as the reference copy `/home/user/fine_grained_crypto/external_openai`; ported copies in `OAI/`, trimmed in `OAIMin/` | `manyList_full` (`OAI.LinearAlgebra.MatrixExponent.BatchDescent`), used by `OAIExt` / `OAIExtMin` to prove the unbounded sorter/checker ratio | read (full text) | Apache License 2.0 (`OAI/NOTICE`, `OAI/LICENSE`, README, `lakefile.toml`) | import closure of `BatchDescent.Hard` (309 files) copied; 21 files changed in the port (85 lines, proof-only); built; `#print axioms` recorded; OAIx notes are read-only source analysis with hand arithmetic | PORT, README, ATT, OAIx, TM, TD, `OAI/NOTICE`, `OAIMin/TRIM.md`, `../external_openai/README.md` |
| 6.2 | openai/math, "The matrix multiplication exponent is nine fourths" (Nov 24, 2026), Theorem 2.2 | Paper statement corresponding to `manyList_full` (distinctness of 2^w words of 2w bits needs volume > N·w^σ) | cited from memory / unverified | not recorded | ATT B3: "Unverified lead"; the notes do not record reading the paper text. The Lean theorem itself was later ported and compiled (entry 6.1) | ATT |
| 6.3 | openai/math "tapes paper" (`history.tex`); LFS records a title "The logarithmic exponent of integer multiplication on tapes" (24 Nov 2026) without linking it to that file | Source of the pointer to the two Oct 2026 Li–Li preprints; n (log n)^(1/2+o(1)) multiplication on tapes | cited from memory / unverified | not recorded | ATT cites one file of it; LFS: "VERIFIED-2ND ... not read" | ATT, LFS |
| 6.4 | OpenAI, "Integer multiplication below n log n" (23 Sep 2026) | Related sub-(n log n) result | cited from memory / unverified | not recorded | VERIFIED-2ND (cited in arXiv 2610.20079 and news reports); not read | LFS |
| 6.5 | OpenAI note, "Finite tensor savings and exact Fourier circuits" (25 Sep 2026) | Sub-(n log n) circuit result said to imply a refutation of Li–Li | cited from memory / unverified | not recorded | VERIFIED-2ND as described in Braverman–He; not read | LFS |
| 6.6 | OpenAI preprint, "The Exponential Time Hypothesis is False" (25 Oct 2026) | E^NP language needing Ω(m·√(log m)) gates infinitely often; nothing for sorting | cited from memory / unverified | not recorded | cited via Wu–Wang; ATT B4 mentions an "ETH paper" in openai/math with the same description | KL, ATT |
| 6.7 | Other openai/math circuit papers named in ATT B4 without titles: Hamiltonian cycle / permanent (Nov 24); matrix multiplication upper bounds; permanent–determinant; Fourier n √log n bound; depth-three bound | Checked for transferable techniques ("Nothing transfers") | cited from memory / unverified | not recorded | extent of reading not recorded; ATT notes only github.com was reachable at the time | ATT |

### 6b. Lean libraries and other repositories

| # | Repository as recorded | Used for | Status | Licence as recorded | Detail from the notes | Files |
|---|---|---|---|---|---|---|
| 6.8 | CSLib: https://github.com/leanprover/cslib, rev 25276c4f91decbefca686493af028a1319b293a0 | Circuit model (B2 circuits); `SortVsCheck/Defs.lean` "imports only CSLib and Mathlib" | not recorded (build dependency) | not recorded | comes transitively at complexitylib's pin | README, ATT, `lakefile.toml`, `lake-manifest.json` |
| 6.9 | complexitylib: https://github.com/cslib-community/complexitylib (package name `cslib-frontier`), rev f95cb53dc35b3de688c8506de7efbc406ec3d2dd | Direct dependency; has `4n − 9d` for affine dispersers and Schnorr-type `2n − 3` (`two_mul_sub_three_le_size_of_threeDistinctPair`), none for sorting | not recorded (build dependency; specific theorems cited by name) | not recorded | — | ATT, `lakefile.toml`, `lake-manifest.json` |
| 6.10 | Mathlib: https://github.com/leanprover-community/mathlib4, rev 0c200c9b54fe785fbaeea52be8f47c60245788bc (inputRev v4.37.0-rc2); the OpenAI reference copy pins d13f23b723b8a846827a245b89c10fc7d3f11612 | Dependency of the project and of the OAI port | not recorded (build dependency) | not recorded | — | README, PORT, `OAI/NOTICE`, `lake-manifest.json` |
| 6.11 | open-goat/pequalnp-proofs (URL not recorded) | Swept for sorting / comparison / exact B2 results (none); leads T7 (LRAT link), T8 (TableSearch), T9 (`fix_many`) | read (full text) | not recorded | parts: Defs/, CircuitLowerBounds/, about 18 other files; "147k Outside/ files unread"; leads marked "Unverified by us" | ATT |
| 6.12 | pequalnp.com (redirects to opengoat.com) | Looked for circuit bounds | could not access | not recorded | blocked by session network | ATT |
| 6.13 | rustling-inc/opengoat-checker (public repo; URL not recorded) | Looked for circuit bounds; holds only a checker stub | read (full text) | not recorded | — | ATT |
| 6.14 | `anthropics/formal-math` | Prior-work check: six Lean projects, nothing on sorting | not recorded | not recorded | existence and contents summary only | ATT |
| 6.15 | `google-deepmind/alphadev` | Prior-work check: assembly instruction counts, not circuits | not recorded | not recorded | existence and contents summary only | ATT |

Code repositories attached to papers listed elsewhere (not counted again): github.com/santy-gegenschatz/gate-elimination-lean (entry 1.29), Lean on Zenodo for entry 1.27, github.com/iqua/li-li-conjecture (4.3), github.com/rtyu-1/coded-sorting-lean (4.5). The notes do not record that any of these was opened, and record no licence.

## 7. Other

| # | Citation as recorded | Used for | Status | Detail from the notes | Files |
|---|---|---|---|---|---|
| 7.1 | Mankowitz et al., *Nature* 618:257–263, 2023 (AlphaDev; title not recorded) | Word-level sorting programs; shown not to be B2 gate counts | read (full text) | paper PDF; the 10^32 enumeration claim is VERIFIED-2ND | LFS |
| 7.2 | Neri, "Shorter and faster than Sort3AlphaDev", arXiv 2307.14503 (2023) | Shows AlphaDev's sort3 optimality depends on the instruction set | read (full text) | — | LFS |
| 7.3 | Ullrich and Hack, "Synthesis of Sorting Kernels" (Saarland University, 2024/25 preprint, compilers.cs.uni-saarland.de/papers/ullrich_sorting_kernels.pdf) | Optimal cmov sorting kernels for n = 3, 4 | read (full text) | — | LFS |
| 7.4 | arXiv 2503.05934 (authors and title not recorded; "using AlphaDev-style networks as base cases") | AlphaDev follow-up | cited from memory / unverified | "seen only as titles. UNVERIFIED" | LFS |
| 7.5 | Dalirrooyfard–Lincoln–V. Williams (arXiv 2008.06591; title not recorded) | not recorded | read (full text) | listed under "Read directly" in ATT; no result from it is quoted | ATT |
| 7.6 | PySAT with cadical153 and the RC2 MaxSAT solver (no citation or URL recorded) | SAT / MaxSAT synthesis and minimality runs in `data/` | not recorded (software tool) | named in scripts' descriptions only | `data/nand/NAND.md`, `data/max/MAX.md`, `data/keystep/CENSUS.md`, `data/machine/checker_lowering.md`, `data/ideas/adversary.md`, `data/twokey/theory/notes.md` |

---

## Names mentioned without usable bibliographic data

These appear in the notes only inside a quotation or summary of another source, with no title, venue or identifier. They are not counted as entries. None was read; treat all as "cited from memory / unverified".

| Name as written | Context | File |
|---|---|---|
| Li–Li conjecture (multiple-unicast; no citation recorded) | hypothesis of the conditional bounds in 3.19, 4.1, 4.2 | LFS, SUC, ATT |
| Aggarwal and Vitter (1988) | indivisibility assumption, via FHLS | LFS |
| Yao 1980 | depth bound ≈2.41 log n, via Kahale et al. | LFS |
| Floyd (1964), Waksman 1969, Shapiro, Green | optimal networks for n = 9, 10, 11, 12, via Codish et al. and Harder | LFS |
| Kospanov 1994 | depth O(log n + log m), size O(mn²), via Koucký–Král | LFS |
| Pippenger (linear-size superconcentrators); Bassalygo, Gabber–Galil, Margulis | via Koucký–Král Thm 17 and Wegener §5.1 | SUC, LFS, KL |
| Schöning 2006, Yuan–Kan 2012, Alon–Capalbo, Dutta–Radhakrishnan | superconcentrator densities, via Kolmogorov–Rolínek (Dutta–Radhakrishnan UNVERIFIED) | SUC |
| Riis; "BGS17-type amplification" | Valiant's conjecture 3; amplification in Braverman–He | SUC, LFS |
| Schnitger–Klawe; Friedman, Pudlák–Vavřín, Shokrollahi–Spielman–Stemann, Lokam; Paturi–Pudlák–Zane; Raz–Shpilka (UNVERIFIED) | depth reduction, rigidity, depth-3 bounds, via GKW | KL, SUC |
| Vadhan–Williams | tightness of gates + inputs for inner product, via GHKK §4 | KL |
| Sattler (81) | quoted from Wegener §5.1 | KL |
| Tiekenheinrich; Dunne; van Voorhis, Pippenger–Valiant (as attributions of Wegener Thm 6.4.1) | monotone bounds 4n − 12, majority 3.5n, T_2 ≤ 2n + o(n) | LSB, KL |
| Klein–Paterson | MUX upper bound 2n + O(√n), via Sergeev survey | LSB, RS |
| Cardot, Soprunenko | credited in the Red'kin 1970 chapter abstract (snippet) | RS |
| Lupanov, Nigmatullin, Lozhkin, Kochergin, Grinchuk, Andreev | searched for; no relevant result found | RS, LC |
| Hastad / Smolensky | AC0 separation, "standard", UNVERIFIED | TD |
| "Alon-Zwick type" constant | Nechiporuk formula bound constant, not computed | TD |
| MPI lecture notes | search snippets for the 3n / 3.1n line | LC |
| LLVM libc++ review D118029 | merge of AlphaDev code, via Mankowitz et al. | LFS |

## Addendum

Ideas-oriented review with its own citation list and read-status flags: `data/perbit/LITERATURE_IDEAS.md` (added after this file was compiled; not yet folded into the tables above).
