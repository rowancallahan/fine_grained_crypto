# Literature review: ideas for the per-bit kill (2026-12-15)

Done by a literature-review agent. Claims are from the sources as cited. The agent read the full text where marked, and only a secondary description otherwise.

## Constraint
- The NAND checker has (n−1)(5w−3) + 2(n−2) = (n−1)(5w−1) − 2 gates. So the total slack is about 1 gate.
- Any amortisation must therefore happen inside one key: a potential that is 0 at the start of each key.
- Measures that lose o(n), or lose a starting potential once per key, are useless here.

## Relevant papers
- Zwick, "A 4n lower bound on the combinational complexity of certain symmetric Boolean functions over the basis of unate dyadic Boolean functions", SIAM J. Comput. 20(3), 1991, doi:10.1137/0220032 (read).
  - Measure: gates − d1, where d1 = number of inputs with fan-out 1. Uses blocking constants (0 for NAND).
- Iwama, Lachish, Morizumi, Raz, "An explicit lower bound of 5n − o(n) for Boolean circuits", doi:10.1007/3-540-45687-2_29 (read).
  - U2, 5 per variable.
  - Path-blocking Prop. 3.2.
  - Cases with 4 deaths where d1 increases by 1.
- Find, Golovnev, Hirsch, Kulikov, FOCS 2016, doi:10.1109/FOCS.2016.19 (read).
  - Measure μ = g + α_I·i + α_T·t + α_Q·q, where t counts troubled gates.
- Li, Yang, "3.1n − o(n) circuit lower bounds for explicit functions", STOC 2022, ECCC TR21-023 (read).
  - Troubled pairs: Φ = (#troubled) − (#pairs).
  - Weights chosen by a linear program.
- Golovnev, Hirsch, Knop, Kulikov, "On the limits of gate elimination", JCSS 96, 2018, doi:10.1016/j.jcss.2018.04.005 (read).
  - Stockmeyer's paired substitution x_i ← f, x_j ← ¬f.
- Stockmeyer, Math. Systems Theory 10, 1977, doi:10.1007/BF01683282 (not accessed).
- Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv:2603.24319, 2026 (read).
  - No nontrivial B2 lower bound is known for comparison or max/min.
  - Upper bounds: CMP ≤ 4n − 3, MAX ≤ 6n − 3, min+max ≤ 7n − 3.
- Gegenschatz, "Two of Schnorr's gate elimination bounds, machine-checked in Lean 4", 2026 (alphaXiv; read status not recorded by the agent): a Lean pattern for gate elimination.
- Carmosino, Dang, Jackman, arXiv:2602.17942, 2026 (read status not recorded by the agent).
  - U2 simplification is not confluent because of inverter pushing. This supports counting functions (M), not gates.

## Ideas, ranked
1. **Per-key potential with LP-chosen weights (FGHK; Li–Yang).**
   - μ = M + α·Φ. Φ counts the troubled pattern inside the current key: min_j = ¬t, t = NAND(x_next, q), plus a second reader. Φ = 0 at the start of each key.
   - First test: tabulate (ΔM, ΔΦ) over the pool and solve the LP. Infeasibility can be found before any proof.
   - Targets the non-uniform quota (4,6)/(5,4) and the inverter case.
2. **d1 = 0 in sorter families (Zwick L3.2/3.4; ILMR Cor 3.3, Props 3.2, 3.5).**
   - A live bit with a single reader NAND(y, h): fixing other variables to make h = 0 makes all outputs independent of y. That is impossible for a sorter.
   - So every case of the form "4 deaths + d1 increases" in ILMR forces a 5th death.
   - The path-blocking lemma targets the masking dichotomy.
   - Risk: ILMR choose the constant; we are committed to 0, MSB first.
3. **n = 3: identify key c with key a bit by bit (substitution by a function, FGHK).**
   - The sorted output of {a, a, b} is min(a,b), a, max(a,b): it still contains a 2-key sorter, and the middle outputs become literals.
   - Gates reading both a_i and c_i collapse: NAND(a_i, ¬c_i) → 1, and NAND(a_i, c_i) → ¬a_i, which merges if ¬a_i is present.
   - Target: 5w − 2 per row. Risk: optimal circuits may not read a_i and c_i together (measure first).
4. **Stockmeyer pair substitution: key_a ← f^w, key_b ← (¬f)^w, with f free of keys a and b.**
   - The multiset of the two keys is {0^w, 1^w}: min_1 → 0, max_n → 1, and the middle outputs form an (n−2)-key sorter.
   - Choosing f = q in the inverter case: t = NAND(x, q) → ¬q, which merges if ¬q is present.
   - Target: 2(5w − 1) per pair of keys.
5. **Per key, choose the 0-restriction (min side) or the 1-restriction (max side), whichever is better** (Zwick's blocking constants).
6. **Lean engineering:** overwrite-in-place representation (Gegenschatz); keep M, not gate counts.

## Known results that settle something
- Zwick's U2 bound for threshold functions is 4·min(n−k, k−1) − 3. With the Lamagna–Savage multi-output bound this gives at most about 3n at w = 1, which is no better than our proved 3n − 2.
- ILMR's 5n − o(n) does not transfer: it needs strong two-dependence, and its o(n) loss is too large.
- The 2-key results (NAND 5w − 1, B2 cells) are likely new (Sergeev 2026 lists no comparator/max lower bound).
- The GHKK ceiling (about 11 + α per substitution) is not an obstacle at 5 per bit.

## Not accessed
- Red'kin 1970/1981; Lai–Muroga 1987; Stockmeyer 1977 original.
- Mishra–Santhanam ECCC TR26-260 (claimed 4n − O(log n) in B2; ECCC is blocked by the session's network policy).
