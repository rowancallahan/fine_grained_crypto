# Parts: compare vs route (2026-12-15, lead/k2-column)

## (3) Which proved gadgets are "compare" and which "route"

Short answer: none of the proved steps counts either part as such. Every proved kill is an ENDPOINT:
one output bit that becomes constant (route side) plus the first gate reading the fixed variable
(usually a comparison gate). The interior of both parts (the comparison carry chain and the
multiplexers) is never counted, because restriction counting only sees classes that DIE (become trivial
or merge), and interior gates can be masked (`x ⊕ v`) so they survive every restriction.

| Gadget (INDUCTION.md) | What dies per fixed variable | Part |
|---|---|---|
| G1 forced top outputs (`IsSort.top*`) | an output threshold becomes constant | route (an output) |
| G2 readers (`reader_drop`) | each gate reading `t` contracts onto its other input | compare (first comparison gate), not sorting-specific |
| G3 `step2`, `kill_two`, `count_step` (+2) | one forced output + the first reader | route endpoint + compare endpoint |
| G4 key zero (+2w) | per key bit: one min-output bit + one first reader | same split, 1 + 1 per bit |
| G5 `last_two` (+4 on the last two) | AND, OR outputs + first non-symmetric gate + one more | 2 route + 2 compare |
| G6 masking dichotomy | says the rest survives: interior gates can be masked | the obstruction (both parts) |
| G7 Fac / first-bad | classifies the first reader (XOR type) | compare |
| G8 Lemma O, G9 Lemma U | a constant class below an XOR reader (one per output) | compare chain, 1 step deep |
| G10–G12 (n = 3, 7 per layer) | 3 outputs + 3 XOR readers + 1 | 3 route + 4 compare |
| G13 layer (2n), G14 two keys (4) | as G3/G5 | 1 route + 1 compare per variable |

So "2 per fixed variable" = 1 route endpoint + 1 compare endpoint. It is NOT "the route half": the
route half alone is about 4 per payload bit (ROUTE(2,w) = 4 per bit below), and the compare half is
about 4 per bit per adjacent pair (the checker). The factor two against the checker (4 per variable)
comes from counting only the first gate of each comparison chain instead of the chain.

What would have to be added: a count of the masked interior of the comparison chain, i.e. a measure that
charges gates that change class (not only gates that die) under a restriction. Every proved tool counts
deaths; masking (G6) caps deaths at 2 per variable for every argument of this kind, and the TwoKill data
(below) is the first sign that two restrictions together can do better than two independent ones.

## (1) Data: CHECK + ROUTE − SORT

ROUTE(n,w) = minimum B2 gates to output the sorted keys when comparison bits are given as extra free inputs
(SAT, `route.py`, 2-min caps; "adj": c_i = [k_i ≤ k_{i+1}]; "all": all pairs). Exact CHECK/SORT values
from data/k2/exact.md (CHECK(n,1), CHECK(2,2), SORT(2,1..2), SORT(3,1), SORT(4,1) are SAT/C++ exact).

| (n,w) | SORT | CHECK | ROUTE adj | ROUTE all | sharing = CHECK + ROUTE_adj − SORT |
|---|---|---|---|---|---|
| (2,1) | 2 | 1 | 2 | 2 | 1 |
| (3,1) | 6 | 3 | 6 | 5 | 3 |
| (4,1) | 10 | 5 | [8,10] (7 UNSAT, 8 timeout) | [8,10] | 3–5 |
| (2,2) | 9 | 5 | 6 | 6 | 2 |
| (2,3) | [11,17] | 9 | ≥ 9 (8 UNSAT) | | unknown |

Readings:
- At w = 1 the comparison bits barely help routing: ROUTE ≈ SORT (2 = 2, 6 = 6, 10 vs ≥ 8). The checker is
  almost entirely shared: sharing ≈ CHECK = 2n − 3, LINEAR in n. So "sorter ≥ check + route − O(1)" is FALSE
  at w = 1; at one bit, sorting is routing, and the comparison comes free (thresholds are both).
- At (2,2) sharing = 2. In the 9-gate optimal sorter (`SmallCases.sort22`) the shared gates are the two
  top-bit strict-comparison flags g2 = ¬a0 ∧ b0 and g5 = a0 ∧ ¬b0: they decide the order (checker
  `check22` computes the same a0 ∧ ¬b0) AND route the top bits (min top g4 = b0 ∧ ¬g2 is derived from g2;
  max top = a0 ∨ b0). The low bits are selected by g2/g5 too. So the 'two steps in one' is: the top-bit
  comparison is itself the top-bit routing (AND/OR are both order and position).
- Prediction: sharing ≈ (number of top-layer comparison gates) ≈ CHECK restricted to the top layer, i.e.
  about 2 per adjacent pair (top bits) plus the full one-bit check; the lower layers' comparison chains
  are not shared in the n = 2 data. Not tested beyond n = 2 at w ≥ 2 (SAT times out).

## (2) Lean statement (proved conditional, `SortVsCheck/Parts.lean`)

`SortGeCheckPlus r n w`: every sorter `S` has a checker `C` with `|C| + r ≤ |S|` (open Prop).
Proved from it, standard axioms only:
- `strictSeparation_of_parts`: `r ≥ 1` ⇒ `StrictSeparation n w` (via a minimum-size checker, `minChecker`).
- `ratio_of_parts`: one checker `K` (the minimal one) with `(4nw + r)|K| ≤ 4nw|S|` for every sorter, i.e.
  `|S|/|K| ≥ 1 + r/(4nw)`; with `r = c·n·w`: ratio ≥ 1 + c/4.
Direction, exactly: the ratio is against the MINIMAL checker (size ≤ `4nw` by `exists_checker_B2_linear`),
not against the constructed one; nothing is claimed about the constructed checker's size relative to the
minimum. Relation to `Relative.LowLevel n` (sorter at w+1 bits ≥ checker at w bits + 4(n−1)+1): LowLevel
compares different widths and gives separation via `CheckStep`; `SortGeCheckPlus` is same-width and needs
no CheckStep. By the w = 1 data, `SortGeCheckPlus r n 1` holds with r = SORT − CHECK ≥ n (proved:
`margin_one_bit`), but a parts-additive form with r ≈ ROUTE would be false there.
