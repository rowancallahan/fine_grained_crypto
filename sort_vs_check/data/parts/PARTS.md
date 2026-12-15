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

## Two-key "conditional flip" trick: classification of per-layer kills (layerclass_*, 2026-12-15)

Families: 275 rebuilt two-key sorter families (166 minimal (2,2), 41 other w=2, 36 w=3, 27 w=4, 5 w=5); the
"383 families" are not stored as a collection on lead/two-key, so w ≥ 3 rests on 36/27/5 families. Peel = fix the
top layer (a_j, b_j) := 0 (c = 1 gives identical numbers). Types: T = layer output (AND/OR of a_j, b_j); D =
symmetric function of position j only (d_j); C = asymmetric position-j function or function of the comparison
state; M = everything else depending on layer j (enable s∧d_p, lower output bits); S-rule = cone of an explicit
gt/lt flag where the circuit has one. Full tables: layerclass_hist_*.txt, layerclass_gates.txt.

- Per layer always: 2 T die (both layer outputs). Functional rule: #M ≥ 1–2, #C+#D ≥ 1 (min over families).
  S-rule (flagged families, 22–23 per w): #C+#D ≥ 4 on every layer, #M ≥ 1 (0 once).
- Natural circuits (ripple-xor, prefix, 18-gate LSB-first): per layer T/D/C/M = 2/1/3/1 → 7. So the "7 = 4
  compare + 3 move" reading holds with move = {min_j, max_j (T), enable p_j = s∧d_j (M)}; strict "≥ 3 M-type
  die" is not the right test (true in only ~1/3 of families at w=2).
- Shared gates: sort22 (9 gates) has no explicit flag; the bit-1 compare and move fuse into one mux
  (max1 = a1∧¬lt0 ∨ b1∧¬gt0, min1 = d1 ⊕ max1); d1 feeds the move only. The 17-gate MSB-first (2,3) circuit
  has no d_i at all (max_j = a_j ⊕ b_j ⊕ min_j, state updates reuse moved-bit gates). The 18-gate LSB-first one
  shares the flag and d1 only.
- So the savings below 7w−3 are NOT just "one shared XOR per bit + top AND/OR": the last-bit compare/move fuse
  and the identity max = a⊕b⊕min lets the comparison state reuse moved bits. Per pair this saved 2 at w=2, 1 at
  w=3 (17 vs 18); data does not show per-bit growth, but w ≥ 3 has few families.
- Bound to aim at: per layer kill ≥ 2 (T) + 4 (compare, S-rule) + 1 (enable) = 7, i.e. SORT(2,w) ≥ 7w − K.
  Proved lemmas see: G1/G5 the 2 T; reader_drop/first-reader 1 compare gate; Lemma O/U one more. Nobody counts
  the 3 interior compare gates (masked chain) or the enable. Data supports 6 per layer as the minimum at the last
  peeled layer and ≥ 7 elsewhere on the families available.
- (3) n keys: a d-type gate is a function of one bit position of TWO keys, so it serves one pair only; a key in
  two adjacent pairs needs two different d's (k_{i−1,j} ⊕ k_{i,j}, k_{i,j} ⊕ k_{i+1,j}). Cross-pair sharing exists
  but is of another kind: CheckerTwo reuses h_i in both borrows (h_i ⊕ t_{i−1}, h_i ⊕ t_i), and at w = 1 thresholds
  serve every pair at once (compare = move entirely, sharing ≈ 2n − 3). In networks, later comparators act on
  intermediate keys, so "d-type in the inputs" does not apply beyond the first layer.

## Thin masked open case (TwoKeyFive.lean:301) on the data (thin_*, 2026-12-15)

- 275 families × 4 variants (id, swap, dual, swap+dual) = 1100 rows: top-layer kill min 5 (w=2), 6 (w=3,4), 7 (w=5);
  1100 XOR-mask adversarial rewrites: min 5 at w=2, ≥ 8 at w ≥ 3. No kill-4 family: TwoKeyThinMaskedOpen not refuted.
- The open case (|KSet| = 3 and masked) occurs ONLY at w = 2 in the data (146 (g,t) cases, 20 distinct families);
  at w ≥ 3 every family has |KSet| ≥ 4 (so the proved `step5_of_K4` route applies there, on this data).
- In the open case the dead classes are always AND, OR, g (step 1, t := 0) and the masking gate g' = t'⊕h (step 2,
  `drop_one`), plus a 5th class X, never an output and never in KSet, in one of two shapes:
  A (34/146): X is a second t-collapser (another direct reader of t, or a child of g such as a1 ⊕ g, or the mux
  b0 ? a1 : b1) → step 1 kills ≥ 4;
  B (112/146): X depends on t' through g' and merges at t' = 0 with a sibling, typically the other key's low output
  bit (min1/max1) and a helper differing only on t' = 1 → step 2 kills ≥ 2.
  Proof plan suggested by the data: dichotomy "step 1 kills ≥ 4 or step 2 kills ≥ 2" in the masked case.
- Enable gate at interior layers (w ≥ 3, 105 family-layers): #M ≥ 1 always (min 1, once; Men type); a lower output
  bit dies in only 15/105; in 24 layers no order-flag gate exists at all. No fusion removing all move-type deaths.
