# Adversarial test of NandKeyStep6 (per-key drop in M), data only

Quantity: for a NAND circuit's function family S (live gates; M = distinct non-constant, non-projection gate functions,
negated projections counted), `drop = max over key k, side c in {0^w,1^w} of M(S) - M(S|rho)`, where M(S|rho) counts distinct
non-constant non-projection restrictions to the subcube. All circuits are exact sorters (exhaustive truth-table check on
every accepted move and again in `summarize.py`). Bit 0 = MSB, key i bit j at position i*w+j, ascending.

Files: `keystep_lib.py` (truth-table engine, NAND sorter networks, B2->NAND lazy-polarity map), `run_constructions.py`,
`anneal_drop.py` (rewire-annealer, spare/mask gates, 105-110 s per run), `monotone_test.py`, `summarize.py` (re-verifies every
json, writes `keystep_adv/best_n_w.json` = best circuit per cell with gate list, outputs, per-(k,c) drops).
Raw: `keystep_adv/anneal_*.json`, `constructions_out.json`, `monotone_out.txt`.

## Result (min over everything tried of max-drop; n+1 = number of keys)
| keys | w | best max drop | M of that family | 6w | 5w-1 | comparison |
|---|---|---|---|---|---|---|
| 4 | 1 | 6 | 20 | 6 | 4 | = 6w (aux, w<3) |
| 4 | 2 | 19 | 75 | 12 | 9 | 1.6 x 6w (aux) |
| 4 | 3 | 43 | 122 | 18 | 14 | 2.4 x 6w, 3.1 x (5w-1) |
| 5 | 1 | 6 | 30 | 6 | 4 | = 6w (aux) |
| 5 | 2 | 22 | 121 | 12 | 9 | 1.8 x 6w (aux) |
| 5 | 3 | 63 | 230 | 18 | 14 | 3.5 x 6w, 4.5 x (5w-1) |
Families: `keystep_adv/best_{keys}_{w}.json`. No family with drop < 6w found in any cell; no counterexample to the local
per-family drop >= 6w for w >= 3 (and none for w=1,2 either, equality at w=1).

## Sources (max drop, before annealing -> after)
- NAND comparator networks (11w-3 comparator, 5-gate w=1 comparator), best 4/5-key networks: (4,3) 50, (5,3) 81; unoptimal
  networks (bubble/insertion) worse (75, 100). w=4: (4,4) 70 vs 6w=24.
- B2 circuits (data/machine) mapped lazily to NAND: (4,3) 108, (5,3) 193; (5,1) 7, (4,2) 35, (5,2) 29 (the smaller B2 circuits give the smaller drops).
- Annealing (random input rewiring that keeps the sorter exact, outputs retargeted to equal-function wires, 12 spare gates,
  accept if max-drop non-increasing, lexicographic with M): (4,3) 45->43 with a chained second run, (5,3) 64->63, (4,2) 21->19, (5,2) 31->22.
  The drop tracks circuit size: annealing mostly deletes gates; the w=3 optima still have 120-230 live functions.
- Masking (b): seeding spare gates with XOR(u,v) networks (4 NAND each) of random input pairs, `mask` runs: (4,2) 21, (4,3) 45,
  (5,1) 8; never below the unmasked run, consistent with monotonicity below (extra members only add to the drop unless
  they let consumers be rewired, which the annealer is free to do and did not exploit).
- Not run: twokey/newupper/keyfix/layermenu B2 families (they are B2 class families, not NAND circuits; the machine circuits
  above are the same B2 source); no NAND-SAT for sorters at these sizes (see NAND.md: timeouts).

## Monotonicity
Adding a member g to S: M(S) rises by 1 if g is a new non-trivial function (else 0), M(S|rho) rises by 0 or 1, so the
drop per (k,c) is non-decreasing. Verified numerically: 9000 random member additions on random NSL families in cells
(3,1) (3,2) (4,1) (4,2) (2,3) (5,1), 0 violations (`monotone_out.txt`). Consequence: the minimum drop is attained on
subset-minimal families, i.e. circuits with dead gates pruned; it suffices to search circuits.

## Caveats
Heuristic search, 2-minute caps; the annealer is a local search from size-heavy seeds, so true minima may be lower (true
optimal NAND sorters are much smaller than these: the (4,3) circuits here have 122-215 gates). Drops are bounded by M, so
any drop < 6w needs M within a small multiple of 6w on the restricted side; the data show drop roughly 0.35 M. Only
w=1 hits 6w exactly (and w<3 is outside the claim).
