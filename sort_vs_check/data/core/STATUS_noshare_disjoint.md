# STATUS: disjoint comparisons, no-sharing

1. Proved, but only from input support: k disjoint comparisons of w-bit keys need k(2w-1) gates (two: 2(2w-1) = 2*CMP_proved, c = 0).
2. This is NOT a structural no-sharing result: it re-uses the single-comparison essential-variable bound (`inputSupport_card_le`) and says nothing relative to a stronger bound.
3. The real content is relative to a stronger single bound L: `CmpDirectSumOpen c` (2 disjoint comparisons >= 2L - c) is OPEN; it must use comparison structure (false for arbitrary functions: Uhlig, Paul).
4. The Blum-Seysen style kill (fix c,d to constants, count dead gates) is stated as `DisjKillOpen kappa` (OPEN); with kappa = 2w-1 it gives the mixed bound CMP_true + CMP_proved. Not proved: needs a circuit-restriction/gate-elimination argument for gates that mix (a,b) with (c,d).
5. Solver: w=1 exact 2 = 2*1 (c = 0). w=2: 8 UNSAT earlier; 9 still unresolved (all 28 first-gate cubes and one plain run hit the 115 s cap here), so value in [9,10]; c >= 1 at w=2 is NOT established.

## Theorems (`SortVsCheck/NoShareDisjoint.lean`, axioms: propext, Classical.choice, Quot.sound)
- `ComputesDisjLE k w C`: C has k*(2w) inputs, k outputs, output r = LE w (block r) (`blockOf`, disjoint blocks via `pos`).
- `disjLE_reads`: every input bit of every block is in `C.inputSupport`.
- `disjLE_size_add_ge`: `k*(2w) <= C.size + k`.
- `disjLE_size_ge`: `k*(2w-1) <= C.size`.  `two_disjLE_size_ge`: `2*(2w-1) <= C.size` (c = 0 relative to CMP_proved only).
- `cmpDirectSumAt_proved`, `cmpDirectSumAtK_proved`: the conclusion of the direct sum holds for every L <= 2w-1.
- `cmpDirectSumOpen_mono`, `cmpDirectSumOpenK_mono`: monotone in c.
- `mixed_of_kill`: `DisjKillOpen kappa` gives `L + kappa w <= size` for any single-comparison bound L.
- `mixedDirectSumOpen_of_kill`: kappa >= 2w-1 gives `MixedDirectSumOpen 0`.
- `mixed_to_direct_of_le`: if L <= 4w-3 the mixed bound is a direct sum with c' = c + 2w-2 (grows with w: the mixed bound alone is not a constant-c direct sum).

## Open (named Props, no sorry)
`CmpDirectSumOpen c`, `CmpDirectSumOpenK c k` (k L - k c), `DisjKillOpen kappa`, `MixedDirectSumOpen c`.

## Solver (data/core/jobs_sat.py 4 2 cmp01+cmp23, 2-min cap)
w=1 (n=4): G=2 SAT, exact 2.  w=2: no new result (G=9 timeout, 28 cubes + plain). Known from OVERLAP.md section 4 (g): >= 9, <= 10. If 9 is SAT, direct sum fails by 1 at w=2 (5+5 = 10); if UNSAT, c = 0 at w=2.
