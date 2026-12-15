# ISO_ADV: families with an exact sorter minimising the max over all 2n isolation fixings iota_{k,c}

Scripts: `iso_adv.py` (builder: `FamK` = Fam with per-restriction class sets for ALL 2n fixings at once; blockzero masked arithmetic;
a gate is rejected if its restricted class is trivial/duplicate under ANY iota_{k,c}; explicit lost gates only for x_i^y_l (n), the n top outputs,
and the pass-through low outputs; middle top outputs via `unmask_mid` = two lost gates), `iso_adv_run.py n w secs nproc [slack]` (sweep of
mask-pool parameters/seeds, evaluates with isolation.run = verify_sl.checks (SL valid, sorter exact) + kill + kill'_dce), `iso_adv_out.txt` (raw log),
best families `isoadv_n_w_{ordinary,dce}.json` (all re-verified with `verify_sl.py`: SLvalid, sorter_exact).
Key mechanism: masks are XORs of LOW bits y (any key's, including key k's own, which stay variables under iota), so the masked wire restricts to
target^mask, a non-constant class that survives under every fixing; only the n tops and the rank-0/rank-(n-1) pass-through outputs are lost.

## Results (best over families built in the 60-200 s x 4-proc budget; max = min over fixings in every row except (3,3) kdce 92/91, (3,4) 117/109, (3,5) 126/121, (4,3) 112/112)
| cell | built/failed | N | max ordinary kill (all 2n equal) | 4w-2 | 4w+4n-10 | max kill'_dce | vs target |
|---|---|---|---|---|---|---|---|
| (2,3) | 90/1100 | 158 | 8  | 10 | 10 | 158 (=N, residual is 1 key) | kill BELOW both |
| (2,4) | 318/1024 | 194 | 10 | 14 | 14 | 194 | below both |
| (2,5) | 633/1498 | 237 | 12 | 18 | 18 | 237 | below both |
| (2,6) | 707/1036 | 279 | 14 | 22 | 22 | 279 | below both |
| (3,2) | 0/33603 (+0/18000 with slack 2,4) | - | - | 6 | 10 | - | build FAILS |
| (3,3) | 26/511 | 762 | 9  | 10 | 14 | 92 | kill below both; kdce 6.5x target |
| (3,4) | 38/223 | 1017 | 10 | 14 | 18 | 117 | kill below both; kdce 6.5x |
| (3,5) | 17/67 | 1417 | 11 | 18 | 22 | 126 | kill below both; kdce 5.7x |
| (4,2) | 0/2609 | - | - | 6 | 14 | - | build FAILS |
| (4,3) | 77/126 | 1234 | 12 | 10 | 18 | 112 | kill below 4w+4n-10, NOT below 4w-2; kdce 6x |
Ordinary kill ~ 2w+2n-2 (n=2: 2w+2; (3,3) reached 9 = one less) on every built cell: constant n+n+(n-2)+(w-1) forced + O(1), independent of N.

## Findings
* Ordinary kill: every built cell is BELOW 4w+4n-10, i.e. the ordinary-kill form of IsolationStep with a = 4 is FALSE at (2,3..6), (3,3..5), (4,3) for these families
  (previous best stored families had 23-45). Below 4w-2 at all n<w cells ((2,w), (3,4), (3,5), (3,3)); (4,3) = 12 > 10. The gap grows with w (slope 2 vs 4).
* kill'_dce is NOT beaten: masked values stay in the residual cone (M_dce ~ 90% of N) but N ~ 760-1430 leaves kdce 92-126 at n=3,4 vs 14-22 (n=2: kdce = N = B(2,w)-type base, trivially
  >= 4w-2). So the semantic (dce) form of IsolationStep survives; a counterexample would need small N AND a cone containing the masks (the adversary trade-off of ADV_SEM).
  Best kdce not obtained by pool tuning (plit 0.6-1.0, nmask 2-3); the dce-best and ordinary-best coincide in every cell.
* Forced collision at (3,2), (4,2) (w=2): y-space has n(w-1) = 3 / 4 variables; builds die after ~10 gates (rc sizes 8-12 per fixing) because the mask products need DISTINCT
  restricted classes under all 2n fixings simultaneously and the pool of cheap y-classes (12 literal-ANDs, few XORs on 3 vars) is exhausted. Allowing 2-4 extra lost gates (slack) did not help.
* n=2 caveat: kill'_dce = N, so only the ordinary column is informative there; the B(2,w) base (natural ~3w) is not affected.
