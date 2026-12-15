# Hunt for counterexamples to the sub-lemmas of PROOF.md (n = 3, w' in {2,3})

All numbers are from scripts in this directory; every run was capped at about 2 minutes. "Kill" = N(S) - N(S|rho) recomputed from scratch from the circuit
(exact sorter check `kf.sort_ok`, truth tables over all 2^(3w') inputs); an independent cross-check of the Z kills against `keyfix/verify_sl.py` was done for the layermenu
families in `layermenu/xcheck.py` (not repeated). Notation as in PROOF.md: T tops, X = {A3,M3,O3}, R_t readers of top t, Q_c = {tops = c}, C(c) = classes constant on Q_c.

## Regions searched
* NAT   : 27 sorter families from the repo (natural nets, `best_*`, `bestZ_*`, `ls_*`, `plain_*`, `adv_*` (keyfix/twokey), `gen_*_1000_*` (chain masks), `adv_chain/adv_top`), + the two optimal-size machine
          sorters (`machine_sort_3_2.json` 27 gates, `machine_sort_3_3.json` 54 gates; converted from `data/machine/circuits`). Files: `stats.out`, `chain_check.out`.
* PART  : the 48 partial masked families in `layermenu/partial/` (not sorters, no outputs): only the output-free claims (Lemma 1 forms) are testable.
* MASK  : 69 NEW masked sorters, `blockzero`-style top-layer-masked builder (`lmadv.build('top',3,3,...)`) with per-item loss accounting restricted to the top layer items (`hunt_masked.py top 3 3 {-1,30} ...`) and a (3,2) chain builder (cap < 0); thin families among them: 19. Files `chain_check_masked.out`, `lemma_out_masked.out`.
* LS    : class-level local search (`layermenu/localsearch.py` via `hunt_ls.py`) minimising the max kill over a CHOSEN item subset (top layer / bottom layer / middle / Z(0,0) alone / top+bottom / all Z),
          start from `best_*`, `ls_*`, `plain_*`, machine sorters, 45-100 s each (`hunt_ls.out`, `hunt_ls2.out`, `run_hunt_ls.sh`); every output re-verified from scratch against the full menu. Best circuits in `circuits/`.
* BUILDER-ACC : masked builders `lmadv.py chain/top` with accounting for ONE item (top0) and caps 4..250 at (3,2) and 4..40 at (3,3).

## Table: sub-lemma -> region -> result
| # | sub-lemma (PROOF.md) | region | result |
|---|---|---|---|
| 1 | Lemma 1: kill(Z(j,c)) >= |R_j u C_j(c)| (all layers) | NAT+PART (63 families, 2 widths, all (j,c)) | no counterexample (`layer_summary.out`) |
| 2 | single-variable form kill(t:=c) >= |R_t u C_t(c)| (B3) | all 63 families, 3 tops x 2 c = 354 checks | no counterexample |
| 3 | ManyKey: kill(Z(0,c)) >= 6 | NAT+MASK+LS (~110 sorters) | holds; minimum actually observed 17 ((3,2), `ls_3_2_s2`, `hls_3_2_top_s3`) and 18 ((3,3)) |
| 4 | **Target**: some Z(0,c) has kill >= 7 (T) | NAT+MASK+LS | holds with large slack: min over families of max_c kill(Z(0,c)) = 17 (3,2), 18 (3,3); kill >= 22 on masked top builders (min over c) |
| 5 | (B4) first reader overall is not in X; M3 is never a first reader | NAT+MASK (all sorters) | no counterexample |
| 6 | (S2) AND/OR-type first reader => |R_t| >= 2 | NAT+MASK | no counterexample (AND-type first readers occur in `ls_3_2_s0/s1`, `machine_sort_3_2`: they have |R_t| = 2..4) |
| 7 | (S3) a class reading two tops has another reader of one of them | NAT+MASK (test (d) in `lemma_out.py`) | no counterexample |
| 8 | (L-II) Step II: kill(Z(0,c)) - kill(t:=c) >= 4 for every t, c | NAT+MASK+LS, 6 pairs per family | no counterexample (`chain_check.out` column fails) |
| 9 | Claim B hypothesis: exists (t,c) with |R_t u {a_c}| >= 3 | NAT: 24 of 27 families; the 3 exceptions are THETA ("thin"): `gen_3_2_1000_0`, `gen_3_2_1000_2`, `gen_3_3_1000_0`; MASK: 19 of 69 are thin | thin families exist (so THETA0 is not vacuous); all have kill >= 22 (min over c) and |R| = 3, |R u X| = 6 |
| 10 | THETA structure: every thin family has singleton XOR-type first readers, o* AND-type, no top literal read by o* | 22 thin families (3 NAT + 19 MASK) | as predicted (`chain_check*.out`, `lemma_out*.out`) |
| 11 | Lemma O (O-and): inputs of o* constant on Q_{c*}, non-trivial members, for the predicted c* | the 14 NAT + 68 MASK families whose o* is AND/OR-type and reads no top literal | no counterexample |
| 12 | Lemma O (O-xor): inputs equal up to ~ on Q_c for both c; later input in D_c, not in X, not a first reader | the 4 NAT families (`best_*`, `bestZ_*`) whose o* is XOR-type and reads no top literal (the 1 XOR-type MASK family reads a top literal: skipped) | no counterexample |
| 13 | THETA0 conclusion: C(c*) contains a member outside X u R | the 22 thin families | holds; extras: 3 (`hunt_top_3_3_top_cap4_s2`, kill 28), 6 (`gen_3_3_1000_0`), 53, 55 ((3,2) gen) |
| 14 | THETA1 (an AO-top, R_t = {A3,O3}) | no family in any region has it | UNTESTED. No instance found; the argument of section 5 has no numerical backing |
| 15 | smaller-than-thin attempt: build a masked family whose top kill is <= 7 (counterexample to T) | BUILDER-ACC: single item top0, chain/top builders | chain/top (3,2): 'mand failed' for every cap in {8,10,12,16,24,40,64,100,150,250} (8 seeds each). top (3,3): builds exist for caps 4..30 with kill(Z(0,0)) = 22 (min over 69 builds), 28 (seed 2), 35, 41-47; none below 22 |
| 16 | class-level search for a family with small top kill | LS: top, Z00 alone, bottom, mid, top+bottom, all-Z at (3,2),(3,3), from 6 starts | min max-kill: top 17 (3,2) / 18 (3,3); bottom 17 / 21; mid 21; Z(0,0) alone 20; (best natural 21). Nothing near 7. N inflates (30 -> 84) when one layer is optimised |
| 17 | syntactic bound |R_j u O_j| >= 7 for some layer j | NAT | holds in all 27 (tight: 7 at `gen_3_2_1000_1/2`, `gen_3_3_1000_0`) but for single layers the minimum is 6 (`min_j |R_j u O_j|` = 6 = 2n); the argument does NOT use this bound |
| 18 | sum trick kill(Z(0,0)) + kill(Z(0,1)) >= 13 | NAT+MASK | holds (trivially, kills >= 17); not needed by the proof |

## Observations that shaped the proof
* Thin families are exactly those whose every top variable has one XOR-type reader (masking); there the first output o* is an AND of two members that are constant on a top subcube Q_c (the "masked AND"): the 3..55 classes
  in C(c) \ (X u R) are the pre-image products (e.g. `r_s & ~v_s` = s & ~v_s, `r_s & v_{s'}`), not consumers of readers in general (`thin_extras.py`).
* The static count X u P u R cannot exceed 6 for a thin family, which is why a semantic extra class (Lemma O/U) is unavoidable.
* Minimal sorters are not minimisers of the top kill: `machine_sort_3_2` (27 gates) has max kill 18, as the best local search; its first readers are AND-type (|R_t| = 3,2,2).

## Reproduce
    cd sort_vs_check/data/cell33
    python3 stats.py                       # per-family table (stats.out)
    python3 layer_summary.py               # Lemma 1 / single-variable checks, minima per layer role
    python3 chain_check.py [files]         # P0..P5 (readers, XOR/AND types, step II, thin classification)
    python3 lemma_out.py [files]           # Lemma O / U numerics, Fact S3, thin witnesses
    python3 thin_extras.py file [c]        # earliest classes of C(c) \ (X u R) in a thin family
    python3 hunt_masked.py top 3 3 30 1 120 top 45   # masked builder with top-layer-only accounting (writes hunt_*.json)
    python3 hunt_ls.py 3 2 ../layermenu/best_3_2.json 100 2 top   # local search on a chosen item subset
