# SORT(3,2) / SORT(2,3) tightening — status

Windows unchanged: SORT(3,2) in [12,27], SORT(2,3) in [11,17]. No new circuits, no new refutations.

## Runs (sat.py sort n w s cadical153 extra=2, 4 cores in parallel, 30 min cap each)
| problem | size | result |
|---|---|---|
| SORT(2,3) | 16 | no result in 30 min (timeout/killed) |
| SORT(2,3) | 15 | no result in 30 min (timeout/killed) |
| SORT(3,2) | 26 | no result in 30 min (timeout/killed) |
| SORT(3,2) | 24 | no result in 30 min (timeout/killed) |

Timed-out runs refute nothing and find nothing. Output files were empty (the worker was restarted mid-run, so
the exact stop reason is unknown); they are not kept.

## Tools
`verify.py FILE.jsonl` brute-forces every sort circuit in a jsonl (checked: construct.py's 27-gate SORT(3,2), 18-gate SORT(2,3)).

## Not yet tried
Hand constructions (shared merge comparators), SAT resynthesis of windows of the 27-gate circuit, SAT at sizes closer to the
bounds with a stronger solver (kissat not installed here).
