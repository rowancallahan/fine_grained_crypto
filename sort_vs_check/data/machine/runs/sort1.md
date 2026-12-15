# SORT(n,1) helper log
- Exact MERGE(a,b) with sorted-input don't-cares (merge_exact.py): M(2,2)=6, M(2,3)>=9, M(3,3)>=10, M(2,4)>=10 (UNSAT below); larger timed out. No gain over comparator merges.
- n=5 whole-circuit exact S=15,14: running (30 min), results pending in runs/sort1/exact5_*.json.
- Resynth K=10 maxin=8 on n=6..12 (rs_run.py, 15 min each, seeds 1,2): pending; no improvement so far.
- Best sizes unchanged: 16,22,27,34,38,47,51,60 (n=5..12).
- n=5 exact: S=15 TIMEOUT(1800s), S=14 TIMEOUT(1800s); S=13 not run.
