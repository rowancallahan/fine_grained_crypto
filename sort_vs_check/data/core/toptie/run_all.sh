#!/bin/sh
# sequential budgets: r=9 sanity, then r=10, r=11 (K=3: both ties kill at most 3)
cd "$(dirname "$0")"
for r in 10 11 9; do
  LOG=logs/adaptive_w3_r${r}_K3.jsonl BUDGET=${BUD:-2400} python3 adv_tie.py 3 $r 3 adaptive tl=30 > logs/adaptive_w3_r${r}_K3.out 2>&1
done
