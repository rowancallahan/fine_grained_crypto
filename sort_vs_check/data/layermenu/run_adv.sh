#!/bin/bash
# budgeted adversary attempts: cap = per-item loss allowed for intermediate classes (outputs exempt)
for cell in "3 2" "3 3" "4 2" "4 3"; do
 for mode in chain top; do
  for cap in 0 8 16 32 64; do
   timeout 400 python3 lmadv.py $mode $cell $cap 0 8 90
  done
 done
done
