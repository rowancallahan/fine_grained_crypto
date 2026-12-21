#!/bin/bash
S=data/core/adversary
run() { .lake/build/bin/adversary mut $1 $2 $3 $4 $5 $6 > $S/mut/m$1_s$3_$7.out 2>&1; }
export -f run; export S
{
for mode in 0 1 2; do for seed in 1 2; do
 echo "run $mode 30000 $seed 24 data/core/twokey6/circuits/w3_17.json 73 w3c73"
 echo "run $mode 30000 $seed 24 data/core/twokey6/circuits/s23plus1_k4.json 166 w3s166"
 echo "run $mode 6000 $seed 34 data/astra/four_mask.json 0 w4mask"
 echo "run $mode 6000 $seed 32 data/core/twokey6/circuits/w4_grow_e1_k3_s2.json 0 w4grow"
done; done
} | xargs -P 3 -I{} bash -c "{}"
echo ALLDONE > $S/mut/done
