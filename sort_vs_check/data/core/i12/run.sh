#!/bin/bash
# 4 parallel lanes of annealing runs for the (I1)/(I2) stress test
cd "$(dirname "$0")/.."
run(){ timeout 1500 python3 i12_sa.py "$@" >> i12/runs.log 2>&1; }
( for m in I1 I2; do run 3 17 150000 ../machine/circuits/sort_2_3.json 11 $m i12/a_$m.json; run 3 20 150000 bottom_sa/ripple_3.json 12 $m i12/b_$m.json; done ) &
( for m in I1 I2; do run 3 22 150000 bottom_sa/prefix_3.json 13 $m i12/c_$m.json; run 3 24 150000 ../machine/circuits/sort_2_3.json 14 $m i12/d_$m.json; done ) &
( for m in I1 I2; do run 4 24 60000 ../machine/circuits/sort_2_4.json 21 $m i12/e_$m.json; run 4 28 60000 bottom_sa/ripple_4.json 22 $m i12/f_$m.json; done ) &
( for m in I1 I2; do run 4 30 60000 bottom_sa/prefix_4.json 23 $m i12/g_$m.json; run 4 32 60000 ../machine/circuits/sort_2_4.json 24 $m i12/h_$m.json; done ) &
wait
