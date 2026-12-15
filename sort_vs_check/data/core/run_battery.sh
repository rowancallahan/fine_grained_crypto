#!/bin/bash
# runs each line of ${B:-battery.txt} (n w jobs) with jobs_sat.py, 3 in parallel, per-G timeout 900 s
cat ${B:-battery.txt} | xargs -P 3 -L 1 sh -c 'python3 jobs_sat.py $0 $1 $2 40 900 > out_$0_$1_$(echo $2 | tr + _).log 2>&1'
