#!/bin/bash
# EIGHT hunt: class-level local search minimising max kill over the FULL menu (spec all), 4 jobs in parallel; output -> eight_ls.out
cd $(dirname $0)
L=../layermenu
jobs_list=(
"3 2 machine_sort_3_2.json 240 21 all"
"3 2 $L/ls_3_2_s0.json 240 22 all"
"3 2 $L/best_3_2.json 240 23 all"
"3 2 machine_sort_3_2.json 240 24 Zall"
"3 3 machine_sort_3_3.json 240 25 all"
"3 3 $L/best_3_3.json 240 26 all"
"3 3 $L/ls_3_3_s1.json 240 27 all"
"3 3 machine_sort_3_3.json 240 28 Zall"
)
printf '%s\n' "${jobs_list[@]}" | xargs -P 4 -I{} sh -c 'python3 hunt_ls.py {}' > eight_ls.out 2>&1
