#!/bin/bash
# runs hunt_ls.py jobs 4 at a time, 100 s each; output -> hunt_ls.out
cd $(dirname $0)
L=../layermenu; K=../keyfix
jobs_list=(
"3 2 $L/best_3_2.json 100 2 top"
"3 2 $L/ls_3_2_s0.json 100 3 top"
"3 2 $L/ls_3_2_s2.json 100 4 top"
"3 2 $K/plain_3_2.json 100 5 top"
"3 2 $L/best_3_2.json 100 6 bot"
"3 2 $L/ls_3_2_s0.json 100 7 bot"
"3 2 $L/best_3_2.json 100 8 Z00"
"3 2 $L/best_3_2.json 100 9 top_bot"
"3 3 $L/best_3_3.json 100 10 top"
"3 3 $L/ls_3_3_s2.json 100 11 top"
"3 3 $L/best_3_3.json 100 12 bot"
"3 3 $L/ls_3_3_s2.json 100 13 mid"
"3 3 $L/best_3_3.json 100 14 Z00"
"3 3 $L/best_3_3.json 100 15 top_bot"
"3 3 $L/ls_3_3_s1.json 100 16 top"
"3 3 $L/best_3_3.json 100 17 Zall"
)
printf '%s\n' "${jobs_list[@]}" | xargs -P 4 -I{} sh -c 'timeout 160 python3 hunt_ls.py {} 2>&1 | tail -2' > hunt_ls.out
