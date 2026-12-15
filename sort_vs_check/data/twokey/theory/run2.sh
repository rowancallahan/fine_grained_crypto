#!/bin/bash
cd "$(dirname "$0")"
xargs -P 4 -L 1 bash -c 'f=hunts2/w2_$0_B$1_$2_s$3.json; timeout 118 python3 adv_top.py 2 $3 $1 $0 100 $2 > $f 2>/dev/null; rc=$?; [ $rc -ne 0 ] && echo "{\"menu\":\"$0\",\"B\":$1,\"forbid\":\"$2\",\"s\":$3,\"result\":\"TIMEOUT\"}" > $f; true' < jobs2.txt
