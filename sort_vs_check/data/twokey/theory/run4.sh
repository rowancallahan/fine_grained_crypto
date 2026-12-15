#!/bin/bash
cd "$(dirname "$0")"
xargs -P 4 -L 1 bash -c 'f=hunts4/w$0_$4_$5_s$3.json; CAP=85 timeout 118 python3 ls_peel.py $0 $1 $2 $3 $4 $5 $6 > $f 2>/dev/null || echo "{\"w\":$0,\"start\":\"$4\",\"mode\":\"$5\",\"seed\":$3,\"result\":\"TIMEOUT\"}" > $f' < jobs4.txt
