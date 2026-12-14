#!/bin/bash
cd "$(dirname "$0")"
xargs -P 4 -L 1 bash -c 'f=hunts3/s$0_seed$2_$3_fr$5.json; timeout 118 python3 ls_z.py $0 $1 $2 $3 $4 $5 > $f 2>/dev/null || echo "{\"s\":$0,\"seed\":$2,\"start\":\"$3\",\"freeze\":$5,\"result\":\"TIMEOUT\"}" > $f' < jobs3.txt
