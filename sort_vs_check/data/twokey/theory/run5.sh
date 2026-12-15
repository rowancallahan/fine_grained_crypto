#!/bin/bash
cd "$(dirname "$0")"
xargs -P 4 -L 1 bash -c 'f=hunts5/seed$1_$2.json; CAP=100 timeout 118 python3 ls_slack.py $0 $1 $2 $3 > $f 2>/dev/null || echo "{\"seed\":$1,\"start\":\"$2\",\"result\":\"TIMEOUT\"}" > $f' < jobs5.txt
