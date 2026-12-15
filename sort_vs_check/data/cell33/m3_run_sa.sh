#!/bin/bash
# runs m3_sa.py on every stored 3-key seed (m3/seeds.txt); 4 parallel; secs per seed = $1
cd "$(dirname "$0")"
awk '{print $3}' m3/seeds.txt | xargs -P 4 -I{} bash -c 'b=$(echo {} | tr "/" "_" | sed "s/^\.\.//"); timeout 120 python3 m3_sa.py {} '"$1"' 1 m3/sa/$b' > m3/sa_runs.out 2>&1
