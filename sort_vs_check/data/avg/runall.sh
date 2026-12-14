for n in 4 5; do for k in sort check checkbal; do
  if [ $k = sort ]; then M=$((n==4?10:12)); else M=$((n==4?6:8)); fi
  for s in $(seq 0 $M); do echo "$k $n $s"; done; done; done | xargs -P 8 -L 1 sh -c 'timeout 120 python3 maxsat.py $0 $1 $2 || echo "$0 $1 $2 timeout"' > table45.txt 2>&1
