cd /home/user/SortVsCheck/data/experiments
for a in "2 1 2 0" "2 1 3 0" "3 1 6 0" "3 1 7 0" "3 1 8 0" "2 2 9 0" "2 2 10 0" "2 2 9 2"; do
 timeout 120 python3 e2.py $a || echo "{\"n,w,s,extra\":\"$a\",\"result\":\"TIMEOUT120\"}"
done > e2.jsonl 2>&1
