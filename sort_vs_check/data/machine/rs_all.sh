cd /home/user/fine_grained_crypto/sort_vs_check/data/machine
for n in 6 7 8 9 10 11 12; do
 python3 rs_run.py $n 900 10 8 $1 >> runs/sort1/rs_$1.log 2>&1
done
