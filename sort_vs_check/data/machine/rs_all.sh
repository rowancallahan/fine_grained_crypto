cd /home/user/fine_grained_crypto/sort_vs_check/data/machine
for n in 12 11 10 9 8 7 6; do
 python3 rs_run.py $n 600 $2 $3 $1 > runs/sort1/rs_${n}_$1.log 2>&1
done
