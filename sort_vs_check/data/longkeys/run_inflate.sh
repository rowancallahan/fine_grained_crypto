C=../core/twokey6/circuits
for i in 0 1 2 3; do python3 inflate.py $C/w3_17.json $((i*400)) 40 60 $i inflate/w3_17_$i.json > inflate/w3_17_$i.log; done
for i in 0 1; do python3 inflate.py $C/long/long_3.json $i 40 60 1$i inflate/long3_$i.json > inflate/long3_$i.log; done
