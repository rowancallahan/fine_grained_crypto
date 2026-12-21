C=../core/twokey6/circuits
for i in 0 1; do python3 inflate.py $C/long/long_4.json $i 30 50 2$i inflate/long4_$i.json > inflate/long4_$i.log; done
python3 inflate.py $C/long/long_5.json 0 20 40 30 inflate/long5_0.json > inflate/long5_0.log
python3 inflate.py $C/long/long_8.json 0 12 30 40 inflate/long8_0.json > inflate/long8_0.log
