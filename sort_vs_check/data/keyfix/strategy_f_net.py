import json, sys
from kf import network_sorter
from strategy_f import run
bub4=[(0,1),(1,2),(2,3),(0,1),(1,2),(0,1)]
for n,w,net in [(3,4,None),(4,3,None),(5,2,None),(4,4,None),(3,5,None),(4,3,bub4),(4,2,bub4),(5,3,None)]:
    fn=f'/tmp/net_{n}_{w}_{len(net or [])}.json'
    json.dump(network_sorter(n,w,net),open(fn,'w')); run(fn)
