"""Dump the 86-circuit sorter pool (reuses cut_stack/pool.py) to pool.json: {cell:[[name,gates,outputs],...]}"""
import sys, os, json
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','cut_stack'))
from pool import pool
res={}
for n,w in ((3,2),(3,3),(4,2),(4,3)):
    res[f'{n}_{w}']=[[nm,c.gates,c.outputs] for nm,c in pool(n,w)]
    print(n,w,len(res[f'{n}_{w}']),flush=True)
json.dump(res,open(os.path.join(HERE,'pool.json'),'w'))
