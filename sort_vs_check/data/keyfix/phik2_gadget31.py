import sys, json
from phik2 import *
# hand gadget (3,1): wires 0,1,2 inputs
A=(0,1,1,0); AND=(0,0,0,1); OR=(0,1,1,1)
g=[(A,0,1),(A,0,2),(AND,3,4),(A,5,0),(A,3,2),(AND,6,7),(OR,6,7)]
json.dump(dict(n=3,w=1,gates=[[list(o),a,b] for o,a,b in g],outputs=[]),open('phik2_out/gad_3_1.json','w'))
ev=Ev2(3,1);print(ev.rls(g))
