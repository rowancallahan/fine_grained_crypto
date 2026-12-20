"""export the test circuits as JSON: {"n","w","circuits":[[[a,b,tt],...],...]}, tt = 4-bit table indexed 2*va+vb.
inputs: var = level*2 + key (level 0 = top)."""
import pickle,json
S='/tmp/claude-0/s/601994350410/scratchpad/'
def tt(op): f10,f01,f11=op; return (f01<<1)|(f10<<2)|(f11<<3)
def conv(g): return [[a,b,tt(op)] for a,b,op in g]
sets={'w3_17':(6,3,list({**pickle.load(open(S+'sort23_1.pkl','rb')),**pickle.load(open(S+'sort23_2.pkl','rb'))}.values())),
      'w3_18':(6,3,list(pickle.load(open(S+'s23plus1.pkl','rb')).values())),
      'w3_19':(6,3,list(pickle.load(open(S+'s23plus2.pkl','rb')).values())),
      'w2_pool':(4,2,[g for g,oi in pickle.load(open(S+'weighted/sort22.pkl','rb'))])}
for name,(n,w,cs) in sets.items():
    # dedupe families as degsix.py did for w3_17 (dict merge)
    json.dump({'n':n,'w':w,'circuits':[conv(g) for g in cs]},open(f'circuits/{name}.json','w'))
    print(name,len(cs))
