import itertools, json
exec(open('exact22.py').read().split("B = int")[0])
cls=[41120, 64250, 26214, 13260, 12480, 53184, 4488, 52800, 64908]
# wires: list of (table) ; build gates choosing op4 over earlier wires (any polarity)
wires=list(var); gates=[]
for t in cls:
    done=False
    for x,y in itertools.combinations(range(len(wires)),2):
        for op in itertools.product((0,1),repeat=4):
            r=0
            for (p,q),f in zip(((0,0),(0,1),(1,0),(1,1)),op):
                if f: r|=(wires[x] if p else wires[x]^FULL)&(wires[y] if q else wires[y]^FULL)
            if norm(r)==t: gates.append((list(op),x,y)); wires.append(r); done=True; break
        if done: break
    assert done
want=[]
c={'n':2,'w':2,'gates':gates}
# outputs: find exact wires up to complement
outs=[]
for o in OUT:
    outs.append(next(i for i,wt in enumerate(wires) if norm(wt)==o))
c['outputs']=outs
# fix polarity so outputs exact: complement gate op & propagate: simply flip op4 of the gate and adjust consumers
tabs=list(var)
json.dump(c,open('opt_2_2.json','w'))
print(len(gates))
