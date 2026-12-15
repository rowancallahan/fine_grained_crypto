import sys, json
c = json.load(open(sys.argv[1])); n, w, V = c['n'], c['w'], c['inputs']
names = [f"{'ab'[i]}{j}" if n == 2 else f"k{i}b{j}" for i in range(n) for j in range(w)]
nm = list(names); opn = {(0,0,0,1):'AND',(0,1,1,1):'OR',(0,1,1,0):'XOR',(1,0,0,1):'XNOR',(1,1,1,0):'NAND',(1,0,0,0):'NOR',(0,0,1,0):'a&~b',(0,1,0,0):'~a&b',(1,0,1,1):'a|~b',(1,1,0,1):'~a|b'}
outs = {o: k for k, o in enumerate(c['outputs'])}; cons = {}
for g, (t, a, b) in enumerate(c['gates']):
    for x in (a, b): cons.setdefault(x, set()).add(V + g)
for g, (t, a, b) in enumerate(c['gates']):
    w_ = V + g; o = opn.get(tuple(t), str(t))
    print(f"g{w_}: {nm[a] if a<V else 'g%d'%a} {o} {nm[b] if b<V else 'g%d'%b}" + (f"   OUT[min/max bit {outs[w_]}]" if w_ in outs else "") + f"   fanout {len(cons.get(w_, ()))}")
    nm.append(f"g{w_}")
