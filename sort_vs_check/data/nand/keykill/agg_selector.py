import pickle
R=pickle.load(open('/tmp/claude-0/s/778134310358/scratchpad/sel.pkl','rb'))
cells={}
for nm,r in R.items():
    n,w=(int(nm[4]),int(nm[5])) if nm.startswith('kk_') else (int(nm[0]),int(nm[2]))
    cells.setdefault((n,w),[]).append((nm,r))
def mn(l): return min(l)
print('## (1) selectors: min over circuits of [max over (k,side)] / [min over all (k,side)]')
for cell,L in sorted(cells.items()):
    n,w=cell
    print(f'cell {cell} circuits={len(L)} 5w-1={5*w-1} nw={n*w}')
    for key in ['kill','dead','Msel','Msel_ext','Msel_b','dead_sel','dead_sel_ext','dead_sel_b','match']:
        hi=min(max(v[key] for v in r['selrows'].values()) for _,r in L)
        lo=min(min(v[key] for v in r['selrows'].values()) for _,r in L)
        # at argmax kill
        am=min(r['selrows'][r['best']][key] for _,r in L)
        print(f'  {key:13s} min-of-max={hi:4d} min-of-all={lo:4d} at-argmax-kill(min)={am:4d}')
print('## (2) two partners')
for cell,L in sorted(cells.items()):
    n,w=cell
    print(f'cell {cell} 5w-1={5*w-1}')
    print('  chain_ok (dead in S => dead in 2-key world) all:',all(v['chain_ok'] for _,r in L for v in r['two'].values()))
    for key in ['kill','dead','A_min','A_max','E_min','Ad_min','Ad_max','U_min','U_max','Ud_min','Ud_max']:
        hi=min(max(v[key] for v in r['two'].values()) for _,r in L)
        lo=min(min(v[key] for v in r['two'].values()) for _,r in L)
        am=min(r['two'][r['best']][key] for _,r in L)
        print(f'  {key:7s} min-of-max={hi:4d} min-of-all={lo:4d} at-argmax(min)={am:4d}')
    # how often Ud_max >= 5w-1 at best-chosen
    ok=sum(1 for _,r in L if max(v['Ud_max'] for v in r['two'].values())>=5*w-1)
    ok2=sum(1 for _,r in L if r['two'][r['best']]['Ud_max']>=5*w-1)
    ok3=sum(1 for _,r in L if max(v['Ud_min'] for v in r['two'].values())>=5*w-1)
    print(f'  circuits with some (k,s,pair) Ud>=5w-1: {ok}/{len(L)}; at argmax-kill: {ok2}/{len(L)}; with Ud_min (all pairs) >=5w-1 for some (k,s): {ok3}/{len(L)}')
