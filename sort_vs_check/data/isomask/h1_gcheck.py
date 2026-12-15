"""For each g meeting H_g and |KSet|=3 (top_i = top 0 := 0) with S2|t:=0 Masked, print what g|t:=0 and g|t:=1 are (const / atom / merge).
usage: python3 -I h1_gcheck.py family.json"""
import sys,numpy as np
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','cell33'))
import thinmask as tm
path=sys.argv[1]
c,cols,ok=tm.families(path); V=c['n']*c['w']; wp=c['w']; ctx=tm.Ctx(V)
G=[np.array(t,np.uint8) for t in cols[V:]]
S=list({g.tobytes():g for g in G}.values())
ti=0; S2=tm.image(ctx,S,[(ti,0)]); x,y=wp,2*wp
symnt={}
for h in S2:
    if not ctx.isTriv(h) and tm.sym2(ctx,h,x,y): symnt.setdefault(ctx.nm(h),h)
twovar={ctx.nm(f) for f in S2 if not ctx.isTriv(f) and tm.two_var_only(ctx,f,x,y)}
print('twovar',len(twovar))
for t,tq in ((x,y),(y,x)):
  S3=tm.image(ctx,S2,[(t,0)])
  if not tm.masked(ctx,tq,0,S3): continue
  for g in S2:
    if ctx.isTriv(g) or tm.sym2(ctx,g,x,y): continue
    if len({ctx.nm(g)}|twovar)!=3: continue
    good=True; kinds=[]
    for cc in (0,1):
        gc=g[ctx.sub(t,cc)]
        if ctx.isTriv(gc): kinds.append('const' if (gc==gc[0]).all() else 'atom'); continue
        if ctx.nm(gc) not in {ctx.nm(hh[ctx.sub(t,cc)]) for hh in symnt.values()}: good=False;break
        kinds.append('merge')
    if good: print('t',t,'g ok, g|t:=0,1 kinds',kinds, 'deps', [v for v in range(V) if ctx.dep(g,v)])
