from synth import synth
# LSB-first block: inputs (c,a,b,s) -> (c', min, max); c = [suffix a > suffix b], s = [whole a > whole b]
rows=[]
for c in (0,1):
  for a in (0,1):
    for b in (0,1):
      for s in (0,1):
        cn = c if a==b else int(a>b)
        mn,mx = (b,a) if s else (a,b)
        rows.append(((c,a,b,s),(cn,mn,mx)))
for k in range(4,9):
    r=synth(4,rows,k,tlim=100); print(k,r,flush=True)
    if r not in (None,'unk'): break
# same, with c=0 (LSB block) and no s-dependence for c' only
rows0=[(x[0],x[1]) for x in rows if x[0][0]==0]
for k in range(3,9):
    r=synth(4,rows0,k,tlim=100); print('lsbblock',k,r,flush=True)
    if r not in (None,'unk'): break
# MSB block of LSB-first chain: only s' = c' (same as above) -> same
# no c' output needed (block for c-chain absent)
rows2=[(x[0],x[1][1:]) for x in rows]
for k in range(3,9):
    r=synth(4,rows2,k,tlim=100); print('outonly',k,r,flush=True)
    if r not in (None,'unk'): break
