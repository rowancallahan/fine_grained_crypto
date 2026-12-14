from synth import synth
rows=[]
for c in (0,1):
  for a in (0,1):
    for b in (0,1):
        s = c if a==b else int(a>b)
        rows.append(((c,a,b),(s,a&b,a|b)))
for k in range(3,9):
    r=synth(3,rows,k,tlim=100); print('msb',k,r,flush=True)
    if r not in (None,'unk'): break
