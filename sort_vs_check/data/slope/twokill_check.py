#!/usr/bin/env python3
"""usage: twokill_check.py L D K [dir]   (reads frontier_L{L}_D{D}.meta, chunk_L{L}_i_of_K.out). Exit 0 only if complete."""
import sys,re,os
L,D,K=map(int,sys.argv[1:4]); d=sys.argv[4] if len(sys.argv)>4 else '.'
bad=[]; fams=set(); tot=0
meta=open(os.path.join(d,f'frontier_L{L}_D{D}.meta')).read().strip()
m=re.fullmatch(r'L=(\d+) D=(\d+) cap=(\d+) count=(\d+) checksum=([0-9a-f]{16})',meta)
if not m or int(m[1])!=L or int(m[2])!=D: print('FAIL: bad meta',meta); sys.exit(1)
cap,count,cs=int(m[3]),int(m[4]),m[5]
exp_hdr=f'FRONTIER count={count} checksum={cs} cap={cap}'
for i in range(K):
    p=os.path.join(d,f'chunk_L{L}_{i}_of_{K}.out')
    if not os.path.exists(p): bad.append((i,'missing')); continue
    lines=open(p).read().split('\n')
    if lines and lines[-1]=='': lines.pop()
    comp=[l for l in lines if l.endswith(' COMPLETE')]
    if len(comp)!=1 or lines[-1]!=comp[0]: bad.append((i,'no single final COMPLETE line')); continue
    c=re.fullmatch(rf'CHUNK {i}/{K} L={L} D={D} states=(\d+) found=(\d+) COMPLETE',comp[0])
    if not c: bad.append((i,'COMPLETE line mismatch: '+comp[0])); continue
    if lines[0]!=exp_hdr: bad.append((i,'frontier header mismatch: '+lines[0])); continue
    fl=[l for l in lines if l.startswith('FAMILY')]
    if len(fl)!=int(c[2]): bad.append((i,'found count mismatch')); continue
    # expected states in chunk i: indices i, i+K, ...
    if int(c[1])!=len(range(i,count,K)): bad.append((i,f'states {c[1]} != expected {len(range(i,count,K))}')); continue
    tot+=int(c[1]); fams.update(fl)
if not bad and tot!=count: bad.append(('sum',f'states sum {tot} != frontier {count}'))
if bad:
    print('FAIL: INCOMPLETE/INVALID'); [print('  chunk',*b) for b in bad]; sys.exit(1)
print(f'OK: L={L} D={D} K={K} cap={cap} all chunks COMPLETE, states={tot}={count}, distinct families found={len(fams)}')
for f in sorted(fams): print(f)
