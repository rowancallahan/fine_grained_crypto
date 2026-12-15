# restore deleted decls by unknown-identifier errors in kept decl chunks
import json,re,os,glob,collections
T='/tmp/claude-0/s/601994350410/scratchpad/trim'
SV='/home/user/fine_grained_crypto/sort_vs_check'
maps=json.load(open(T+'/maps.json'))
rows=[l.rstrip('\n').split('\t') for l in open(T+'/allranges.tsv') if l.strip()]
byLast=collections.defaultdict(list)
for r in rows:
    byLast[r[3].split('.')[-1]].append(r)
# import graph
imps={}
for d,_,fs in os.walk(SV+'/OAI'):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f); m=os.path.relpath(p,SV)[:-5].replace('/','.')
            imps[m]=re.findall(r'^import\s+(OAI\.\S+)',open(p).read(),re.M)
anc={}
def ancestors(m):
    if m in anc: return anc[m]
    anc[m]={m}
    s={m}
    for i in imps.get(m,[]): s|=ancestors(i)
    anc[m]=s; return s
extra=set(l.strip() for l in open(T+'/extra_roots.txt') if l.strip())
new=0; unres=[]
for lg in sorted(glob.glob(T+'/logs/*.log')):
    b=os.path.basename(lg)
    if not b.startswith('OAIMin.'): continue
    m='OAI.'+b[len('OAIMin.'):-4]
    if m not in maps: continue
    txt=open(lg).read()
    for ln,col,msg in re.findall(r'^[^\s:]+\.lean:(\d+):(\d+): (error[^\n]*)',txt,re.M):
        ln=int(ln)
        ch=next((c for c in maps[m] if c[0]<=ln<=c[1]),None)
        if not ch or ch[4][0]!='decl': continue
        mm=re.search(r'Unknown (?:identifier|constant) `([^`]+)`',msg)
        if not mm: unres.append((m,ln,msg[:100])); continue
        x=mm.group(1)
        cands=[r for r in byLast.get(x.split('.')[-1],[]) if r[0] in ancestors(m) and r[3].endswith(x)]
        if not cands: unres.append((m,ln,'nocand '+x)); continue
        for r in cands:
            if r[3] not in extra: extra.add(r[3]); new+=1
open(T+'/extra_roots.txt','w').write('\n'.join(sorted(extra))+'\n')
print('new roots',new)
for u in unres[:40]: print(u)
print(len(unres),'unresolved')
