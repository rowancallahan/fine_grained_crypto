import os,re,sys,collections,json
sys.path.insert(0,'/tmp/claude-0/s/601994350410/scratchpad/trim')
from chunk import chunks
SV='/home/user/fine_grained_crypto/sort_vs_check'
T='/tmp/claude-0/s/601994350410/scratchpad/trim'
FINAL=len(sys.argv)>1 and sys.argv[1]=='final'
used=collections.defaultdict(set)   # module -> start lines
for l in open(T+'/used.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)<5: continue
    used[p[0]].add(int(p[1]))
# extra manual keeps: module \t line  (start line in original)
extra=collections.defaultdict(set)
dropcmd=collections.defaultdict(set)
if os.path.exists(T+'/extra_keep.tsv'):
    for l in open(T+'/extra_keep.tsv'):
        p=l.split()
        if len(p)>=2: extra[p[0]].add(int(p[1]))
if os.path.exists(T+'/drop_cmd.tsv'):
    for l in open(T+'/drop_cmd.tsv'):
        p=l.split()
        if len(p)>=2: dropcmd[p[0]].add(p[1])
usedn=set()
for l in open(T+'/used.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)>=5:
        usedn.add(p[4]); 
        # also all suffixes of component names
suf=set()
for n in usedn:
    parts=n.split('.')
    for k in range(len(parts)): suf.add('.'.join(parts[k:]))
def fix_attr(c):
    m=re.match(r'(\s*attribute\s*\[[^\]]*\])\s*(.*?)\s*$',c['text'],re.S)
    if not m: return c
    names=m.group(2).split()
    kept=[x for x in names if x in suf]
    if not kept: return None
    c=dict(c); c['text']=m.group(1)+' '+' '.join(kept)+'\n\n'
    return c
mods={}
for d,_,fs in os.walk(SV+'/OAI'):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f); m=os.path.relpath(p,SV)[:-5].replace('/','.')
            mods[m]=p
BORING={'namespace','section','end','open','variable','universe','include','omit','import'}
info={}
stats=collections.Counter()
for m,p in mods.items():
    t=open(p).read()
    cs=chunks(t)
    keep=[]
    imps=[]
    meaningful=False
    ndecl=0; kdecl=0
    for c in cs:
        k=c['kind']
        if k[0]=='cmd' and k[1] not in ('namespace','section','end','import') and c['key'] in dropcmd.get(m,()): continue
        if k[0] in('decl',):
            ndecl+=1
            s=used.get(m,set())|extra.get(m,set())
            if any(c['start']<=x<=c['end'] for x in s):
                keep.append(c); kdecl+=1; meaningful=True
            else: stats['deldecl_lines']+=c['end']-c['start']+1
        elif k==('cmd','import'):
            imps+= re.findall(r'^import\s+(\S+)',c['text'],re.M)
        elif k[0]=='cmd' and k[1] not in BORING:
            if k[1]=='attribute' and not re.match(r'\s*attribute\s*\[local',c['text']):
                c=fix_attr(c)
                if c is None: continue
            keep.append(c)
            if k[1]=='export': continue
            if not re.match(r'\s*(local\b|attribute\s*\[local|set_option)',c['text']): meaningful=True
        elif k[0]=='doc':
            keep.append(c)
        else:
            keep.append(c)
    mk=[]
    for c in keep:
        if 'orig' in c and mk and mk[-1][0]=='orig' and mk[-1][1]['start']==c['start']:
            mk[-1][2].append(c)
        elif 'orig' in c: mk.append(['orig',c,[c]])
        else: mk.append(['one',c,[c]])
    keep=[]
    for kind,c,grp in mk:
        if FINAL and kind=='orig' and len(grp)==c['n']:
            d=dict(c); d['text']=c['orig']; d['key']=str(c['start']); del d['orig']; keep.append(d)
        else: keep+=grp
    # remove scopes (namespace/section ... end) that contain nothing but boring commands
    stack=[]; rm=set(); content=[False]
    for idx,c in enumerate(keep):
        k=c['kind']
        if k[0]=='cmd' and k[1] in ('namespace','section'):
            stack.append(idx); content.append(False)
        elif k==('cmd','end') and stack:
            s0=stack.pop(); has=content.pop()
            if not has: rm.update(range(s0,idx+1))
            else: content[-1]=True
        elif k[0]=='decl' or (k[0]=='cmd' and k[1] not in BORING):
            content[-1]=True
    keep=[c for i2,c in enumerate(keep) if i2 not in rm]
    stats['scope_removed_chunks']+=len(rm)
    info[m]=dict(chunks=keep,imps=imps,meaningful=meaningful,ndecl=ndecl,kdecl=kdecl,total=len(t.split('\n')))
alive={m for m,i in info.items() if i['meaningful']}
_memo={}
def resolve(i):
    if i not in _memo: _memo[i]=_resolve(i)
    return _memo[i]
def _resolve(i):
    """map an OAI import to list of OAIMin-imports"""
    if not i.startswith('OAI.'): return [i]
    if i in alive: return ['OAIMin.'+i[4:]]
    if i not in info: return [i]
    r=[]
    for j in info[i]['imps']:
        for x in resolve(j):
            if x not in r: r.append(x)
    return r
out=SV+'/OAIMin'
MAPS={}
import shutil
tot_after=0
NOPRUNE=set(l.strip() for l in open(T+'/noprune_mods.txt')) if os.path.exists(T+'/noprune_mods.txt') else set()
PRUNE = os.path.exists(T+'/modrefs.tsv') and not os.path.exists(T+'/no_prune')
refs=collections.defaultdict(set)
for l in open(T+'/modrefs.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)==2: refs[p[0]].add(p[1])
IMPS={}
for m in alive:
    imps=[]
    for j in info[m]['imps']:
        for r in resolve(j):
            if r not in imps: imps.append(r)
    IMPS[m]=imps
# prune
order=[]; vis=set()
def topo(m):
    if m in vis: return
    vis.add(m)
    for x in IMPS[m]:
        if x.startswith('OAIMin.') and 'OAI.'+x[7:] in alive: topo('OAI.'+x[7:])
    order.append(m)
for m in sorted(alive): topo(m)
TC={}
npruned=0
for m in order:
    imps=IMPS[m]
    if PRUNE and m not in NOPRUNE:
        oai=[x for x in imps if x.startswith('OAIMin.')]
        other=[x for x in imps if not x.startswith('OAIMin.')]
        def tcof(x): return TC['OAI.'+x[7:]]
        R={ 'OAIMin.'+x[4:] for x in refs.get(m,()) if x in alive }
        S=list(oai)
        cover=set()
        for x in S: cover|=tcof(x)
        for r in sorted(R-cover):
            S.append(r); cover|=tcof(r)
        # greedy removal
        for x in list(S):
            rest=[y for y in S if y!=x]
            c2=set()
            for y in rest: c2|=tcof(y)
            if R<=c2:
                S=rest
        npruned+=len(oai)-len(S)
        imps=other+S if True else imps
        IMPS[m]=imps
    tc={'OAIMin.'+m[4:]}
    for x in imps:
        if x.startswith('OAIMin.'): tc|=TC['OAI.'+x[7:]]
    TC[m]=tc
stats['imports_pruned']=npruned
for m in sorted(alive):
    i=info[m]
    imps=IMPS[m]
    # drop imports implied transitively? (skip)
    body=''.join(c['text'] for c in i['chunks'])
    stripped=body.lstrip('\n'); lead=len(body)-len(stripped)
    hdr=''.join('import %s\n'%x for x in imps)+'\n'
    txt=hdr+stripped
    ln=hdr.count('\n')+1-lead  # line number (1-based) of first chunk start after accounting leading removal
    cm=[]
    for c in i['chunks']:
        n=c['text'].count('\n')
        cm.append((ln,ln+n-1 if c['text'].endswith('\n') else ln+n,c['key'],c['end'],list(c['kind'])))
        ln+=n
    MAPS[m]=cm
    # strip chunks of pure boilerplate? keep
    mm='OAIMin.'+m[4:]
    path=os.path.join(SV,mm.replace('.','/')+'.lean')
    os.makedirs(os.path.dirname(path),exist_ok=True)
    if not (os.path.exists(path) and open(path).read()==txt): open(path,'w').write(txt)
    tot_after+=len(txt.split('\n'))
want={SV+'/OAIMin/'+m[4:].replace('.','/')+'.lean' for m in alive}
for d,_,fs in os.walk(out):
    for f in fs:
        if f.endswith('.lean') and os.path.join(d,f) not in want: os.remove(os.path.join(d,f)); print('removed stale',os.path.join(d,f))
for f in ['LICENSE','NOTICE']:
    if os.path.exists(SV+'/OAI/'+f): shutil.copy(SV+'/OAI/'+f,out+'/'+f)
print(dict(stats))
print('alive',len(alive),'of',len(info),'lines before',sum(i['total'] for i in info.values()),'after',tot_after)
print('decls kept',sum(i['kdecl'] for i in info.values()),'of',sum(i['ndecl'] for i in info.values()))
json.dump(MAPS,open(T+'/maps.json','w'))
for m in sorted(alive):
    if info[m]['kdecl']==0: print('NODECL',m,[ (c['kind'],c['text'][:60]) for c in info[m]['chunks'] if c['kind'][0]=='cmd' and c['kind'][1] not in BORING])
