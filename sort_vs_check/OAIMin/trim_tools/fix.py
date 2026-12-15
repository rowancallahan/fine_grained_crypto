import json,re,os,glob,collections
T='/tmp/claude-0/s/601994350410/scratchpad/trim'
maps=json.load(open(T+'/maps.json'))
drop=collections.defaultdict(set)
if os.path.exists(T+'/drop_cmd.tsv'):
    for l in open(T+'/drop_cmd.tsv'):
        p=l.split()
        if len(p)>=2: drop[p[0]].add(p[1])
newd=0; other=[]
for lg in sorted(glob.glob(T+'/logs/*.log')):
    m='OAI.'+os.path.basename(lg)[:-4][len('OAIMin.'):] if os.path.basename(lg).startswith('OAIMin.') else None
    if m is None or m not in maps: continue
    txt=open(lg).read()
    if 'error' not in txt: continue
    errs=re.findall(r'^[^\s:]+\.lean:(\d+):(\d+): error[^\n]*',txt,re.M)
    full=re.findall(r'^[^\s:]+\.lean:(\d+):(\d+): (error[^\n]*)',txt,re.M)
    for ln,col,msg in full:
        ln=int(ln)
        ch=None
        for (a,b,oa,ob,k) in maps[m]:
            if a<=ln<=b: ch=(a,b,oa,ob,k); break
        if ch is None: other.append((m,ln,'nochunk',msg)); continue
        k=ch[4]
        if k[0]=='cmd' and k[1] not in ('namespace','section','end','import'):
            if str(ch[2]) not in drop[m]: drop[m].add(str(ch[2])); newd+=1
        else:
            other.append((m,ln,k,msg[:160]))
with open(T+'/drop_cmd.tsv','w') as f:
    for m,s in drop.items():
        for x in sorted(s,key=lambda z:[int(q) for q in str(z).split(".")]): f.write(f'{m} {x}\n')
print('new drops',newd)
for o in other[:60]: print(o)
print(len(other),'other errors')
