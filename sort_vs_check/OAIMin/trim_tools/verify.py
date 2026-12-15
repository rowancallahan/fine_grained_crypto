import os,re,sys
SV='/home/user/fine_grained_crypto/sort_vs_check'
def norm(s): return re.sub(r'\s+',' ',s).strip()
bad=0; files=0; lines_checked=0
for d,_,fs in os.walk(SV+'/OAIMin'):
    for f in fs:
        if not f.endswith('.lean'): continue
        p=os.path.join(d,f); rel=os.path.relpath(p,SV+'/OAIMin')
        orig=SV+'/OAI/'+rel
        o=open(orig).read()
        # drop import lines from original
        o='\n'.join(l for l in o.split('\n') if not l.startswith('import '))
        on=norm(o)
        cur=0
        files+=1
        for ln in open(p).read().split('\n'):
            if ln.startswith('import '): continue
            s=norm(ln)
            if not s: continue
            m=re.match(r'(variable|include|omit|open)\s+(.*)$',s)
            key=m.group(2) if m else s
            j=on.find(key,cur)
            if j<0:
                bad+=1; print('NOT-SUBSEQ',rel,repr(ln[:100])); break
            cur=j+len(key) if not m else j+len(key)
            lines_checked+=1
print('files',files,'lines',lines_checked,'bad',bad)
for w in ('sorry','native_decide','axiom '):
    import subprocess
