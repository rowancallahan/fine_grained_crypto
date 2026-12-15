import os,re,subprocess,sys,time,concurrent.futures as cf
SV='/home/user/fine_grained_crypto/sort_vs_check'
L='/tmp/claude-0/s/601994350410/scratchpad/trim/logs'; os.makedirs(L,exist_ok=True)
os.chdir(SV)
import glob
for f in glob.glob(L+'/*.log'): os.remove(f)
lp=open('/tmp/claude-0/s/601994350410/scratchpad/leanpath.txt').read().strip()
lp=SV+'/.lake/build/lib/lean:'+lp
env=dict(os.environ,LEAN_PATH=lp,PATH=os.environ['HOME']+'/.elan/bin:'+os.environ['PATH'])
mods={}
for root in ('OAIMin','OAIExtMin'):
  for d,_,fs in os.walk(root):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f); m=p[:-5].replace('/','.')
            imps=re.findall(r'^import\s+(\S+)',open(p).read(),re.M)
            mods[m]=(p,[i for i in imps if i.startswith(('OAIMin.','OAIExtMin.'))])
def oleanp(m): return '.lake/build/lib/lean/'+m.replace('.','/')+'.olean'
def mt(m):
    try: return os.path.getmtime(oleanp(m))
    except: return 0
dirty={}
def isdirty(m):
    if m in dirty: return dirty[m]
    p,deps=mods[m]
    dirty[m]=False
    r = mt(m)<os.path.getmtime(p) or any(isdirty(d) or mt(d)>mt(m) for d in deps if d in mods)
    dirty[m]=r; return r
# remove oleans of modules that no longer exist? skip
todo=[m for m in mods if isdirty(m)]
print(len(todo),'to build',flush=True)
done=set(); failed=set()
def build(m):
    p,_=mods[m]
    o=oleanp(m); os.makedirs(os.path.dirname(o),exist_ok=True)
    t=time.time()
    r=subprocess.run(['lean','-DautoImplicit=false','-o',o,'-i',o[:-6]+'.ilean',p],env=env,capture_output=True,text=True)
    open(L+'/'+m+'.log','w').write(r.stdout+r.stderr)
    if r.returncode!=0 and os.path.exists(o): os.remove(o)
    return m,r.returncode,time.time()-t
pending=set(todo); running={}
W=int(sys.argv[1]) if len(sys.argv)>1 else 3
with cf.ThreadPoolExecutor(W) as ex:
    while pending or running:
        for m in sorted(pending):
            deps=[d for d in mods[m][1] if d in dirty and dirty[d]]
            if any(d in failed for d in deps): pending.discard(m); failed.add(m); print('SKIP',m,flush=True); continue
            if all(d in done for d in deps) and len(running)<W:
                pending.discard(m); running[ex.submit(build,m)]=m
        if not running: break
        fin,_=cf.wait(list(running),return_when=cf.FIRST_COMPLETED)
        for f in fin:
            m,rc,t=f.result(); del running[f]
            if rc==0: done.add(m); print('OK',m,round(t),flush=True)
            else: failed.add(m); print('FAIL',m,flush=True)
print('done',len(done),'failed',len(failed))
