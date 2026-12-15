"""For THETA families: AO-top present (THETA1)? type of the FIRST X class (canonical order)."""
import sys, os, glob, collections
import c33, eight_r2
files = c33.fam_files() + sorted(glob.glob(os.path.join(c33.HERE,'circuits','*.json'))) + sorted(glob.glob(os.path.join(c33.HERE,'thin_new','*.json')))
H=collections.Counter(); ex={}
for f in files:
    try: r=eight_r2.analyse(f)
    except Exception as e: continue
    if r is None or not r['theta']: continue
    c=c33.load(f); F=c33.Fam(c); T=c33.top_vars(F)
    Rt={t:c33.reader_classes(F,t) for t in T}
    info=r['info']; Xc={v['cls']:k for k,v in info.items()}
    ao=any({info['A3']['cls'],info['O3']['cls']}<=Rt[t] for t in T)
    first=min(Xc, key=lambda ci: F.first_gate[ci])
    key=('THETA1' if ao else 'THETA0', Xc[first], info[Xc[first]]['ty'])
    H[key]+=1; ex.setdefault(key,r['file'])
for k,v in sorted(H.items()): print(k,v,ex[k])
