import json,sys,os
from nw import *
D='../../'
srcs={
 '3_2':['machine/circuits/sort_3_2.json','keyfix/phik2_best/best_3_2.json','layermenu/best_3_2.json','layermenu/bestZ_3_2.json'],
 '4_2':['machine/circuits/sort_4_2.json','keyfix/phik2_best/best_4_2.json','layermenu/bestZ_4_2.json'],
 '3_3':['machine/circuits/sort_3_3.json','keyfix/phik2_best/best_3_3.json','twokey/newupper/circ_3_3_N50_s4.json','layermenu/bestZ_3_3.json','twokey/newupper/sorter_3_3_1.json','twokey/newupper/sorter_3_3_2.json'],
}
os.makedirs('init',exist_ok=True)
for k,fl in srcs.items():
    for f in fl:
        try:
            d=json.load(open(D+f))
            if not d.get('outputs'): print('skip',f); continue
            d['gates']=[(g[1],g[2],g[0]) if isinstance(g[0],list) else tuple(g) for g in d['gates']]
            g,o=convert(d); n,w=d['n'],d['w']
            ok=verify(n,w,g,o)
            print(k,f,'b2gates',len(d['gates']),'nand',len(g),ok)
            if ok:
                name=f.replace('/','_').replace('.json','')
                with open('init/%s__%s.txt'%(k,name),'w') as fo:
                    fo.write('%d %d %d %d\n'%(n,w,len(g),len(o)))
                    fo.write(' '.join(map(str,o))+'\n')
                    for a,b in g: fo.write('%d %d\n'%(a,b))
        except Exception as e: print('ERR',f,e)
