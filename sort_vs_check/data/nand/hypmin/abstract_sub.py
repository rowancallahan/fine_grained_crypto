"""abstract family {~y, c=NAND(x,y), mo=NAND(c,c), d=NAND(x,~y)} under substitutions of x"""
import itertools
nand=lambda a,b:1-(a&b)
def fam(x,y):
    ny=1-y; c=nand(x,y); return [ny,c,nand(c,c),nand(x,ny)]
for name,sub in (('x:=0',lambda y:0),('x:=1',lambda y:1),('x:=y',lambda y:y),('x:=~y',lambda y:1-y)):
    tabs=list(zip(*[fam(sub(y),y) for y in (0,1)]))   # per member truth table over y
    atoms={(0,0),(1,1),(0,1)}   # 0,1,y
    img={t for t in tabs if t not in atoms}
    print(name,'M=4 image non-atoms=%d drop=%d'%(len(img),4-len(img)))
