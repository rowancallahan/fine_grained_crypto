import re,sys,ast
for f in sys.argv[1:]:
    rows=[]
    for l in open(f):
        m=re.match(r"(\(.*?\)) (\{.*\})$",l.strip())
        if m: rows.append((ast.literal_eval(m.group(1)),ast.literal_eval(m.group(2))))
    if not rows: continue
    mb=max(r[1]['b2'][1] for r in rows); mn=max(r[1]['nand'][1] for r in rows)
    ob=max(r[1]['b2'][0] for r in rows)
    unres=sum(1 for r in rows if r[1]['b2'][2] is None or r[1]['nand'][2] is None)
    print(f,len(rows),'a-sets done; max outputs',ob,'max NF_N',mb,'max NF_M',mn,'unresolved',unres,'argmax N',[r[0] for r in rows if r[1]['b2'][1]==mb][:3])
