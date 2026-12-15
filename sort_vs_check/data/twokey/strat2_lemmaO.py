r"""Strategy 2: Lemma O applied to every top threshold.  usage: python3 strat2_lemmaO.py [-v] files...
Family loaders: kf circuits {n,w,gates,outputs} (tops = vars i*w) and blockzero {nx,ny,gates} (tops = x vars).
Per side c in {0,1}: Q_c = {all tops = c}.  D_c = dying classes (trivial image or equal image to an earlier class).
R = classes whose canonical gate reads a top literal (atom or alias), X = classes of thr_1..thr_n of the tops.
Lemma O set LO_c: for each non-trivial thr_k with canonical gate g = op(p,q):
  AND-type, active on the side c where g takes its rare value: p,q (non-top inputs) constant on Q_c -> in LO_c
  XOR-type: p|Q_c = +-q|Q_c both c: later class input in LO_0 and LO_1 (if other input is a literal/top literal: member input in both)
Output: per family  n, |R u X|, kill_c, extras |D_c \ (R u X)|, extras from Lemma O, split by where inputs land."""
import sys, os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf

def load(path):
    c = json.load(open(path))
    if 'nx' in c:   # blockzero: wire 0 const, 1..ny lows, ny+1..ny+nx tops, gates
        nx, ny = c['nx'], c['ny']; V = nx + ny
        def W(w): return -1 if w == 0 else w - 1
        gates = []
        for op, a, b in c['gates']:
            if op == 'xor': o = (0, 1, 1, 0)
            else:
                i, j = int(op[3]), int(op[4]); o = tuple(int(((p ^ i) & (q ^ j))) for p in (0, 1) for q in (0, 1))
            gates.append((o, W(a), W(b)))
        # kf.inputs: var 0 = MSB of index. blockzero order: lows first then tops: variable v = index into that order
        return dict(V=V, tops=list(range(ny, V)), gates=gates, name=os.path.basename(path), n=nx)
    if 'n' not in c or 'gates' not in c: return None
    n, w = c['n'], c['w']
    if c['gates'] and isinstance(c['gates'][0][0], int):   # machine/circ.py format [a,b,tt]
        gates = [(tuple(tt), a, b) for a, b, tt in c['gates']]
    else:
        gates = [(tuple(op), a, b) for op, a, b in c['gates']]
    return dict(V=n * w, tops=[i * w for i in range(n)], gates=gates, name=os.path.basename(path), n=n)

def nrm(a): return np.packbits(a ^ a[0]).tobytes()

class Fam:
    def __init__(self, c):
        self.c = c; V = self.V = c['V']; self.T = set(c['tops']); self.n = c['n']
        self.X = kf.inputs(V, 1)  # V variables, width 1 -> var v = bit V-1-v of index
        cols = list(self.X); self.R_ = 1 << V
        z = np.zeros(self.R_, np.uint8)
        for op, a, b in c['gates']:
            A = z if a == -1 else cols[a]; B = z if b == -1 else cols[b]; t = np.zeros_like(A)
            for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
                if op[k]: t |= ((A == p) & (B == q)).astype(np.uint8)
            cols.append(t)
        self.cols = cols
        zk = nrm(z); self.zk = zk
        self.litkey = {nrm(cols[v]): v for v in range(V)}
        self.alias = {v: v for v in range(V)}        # wire -> variable it equals (+-)
        self.cls = {}; self.members = []; self.first = []   # key->cid ; list of wires ; first gate wire
        self.gcls = {}                                 # wire -> cid
        self.const = set()                             # wires equal to a constant
        for t, (op, a, b) in enumerate(c['gates']):
            w = V + t; k = nrm(cols[w])
            if k == zk: self.const.add(w); continue
            if k in self.litkey: self.alias[w] = self.litkey[k]; continue
            if k not in self.cls: self.cls[k] = len(self.members); self.members.append([]); self.first.append(w)
            self.members[self.cls[k]].append(w); self.gcls[w] = self.cls[k]
        self.N = len(self.members)
        # thresholds of tops
        tops = sorted(self.T); S = sum(cols[v].astype(np.int32) for v in tops)
        self.thr = {}
        for k in range(1, self.n + 1):
            key = nrm((S >= k).astype(np.uint8))
            if key in self.cls: self.thr[k] = self.cls[key]
        self.Xc = set(self.thr.values())
        # canonical gate reads
        self.Rc = set()
        for ci in range(self.N):
            op, a, b = c['gates'][self.first[ci] - V]
            for x in (a, b):
                if x >= 0 and x in self.alias and self.alias[x] in self.T: self.Rc.add(ci)
        # restrictions
        self.side = {}
        for cc in (0, 1):
            sel = np.ones(self.R_, bool)
            for v in self.T: sel &= (cols[v] == cc)
            idx = np.nonzero(sel)[0]
            ims = [nrm(cols[self.first[ci]][idx]) for ci in range(self.N)]
            triv = {nrm(np.zeros(len(idx), np.uint8))} | {nrm(cols[v][idx]) for v in range(V) if v not in self.T}
            seen = set(); D = set(); C = set()
            for ci in range(self.N):
                col = cols[self.first[ci]][idx]
                if not col.any() or col.all(): C.add(ci)
                if ims[ci] in triv or ims[ci] in seen: D.add(ci)
                else: seen.add(ims[ci])
            self.side[cc] = dict(idx=idx, D=D, C=C, ims=ims, triv=triv)

    def kind(self, ci):
        op, a, b = self.c['gates'][self.first[ci] - self.V]
        s = sum(op)
        if s == 2 and op[0] == op[3] and op[1] == op[2]: return 'xor', op, a, b
        if s in (1, 3): return 'and', op, a, b
        return 'deg', op, a, b
    def val(self, wire, cc):
        if wire == -1: return 0
        return int(self.cols[wire][self.side[cc]['idx'][0]])
    def inkind(self, x):
        """input wire -> ('const',) ('top',v) ('low',v) ('cls',cid)"""
        if x == -1 or x in self.const: return ('const', None)
        if x in self.alias:
            v = self.alias[x]; return ('top', v) if v in self.T else ('low', v)
        return ('cls', self.gcls[x])

def lemmaO(F, k):
    """returns dict side-> set of classes forced to die/const by Lemma O on thr_k ; plus info"""
    ci = F.thr[k]; kind, op, a, b = F.kind(ci)
    ins = [F.inkind(a), F.inkind(b)]
    res = {0: set(), 1: set()}; info = dict(kind=kind, reader=any(i[0] == 'top' for i in ins), active=None)
    if kind == 'and':
        rare = 1 if sum(op) == 1 else 0
        act = [cc for cc in (0, 1) if F.val(F.first[ci], cc) == rare]
        info['active'] = act
        for cc in act:
            for i in ins:
                if i[0] == 'cls': res[cc].add(i[1])
    elif kind == 'xor':
        mem = [i[1] for i in ins if i[0] == 'cls']
        if len(mem) == 2: u = [max(mem)]        # later canonical class
        else: u = mem
        # a top literal input forces the other member constant on both sides; low literal -> trivial image; both die
        for cc in (0, 1):
            res[cc].update(u)
    return res, info


def closure(F, cc, seeds=None, depth=None):
    """Lemma-O closure on side cc.  Start: all thr classes (constant on Q_cc).  Rule for a class m constant on Q_cc with canonical gate (op,a,b):
       AND-type and value == rare value -> both member inputs forced constant on Q_cc;
       XOR-type -> if an input is actually constant on Q_cc (or a literal/const), both member inputs are constant, else the later member input dies (nonconst).
       Returns (forced_const set (levels dict), forced_dying nonconst set).  depth = number of propagation rounds (1 = plain Lemma O)."""
    S = F.side[cc]; idx = S['idx']; V = F.V
    def isconst(ci):
        return ci in S['C']
    level = {}; dying = set(); frontier = list(seeds if seeds is not None else sorted(F.Xc))
    for m in frontier: level[m] = 0
    d = 0
    while frontier and (depth is None or d < depth):
        nxt = []
        for m in frontier:
            kind, op, a, b = F.kind(m); ins = [F.inkind(a), F.inkind(b)]
            mem = [i[1] for i in ins if i[0] == 'cls']
            if kind == 'and':
                rare = 1 if sum(op) == 1 else 0
                if F.val(F.first[m], cc) == rare:
                    for x in mem:
                        if x not in level: level[x] = d + 1; nxt.append(x)
            elif kind == 'xor':
                if any(i[0] in ('top', 'const') for i in ins) or any(isconst(x) for x in mem):
                    for x in mem:
                        if x not in level: level[x] = d + 1; nxt.append(x)
                elif len(mem) == 2: dying.add(max(mem))
                elif len(mem) == 1: dying.add(mem[0])
        frontier = nxt; d += 1
    return level, dying

def analyse(F, verbose=False):
    n = F.n; RX = F.Rc | F.Xc
    out = dict(name=F.c['name'], n=n, N=F.N, RX=len(RX), X=len(F.Xc), R=len(F.Rc - F.Xc))
    tot = 0; allextra = {0: set(), 1: set()}; viol = []
    for cc in (0, 1):
        D = F.side[cc]['D']; out[f'kill{cc}'] = len(D); out[f'ex{cc}'] = len(D - RX)
        if not RX <= D: viol.append(f'R u X not subset of D_{cc}')
    types = {'and': 0, 'xor': 0, 'deg': 0, 'reader': 0}
    land = {'X': 0, 'R': 0, 'new': 0}
    for k in sorted(F.thr):
        res, info = lemmaO(F, k)
        types['reader' if info['reader'] else info['kind']] += 1
        for cc in (0, 1):
            for m in res[cc]:
                if m not in F.side[cc]['D']: viol.append(f'thr{k}: input {m} not in D_{cc}')
                allextra[cc].add(m)
    for cc in (0, 1):
        for m in allextra[cc]:
            land['X' if m in F.Xc else 'R' if m in F.Rc else 'new'] += 1
    newset = {cc: allextra[cc] - RX for cc in (0, 1)}
    out.update(types=types, land=land, LOnew=len(newset[0]) + len(newset[1]), LOnew0=len(newset[0]), LOnew1=len(newset[1]),
               LOnew_distinct=len(newset[0] | newset[1]), viol=viol, fullextra=out['ex0'] + out['ex1'])
    for dep in (1, 2, None):
        tot = 0
        for cc in (0, 1):
            lv, dy = closure(F, cc, depth=dep)
            forced = (set(lv) | dy) - RX
            assert forced <= F.side[cc]['D'] | (set(lv) & F.side[cc]['C']), 'closure not in D'
            tot += len(forced)
        out['clos%s' % ('inf' if dep is None else dep)] = tot
    return out

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('-')]
    for f in args:
        c = load(f)
        if c is None or c['V'] > 17: continue
        F = Fam(c)
        if len(F.thr) < F.n: print(c['name'], 'thresholds missing', len(F.thr), F.n); continue
        o = analyse(F)
        print(f"{o['name'][:28]:28s} n={o['n']:2d} N={o['N']:5d} |RuX|={o['RX']:3d} (X{o['X']} R{o['R']}) kill={o['kill0']},{o['kill1']} extras={o['ex0']},{o['ex1']} | LOextras new={o['LOnew0']},{o['LOnew1']} (distinct {o['LOnew_distinct']}) types={o['types']} land={o['land']} clos1/2/inf={o['clos1']}/{o['clos2']}/{o['closinf']} viol={o['viol']}")
