"""Family 4: greedy/annealed local search over SL families that contain the exact sorter outputs, minimising max-kill over the full layer menu.
A family = set S of classes (up to complement) closed under 'derivable from two earlier members/variables by a binary op' (so it is realisable
as an SL circuit with one gate per class), outputs fixed.  Moves: add a class op(a,b) of two universe elements; remove a non-output class whose
removal keeps every other class derivable (checked by a fixpoint over stored derivation pairs).  Gate rewrites are implied (a class is
re-derived from other pairs).  Score E = sum_r kills_r^4 (smooth max).  usage: python3 localsearch.py n wp start.json seconds seed"""
import sys, os, json, time, random, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import lm, kf

def pack(a): return np.packbits(a).view(np.uint64) if (len(a) % 64 == 0) else None

class Fam:
    def __init__(self, ctx, c):
        self.ctx = ctx; self.V = V = ctx.V; self.R = 1 << V
        cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
        self.cap = 6000; self.free = []; self.W = max(1, self.R // 64)
        self.U8 = np.zeros((self.cap, self.R), np.uint8); self.UP = np.zeros((self.cap, self.W), np.uint64)
        self.active = np.zeros(self.cap, bool); self.nid = 0; self.keyid = {}
        self.isvar = []; self.members = set(); self.outputs = set(); self.D = {}; self.log = []
        zero = np.zeros(self.R, np.uint8)
        self.varkeys = {self.norm(zero)}
        for v in range(V):
            i = self._new(np.array(cols[v], np.uint8)); self.active[i] = True; self.isvar.append(i); self.varkeys.add(self.key(i))
        self.items = ctx.items; self.pre = ctx.pre
        self.cnt = [dict() for _ in self.items]; self.N = 0; self.img = {}
        order = []
        for g in range(len(c['gates'])): order.append(V + g)
        outs = set(c['outputs'])
        for w_ in order:
            k = self.norm(np.array(cols[w_], np.uint8))
            if k in self.varkeys or k in self.keyid: continue
            i = self._new(np.array(cols[w_], np.uint8)); self.keyid[k] = i; self.active[i] = True
            self.members.add(i); self.add_img(i); self.N += 1
        self.outpos = []; self.target = {}
        for w_ in c['outputs']:
            if w_ >= V:
                k = self.norm(np.array(cols[w_], np.uint8)); self.outputs.add(self.keyid[k]); self.target[self.keyid[k]] = np.array(cols[w_], np.uint8)
                self.outpos.append(('g', self.keyid[k]))
            else: self.outpos.append(('v', w_))
        # derivation pairs
        ids = list(self.isvar) + sorted(self.members)
        for h in sorted(self.members): self.D[h] = self.pairs_for(h, ids)
        assert self.closure_ok(set())
    def norm(self, a): return np.packbits(a ^ a[0]).tobytes()
    def key(self, i): return self.norm(self.U8[i])
    def _new(self, a):
        if self.free: i = self.free.pop()
        else: i = self.nid; self.nid += 1
        self.U8[i] = a; self.UP[i] = np.packbits(a).view(np.uint64); return i
    def pairs_for(self, h, ids):
        ids = np.array(ids); ids = ids[ids != h]
        A = self.UP[ids]; hp = self.UP[h]; res = []
        for ai in range(len(ids)):
            Ua = A[ai]; Ub = A[ai + 1:]
            if len(Ub) == 0: break
            ok = np.ones(len(Ub), bool)
            for ca, cb in ((Ua, Ub), (Ua, ~Ub), (~Ua, Ub), (~Ua, ~Ub)):
                cell = ca & cb
                ok &= ~(((cell & hp) != 0).any(axis=1) & ((cell & ~hp) != 0).any(axis=1))
            for t in np.nonzero(ok)[0]: res.append((int(ids[ai]), int(ids[ai + 1 + t])))
        return res
    def add_img(self, i):
        a = self.U8[i]; ims = []
        for r, (idx, trv) in enumerate(self.pre):
            b = a[idx]; k = np.packbits(b ^ b[0]).tobytes()
            if k in trv: ims.append(None)
            else:
                ims.append(k); self.cnt[r][k] = self.cnt[r].get(k, 0) + 1
        self.img[i] = ims
    def del_img(self, i):
        for r, k in enumerate(self.img[i]):
            if k is not None:
                self.cnt[r][k] -= 1
                if self.cnt[r][k] == 0: del self.cnt[r][k]
        del self.img[i]
    def kills(self): return [self.N - len(c) for c in self.cnt]
    def energy(self): ks = self.kills(); return sum(k ** 4 for k in ks), max(ks)
    def closure_ok(self, removed):
        der = set(self.isvar); todo = [h for h in self.members if h not in removed]
        changed = True
        while changed and todo:
            changed = False; rest = []
            for h in todo:
                if any(a in der and b in der for a, b in self.D[h] if a not in removed and b not in removed): der.add(h); changed = True
                else: rest.append(h)
            todo = rest
        return not todo
    def can_remove(self, c):
        return c not in self.outputs and self.closure_ok({c})
    def remove(self, c):
        self.members.discard(c); self.active[c] = False; self.del_img(c); self.N -= 1
        for h in self.D:
            pass
        self.log.append(('rm', c))
    def unremove(self, c):
        self.members.add(c); self.active[c] = True; self.add_img(c); self.N += 1
    def add_fn(self, a):
        k = self.norm(a)
        if k in self.varkeys or k in self.keyid: return None
        i = self._new(a); self.keyid[k] = i; self.active[i] = True
        ids = list(self.isvar) + sorted(self.members)
        self.D[i] = self.pairs_for(i, ids)
        if not self.D[i]: self.active[i] = False; del self.keyid[k]; self.D.pop(i); self.free.append(i); return None
        # new member as input of existing ones
        added = []
        for h in list(self.members):
            ps = self.pairs_one(h, i, ids)
            if ps: self.D[h].extend(ps); added.append((h, len(ps)))
        self.members.add(i); self.add_img(i); self.N += 1
        return i, added
    def pairs_one(self, h, x, ids):
        ids = np.array([j for j in ids if j != h and j != x]); A = self.UP[ids]; Ux = self.UP[x]; hp = self.UP[h]
        ok = np.ones(len(ids), bool)
        for ca, cb in ((Ux, A), (Ux, ~A), (~Ux, A), (~Ux, ~A)):
            cell = ca & cb
            ok &= ~(((cell & hp) != 0).any(axis=1) & ((cell & ~hp) != 0).any(axis=1))
        return [(x, int(ids[t])) for t in np.nonzero(ok)[0]]
    def undo_add(self, i, added):
        for h, n in added: del self.D[h][-n:]
        self.members.discard(i); self.active[i] = False; self.del_img(i); self.N -= 1
        del self.keyid[self.key(i)]; self.D.pop(i); self.free.append(i)
    def circuit(self, n, wp):
        """emit an SL circuit (one gate per class) with exact sorter outputs; independent re-verification is done by the caller"""
        V = self.V; gates = []; wire = {i: v for v, i in enumerate(self.isvar)}; todo = set(self.members)
        em = lambda h: self.target.get(h, self.U8[h])
        arr = {i: self.U8[i] for i in self.isvar}
        while todo:
            prog = False
            for h in sorted(todo):
                for a, b in self.D[h]:
                    if a in wire and b in wire:
                        ha = em(h); A = arr[a]; B = arr[b]; op = []
                        for p, q in ((0, 0), (0, 1), (1, 0), (1, 1)):
                            m = (A == p) & (B == q); op.append(int(ha[m][0]) if m.any() else 0)
                        gates.append((tuple(op), wire[a], wire[b])); wire[h] = V + len(gates) - 1; arr[h] = ha; todo.discard(h); prog = True; break
            assert prog
        outs = [wire[x] if t == 'g' else x for t, x in self.outpos]
        return {'n': n, 'w': wp, 'gates': gates, 'outputs': outs}

TEMP = float(os.environ.get('TEMP0', '0.3'))
def run(n, wp, start, seconds, seed, log=print):
    rng = random.Random(seed); ctx = lm.Ctx(n, wp)
    c = json.load(open(start)); c['gates'] = [(tuple(op), a, b) for op, a, b in c['gates']]
    cols0 = kf.evaluate(c)
    F = Fam(ctx, c); t0 = time.time(); E, mx = F.energy(); best = (mx, E, None)
    log(f'start N={F.N} members={len(F.members)} kills max={mx} E={E} items={len(F.items)}')
    ops = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0)]
    it = 0; acc = 0; bestsnap = None; best_saved = 10**9; lastsave = 0
    while time.time() - t0 < seconds:
        it += 1
        T = TEMP * (1 - (time.time() - t0) / seconds) + TEMP / 15
        ks = F.kills(); mxk = max(ks); worst = [r for r, k in enumerate(ks) if k >= mxk - 1]
        mode = rng.random()
        if mode < 0.4:
            # guided removal: pick a member lost under a worst item
            r = rng.choice(worst); cand = []
            for c_ in F.members:
                k = F.img[c_][r]
                if k is None or F.cnt[r][k] > 1: cand.append(c_)
            if not cand: continue
            c_ = rng.choice(cand)
            if not F.can_remove(c_): continue
            F.remove(c_); E2, m2 = F.energy()
            if E2 <= E or rng.random() < math.exp(-(E2 - E) / (T * max(E, 1) + 1e-9)): E, mx = E2, m2; acc += 1
            else: F.unremove(c_)
        else:
            pool = F.isvar + sorted(F.members)
            a, b = rng.sample(pool, 2); op = rng.choice(ops)
            A = F.U8[a]; B = F.U8[b]
            x = np.zeros(F.R, np.uint8)
            for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
                if op[k]: x |= ((A == p) & (B == q)).astype(np.uint8)
            res = F.add_fn(x)
            if res is None: continue
            i, added = res
            # greedily remove up to a few members to compensate
            removed = []
            cands = list(F.members); rng.shuffle(cands)
            for r in worst[:1]:
                for c_ in cands:
                    if c_ == i: continue
                    k = F.img[c_][r]
                    if (k is None or F.cnt[r][k] > 1) and F.can_remove(c_):
                        F.remove(c_); removed.append(c_)
                        if len(removed) >= 3: break
            E2, m2 = F.energy()
            if E2 <= E or rng.random() < math.exp(-(E2 - E) / (T * max(E, 1) + 1e-9)): E, mx = E2, m2; acc += 1
            else:
                for c_ in removed: F.unremove(c_)
                F.undo_add(i, added)
        if mx < best[0] or (mx == best[0] and E < best[1]):
            best = (mx, E, None)
            if time.time() - lastsave > 20 or mx < best_saved:
                try: bestsnap = F.circuit(n, wp); best_saved = mx; lastsave = time.time()
                except AssertionError: pass
        if it % 200 == 0: log(f'it={it} t={time.time()-t0:.0f}s N={F.N} max={mx} E={E} best={best[:2]} acc={acc}')
    return F, best, bestsnap, ctx, cols0

if __name__ == '__main__':
    n, wp = int(sys.argv[1]), int(sys.argv[2]); start = sys.argv[3]; secs = float(sys.argv[4]); seed = int(sys.argv[5])
    F, best, snap, ctx, cols0 = run(n, wp, start, secs, seed, log=lambda s: print(s, flush=True))
    c = best_circuit = snap
    if c is not None:
        r = ctx.report(c)   # independent re-evaluation: exact sort check + kills from scratch
        print('VERIFIED best circuit: gates', len(c['gates']), 'N', r['N'], 'Zmax', r['zmax'], 'menu_max', r['mmax'], r['marg'], r['bytype'])
        json.dump(c, open(f'ls_{n}_{wp}_s{seed}.json', 'w'))
    print('FINAL best max-kill', best[0], 'start file', start)
