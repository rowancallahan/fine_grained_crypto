import sys, ast
def canon(w, gates):
    n = 2 * w; gates = [list(g) for g in gates]
    changed = True
    while changed:
        changed = False
        for k in range(len(gates) - 1):
            g, h = gates[k], gates[k + 1]
            if n + k in (h[0], h[1]): continue
            if (h[0], h[1]) < (g[0], g[1]):
                a, b = n + k, n + k + 1
                def rm(x): return b if x == a else a if x == b else x
                gates[k], gates[k + 1] = h, g
                for t in gates:
                    t[0], t[1] = rm(t[0]), rm(t[1])
                    if t[0] > t[1]: raise Exception('order')
                changed = True
    return [tuple(g) for g in gates]
if __name__ == '__main__':
    from eval_tie import ripple
    w = int(sys.argv[1]); print(canon(w, ripple(w)))
