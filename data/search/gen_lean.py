#!/usr/bin/env python3
"""gen_lean.py : read circuit JSON lines on stdin (lines with "circuit"), emit Lean defs+examples."""
import sys, json
OPS = {(0,0,0,1): 'fun a b => a && b', (0,1,1,1): 'fun a b => a || b', (0,1,1,0): 'fun a b => a != b',
       (1,0,0,1): 'fun a b => a == b', (0,0,1,0): 'fun a b => a && !b', (0,1,0,0): 'fun a b => !a && b',
       (1,1,1,0): 'fun a b => !(a && b)', (1,0,0,0): 'fun a b => !(a || b)', (1,0,1,1): 'fun a b => a || !b',
       (1,1,0,1): 'fun a b => !a || b'}
def wire(i, N):
    return f'(.input ⟨{i}, by decide⟩)' if i < N else f'(.gate ⟨{i-N}, by decide⟩)'
def emit(c, doc):
    kind, n, w, s = c['kind'], c['n'], c['w'], c['size']; N = n*w
    name = f'{kind}{n}{w}'
    m = f'({n} * {w})' if kind == 'sort' else '1'
    prog = 'Program.empty'
    lines = []
    for (a, b, tt) in c['gates']:
        lines.append(f'    |>.gate (g2 ({OPS[tuple(tt)]}) {wire(a,N)} {wire(b,N)})')
    outs = c['outputs']
    if len(outs) == 1:
        of = f'fun _ => {wire(outs[0], N)}'
    else:
        of = 'fun k =>\n      ' + ' else\n      '.join(
            [f'if k.val = {h} then {wire(o, N)}' for h, o in enumerate(outs[:-1])] + [wire(outs[-1], N)])
    spec = 'Sorts' if kind == 'sort' else 'ChecksSorted'
    return (f'/-- {doc} -/\ndef {name} : Circuit (fullSignature 2 Bool) ({n} * {w}) {m} :=\n  ⟨Program.empty\n'
            + '\n'.join(lines) + f',\n    {of}⟩\n\n'
            f'theorem {name}_correct : {spec} B2 {name} := by decide +kernel\n'
            f'theorem {name}_size : {name}.size = {s} := by decide +kernel\n')
if __name__ == '__main__':
    for line in sys.stdin:
        d = json.loads(line)
        print(emit(d['circuit'], d.get('doc', '')))
