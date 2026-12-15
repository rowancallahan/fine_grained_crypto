# Proved bounds only. Sorter = lower bound, checker = upper bound.
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
S = {'All gates': lambda n, w: {2: 4*w, 3: 7*w - 1}.get(n, 2*n*w + n - 3),
     'NAND only': lambda n, w: {2: 5*w - 1, 3: 8*w - 1}.get(n, 3*n*w - w - 1)}
C = {'All gates': lambda n, w: {2: 4*w - 3, 3: 8*w - 5}.get(n, 4*n*w - 2*n - 4*w + 1),
     'NAND only': lambda n, w: {2: 5*w - 3, 3: 10*w - 4}.get(n, 5*n*w - n - 5*w - 1)}
BLUE, ORANGE, INK, MUTE = '#257de0', '#f47230', '#191919', '#666666'
fig, ax = plt.subplots(2, 3, figsize=(13, 7.5))
for r, m in enumerate(S):
    for c, (xs, f, xl, t) in enumerate([
            (range(2, 17), lambda n: (S[m](n, 8), C[m](n, 8)), 'keys n', 'gates, key width 8'),
            (range(3, 17), lambda w: (S[m](4, w), C[m](4, w)), 'key width w', 'gates, 4 keys'),
            (range(2, 17), lambda n: (S[m](n, 8) / C[m](n, 8),) * 2, 'keys n', 'sorter bound / checker bound, width 8')]):
        a = ax[r][c]; xs = list(xs); s, k = zip(*map(f, xs))
        assert all(v > 0 for v in s + k)
        if c < 2:
            a.plot(xs, k, color=BLUE, lw=2); a.plot(xs, s, color=ORANGE, lw=2)
            a.annotate('checker needs at most', (xs[-1], k[-1]), xytext=(-6, 6), textcoords='offset points', ha='right', color=INK, fontsize=9)
            a.annotate('sorter needs at least', (xs[-1], s[-1]), xytext=(-6, -14), textcoords='offset points', ha='right', color=INK, fontsize=9)
            a.set_ylim(0)
        else:
            a.plot(xs, s, color=ORANGE, lw=2); a.axhline(1, color=MUTE, lw=1, ls='--')
            a.annotate('separation proved above this line', (xs[-1], 1), xytext=(0, 5), textcoords='offset points', ha='right', color=MUTE, fontsize=9)
            a.set_ylim(0.4, 1.2)
        a.set_title(f'{m}: {t}', loc='left', fontsize=10, color=INK); a.set_xlabel(xl, color=MUTE)
        a.grid(axis='y', color='#e6e6e6', lw=0.8); a.spines[['top', 'right']].set_visible(False); a.tick_params(colors=MUTE)
fig.suptitle('Proved bounds: sorting lower bound vs checking upper bound', x=0.01, ha='left', fontsize=12, color=INK)
fig.tight_layout(); fig.savefig('data/plots/bounds.png', dpi=200)
