# All-gates model: which cells have separation proved, and how many gates the sorter bound is short elsewhere.
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
NS, WS = range(2, 7), range(1, 9)
proved = lambda n, w: w <= 2 or n == 2 or (n == 3 and w <= 3)
short = lambda n, w: w - 3 if n == 3 else 4 if (n, w) == (4, 3) else 2*n*w - 3*n - 4*w + 5   # checker upper − sorter lower + 1
NEXT = {(3, w) for w in WS if w >= 4}
fig, a = plt.subplots(figsize=(10, 5.2))
for i, n in enumerate(NS):
    for j, w in enumerate(WS):
        p = proved(n, w); assert p or short(n, w) > 0
        a.add_patch(plt.Rectangle((j + .04, i + .04), .92, .92, fc='#257de0' if p else '#f2f2f2',
                                  ec='#f47230' if (n, w) in NEXT else 'none', lw=3))
        a.text(j + .5, i + .5, 'proved' if p else f'short by {short(n, w)}' + ('\n1 lemma left' if n == 3 else ''), ha='center', va='center',
               color='white' if p else '#191919', fontsize=9)
a.set_xlim(0, len(WS)); a.set_ylim(len(NS), 0); a.set_aspect('equal')
a.set_xticks([j + .5 for j in range(len(WS))], [f'{w}' for w in WS]); a.set_yticks([i + .5 for i in range(len(NS))], [f'{n}' for n in NS])
a.set_xlabel('key width w (bits)'); a.set_ylabel('number of keys n'); a.tick_params(length=0); a.spines[:].set_visible(False)
a.set_title('All-gates model: is "sorting costs more than checking" proved?\nBlue = proved. Grey = gates still missing from the sorter bound. Orange outline = follows from one open lemma.', loc='left', fontsize=10)
fig.tight_layout(); fig.savefig('data/plots/matrix.png', dpi=200)
