import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
ws = [2,3,4,5,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1024]
chk = lambda w: 8*w-5
lo = lambda w: 7*w
up = lambda w: 21*w-12
assert lo(4) > chk(4) and lo(5) == chk(5) and lo(6) < chk(6)
fig, ax = plt.subplots(figsize=(8,4.6), dpi=200)
c1, c2, tx, t2 = "#257de0", "#d9622b", "#191919", "#666666"
ax.plot(ws, [up(w)/chk(w) for w in ws], color=c2, lw=2, marker="o", ms=4)
ax.plot(ws, [lo(w)/chk(w) for w in ws], color=c1, lw=2, marker="o", ms=4)
ax.axhline(1, color=t2, lw=1, ls=(0,(4,3)))
ax.set_xscale("log", base=2); ax.set_xticks([2,4,8,16,32,64,128,256,512,1024]); ax.set_xticklabels([2,4,8,16,32,64,128,256,512,1024])
ax.set_ylim(0.6, 2.9); ax.set_xlim(1.8, 1500)
ax.text(1024, up(1024)/chk(1024)+0.07, "best sorter circuit ÷ checker  → 2.63", color=tx, ha="right", fontsize=9)
ax.text(1024, lo(1024)/chk(1024)-0.14, "proved sorter minimum ÷ checker  → 0.875", color=tx, ha="right", fontsize=9)
ax.text(16, 1.04, "checker cost (ratio 1)", color=t2, fontsize=8)
for w in (64,512,1024): ax.annotate(f"{lo(w)/chk(w):.3f}", (w, lo(w)/chk(w)), textcoords="offset points", xytext=(0,7), ha="center", fontsize=8, color=tx)
ax.set_xlabel("key width w (bits)", color=tx); ax.set_ylabel("gates ÷ checker gates (8w − 5)", color=tx)
ax.set_title("Three keys: proved sorter bound falls below the checker and stays there", color=tx, fontsize=11, loc="left")
for s in ("top","right"): ax.spines[s].set_visible(False)
ax.grid(axis="y", color="#e6e6e6", lw=0.6); ax.set_axisbelow(True)
fig.tight_layout(); fig.savefig("/home/user/fine_grained_crypto/sort_vs_check/data/plots/three_key_gap.png")
for w in (4,5,64,512,1024): print(w, chk(w), lo(w), up(w), chk(w)-lo(w), round(lo(w)/chk(w),4))
