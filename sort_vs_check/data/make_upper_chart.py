"""Upper-bound chart: best constructed sorter vs checker, log-log, with power-law fits.
usage: python3 make_upper_chart.py data/machine/tricks.json > data/upper_chart.html"""
import json, math, sys

d = json.load(open(sys.argv[1]))
WS, NS = [1, 2, 3, 4, 8, 16], list(range(2, 17))
best = {}
for k, v in d.items():
    if "size" not in v: continue
    key = (v["n"], v["w"])
    if key not in best or v["size"] < best[key][0]: best[key] = (v["size"], k.split("/")[0])
assert all((n, w) in best for n in NS for w in WS)
chk = lambda n, w: (n - 1) * (4 * w - 3) + (n - 2)

def fit(pts):  # least squares on logs: y = a * n^b
    xs, ys = [math.log(n) for n, _ in pts], [math.log(y) for _, y in pts]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return math.exp(my - b * mx), b

COL = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17"]
DARK = ["#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b", "#0aac23"]
W, H, L, R, T, B = 560, 380, 52, 70, 16, 40

def panel(series, ymin, ymax, ylab, ticks):
    X = lambda n: L + (W - L - R) * (math.log(n) - math.log(2)) / (math.log(16) - math.log(2))
    Y = lambda y: H - B - (H - T - B) * (math.log(y) - math.log(ymin)) / (math.log(ymax) - math.log(ymin))
    s = f'<svg viewBox="0 0 {W} {H}" role="img">'
    for t in ticks:
        s += f'<line class="g" x1="{L}" x2="{W-R}" y1="{Y(t):.1f}" y2="{Y(t):.1f}"/><text class="ax" x="{L-6}" y="{Y(t)+4:.1f}" text-anchor="end">{t:g}</text>'
    for n in [2, 3, 4, 6, 8, 12, 16]:
        s += f'<text class="ax" x="{X(n):.1f}" y="{H-B+16}" text-anchor="middle">{n}</text>'
    s += f'<text class="ax" x="{(L+W-R)/2}" y="{H-6}" text-anchor="middle">keys n (log scale)</text>'
    s += f'<text class="ax" x="{L}" y="{T-4}">{ylab}</text>'
    ends = []
    for i, (name, pts, tips) in enumerate(series):
        path = " ".join(f"{'M' if j == 0 else 'L'}{X(n):.1f},{Y(y):.1f}" for j, (n, y) in enumerate(pts))
        s += f'<path d="{path}" fill="none" stroke="var(--s{i})" stroke-width="2"/>'
        for (n, y), tip in zip(pts, tips):
            s += f'<circle cx="{X(n):.1f}" cy="{Y(y):.1f}" r="7" fill="transparent"><title>{tip}</title></circle><circle cx="{X(n):.1f}" cy="{Y(y):.1f}" r="2.5" fill="var(--s{i})" pointer-events="none"/>'
        ends.append([Y(pts[-1][1]), name, i])
    ends.sort()
    for j in range(1, len(ends)): ends[j][0] = max(ends[j][0], ends[j - 1][0] + 13)
    for y, name, i in ends:
        s += f'<rect x="{W-R+6}" y="{y-5:.1f}" width="8" height="8" rx="2" fill="var(--s{i})"/><text class="lb" x="{W-R+18}" y="{y+3:.1f}">{name}</text>'
    return s + "</svg>"

sizes = [(f"{w}-bit", [(n, best[n, w][0]) for n in NS],
          [f"n={n}, {w}-bit: {best[n, w][0]} gates ({best[n, w][1]}); checker {chk(n, w)}" for n in NS]) for w in WS]
ratios = [(f"{w}-bit", [(n, best[n, w][0] / chk(n, w)) for n in NS],
           [f"n={n}, {w}-bit: {best[n, w][0]}/{chk(n, w)} = {best[n, w][0] / chk(n, w):.2f}" for n in NS]) for w in WS]
rows = ""
for w in WS:
    a, b = fit([(n, best[n, w][0]) for n in NS if n >= 4])
    s16, m16 = best[16, w]
    rows += f"<tr><td>{w}</td><td>{a:.2f}</td><td>{b:.2f}</td><td>{s16}</td><td>{chk(16, w)}</td><td>{s16 / chk(16, w):.1f}</td><td>{s16 / (16 * w * 4):.2f}</td><td>{m16}</td></tr>"

css = ":root{" + "".join(f"--s{i}:{c};" for i, c in enumerate(COL)) + "--bg:#fff;--tx:#191919;--t2:#666;--gr:#e6e6e6}" \
    "@media(prefers-color-scheme:dark){:root{" + "".join(f"--s{i}:{c};" for i, c in enumerate(DARK)) + "--bg:#191919;--tx:#efefef;--t2:#9c9c9c;--gr:#333}}" \
    "body{background:var(--bg);color:var(--tx);font:14px system-ui,sans-serif;max-width:1180px;margin:20px auto;padding:0 16px}" \
    ".row{display:flex;flex-wrap:wrap;gap:16px}.row>div{flex:1 1 480px}h2{font-size:15px;margin:8px 0 2px}p{color:var(--t2);margin:2px 0 8px}" \
    ".g{stroke:var(--gr);stroke-width:1}.ax{fill:var(--t2);font-size:11px}.lb{fill:var(--tx);font-size:11px}" \
    "table{border-collapse:collapse;margin-top:12px}td,th{padding:4px 12px;text-align:right;border-bottom:1px solid var(--gr)}th{color:var(--t2);font-weight:500}"
print(f"""<!DOCTYPE html><html><head><meta charset="utf-8"><title>Sorter upper bounds</title><style>{css}</style></head><body>
<h1 style="font-size:18px">Best constructed sorter vs checker (upper bounds, data only)</h1>
<p>Smallest verified circuit over five constructions (comparator network, bucket, two radix sorts, rank-and-route), not optimal circuits. Checker = (n&minus;1)(4w&minus;3)+(n&minus;2).</p>
<div class="row"><div><h2>Sorter gates</h2>{panel(sizes, 1, 10000, "gates (log scale)", [1, 10, 100, 1000, 10000])}</div>
<div><h2>Sorter gates &divide; checker gates</h2>{panel(ratios, 1, 10, "ratio (log scale)", [1, 2, 3, 5, 10])}</div></div>
<h2>Power-law fit: gates &asymp; a &middot; n^b (fitted on n = 4..16)</h2>
<table><tr><th>bits w</th><th>a</th><th>exponent b</th><th>sorter at n=16</th><th>checker at n=16</th><th>ratio</th><th>sorter &divide; (nw&middot;log&#8322;n)</th><th>winning construction at n=16</th></tr>{rows}</table>
</body></html>""")
