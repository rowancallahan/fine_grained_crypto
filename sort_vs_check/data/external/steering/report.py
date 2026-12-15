import json,glob,os,statistics as st
HERE=os.path.dirname(os.path.abspath(__file__))
cells=[(3,4),(3,5),(3,8),(4,8),(5,8)]
L=["# Steering functions and per-bit loss in NAND sorters (n keys, w bits)","",
"Scripts: `steer.py` (circuits, verification, measurement), `rank_identity.py`, `report.py`; raw: `out/cell_n_w.json`.",
"Conventions: bit j=0 is the MSB; out_0 = min (ascending); a key's bits z; context 'prefix': key k's top j bits forced 0 (the rank-identity setting), then x = bit j set to c.",
"Evaluation: truth vectors on a fixed sample of 2^16 inputs (mixture: uniform / keys with random zero-prefix depth / few distinct values / near-equal keys), 64-bit hash equality; EXACT (all 2^(nw) inputs) for (3,4) only [(3,5)=2^15 also exhaustive]. Evidence, not proof, for the other cells.",
"Definitions (per circuit, key k, bit j):",
"- strict_c: #gates non-constant, non-literal before and constant after x:=c. merge_c: M(before)-M(after), M = #distinct non-constant non-literal functions (so counts merges and deaths to literals).",
"- S: #distinct (up to complement) gate functions f with f|x=0 != f|x=1. d_f = f|x=1 XOR f|x=0. S': those with d_f == [m=r] exactly for some r (m = #other keys with top j+1 bits zero), i.e. pure steering. S'': d_f nonzero and d_f implies [m=r] (x AND [m=r] AND stuff). sel: #distinct r for which an exact selector gate exists (max n). out_exact: #ranks r whose output bit out_r[j] has d == [m=r] (rank identity on the circuit; max n).",
"- 'min' columns are over all n keys; main columns for the last key k=n-1.","",
"Rank identity (`rank_identity.py`): exhaustive for n+1 in {2,3,4} keys, w<=3, all j, r: 33552 cases, 0 violations (rank 0 = min; r indexes sorted ascending; m counts the OTHER keys with top j+1 bits 0).","",
"## Verification of circuits",""]
data={}
for n,w in cells:
    p=os.path.join(HERE,'out',f'cell_{n}_{w}.json')
    if os.path.exists(p): data[(n,w)]=json.load(open(p))
for (n,w),d in data.items():
    for nm,c in d['circuits'].items(): L.append(f"- ({n},{w}) {nm}: {c['size']} gates, {c['verify_how']}: {'OK' if c['verified'] else 'FAIL'}; measurement sample {c['S']} ({'exhaustive' if c['exhaustive'] else 'sampled'})")
L+=["","## Per-bit table (key k=n-1, prefix context)","",
"| cell | circuit | size | j | strict x:=0 | strict x:=1 | merge x:=0 | merge x:=1 | min-over-keys strict0 / merge0 | S | S' | S'' | sel | out_exact |","|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
summ=[]
for (n,w),d in data.items():
    for nm,c in d['circuits'].items():
        kk=c['keys']; rows=kk[n-1]
        for r in rows:
            j=r['j']
            ms=min(kk[k][j]['prefix_strict0'] for k in range(n)); mm=min(kk[k][j]['prefix_merge0'] for k in range(n))
            L.append(f"| ({n},{w}) | {nm} | {c['size']} | {j} | {r['prefix_strict0']} | {r['prefix_strict1']} | {r['prefix_merge0']} | {r['prefix_merge1']} | {ms} / {mm} | {r['S']} | {r['Sp']} | {r['Spp']} | {r['sel_realised']}/{r['sel_nonempty']} | {r['out_exact']}/{n} |")
        allr=[r for k in kk for r in k]
        f=lambda key: [r[key] for r in allr]
        mn=lambda key: min(f(key)); me=lambda key: st.mean(f(key))
        summ.append((n,w,nm,c['size'],min(min(f('prefix_strict0')),min(f('prefix_strict1'))),min(f('prefix_merge0')),me('prefix_strict0'),me('prefix_strict1'),me('prefix_merge0'),me('prefix_merge1'),me('Sp'),me('Spp'),me('S'),mn('Sp'),max(f('Sp'))))
L+=["","## Summary (all keys, all bits)","",
"| cell | circuit | size | min strict (both sides) | min merge x:=0 | mean strict0 | mean strict1 | mean merge0 | mean merge1 | mean S' | min S' | max S' | mean S'' | mean S |","|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
for s in summ:
    L.append(f"| ({s[0]},{s[1]}) | {s[2]} | {s[3]} | {s[4]} | {s[5]} | {s[6]:.1f} | {s[7]:.1f} | {s[8]:.1f} | {s[9]:.1f} | {s[10]:.1f} | {s[13]} | {s[14]} | {s[11]:.1f} | {s[12]:.1f} |")
L+=["","Free context (single bit x:=c, no prefix zeroed) is in the json as `free_*`.",""]
open(os.path.join(HERE,'STEERING.md'),'w').write('\n'.join(L))
open(os.path.join(HERE,'STEERING.md'),'a').write("""
## Findings
- Network circuits (11w-3 comparator): strict x:=0 loss per bit is about 11-19 gates (mean 11-19), x:=1 strict loss is about 0-2 (min 0 at many positions); with merges the x:=0 loss is >= 10 in every cell. Loss grows slowly with the comparator count (n=3: ~11, n=4/5: 11-19), not with w.
- Bucket circuits: strict loss per bit >= 2-3 for every key/bit/side, but means grow with w (they are far larger circuits), at fixed w=8 roughly flat in n (377-407 strict0).
- S' (pure steering gates): networks have exactly n (one exact selector per rank, i.e. the output gates) to n+2; the n selectors [m=r] are realised in every case (sel column = n). Bucket circuits realise many extra copies (S' mean 126-252 at w=8, growing with n).
- (5,8) bucket_best and bucket_fa are the same gate list (the variant choice coincides at n=5).
- Caveat: (4,8),(5,8) measurements are sampled (2^16 inputs), evidence only; (3,4),(3,5) exact; (3,8) verification exact (2^24) but measurement sampled.
""")
