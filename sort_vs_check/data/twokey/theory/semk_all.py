"""battery: python3 semk_all.py <group> [exact_tmax]  groups: bz, k8, adv, net, n2"""
import sys, glob, json
from semk_run import *
base = os.path.join(HERE, '..', '..')
K8 = '/tmp/claude-0/s/485910380405/scratchpad/kk/sort_vs_check/data'   # lead/k8-column extract
SMALL = {(e['n'], e['k']): e['sort'] for e in json.load(open(os.path.join(base, 'small_cases.json')))}
def files(g):
    if g == 'bz': return [os.path.join(base, 'blockzero/sorter_4_3_1.json'), os.path.join(base, 'layermenu/bzfam/sorter_3_3_1.json'), os.path.join(base, 'layermenu/bzfam/sorter_3_3_2.json')]
    if g == 'k8': return sorted(glob.glob(K8 + '/cell33/circuits/*.json') + glob.glob(K8 + '/cell33/hls_*.json') + glob.glob(K8 + '/cell33/thin_new/*.json'))
    if g == 'adv': return sorted(glob.glob(base + '/twokey/adv_*.json') + glob.glob(base + '/keyfix/adv_*.json') + glob.glob(base + '/layermenu/adv_*.json'))
    if g == 'n2': return sorted(glob.glob(base + '/doubling/plain_2*.json') + glob.glob(base + '/keyfix/*2_*.json') + glob.glob(K8 + '/keystep/*compose*2*.json'))
    return []
if __name__ == '__main__':
    g = sys.argv[1]; et = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    if g == 'net':
        for n, w in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3)]:
            run(f'net_{n}_{w}', kf.network_sorter(n, w), et)
    else:
        seen = set()
        for p in files(g):
            try: c = load_bz(p) if ('blockzero' in p or 'bzfam' in p) else load(p)
            except Exception as e: continue
            if not c or 'outputs' not in c or c['n'] * c['w'] > 12: continue
            try: run(p.split('data/')[-1] if 'data/' in p else p, c, et, restarts=5)
            except AssertionError as e: print('skip', p, e)
