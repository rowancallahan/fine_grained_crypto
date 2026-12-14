import itertools, json, sys
from killeval import tables, classes, restrict
def twostep(n, gates):
    fs = tables(n, gates)[n:]; N = len(classes(n, fs)); best = 0
    for v, c in itertools.product(range(n), (0, 1)):
        f1 = [restrict(n, f, v, c) for f in fs]
        for u, d in itertools.product([x for x in range(n) if x != v], (0, 1)):
            best = max(best, N - len(classes(n, [restrict(n, f, u, d) for f in f1])))
    return N, best
g = [[4,0,[0,1,1,0]],[5,3,[0,1,1,0]],[3,4,[0,1,1,0]],[5,7,[0,1,1,1]],[6,8,[0,1,1,0]],[1,6,[0,1,1,0]],[10,2,[0,1,1,0]],[6,11,[0,1,1,0]],[10,12,[0,1,1,1]],[11,13,[0,1,1,0]],[14,9,[0,1,1,0]],[14,9,[0,0,0,1]],[9,14,[0,1,1,1]],[8,13,[0,0,1,0]],[9,18,[0,1,1,0]],[11,16,[0,0,0,1]],[11,17,[0,1,1,1]]]
print('adv17', twostep(5, g))
for line in open('../search/constructed.jsonl'):
    d = json.loads(line)['circuit']
    if d['kind'] == 'sort' and d['w'] == 1: print(d['size'], twostep(5, d['gates']))
