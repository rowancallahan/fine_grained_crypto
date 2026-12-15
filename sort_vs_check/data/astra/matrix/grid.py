"""Run python3 grid.py > README.md to reproduce the table."""
def cell(n, w):
    lower = (2 if w == 1 else 4*w) if n == 2 else 2*n*w + max(n-3,w-1)
    upper = 5*n-5-n%2 if w == 2 else (n-1)*(4*w-3)+n-2
    conditional = n >= 3 and w >= 2 and 2*n*w+w > upper
    status = 'P' if lower > upper else ('C' if conditional else '?')
    return f'{lower}/{upper} {status}'

assert cell(4,3) == '26/29 ?' and cell(3,4) == '27/27 C'
print("""# B2 gate bounds

Each cell gives sorter lower bound / checker upper bound. P means proved separation,
C means separation conditional on Four8, and ? means unresolved by these bounds.
The numbers themselves are unconditional. They need not be optimal.

| keys / bits | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|""")
for n in range(2,9):
    print('|', n, '|', ' | '.join(cell(n,w) for w in range(1,9)), '|')
print("""
For n ≥ 3 the [Lean proof](Bounds.lean) propagates the three-key bound by adding
2w per key and takes the maximum with the general bound. This gives
2nw + max(n−3,w−1), improving 2nw+n−3 whenever w ≥ n−1.
Four8 would give 2nw+w for w ≥ 2. At (3,4) that is 28 versus 27.
At (4,3) it gives only 27 versus 29, three short of strict separation.

Two-key bounds use the two distinct one-bit outputs and sortFamBound_two_4w
(file TwoKeyBase8.lean) for larger widths. Checker bounds use exists_checker_B2
and CheckerTwo.exists_checker_B2_two. From sort_vs_check run
`lake env lean data/astra/matrix/Bounds.lean` and
`python3 data/astra/matrix/grid.py | diff - data/astra/matrix/README.md`.""")
