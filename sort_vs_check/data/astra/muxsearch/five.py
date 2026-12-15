"""Bounded synthesis for the five-input two-column restriction."""
import argparse
from itertools import combinations
from pathlib import Path
import sys

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def word(rows, function):
    return sum(int(function(row)) << row for row in rows)


def columns():
    rows = range(32)
    atoms = [word(rows, lambda row: (row >> i) & 1) for i in range(5)]
    a, b, c, high, top = atoms
    fixed = [high & top, high & ~top]
    outputs = [0, 0, 0]
    for row in rows:
        keys = [row & 1, ((row >> 1) & 1) + 2 * ((row >> 3) & 1),
                ((row >> 2) & 1) + 4 * ((row >> 4) & 1)]
        for rank, key in enumerate(sorted(keys)):
            outputs[rank] |= (key & 1) << row
    return atoms, fixed, outputs


def encode(size, projections, single_readers, six_families):
    atoms, fixed, outputs = columns()
    pool = IDPool()
    cnf = CNF()
    values = [[pool.id(("v", gate, row)) for row in range(32)]
              for gate in range(5 + size)]

    for gate, bits in enumerate(atoms + fixed):
        for row in range(32):
            cnf.append([values[gate][row] if bits >> row & 1 else -values[gate][row]])

    for gate in range(7, 5 + size):
        cnf.append([-values[gate][0]])
        # Signed literals are absorbed by the five normalized nontrivial ops.
        left = [pool.id(("l", gate, row)) for row in range(32)]
        right = [pool.id(("r", gate, row)) for row in range(32)]
        for tag, wires in (("L", left), ("R", right)):
            selectors = [pool.id((tag, gate, source)) for source in range(gate)]
            cnf.extend(CardEnc.equals(selectors, bound=1, vpool=pool).clauses)
            for source, choice in enumerate(selectors):
                for row in range(32):
                    cnf.append([-choice, -values[source][row], wires[row]])
                    cnf.append([-choice, values[source][row], -wires[row]])
        for a in range(gate):
            for b in range(a + 1):
                cnf.append([-pool.id(("L", gate, a)), -pool.id(("R", gate, b))])
        table = [None] + [pool.id(("t", gate, i)) for i in range(1, 4)]
        # Tables are (01, 10, 11), excluding zero and the two projections.
        cnf.extend([list(table[1:]),
                    [-table[1], table[2], -table[3]],
                    [table[1], -table[2], -table[3]]])
        for row in range(1, 32):
            cnf.append([left[row], right[row], -values[gate][row]])
            for i in range(1, 4):
                guards = [-left[row] if i & 2 else left[row],
                          -right[row] if i & 1 else right[row]]
                cnf.append([*guards, -table[i], values[gate][row]])
                cnf.append([*guards, table[i], -values[gate][row]])

    if single_readers:
        for source in (3, 4):
            readers = [pool.id((tag, gate, source))
                       for gate in range(7, 5 + size) for tag in ("L", "R")]
            cnf.extend(CardEnc.equals(readers, bound=1, vpool=pool).clauses)
            bit = 1 << source
            for row in range(32):
                if row & bit or not any((output >> row ^ output >> (row | bit)) & 1
                                        for output in outputs):
                    continue
                for gate in range(7, 5 + size):
                    low, high = values[gate][row], values[gate][row | bit]
                    for tag in ("L", "R"):
                        selected = pool.id((tag, gate, source))
                        cnf.append([-selected, low, high])
                        cnf.append([-selected, -low, -high])
        for gate in range(7, 5 + size):
            for tag in ("L", "R"):
                for source in (5, 6):
                    cnf.append([-pool.id((tag, gate, source))])

    for bits in outputs:
        choices = []
        for gate in range(7, 5 + size):
            choice = pool.id(("out", bits, gate))
            choices.append(choice)
            if single_readers:
                # All low outputs depend on both controls, and none has a
                # control cofactor that is constant or the complement of
                # its other cofactor. A unique reader cannot itself output.
                for source in (3, 4):
                    for reader in range(gate, 5 + size):
                        for tag in ("L", "R"):
                            cnf.append([-choice, -pool.id((tag, reader, source))])
            for row in range(32):
                cnf.append([-choice, values[gate][row] if bits >> row & 1 else -values[gate][row]])
        cnf.append(choices)

    if projections:
        for bit in (3, 4):
            rows = [row for row in range(1, 32) if not row >> bit & 1]
            fresh = []
            for gate in range(7, 5 + size):
                is_fresh = pool.id(("fresh", bit, gate))
                fresh.append(is_fresh)
                for source in range(gate):
                    differences = []
                    for row in rows:
                        xi, xj = values[source][row], values[gate][row]
                        d = pool.id(("diff", bit, gate, source, row))
                        differences.append(d)
                        cnf.append([-d, xi, xj])
                        cnf.append([-d, -xi, -xj])
                    cnf.append([-is_fresh, *differences])
            # Both projections are the previously verified 4-input residual.
            cnf.extend(CardEnc.atleast(fresh, bound=8, vpool=pool).clauses)

    if six_families:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six"))
        from residual import one_bit_families

        choices = []
        for family in one_bit_families():
            choice = pool.id(("six", family))
            choices.append(choice)
            allowed = (0, 0xaa, 0xcc, 0xf0, *family)
            for gate in range(7, 5 + size):
                for word in range(0, 256, 2):
                    if word not in allowed:
                        cnf.append([-choice, *[
                            -values[gate][row] if word >> row & 1 else values[gate][row]
                            for row in range(1, 8)
                        ]])

        # The alternative is at least seven classes after both controls
        # are fixed to zero. This also covers an exactly seven-class family.
        seven = pool.id("at least seven")
        choices.append(seven)
        fresh = []
        for gate in range(7, 5 + size):
            is_fresh = pool.id(("fresh", "both", gate))
            fresh.append(is_fresh)
            for source in range(gate):
                differences = []
                for row in range(1, 8):
                    xi, xj = values[source][row], values[gate][row]
                    d = pool.id(("diff", "both", gate, source, row))
                    differences.append(d)
                    cnf.append([-d, xi, xj])
                    cnf.append([-d, -xi, -xj])
                cnf.append([-is_fresh, *differences])
        for clause in CardEnc.atleast(fresh, bound=7, vpool=pool).clauses:
            cnf.append([-seven, *clause])
        cnf.append(choices)

    return cnf, values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--projections", action="store_true")
    parser.add_argument("--single-readers", action="store_true")
    parser.add_argument("--six-families", action="store_true")
    parser.add_argument("--budget", type=int, default=50000)
    args = parser.parse_args()
    if args.size < 10:
        parser.error("The eight-gate projection bound plus two fixed gates gives size at least ten.")
    if args.single_readers and args.size != 11:
        parser.error("The single-reader consequence is derived only at size eleven.")
    cnf, values = encode(args.size, args.projections, args.single_readers, args.six_families)
    print(f"{cnf.nv} variables, {len(cnf.clauses)} clauses", flush=True)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        solver.conf_budget(args.budget)
        result = solver.solve_limited()
        print(result, solver.accum_stats(), flush=True)
        if result:
            model = set(solver.get_model())
            words = [sum((entry in model) << row for row, entry in enumerate(column))
                     for column in values]
            atoms, fixed, outputs = columns()
            assert words[:7] == atoms + fixed
            assert set(outputs) <= set(words)
            for gate, value in enumerate(words[7:], 7):
                assert any(value in (a & b, a & ~b, ~a & b, a ^ b, a | b)
                           for a, b in combinations(words[:gate], 2))
            print("witness:", [f"{bits:08x}" for bits in words[5:]], flush=True)


if __name__ == "__main__":
    main()
