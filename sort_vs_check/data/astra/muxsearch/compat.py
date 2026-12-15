"""Check common one-bit projections of optimal four-input residuals."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six"))
from residual import inputs, one_bit_families, solve, three_outputs

from five import common_bounds, exact_common_freshness


def omit_pair(word, budget):
    """Can a one-reader eight-gate residual omit a projected pair class?"""
    pool = IDPool()
    cnf = CNF()
    columns = [[pool.id(("value", gate, row)) for row in range(16)]
               for gate in range(12)]
    for gate, bits in enumerate(inputs(4)):
        for row, var in enumerate(columns[gate]):
            cnf.append([var if bits >> row & 1 else -var])

    readers = []
    outputs = three_outputs(4, singled=True)
    for gate in range(4, 12):
        value = columns[gate]
        cnf.append([-value[0]])
        cnf.append([-var if word >> row & 1 else var for row, var in enumerate(value[:8])])
        local_readers = [pool.id((side, gate, 3)) for side in ("L", "R")]
        for source in range(gate):
            differences = []
            for row in range(1, 8):
                xi, xj = columns[source][row], value[row]
                difference = pool.id(("diff", gate, source, row))
                differences.append(difference)
                cnf.append([-difference, xi, xj])
                cnf.append([-difference, -xi, -xj])
            # Seven nontrivial classes project, so every non-reader is fresh.
            cnf.append([*local_readers, *differences])
        for row in range(8):
            if any((output >> row ^ output >> (row | 8)) & 1 for output in outputs):
                for reader in local_readers:
                    cnf.append([-reader, value[row], value[row | 8]])
                    cnf.append([-reader, -value[row], -value[row | 8]])
        operands = []
        for side in ("L", "R"):
            selectors = [pool.id((side, gate, src)) for src in range(gate)]
            readers.append(selectors[3])
            cnf.extend(CardEnc.equals(selectors, bound=1, vpool=pool).clauses)
            operands.append([pool.id(("op", side, gate, row)) for row in range(16)])
            for source, use in enumerate(selectors):
                for v, w in zip(columns[source], operands[-1]):
                    cnf.append([-use, -v, w])
                    cnf.append([-use, v, -w])
        for a in range(gate):
            for b in range(a + 1):
                cnf.append([-pool.id(("L", gate, a)), -pool.id(("R", gate, b))])
        tt = [pool.id(("tt", gate, i)) for i in range(1, 4)]
        cnf.extend([tt, [-tt[0], tt[1], -tt[2]], [tt[0], -tt[1], -tt[2]]])
        for row in range(1, 16):
            l, r = operands[0][row], operands[1][row]
            cnf.append([l, r, -value[row]])
            for code, (x, y) in enumerate(((l, -r), (-l, r), (-l, -r))):
                cnf.append([x, y, -tt[code], value[row]])
                cnf.append([x, y, tt[code], -value[row]])
    cnf.extend(CardEnc.equals(readers, bound=1, vpool=pool).clauses)
    for output in outputs:
        choices = []
        for gate in range(4, 12):
            choice = pool.id(("out", output, gate))
            choices.append(choice)
            for reader in range(gate, 12):
                for side in ("L", "R"):
                    cnf.append([-choice, -pool.id((side, reader, 3))])
            for row, var in enumerate(columns[gate]):
                cnf.append([-choice, var if output >> row & 1 else -var])
        cnf.append(choices)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        solver.conf_budget(budget)
        result = solver.solve_limited()
        print(f"omit {word:02x}: {result}, {solver.accum_stats()}", flush=True)
        if result:
            model = set(solver.get_model())
            words = [sum((var in model) << row for row, var in enumerate(column))
                     for column in columns]
            assert set(three_outputs(4, singled=True)) <= set(words)
            assert all((value & 255) != word for value in words[4:])
            for j, value in enumerate(words[4:], 4):
                assert any(value in (a & b, a | b, a ^ b, a & ~b, ~a & b)
                           for a, b in combinations(words[:j], 2))
            print(f"witness: {[f'{value:04x}' for value in words[4:]]}", flush=True)


def check_joint_six(solver_name):
    a, b, _ = inputs(3)
    families = one_bit_families()
    feasible = set()
    for family in families:
        witness = solve(family, size=8, solver_name=solver_name)
        print(" ".join(f"{bits:02x}" for bits in family), witness, flush=True)
        assert bool(witness) == ({a & b, a | b} <= set(family))
        if witness:
            projected = {word & 255 for word in witness} - {0, *inputs(3)}
            assert projected == set(family)
            feasible.add(family)

    def swap_low_bits(word):
        return sum(((word >> ((row & 1) | ((row & 2) << 1) | ((row & 4) >> 1))) & 1)
                   << row for row in range(8))

    swapped = {tuple(sorted(map(swap_low_bits, family))) for family in feasible}
    assert not (feasible & swapped)
    print(f"Joint projection: {len(feasible)} feasible families per orientation, no overlap.")


def check_freshness(slots):
    """Unit-check both directions of the freshness constraints on fixed tables."""
    atoms = [*inputs(3), 0, 0, 0, 0]
    family = list(one_bit_families()[0])
    extras = [word for word in range(2, 256, 2) if word not in family + atoms]
    for count in (6, 7, 8):
        gates = (family + extras[:count - 6] + [family[0], 0, atoms[0], 0])[:slots]
        words = atoms + gates
        pool = IDPool()
        cnf = CNF()
        columns = [[pool.id(("unit", gate, row)) for row in range(8)]
                   for gate in range(len(words))]
        for column, word in zip(columns, words):
            for row, lit in enumerate(column):
                cnf.append([lit if (word >> row) & 1 else -lit])
        fresh = exact_common_freshness(cnf, pool, columns)
        seen = set(atoms)
        expected = []
        for flag, word in zip(fresh, gates):
            expected.append(flag if word not in seen else -flag)
            seen.add(word)
        with Solver(name="cadical195", bootstrap_with=cnf) as solver:
            assert solver.solve(assumptions=expected)
            assert all(not solver.solve(assumptions=[-lit]) for lit in expected)
        for target in (6, 7, 8):
            test = cnf.copy()
            test.extend(CardEnc.equals(fresh, bound=target, vpool=pool).clauses)
            with Solver(name="cadical195", bootstrap_with=test) as solver:
                assert solver.solve() == (count == target)
    print(f"Checked exact cardinality and every freshness flag on {slots} fixed slots.")


def check_size12_partition():
    patterns = {flags for flags in product("FN", repeat=10) if 6 <= flags.count("F") <= 8}
    full_cubes = set()
    for count in (6, 7, 8):
        for nonfresh in combinations(range(1, 11), 10 - count):
            assert common_bounds(12, False, count, nonfresh, None) == (count, count)
            flags = tuple("N" if slot in nonfresh else "F" for slot in range(1, 11))
            assert flags not in full_cubes
            full_cubes.add(flags)
    assert full_cubes == patterns
    prefixes = Counter("".join(flags[:3]) for flags in patterns)
    assert len(prefixes) == 8
    for prefix in prefixes:
        assert common_bounds(12, False, None, None, prefix) == (6, 8)
    print(f"Size twelve: {len(full_cubes)} disjoint full cubes; prefix counts {sorted(prefixes.items())}.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--omit-budget", type=int)
    cli.add_argument("--solver", default="cadical195")
    cli.add_argument("--check-freshness", action="store_true")
    args = cli.parse_args()
    a, b, _ = inputs(3)
    check_joint_six(args.solver)
    if args.check_freshness:
        check_freshness(9)
        check_freshness(10)
        check_size12_partition()
    if args.omit_budget is not None:
        for word in (a & b, a | b):
            omit_pair(word, args.omit_budget)
