"""Enumerate optimal one-bit families and check the four-input residual."""
from itertools import combinations
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def inputs(n):
    return tuple(sum(((row >> bit) & 1) << row for row in range(1 << n))
                 for bit in range(n))


def three_outputs(n, singled=False):
    outputs = [0, 0, 0]
    for row in range(1 << n):
        lows = [(row >> bit) & 1 for bit in range(3)]
        keys = lows.copy()
        if singled:
            keys[2] += 2 * (row >> 3)
        for rank, key in enumerate(sorted(keys)):
            outputs[rank] |= (key & 1) << row
    return tuple(outputs)


def one_bit_families():
    # List all five normalized nontrivial binary operations. The other
    # normalized operations are the two projections and the constant zero.
    reachable = {frozenset()}
    atoms = inputs(3)
    target = set(three_outputs(3))
    for depth in range(6):
        next_reachable = set()
        for family in reachable:
            if len(target - family) > 6 - depth:
                continue
            for u, v in combinations((*atoms, *family), 2):
                for value in (u & v, u & ~v, ~u & v, u ^ v, u | v):
                    if value and value not in atoms and value not in family:
                        next_reachable.add(family | {value})
        reachable = next_reachable
    return sorted(tuple(sorted(family)) for family in reachable if target <= family)


def solve(family, size=7, solver_name="cadical195", check_proof=False):
    pool = IDPool()
    cnf = CNF()
    atoms = inputs(4)
    outputs = three_outputs(4, singled=True)
    # Reserve inputs 0..3 for the low bits and the remaining top bit.
    value = [[pool.id(("value", j, row)) for row in range(16)]
             for j in range(4 + size)]
    for j, bits in enumerate(atoms):
        for row in range(16):
            cnf.append([value[j][row] if bits >> row & 1 else -value[j][row]])

    def match(column, bits, rows):
        return [column[row] if bits >> row & 1 else -column[row] for row in rows]

    for j in range(4, 4 + size):
        cnf.append([-value[j][0]])
        left = [pool.id(("left", j, row)) for row in range(16)]
        right = [pool.id(("right", j, row)) for row in range(16)]
        table = [pool.id(("table", j, k)) for k in range(4)]
        for wires, tag in ((left, "l"), (right, "r")):
            choices = [pool.id((tag, j, i)) for i in range(j)]
            cnf.append(choices)
            for a, b in combinations(choices, 2):
                cnf.append([-a, -b])
            for i, choice in enumerate(choices):
                for row in range(16):
                    cnf.append([-choice, -value[i][row], wires[row]])
                    cnf.append([-choice, value[i][row], -wires[row]])
        for a in range(j):
            for b in range(a + 1):
                cnf.append([-pool.id(("l", j, a)), -pool.id(("r", j, b))])
        for row in range(16):
            for k, entry in enumerate(table):
                guards = [(-left[row] if k & 2 else left[row]),
                          (-right[row] if k & 1 else right[row])]
                cnf.append([*guards, -entry, value[j][row]])
                cnf.append([*guards, entry, -value[j][row]])
        if family is not None:
            choices = []
            for bits in (0, *inputs(3), *family):
                choice = pool.id(("project", j, bits))
                choices.append(choice)
                for literal in match(value[j], bits, range(8)):
                    cnf.append([-choice, literal])
            cnf.append(choices)

    for bits in outputs:
        witnesses = []
        for j in range(4, 4 + size):
            witness = pool.id(("output", bits, j))
            witnesses.append(witness)
            for literal in match(value[j], bits, range(16)):
                cnf.append([-witness, literal])
        cnf.append(witnesses)

    with Solver(name=solver_name, bootstrap_with=cnf, with_proof=check_proof) as solver:
        if not solver.solve():
            if check_proof:
                verify_rup(cnf, solver.get_proof())
            return None
        model = set(solver.get_model())
    tables = [sum((entry in model) << row for row, entry in enumerate(column))
              for column in value]
    assert set(outputs) <= set(tables)
    for j, bits in enumerate(tables[4:], 4):
        assert any(bits in (0, a, b, a & b, a & ~b, ~a & b, a ^ b, a | b)
                   for a, b in combinations(tables[:j], 2))
        if family is not None:
            assert (bits & 255) in (0, *inputs(3), *family)
    return tables[4:]



def verify_rup(cnf, proof):
    # Keep deleted clauses, which are already entailed by the initial CNF.
    # Check each added clause by assuming its negation and propagating only.
    count = 0
    with Solver(name="minisat22", bootstrap_with=cnf) as checker:
        for line in proof:
            if line.startswith("d "):
                continue
            *clause, terminator = map(int, line.split())
            assert terminator == 0
            if clause:
                consistent, _ = checker.propagate(assumptions=[-lit for lit in clause])
                assert not consistent, f"RUP check failed at addition {count + 1}"
                checker.add_clause(clause)
            else:
                # propagate([]) may skip the root trail in this interface.
                # Try both polarities of one variable: both must propagate
                # to conflict, or the helper needs an explicit root probe.
                assert not checker.propagate(assumptions=[1])[0]
                assert not checker.propagate(assumptions=[-1])[0]
                print(f"Checked {count} RUP additions and final conflict", flush=True)
                return
            count += 1
    raise AssertionError("Proof did not end in a verified conflict")


if __name__ == "__main__":
    families = one_bit_families()
    print(f"{len(families)} six-class families", flush=True)
    for family in families:
        print(" ".join(f"{x:02x}" for x in family), solve(family), flush=True)

    for solver_name in ("cadical195", "glucose4"):
        result = solve(None, solver_name=solver_name, check_proof=solver_name == "glucose4")
        print(f"{solver_name}: unrestricted 7 gates: {result}", flush=True)
        assert result is None
    witness = solve(None, size=8)
    print(f"Unrestricted 8 gates: {witness}", flush=True)
    assert witness is not None
