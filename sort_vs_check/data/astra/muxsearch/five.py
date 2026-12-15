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


def positive_control():
    """Construct a normalized 15-gate comparator and insertion network."""
    atoms, fixed, _ = columns()
    a, b, c, high, top = atoms
    first_guard = high | b
    first = a & first_guard
    second_guard = a & ~high
    second = b | second_guard
    min_guard = top | c
    minimum = first & min_guard
    tail = c & ~fixed[1]
    head = second & ~top
    maximum = head | tail
    ab_parity = a ^ b
    input_parity = ab_parity ^ c
    output_parity = minimum ^ maximum
    median = output_parity ^ input_parity
    return [*atoms, *fixed, first_guard, first, second_guard, second,
            min_guard, minimum, tail, head, maximum,
            ab_parity, input_parity, output_parity, median]


def exact_common_freshness(cnf, pool, values):
    """Mark first occurrences of new classes under both controls fixed to zero."""
    fresh = []
    for gate in range(7, len(values)):
        first = pool.id(("common-first", gate))
        fresh.append(first)
        distinct = []
        for source in range(gate):
            mismatches = []
            for row in range(1, 8):
                left, right = values[source][row], values[gate][row]
                mismatch = pool.id(("common-mismatch", gate, source, row))
                mismatches.append(mismatch)
                cnf.extend([[-mismatch, left, right], [-mismatch, -left, -right],
                            [mismatch, left, -right], [mismatch, -left, right]])
            differs = pool.id(("common-differs", gate, source))
            distinct.append(differs)
            cnf.append([-differs, *mismatches])
            cnf.extend([[-mismatch, differs] for mismatch in mismatches])
        cnf.extend([[-first, differs] for differs in distinct])
        cnf.append([first, *(-differs for differs in distinct)])
    return fresh


def common_bounds(size, exact_seven, common_size, nonfresh_slots, freshness_prefix):
    """Validate the common-projection split and give its class count interval."""
    if exact_seven and size != 11:
        raise ValueError("--exact-seven is specific to size eleven.")
    if common_size is not None and (size != 12 or common_size not in (6, 7, 8)):
        raise ValueError("--common-size selects 6, 7, or 8 classes at size twelve.")
    if freshness_prefix is not None and size != 12:
        raise ValueError("--freshness-prefix is specific to size twelve.")

    count = 7 if exact_seven else common_size
    slots = size - 2
    if nonfresh_slots is not None:
        if (
            count is None
            or len(nonfresh_slots) != slots - count
            or len(set(nonfresh_slots)) != len(nonfresh_slots)
            or any(not 1 <= slot <= slots for slot in nonfresh_slots)
        ):
            raise ValueError("Specify every nonfresh slot exactly once for a selected class count.")
    if freshness_prefix is not None:
        if nonfresh_slots is not None:
            raise ValueError("Choose either a full slot cube or a prefix.")
        if not 1 <= len(freshness_prefix) <= slots or any(
            flag not in "FN" for flag in freshness_prefix
        ):
            raise ValueError("The prefix must contain 1–10 F or N characters.")
        lower, upper = (6, 8) if count is None else (count, count)
        forced = freshness_prefix.count("F")
        if forced > upper or forced + slots - len(freshness_prefix) < lower:
            raise ValueError("The prefix cannot realize the selected class count.")
        return lower, upper
    if count is not None:
        return count, count
    return None


def encode(size, projections, single_readers, six_families,
           exact_seven=False, nonfresh_slots=None, common_size=None, freshness_prefix=None):
    bounds = common_bounds(size, exact_seven, common_size, nonfresh_slots, freshness_prefix)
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

    if bounds is not None:
        lower, upper = bounds
        fresh = exact_common_freshness(cnf, pool, values)
        if lower == upper:
            cnf.extend(CardEnc.equals(fresh, bound=lower, vpool=pool).clauses)
        else:
            cnf.extend(CardEnc.atleast(fresh, bound=lower, vpool=pool).clauses)
            cnf.extend(CardEnc.atmost(fresh, bound=upper, vpool=pool).clauses)
        if nonfresh_slots is not None:
            for slot, is_fresh in enumerate(fresh, 1):
                cnf.append([-is_fresh if slot in nonfresh_slots else is_fresh])
        if freshness_prefix is not None:
            for flag, is_fresh in zip(freshness_prefix, fresh):
                cnf.append([is_fresh if flag == "F" else -is_fresh])

    return cnf, values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--projections", action="store_true")
    parser.add_argument("--single-readers", action="store_true")
    parser.add_argument("--six-families", action="store_true")
    parser.add_argument("--positive-control", action="store_true")
    parser.add_argument("--exact-seven", action="store_true")
    parser.add_argument("--common-size", type=int, choices=(6, 7, 8),
                        help="select a common-projection class count at size twelve")
    parser.add_argument("--nonfresh-slots", type=int, nargs="+", metavar="SLOT",
                        help="specify all nonfresh slots, numbered after q and r")
    parser.add_argument("--freshness-prefix", metavar="FN",
                        help="at size twelve, fix the initial slots (F=fresh, N=nonfresh)")
    parser.add_argument("--budget", type=int, default=50000)
    args = parser.parse_args()
    if args.size < 10:
        parser.error("The eight-gate projection bound plus two fixed gates gives size at least ten.")
    if args.single_readers and args.size != 11:
        parser.error("The single-reader consequence is derived only at size eleven.")
    if args.positive_control and args.size != 15:
        parser.error("The positive control has size fifteen.")
    try:
        bounds = common_bounds(args.size, args.exact_seven, args.common_size,
                               args.nonfresh_slots, args.freshness_prefix)
    except ValueError as exc:
        parser.error(str(exc))
    cnf, values = encode(args.size, args.projections, args.single_readers,
                         args.six_families, args.exact_seven, args.nonfresh_slots,
                         args.common_size, args.freshness_prefix)
    assumptions = []
    if args.positive_control:
        for column, bits in zip(values, positive_control()):
            assumptions.extend(lit if bits >> row & 1 else -lit
                               for row, lit in enumerate(column))
    print(f"{cnf.nv} variables, {len(cnf.clauses)} clauses", flush=True)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        solver.conf_budget(args.budget)
        result = solver.solve_limited(assumptions=assumptions)
        if args.positive_control:
            assert result
        print(result, solver.accum_stats(), flush=True)
        if result:
            model = set(solver.get_model())
            words = [sum((entry in model) << row for row, entry in enumerate(column))
                     for column in values]
            atoms, fixed, outputs = columns()
            assert words[:7] == atoms + fixed
            assert set(outputs) <= set(words)
            if bounds is not None:
                seen = {word & 255 for word in words[:7]}
                nonfresh = set()
                for slot, word in enumerate(words[7:], 1):
                    projected = word & 255
                    if projected in seen:
                        nonfresh.add(slot)
                    seen.add(projected)
                lower, upper = bounds
                assert lower <= args.size - 2 - len(nonfresh) <= upper
                if args.nonfresh_slots is not None:
                    assert nonfresh == set(args.nonfresh_slots)
                if args.freshness_prefix is not None:
                    assert all((slot in nonfresh) == (flag == "N")
                               for slot, flag in enumerate(args.freshness_prefix, 1))
            for gate, value in enumerate(words[7:], 7):
                assert any(value in (a & b, a & ~b, ~a & b, a ^ b, a | b)
                           for a, b in combinations(words[:gate], 2))
            print("witness:", [f"{bits:08x}" for bits in words[5:]], flush=True)


if __name__ == "__main__":
    main()
