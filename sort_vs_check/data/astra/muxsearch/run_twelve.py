"""Resume size-twelve common-projection cubes with one solver at a time."""

from hashlib import sha256
import json
from pathlib import Path
from itertools import combinations, product
from math import comb

from run_eleven import run_cubes, run_parser


UNKNOWN_PREFIXES = frozenset(("NNF", "NFN", "NFF", "FNN", "FNF"))


def refined_prefixes():
    def tails(prefix):
        fresh = prefix.count("F")
        return sum(comb(4, n) for n in range(5) if 6 <= fresh + n <= 8)

    candidates = (p for p in product("NF", repeat=6)
                  if "".join(p[:3]) in UNKNOWN_PREFIXES)
    return tuple(sorted((p for p in candidates if tails(p)), key=tails))


def uncovered_patterns():
    directory = Path(__file__).resolve().parent
    digest = sha256((directory / "five.py").read_bytes()).hexdigest()
    patterns = {p for p in product("NF", repeat=10) if 6 <= p.count("F") <= 8}
    covered = set()
    for name, count, length in (("eight-cubes", 27, 2), ("prefixes", 3, 3), ("refined", 17, 6)):
        decided = set()
        with (directory / f"twelve-{name}.jsonl").open(encoding="utf-8") as log:
            for line in log:
                row = json.loads(line)
                if row.get("event") != "cube" or row.get("result") != "unsat":
                    continue
                cube = tuple(row["cube"])
                base = ["12", "--projections"]
                if name == "eight-cubes":
                    base += ["--common-size", "8"]
                    flags = base + ["--nonfresh-slots", *map(str, cube)]
                    assert tuple(sorted(set(cube))) == cube and all(1 <= i <= 10 for i in cube)
                else:
                    base += ["--freshness-prefix"]
                    flags = base + ["".join(cube)]
                    assert set(cube) <= {"F", "N"}
                assert row["configuration"]["encoder_sha256"] == digest
                assert row["configuration"]["flags"] == base
                assert row["flags"][:-2] == flags and row["flags"][-2] == "--budget"
                assert row["returncode"] == 0 and any(
                    line.startswith("False {") for line in row["output"].splitlines())
                assert len(cube) == length
                decided.add(cube)
        assert len(decided) == count
        if name == "eight-cubes":
            covered.update(tuple("N" if i in c else "F" for i in range(1, 11)) for c in decided)
        else:
            covered.update(p for p in patterns if p[:length] in decided)
    assert covered <= patterns
    return tuple(sorted(patterns - covered,
                        key=lambda p: tuple(i for i, flag in enumerate(p) if flag == "N"),
                        reverse=True))


def main():
    parser = run_parser(__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prefixes", action="store_true")
    mode.add_argument("--refine-unknown", action="store_true")
    mode.add_argument("--uncovered", action="store_true")
    parser.add_argument("--common-size", type=int, choices=(6, 7, 8), default=8)
    args = parser.parse_args()
    if args.uncovered:
        run_cubes(("12", "--projections", "--freshness-prefix"), uncovered_patterns(),
                  args, parser, lambda cube: ("".join(cube),))
        return
    if args.prefixes or args.refine_unknown:
        cubes = refined_prefixes() if args.refine_unknown else tuple(product("NF", repeat=3))
        run_cubes(("12", "--projections", "--freshness-prefix"), cubes, args, parser,
                  lambda cube: ("".join(cube),))
        return
    nonfresh = 10 - args.common_size
    # The size-eleven run found later nonfresh slots cheaper on average.
    cubes = tuple(reversed(tuple(combinations(range(1, 11), nonfresh))))
    assert len(cubes) == comb(10, nonfresh)
    run_cubes(("12", "--projections", "--common-size", str(args.common_size)),
              cubes, args, parser)


if __name__ == "__main__":
    main()
