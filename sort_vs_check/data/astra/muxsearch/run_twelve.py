"""Resume size-twelve common-projection cubes with one solver at a time."""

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


def main():
    parser = run_parser(__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prefixes", action="store_true")
    mode.add_argument("--refine-unknown", action="store_true")
    parser.add_argument("--common-size", type=int, choices=(6, 7, 8), default=8)
    args = parser.parse_args()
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
