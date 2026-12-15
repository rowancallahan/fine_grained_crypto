"""Resume size-twelve common-projection cubes with one solver at a time."""

from itertools import combinations, product
from math import comb

from run_eleven import run_cubes, run_parser


def main():
    parser = run_parser(__doc__)
    parser.add_argument("--prefixes", action="store_true")
    parser.add_argument("--common-size", type=int, choices=(6, 7, 8), default=8)
    args = parser.parse_args()
    if args.prefixes:
        cubes = tuple(product("NF", repeat=3))
        assert len(cubes) == 8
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
