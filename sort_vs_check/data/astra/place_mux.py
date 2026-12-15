"""Exhaustively check the power-of-two PLACE-to-MUX input substitution."""

from itertools import product


def check_mux(n: int, payload_width: int) -> int:
    address_width = (n - 1).bit_length()
    assert n == 1 << address_width
    cases = 0

    for address in range(n):
        ranks = [index ^ address for index in range(n)]
        assert sorted(ranks) == list(range(n))

        for payloads in product(range(1 << payload_width), repeat=n):
            keys = [
                (rank << payload_width) | payload
                for rank, payload in zip(ranks, payloads)
            ]
            routed = [keys[index] for index in sorted(range(n), key=ranks.__getitem__)]
            assert routed == sorted(keys), (n, payload_width, address, payloads)
            payload_mask = (1 << payload_width) - 1
            assert routed[0] & payload_mask == payloads[address], (
                n, payload_width, address, payloads
            )
            cases += 1

    return cases


if __name__ == "__main__":
    for n in (2, 4):
        for payload_width in (1, 2):
            count = check_mux(n, payload_width)
            print(f"n={n}, payload width={payload_width}: {count} cases passed")
