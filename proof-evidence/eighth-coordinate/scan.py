from math import isqrt
import sys


def quotient_bits(limit):
    bits = bytearray(limit // 8 + 1)
    for z in range(isqrt(isqrt(60 * limit // 11)) + 1):
        numerator_part = 11 * z**4
        w_bound = isqrt(60 * limit - numerator_part)
        for residue in range(60):
            if (numerator_part + residue * residue) % 60 != 0:
                continue
            for w in range(residue, w_bound + 1, 60):
                index = (numerator_part + w * w) // 60
                bits[index // 8] |= 1 << (index % 8)
    return int.from_bytes(bits, "little")


def first_set_bit(bitmap):
    return (bitmap & -bitmap).bit_length() - 1 if bitmap else None


def main(limit):
    all_inputs = (1 << (limit + 1)) - 1
    quotient = quotient_bits(limit)
    with_square = 0
    for y in range(isqrt(limit) + 1):
        with_square |= quotient << (y * y)
    for a in (1, 2, 5):
        with_small_x = with_square | (with_square << a)
        missed_small = all_inputs & ~with_small_x

        covered = with_small_x
        x = 2
        while a * x**8 <= limit:
            covered |= with_square << (a * x**8)
            restricted_gap = all_inputs & ~covered
            print(f"   x <= {x} misses={restricted_gap.bit_count()} first={first_set_bit(restricted_gap)}")
            x += 1
        missed = all_inputs & ~covered
        print(f"a={a} range=0..{limit} x<=1 misses={missed_small.bit_count()} "
              f"first={first_set_bit(missed_small)} unrestricted misses={missed.bit_count()}",
              flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2 or not 0 <= int(sys.argv[1]) <= 10_000_000:
        raise SystemExit("usage: scan.py LIMIT (0 <= LIMIT <= 10000000)")
    main(int(sys.argv[1]))
