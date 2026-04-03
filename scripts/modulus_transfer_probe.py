#!/usr/bin/env python3
"""Explore finite low-modulus Collatz transfer rows.

This is an exploratory script for the deterministic modulus-transfer program.
It computes the finite counts

  a < 2^B, a odd, a ≡ r (mod q), collatzOdd(a) ≡ s (mod q)

and prints both raw counts and normalized row weights. The goal is to spot
stable low-modulus transition patterns before formalizing them in Lean.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction


def v2(n: int) -> int:
    k = 0
    while n % 2 == 0:
        k += 1
        n //= 2
    return k


def collatz_odd(n: int) -> int:
    return (3 * n + 1) // (2 ** v2(3 * n + 1))


def odd_residues(q: int) -> list[int]:
    return [r for r in range(q) if r % 2 == 1]


def transfer_row(B: int, q: int, r: int) -> tuple[int, dict[int, int]]:
    counts: dict[int, int] = defaultdict(int)
    lifts = 0
    for a in range(2**B):
        if a % 2 == 1 and a % q == r % q:
            lifts += 1
            counts[collatz_odd(a) % q] += 1
    return lifts, dict(counts)


def normalize_row(lifts: int, counts: dict[int, int], residues: list[int]) -> list[Fraction]:
    if lifts == 0:
        return [Fraction(0, 1) for _ in residues]
    return [Fraction(counts.get(s, 0), lifts) for s in residues]


def format_fraction(x: Fraction) -> str:
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def probe_modulus(q: int, max_B: int, residues: list[int] | None = None) -> None:
    residues = residues or odd_residues(q)
    print(f"q={q}, odd residues={residues}")
    for r in residues:
        print(f"source r={r}")
        for B in range(max_B + 1):
            lifts, counts = transfer_row(B, q, r)
            row_counts = [counts.get(s, 0) for s in residues]
            row_probs = [format_fraction(x) for x in normalize_row(lifts, counts, residues)]
            print(
                f"  B={B:2d} lifts={lifts:5d} "
                f"counts={row_counts} probs={row_probs}"
            )
        print()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--moduli",
        type=int,
        nargs="+",
        default=[4, 8, 16],
        help="moduli q to probe",
    )
    parser.add_argument(
        "--max-bits",
        type=int,
        default=12,
        help="largest precision B to inspect",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    for i, q in enumerate(args.moduli):
        if i:
            print("-" * 72)
        probe_modulus(q, args.max_bits)


if __name__ == "__main__":
    main()
