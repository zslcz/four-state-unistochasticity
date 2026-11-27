"""Scan integer Householder directions for real returns to a Walsh mixing line."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd
from sys import argv

import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring


RING, T = ring("t", ZZ)
ENDPOINTS = T**3 * (T-1)
WALSH = ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))


def mixing_table(v):
    norm = sum(x*x for x in v)
    transformed = [sum(x*row[j] for row, x in zip(WALSH, v)) for j in range(4)]
    return [[norm**2 + T*((norm*h - 2*x*transformed[j])**2 - norm**2)
             for j, h in enumerate(row)] for row, x in zip(WALSH, v)]


def pair_constraint(rows, j, k):
    a, b, c, d = [row[j]*row[k] for row in rows]
    return ((a+b-c-d)**2 - 4*a*b - 4*c*d)**2 - 64*a*b*c*d


def residual_gcd(rows):
    common = RING.zero
    for table in (rows, list(zip(*rows))):
        for j, k in combinations(range(4), 2):
            constraint = pair_constraint(table, j, k)
            if constraint:
                residual = constraint.exquo(ENDPOINTS).primitive()[1]
                common = common.gcd(residual)
                if common.degree() == 0:
                    return common
    return common


def entire_real_line(rows):
    slopes = [[p.get((1,), 0) for p in row] for row in rows]
    for ordering in permutations(WALSH[1:]):
        signs = (WALSH[0], *ordering)
        good = True
        for j, k in combinations(range(4), 2):
            distinct, equal_count, equal_sum = Counter(), 0, 0
            for i, row in enumerate(slopes):
                a, b = row[j], row[k]
                sign = signs[i][j]*signs[i][k]
                if a == b:
                    equal_count += sign
                    equal_sum += sign*a
                else:
                    distinct[tuple(sorted((a,b)))] += sign
            if equal_count or equal_sum or any(distinct.values()):
                good = False
                break
        if good:
            return True
    return False


def scan(limit):
    counts = Counter()
    for entries in combinations_with_replacement(range(limit+1), 4):
        if gcd(*entries) != 1:
            continue
        for sign in ((1, -1) if entries[0] else (1,)):
            direction = (sign*entries[0], *entries[1:])
            g = residual_gcd(mixing_table(direction))
            if not g:
                key = "entire real line" if entire_real_line(mixing_table(direction)) else "zero without global signs"
                counts[key] += 1
                if counts[key] <= 12:
                    print(key, direction, flush=True)
                continue
            if g.degree() == 0:
                counts["no interior candidate"] += 1
                continue
            poly = sp.Poly(g.as_expr(), T.as_expr())
            for root in (0, 1):
                while poly.eval(root) == 0:
                    poly = poly.exquo(sp.Poly(T.as_expr()-root, T.as_expr()))
            if poly.degree() and poly.count_roots(0, 1):
                counts["interior candidate"] += 1
                if counts["interior candidate"] <= 20:
                    print("candidate", direction, sp.factor(poly.as_expr()), flush=True)
            else:
                counts["no interior candidate"] += 1
    print(dict(counts), flush=True)


if __name__ == "__main__":
    scan(int(argv[1]) if len(argv) > 1 else 5)
