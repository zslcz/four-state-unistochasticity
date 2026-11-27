"""Inspect whole rational rays for a gap with strict witnesses on both sides.

Every sample represents a complete open projection cell. No assertion about
membership at isolated exceptional radii is needed for a strict witness pair.
"""
from random import Random

import sympy as sp

from search_full_dimension import exact_member
from verify_radial_sections import FOLD_U, J, STAR, W, identities, t, x


def dyadic_between(left, right):
    scale = 1
    while True:
        p = int(sp.floor(left * scale)) + 1
        if p < right * scale:
            return sp.Rational(p, scale)
        scale *= 2


def directions():
    yield "star", STAR - J
    fold = FOLD_U.multiply_elementwise(FOLD_U.conjugate()).applyfunc(sp.expand)
    yield "fold", fold - J
    rng = Random(170921)
    for k in range(36):
        if k < 12:
            # Approach the forbidden all-negative Walsh chamber from one positive entry.
            A = sp.Matrix(3, 3, [-rng.randint(2, 17) for _ in range(9)])
            A[k % 3, (k // 3) % 3] = sp.Rational(1, (1, 7, 49, 343)[k // 3])
            yield f"face-{k+1:02}", W * A * W.T
        elif k < 24:
            # Perturb both documented fold directions over several scales.
            A = sp.Matrix(3, 3, [rng.randint(-4, 4) for _ in range(9)])
            base = STAR if k % 2 else fold
            yield f"perturb-{k-11:02}", base - J + W*A*W.T / (16, 91, 512)[k%3]
        else:
            A = sp.Matrix(3, 3, [rng.choice((-1, 1))*rng.randint(1, 13) for _ in range(9)])
            yield f"general-{k-23:02}", W * A * W.T


def ray_cells(direction):
    B = J + t * direction
    end = min(-sp.Rational(1, 4)/a for a in direction if a < 0)
    raw, tests, _ = identities(B)
    # Keep the sextic with its resultant normalization. Retain its content as
    # an exceptional parameter so its removal cannot change cell membership.
    sextic = sp.Poly(raw, x, domain=sp.QQ[t]).exquo(
        sp.Poly(256*x**2*tests[1]**2, x, domain=sp.QQ[t]))
    content, f = sextic.primitive()
    f = f.clear_denoms(convert=True)[1]
    if f.degree() != 6:
        return None
    a, b, c, d = [B.col(j) for j in range(4)]
    left = a.multiply_elementwise(b)
    right = c.multiply_elementwise(d)
    exceptional = [content, f.LC(), f.discriminant(), left[0]-left[1], right[0]-right[1],
                   sp.resultant(tests[1], tests[2], x)]
    exceptional.extend(f.resultant(sp.Poly(g, x, domain=f.domain)) for g in tests)
    if any(p == 0 for p in exceptional):
        return None
    factors = set()
    for p in exceptional:
        for g, _ in sp.factor_list(p,t)[1]:
            if sp.degree(g,t) and sp.expand(g) != t:
                factors.add(g)
    cuts = [(sp.S.Zero,sp.S.Zero)]
    for (lo,hi), _ in sp.polys.polytools.intervals(
        sorted(factors, key=sp.default_sort_key), inf=0, sup=end,
        eps=min(end/10**8, sp.Rational(1,10**10)), strict=True):
        if lo == hi and lo in (0, end):
            continue
        assert 0 < lo <= hi < end
        cuts.append((lo,hi))
    cuts.append((end,end))
    cells = []
    for (_,lo),(hi,_) in zip(cuts,cuts[1:]):
        sample = dyadic_between(lo, hi)
        cells.append((sample, exact_member(J + sample*direction)))
    return cells


def main():
    total = certified = 0
    for label, direction in directions():
        cells = ray_cells(direction)
        if cells is None:
            print(label, "exceptional pencil, skipped", flush=True)
            continue
        certified += 1
        total += len(cells)
        states = "".join("+" if yes else "-" for _,yes in cells)
        print(label, len(cells), states, flush=True)
        for i, (inner, feasible) in enumerate(cells):
            if feasible:
                continue
            for outer, later_feasible in cells[i+1:]:
                if later_feasible:
                    print("REENTRY",label,"M =",W.T*direction*W,
                          "inner =",inner,"outer =",outer, flush=True)
                    raise SystemExit("Reversed strict witnesses found; reconstruct the two certificates.")
    print("No reversed strict witnesses:", certified, "regular rays,",total,"open cells.",flush=True)


if __name__ == "__main__":
    main()
