"""Decide both strict hard-sector systems on a whole rational seven-parameter fibre.

Use --weights followed by six normalized rationals in 12,13,14,23,24,34 order,
and --kernel followed by the last two entries of (v,1,z3,z4).
"""
import argparse
from dataclasses import dataclass

import sympy as sp

from hard_sector_sos import BASE, axial_interval, fibre_polynomials


@dataclass(frozen=True)
class FibreDecision:
    interval: tuple
    degree: int
    cells: int
    eligible: tuple
    witnesses: tuple


def cell_samples(wall, lo, hi):
    """Rational interior samples; conjugates of irrational endpoints add no cells."""
    v = wall.gen
    boundaries = [sp.minpoly(endpoint,v) for endpoint in (lo,hi)]
    isolated = sp.polys.polytools.intervals([wall.as_expr(),*boundaries],strict=True)
    def endpoint_index(value, label):
        return next(i for i,((a,b),indices) in enumerate(isolated)
                    if label in indices and a<=value<=b)
    left,right = endpoint_index(lo,1),endpoint_index(hi,2)
    brackets = [isolated[left][0]]
    brackets.extend(bounds for bounds,indices in isolated[left+1:right] if 0 in indices)
    brackets.append(isolated[right][0])
    for (_,a),(b,_) in zip(brackets,brackets[1:]):
        s = (a+b)/2
        assert lo<s<hi and wall.eval(s)!=0
        yield s


def decide(weights, z3, z4):
    """Return exact samples for the positive cells and for any strict-system witnesses."""
    p = tuple(map(sp.Rational,weights))
    z3,z4 = map(sp.Rational,(z3,z4))
    lo,hi = axial_interval(p,z3,z4)
    if lo>=hi:
        return FibreDecision((lo,hi),0,0,(),())
    _,kappa,F,disc,T,Z = fibre_polynomials(p,(1,z3,z4))
    wall = kappa*F*disc
    if wall.is_zero:
        return FibreDecision((lo,hi),0,0,(),())
    assert wall.degree()<=36
    samples = tuple(cell_samples(wall,lo,hi))
    eligible = tuple(s for s in samples if all(f.eval(s)>0 for f in (kappa,F,disc)))
    witnesses = tuple(s for s in eligible if T.eval(s)<0 or Z.eval(s)>0)
    assert len(samples)<=37 and len(eligible)<=wall.degree()//2+1<=19
    return FibreDecision((lo,hi),wall.degree(),len(samples),eligible,witnesses)


def verify():
    v = sp.Symbol("v")
    # Shared endpoints, their algebraic conjugates, and an even-multiplicity wall.
    wall = sp.Poly((v*v-2)*(v*v-3)**2*(v-2)**2,v)
    samples = list(cell_samples(wall,-sp.sqrt(2),sp.sqrt(7)))
    assert len(samples)==4 and samples[0]<sp.sqrt(2)<samples[1]<sp.sqrt(3)<samples[2]<2<samples[3]
    # Check the signature-sum indicator in all possible sign cases, including h=0.
    from itertools import product
    for a in product((-1,1), repeat=5):
        expanded = sum(sp.prod(s for s,take in zip(a,mask) if take)
                       for mask in product((False,True),repeat=5))
        for h in (-1,0,1):
            assert (h*h+h)*expanded == 64*int(min(a)>0 and h>0)
    result = decide(BASE,-1,-2)
    assert result.interval==(2,sp.Rational(850562,347281))
    assert result.degree==36 and result.eligible and not result.witnesses
    print(result)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--weights",nargs=6)
    cli.add_argument("--kernel",nargs=2)
    args = cli.parse_args()
    if args.weights is None and args.kernel is None:
        verify()
    elif args.weights is None or args.kernel is None:
        cli.error("Supply both --weights and --kernel.")
    else:
        print(decide(args.weights,*args.kernel))
