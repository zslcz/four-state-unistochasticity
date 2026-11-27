"""Test four-state probability tables via two planar Gram matrices."""

from itertools import permutations

import numpy as np
import sympy as sp


def correlation_lift(weights, biases):
    """Build a 4x4 unitary for the four symmetric blocks, using Bloch vectors."""
    centers = biases[0]*biases[1]
    radii = np.sqrt(np.maximum(0, (1-biases[0]**2)*(1-biases[1]**2)))
    low, high = max(centers-radii), min(centers+radii)
    if low > high+1e-12:
        raise ValueError("The Bloch intervals are disjoint.")
    dot = np.clip((low+high)/2, -1, 1)
    sine = np.sqrt(1-dot**2)
    left = np.array([[0,0,1], [sine,0,dot]])
    right = []
    for first, second in biases.T:
        x = (second-dot*first)/sine if sine > 1e-12 else 0.
        right.append([x, np.sqrt(max(0., 1-first**2-x**2)), first])

    def basis(vec):
        x, y, z = vec
        if z < -1+1e-14:
            return np.array([[0,-1], [1,0]], dtype=complex)
        a = np.sqrt((1+z)/2)
        b = (x+1j*y)/(2*a)
        return np.array([[a,-np.conj(b)], [b,a]])

    blocks = [[np.sqrt(weights[i,j])*basis(left[i]).conj().T@basis(right[j])
               for j in range(2)] for i in range(2)]
    blocks[0][1] *= -1
    return np.block(blocks)


def test_block_rays(seed=4081, samples=240):
    """Include unequal CS singular values; test necessity and the radial construction."""
    rng = np.random.default_rng(seed)
    hadamard = np.array([[1,1],[1,-1]])/np.sqrt(2)
    def flat_basis():
        phases = np.exp(2j*np.pi*rng.random((2,2)))
        return phases[0][:,None]*hadamard*phases[1]
    worst = 0.
    for _ in range(samples):
        cosines = np.cos(rng.uniform(0,np.pi/2,2))
        C, S = np.diag(cosines), np.diag(np.sqrt(1-cosines**2))
        L, R = [flat_basis() for _ in range(2)], [flat_basis() for _ in range(2)]
        endpoint = abs(np.block([[L[0]@C@R[0], -L[0]@S@R[1]],
                                 [L[1]@S@R[0], L[1]@C@R[1]]]))**2
        for t in (0., .03, .2, .5, .87, .995, 1.):
            table = t*endpoint+(1-t)/4
            weights = table[::2,::2]+table[::2,1::2]
            biases = (table[::2,::2]-table[::2,1::2])/weights
            u = correlation_lift(weights, biases)
            worst = max(worst, np.max(abs(abs(u)**2-table)),
                        np.max(abs(u.conj().T@u-np.eye(4))))
    print("block reconstructions, largest entrywise error:", 7*samples, worst)
    assert worst < 1e-10


def pair_data(table):
    a, b, c, d = table.T.tolist()
    left = [u*v for u, v in zip(a, b)]
    right = [u*v for u, v in zip(c, d)]

    def shift(i, j):
        return (a[i]*a[j] + b[i]*b[j] - c[i]*c[j] - d[i]*d[j])/2

    return left, right, shift(0, 1), shift(0, 2)


def diagonal_interval(squares):
    p, q, r, s = np.sqrt(np.array(squares, dtype=float))
    return max((p-q)**2, (r-s)**2), min((p+q)**2, (r+s)**2)


def dot_branches(squares, x):
    a, b, c, d = squares
    u, v = x+(a-b), x+(c-d)
    spread = np.sqrt(np.maximum(0, 4*x*a-u*u)*np.maximum(0, 4*x*c-v*v))
    return np.stack([(-u*v-spread)/(4*x), (-u*v+spread)/(4*x)])


def finds_crossing(table, points=65):
    left, right, shift12, shift13 = pair_data(table)
    delta = right[0]+right[1]-left[0]-left[1]+2*shift12
    low, high = diagonal_interval(left)
    other_low, other_high = diagonal_interval(right)
    low, high = max(low, other_low-delta), min(high, other_high-delta)
    if high <= low:
        return False
    grid = (1-np.cos(np.linspace(0, np.pi, points)))/2
    x = low+(high-low)*grid
    if min(x[0], x[0]+delta) <= 1e-15:
        x = x[1:]
    lval = dot_branches(left, x)
    rval = dot_branches(right, x+delta)
    diff = lval[:, None, :]+shift13-rval[None, :, :]
    return bool(np.any((diff.min(axis=2)<0) & (diff.max(axis=2)>0)))


def exact_curves(table):
    """Two cubic determinants, in the (12,13) Gram entries of the first table."""
    x, y = sp.symbols("x y")
    left, right, shift12, shift13 = pair_data(sp.Matrix(table))

    def gram(squares, u, v):
        a, b, c, d = squares
        w = (d-a-b-c)/2-u-v
        return sp.Matrix([[a, u, v], [u, b, w], [v, w, c]])

    return x, y, gram(left, x, y), gram(right, x+shift12, y+shift13)


def test_negative_control():
    direction = sp.Matrix([3,-1,-1,-1])
    table = sp.ones(4)/4-direction*direction.T/60
    x, y, first, second = exact_curves(table)
    resultant = sp.Poly(sp.resultant(first.det(), second.det(), y), x)
    roots = sp.polys.polytools.ground_roots(resultant)
    assert resultant.degree() == sum(roots.values()) == 6
    assert all(root**2 > first[0,0]*first[1,1] for root in roots)
    print("exact negative control, inadmissible Gram entries:", roots)


def scan(seed=4221, samples=350):
    rng = np.random.default_rng(seed)
    tested, uncertain, worst = 0, 0, None
    for i in range(samples):
        n = 3 if i % 3 == 2 else 4
        z = rng.normal(size=(n,n))
        if i % 3:
            z = z+1j*rng.normal(size=(n,n))
        endpoint = np.eye(4)
        endpoint[:n,:n] = abs(np.linalg.qr(z)[0])**2
        for t in (0.001, 0.05, 0.3, 0.7, 0.97, 0.9995):
            table = t*endpoint+(1-t)/4
            tested += 1
            if finds_crossing(table):
                continue
            # A different pairing resolves many narrow or tangent intersections.
            ordered = [np.array(idx) for idx in permutations(range(4))]
            if any(finds_crossing(table[idx][:, col], 257)
                   for idx in ordered[:6] for col in ordered[:6]):
                continue
            uncertain += 1
            if worst is None:
                worst = (i, t, endpoint)
    print("sampled tables, no crossing detected:", tested, uncertain)
    if worst is not None:
        print("first unresolved sample:", worst)


if __name__ == "__main__":
    test_negative_control()
    test_block_rays()
    scan()
