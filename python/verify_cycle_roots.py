"""Exact collision-probability search for unitary square roots of a cyclic shift.

Run: python verify_cycle_roots.py
The search uses Python integers and fractions. NumPy is used only for an
independent check with matrices and the measurement protocol.
"""

from fractions import Fraction
from math import floor
from random import Random

import numpy as np


def collision_numerator(n, negative_mask):
    """n**3 times the collision probability, by negaperiodic autocorrelation."""
    half_mask = (1 << n) - 1
    word = negative_mask | ((negative_mask ^ half_mask) << n)
    full_mask = (1 << (2 * n)) - 1
    total = n * n
    for shift in range(1, (n + 1) // 2):
        rotation = ((word << shift) & full_mask) | (word >> (2 * n - shift))
        correlation = n - (word ^ rotation).bit_count()
        total += 2 * correlation * correlation
    # C(n-h)=-C(h), and C(n/2)=0 for even n.
    return total


def direct_check(n, mask):
    """Build a root of e_x -> e_(x+1) and explicitly measure in between."""
    indices = np.arange(n)
    signs = np.array([1 - 2 * ((mask >> k) & 1) for k in range(n)])
    eigenvalues = signs * np.exp(-1j * np.pi * indices / n)
    kernel = np.fft.ifft(eigenvalues)
    root = kernel[(indices[:, None] - indices) % n]
    target = np.roll(np.eye(n), 1, axis=0)
    probabilities = abs(root) ** 2
    measured = (probabilities @ probabilities)[(indices + 1) % n, indices]
    exact = Fraction(collision_numerator(n, mask), n**3)
    return max(
        np.max(abs(root @ root - target)),
        np.max(abs(root.conj().T @ root - np.eye(n))),
        np.max(abs(measured - float(exact))),
    )


def sufficient_candidates(n):
    """Represent every potential maximizer up to translation and odd dilation.

    For n a power of two, the impulse probabilities occur in equal pairs.
    If their squared sum is at least 1/3, their maximum p satisfies
    1/3 <= 2*(p*p+(1/2-p)**2), with p >= 1/3. Thus sqrt(p)>0.6279.
    Regard a sign vector as one point from each antipodal pair in Z/(2*n).
    Odd dilations permute all odd Fourier frequencies. Move the largest
    coefficient to frequency 1, then rotate the points by an integer so
    its argument is within pi/(2*n) of the semicircle midpoint.

    Each flip j away from the first semicircle costs 2*sin(theta_j) in
    projection, theta_j=pi*(min(j,n-1-j)+1/2)/n. The all-positive
    projection is csc(pi/(2*n)). Every potential maximizer therefore has
    total flip cost <= csc(pi/(2*n))-n*0.6279*cos(pi/(2*n)).
    Outward rational bounds and downward quantization only enlarge the search.
    """
    if n < 2 or n & (n - 1):
        raise ValueError("The symmetry reduction requires a power of two >= 2.")
    pi_lo, pi_hi = Fraction(314159, 100000), Fraction(355, 113)
    scale = 10**7

    def sine_lower(fraction_of_pi):
        lo, hi = pi_lo * fraction_of_pi, pi_hi * fraction_of_pi
        return lo - hi**3 / 6

    step = Fraction(1, 2 * n)
    cosine_lower = 1 - (pi_hi * step) ** 2 / 2
    projection_upper = 1 / sine_lower(step)
    cost_upper = projection_upper - n * Fraction(6279, 10000) * cosine_lower
    budget = floor(scale * cost_upper)
    weights = []
    for j in range(n):
        edge_distance = min(j, n - 1 - j)
        angle = Fraction(2 * edge_distance + 1, 2 * n)
        weights.append((floor(scale * 2 * sine_lower(angle)), j))
    weights.sort()

    def masks(start, remaining, mask):
        yield mask
        for i in range(start, n):
            weight, j = weights[i]
            if weight > remaining:
                break
            yield from masks(i + 1, remaining - weight, mask | (1 << j))

    yield from masks(0, budget, 0)


def search(n, masks):
    best, winner, count = -1, 0, 0
    for mask in masks:
        value = collision_numerator(n, mask)
        count += 1
        if value > best:
            best, winner = value, mask
    return Fraction(best, n**3), winner, count


def observed_min_support(n):
    """Independent FFT cross-check; the threshold only affects this diagnostic."""
    spectral_indices = np.arange(n)
    phases = np.exp(-1j * np.pi * spectral_indices / n)
    total = 1 << (n - 1)
    smallest = n
    for offset in range(0, total, 1024):
        masks = np.arange(offset, min(offset + 1024, total))[:, None]
        signs = 1 - 2 * ((masks >> spectral_indices) & 1)
        kernels = np.fft.ifft(signs * phases, axis=1)
        support_sizes = np.count_nonzero(abs(kernels) > 1e-11, axis=1)
        smallest = min(smallest, int(support_sizes.min()))
    return smallest


def main():
    rng = Random(20261125)
    brute = {}
    worst_error = 0.0
    for n in range(1, 19):
        # Changing every sign preserves the collision probability.
        value, winner, count = search(n, range(1 << (n - 1)))
        brute[n] = value
        for mask in [winner] + [rng.getrandbits(n) for _ in range(5)]:
            worst_error = max(worst_error, direct_check(n, mask))
        support = observed_min_support(n)
        if support != (n & -n):
            raise AssertionError("The FFT support check disagrees with the theorem.")
        print(f"full n={n:3}   masks={count:8}   maximum={value}   support={support}")

    for n in (2, 4, 8, 16, 32, 64, 128):
        value, winner, count = search(n, sufficient_candidates(n))
        if n in brute and value != brute[n]:
            raise AssertionError("Pruned search disagrees with full enumeration.")
        baseline = Fraction(n * n + 2, 3 * n * n)
        print(f"pruned n={n:3}   masks={count:8}   maximum={value}"
              f"   semicircle={baseline}", flush=True)
        worst_error = max(worst_error, direct_check(n, winner))
    print(f"Maximum entrywise error in independent matrix checks: {worst_error:.3g}")
    if worst_error > 1e-10:
        raise ArithmeticError("The matrix calculation contradicts the integer check.")


if __name__ == "__main__":
    main()
