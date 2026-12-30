"""Numbers of the numerical illustrations. No proof in the paper uses them.

Cycle means and dimension values are exact rationals. The Fourier
coefficients are floating point: each phase t/3^j is first reduced to
(t mod 3^j)/3^j by integer arithmetic.
"""
from fractions import Fraction
from itertools import product
import cmath
import math

from ouropen_emit import Emitter


def cycle_mean(p, d, target):
    """Least mean cost of a periodic digit sequence, over simple cycles.

    Vertices are words of length d-1, edges words of length d (Lemma on
    cycles). Every simple cycle is enumerated from its least vertex.
    """
    verts = list(product(range(p), repeat=d - 1))
    index = {v: i for i, v in enumerate(verts)}
    cost = {w: 0 if w in target else 1 for w in product(range(p), repeat=d)}
    best = None

    def walk(start, v, seen, total, length):
        nonlocal best
        for a in range(p):
            w = v + (a,)
            u = w[1:]
            if index[u] < index[start]:
                continue
            if u == start:
                mean = Fraction(total + cost[w], length + 1)
                best = mean if best is None or mean < best else best
            elif u not in seen:
                walk(start, u, seen | {u}, total + cost[w], length + 1)

    for s in verts:
        walk(s, s, {s}, 0, 0)
    return best


def uniform_cost(p, d, target):
    return 1 - Fraction(len(target), p ** d)


def dimension(delta, c, u):
    return max(Fraction(0), min(Fraction(1), (delta - c) / (u - c)))


def coefficient(t, extra=60):
    """|mu^(t)| for independent ternary digits that are 1 with chance 1/4."""
    terms = len(str(t)) * 3 + extra
    value = 1.0
    for j in range(1, terms):
        residue = t % 3 ** j
        value *= abs(3 + cmath.exp(2j * math.pi * residue / 3 ** j)) / 4
    return value


def main():
    e = Emitter()
    target = {(0, 1)}
    c = cycle_mean(2, 2, target)
    u = uniform_cost(2, 2, target)
    e.check('alternating', c == Fraction(1, 2))
    e.emit('binc', c, tex=f'{c.numerator}/{c.denominator}',
           note='least cycle mean, p=2, B={(0,1)}')
    e.emit('binU', u, tex=f'{u.numerator}/{u.denominator}',
           note='uniform cost, p=2, B={(0,1)}')
    delta = Fraction(5, 8)
    f = dimension(delta, c, u)
    e.emit('bindelta', delta, tex='5/8', note='sample budget')
    e.emit('binF', f, tex=f'{f.numerator}/{f.denominator}',
           note='F_B at the sample budget')
    # Ternary example of the corollary: U = 1/3 and c = 0 for B = {0, 1}.
    tern = {(0,), (1,)}
    e.check('ternary_c', cycle_mean(3, 1, tern) == 0)
    e.check('ternary_U', uniform_cost(3, 1, tern) == Fraction(1, 3))
    # Diagonal target in base three: U = 2/3.
    diag = {(a, a) for a in range(3)}
    e.check('diag_U', uniform_cost(3, 2, diag) == Fraction(2, 3))
    phi = 1.0
    for j in range(1, 80):
        phi *= abs(3 + cmath.exp(2j * math.pi / 3 ** j)) / 4
    e.emit('controllimit', round(phi ** 2, 5), tex=f'{phi ** 2:.5f}',
           note='|mu^(1)|^2')
    kmin, kmax = 64, 128
    e.emit('kmin', kmin, note='range of k')
    e.emit('kmax', kmax, note='range of k')
    top = max(coefficient(2 ** k) for k in range(kmin, kmax + 1))
    low = min(coefficient(3 ** k - 1) for k in range(kmin, kmax + 1))
    bound_top = float(f'{top:.0e}') * 2
    e.check('pow_below', top < bound_top)
    e.emit('maxpow', bound_top, tex=f'{bound_top:.0e}'.replace('e-0', '\\cdot10^{-').replace('e-', '\\cdot10^{-') + '}',
           note='upper bound for |mu^(2^k)|')
    e.emit('mincontrol', math.floor(low * 1000) / 1000,
           tex=f'{math.floor(low * 1000) / 1000:.3f}',
           note='lower bound for |mu^(3^k-1)|')
    e.save()


if __name__ == '__main__':
    main()
