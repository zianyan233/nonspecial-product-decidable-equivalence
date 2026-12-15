#!/usr/bin/env python3
"""Deterministic exact verifier and total equivalence algorithm (SymPy over QQ)."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from typing import NamedTuple
import platform

from sympy import Poly, QQ, Rational, groebner, symbols, __version__ as sympy_version


def var(i):
    return ("x", i)


zero = ("0",)


def add(t, u):
    return ("+", t, u)


def scale(c, t):
    return ("c", Q(c), t)


def star(t, u):
    return ("*", t, u)


def rename(t, offset):
    match t:
        case ("x", i):
            return var(i + offset)
        case ("0",):
            return t
        case ("c", c, s):
            return scale(c, rename(s, offset))
        case (op, s, u):
            return (op, rename(s, offset), rename(u, offset))
    raise ValueError(t)


@cache
def deriv(t, row):
    """Literal structural extension D(u⋆v) = D(u)⋆D(u)."""
    match t:
        case ("x", i):
            return row[i]
        case ("0",):
            return t
        case ("c", c, s):
            return scale(c, deriv(s, row))
        case ("+", s, u):
            return add(deriv(s, row), deriv(u, row))
        case ("*", s, _):
            q = deriv(s, row)
            return star(q, q)
    raise ValueError(t)


@cache
def scalar(t, z, nonempty=False):
    match t:
        case ("x", i):
            return z[i]
        case ("0",):
            return Q(0)
        case ("c", c, s):
            return c * scalar(s, z, nonempty)
        case ("+", s, u):
            return scalar(s, z, nonempty) + scalar(u, z, nonempty)
        case ("*", s, u):
            x = scalar(s, z, nonempty)
            return x * (x if nonempty else scalar(u, z))
    raise ValueError(t)


class Machine(NamedTuple):
    F: tuple
    D: tuple
    start: tuple

    def literal(self, w):
        t = self.start
        for a in w:
            t = deriv(t, self.D[a])
        return scalar(t, self.F)

    def vector(self, w):
        z = self.F
        for i, a in enumerate(reversed(w)):
            z = tuple(scalar(t, z, i > 0) for t in self.D[a])
        return z

    def via_vector(self, w):
        return scalar(self.start, self.vector(w), bool(w))


def compile_term(t, X):
    match t:
        case ("x", i):
            return X[i]
        case ("0",):
            return Rational(0)
        case ("c", c, s):
            return Rational(c.numerator, c.denominator) * compile_term(s, X)
        case ("+", s, u):
            return compile_term(s, X) + compile_term(u, X)
        case ("*", s, _):
            return compile_term(s, X) ** 2
    raise ValueError(t)


def equivalent(A, B):
    """Return (decision, closure enlargements, final basis size).
    Inputs use a common finite alphabet coded as 0,...,len(D)-1.
    The basis is for p composed with all prefix substitutions.
    """
    assert len(A.D) == len(B.D)
    if A.literal(()) != B.literal(()):
        return False, 0, 0
    if not A.D:
        return True, 0, 0
    off = len(A.F)
    X = symbols(f"x:{max(1, off + len(B.F))}")
    T = [dict(zip(X, (compile_term(t, X) for t in
                     rowA + tuple(rename(t, off) for t in rowB))))
         for rowA, rowB in zip(A.D, B.D)]
    p = compile_term(A.start, X) - compile_term(rename(B.start, off), X)

    def basis(G):
        return groebner(G, *X, domain=QQ, order="grevlex")

    G = basis([p])
    rounds = 0
    while True:
        polys = [g.as_expr() for g in G.polys]
        images = [Poly(g.xreplace(Ta), *X, domain=QQ).as_expr()
                  for g in polys for Ta in T]
        new = [v for v in images if G.reduce(v)[1] != 0]
        if not new:
            break
        G = basis(polys + new)
        rounds += 1

    for a in range(len(T)):
        z = A.vector((a,)) + B.vector((a,))
        subst = dict(zip(X, map(Rational, z)))
        if any(g.xreplace(subst) != 0 for g in polys):
            return False, rounds, len(polys)
    return True, rounds, len(polys)


def main():
    print(f"Python {platform.python_version()}, SymPy {sympy_version}, exact QQ")
    x, y = var(0), var(1)
    sq = Machine((Q(2),), ((star(x, x),), (star(x, x),)), x)
    samples = tuple(sq.literal((0,) * n) for n in range(8))
    assert samples == tuple(Q(2 ** (2 ** n)) for n in range(8))
    print("Square witness log2 coefficients:", [v.numerator.bit_length() - 1 for v in samples])

    # Multiple alphabet symbols, asymmetry, exact fractional coefficients.
    general = Machine((Q(2, 3), Q(-1, 5)),
                      ((star(x, y), add(scale(Q(1, 2), x), y)),
                       (add(x, scale(Q(-3, 4), y)), star(y, x))),
                      add(star(y, x), scale(Q(2, 7), star(x, y))))
    words = [w for n in range(7) for w in product(range(2), repeat=n)]
    for w in words:
        assert general.literal(w) == general.via_vector(w), w
    assert general.literal((0, 1)) != general.literal((1, 0))
    print(f"Literal term derivatives agree with vector semantics on {len(words)} binary words.")

    # Same nonempty series though syntax differs, with empty coefficients arranged equal.
    left = Machine((Q(2), Q(2)), ((x, zero), (x, add(y, x))), star(x, x))
    right = left._replace(start=star(x, y))
    epsilon_decoy = right._replace(F=(Q(2), Q(3)))
    assert all(left.literal(w) == right.literal(w) for w in words)
    assert equivalent(left, right)[0]
    assert not equivalent(left, epsilon_decoy)[0]
    print("Right operand ignored after epsilon; epsilon difference correctly rejected.")

    # A first-letter seed must multiply both operands, not square the left one.
    seed_trap = Machine((Q(1), Q(0)), ((star(x, y), y), (x, y)), x)
    constant_x = seed_trap._replace(D=((x, y), (x, y)))
    assert seed_trap.literal(()) == constant_x.literal(())
    assert seed_trap.literal((0,)) == 0 < constant_x.literal((0,))
    assert seed_trap.literal((1,)) == constant_x.literal((1,))
    assert not equivalent(seed_trap, constant_x)[0]
    print("Last-letter seed split detects the boundary counterexample.")

    # Same noncommuting two-letter series in two different encodings of its variables.
    general = general._replace(start=x)
    swapped = Machine(tuple(reversed(general.F)),
                      tuple(tuple(_swap(t) for t in reversed(row)) for row in general.D),
                      _swap(general.start))
    assert all(general.literal(w) == swapped.literal(w) for w in words)
    e, rounds, size = equivalent(general, swapped)
    assert e and rounds > 0
    print(f"Renamed nonlinear machines: equivalent, {rounds} strict enlargements, basis size {size}.")

    # First distinguishing word is longer than the finite sample window.
    n = 9
    delayed = Machine((Q(0),) * n + (Q(1),),
                      (tuple(var(i + 1) for i in range(n)) + (zero,),), var(0))
    allzero = delayed._replace(start=zero)
    assert all(delayed.literal((0,) * i) == 0 for i in range(n))
    assert delayed.literal((0,) * n) == 1
    e, rounds, size = equivalent(delayed, allzero)
    assert not e and rounds == n
    print(f"Delayed inequivalence: first difference at length {n}, {rounds} strict enlargements.")
    assert equivalent(left._replace(D=()), right._replace(D=())) == (True, 0, 0)
    print("Empty alphabet checked. All deterministic exact assertions passed.")


def _swap(t):
    match t:
        case ("x", i):
            return var(1 - i)
        case ("0",):
            return t
        case ("c", c, s):
            return scale(c, _swap(s))
        case (op, s, u):
            return (op, _swap(s), _swap(u))
    raise ValueError(t)


if __name__ == "__main__":
    main()
