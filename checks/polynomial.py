"""Exact expansion for the short multivariate identities in verify.py.

Each key is a sorted tuple of variable names. Repeated names are factors,
so ('x', 'x', 'y') stands for x squared times y. The empty key is 1.
"""

from collections import defaultdict


class Polynomial:
    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    def __add__(self, other):
        result = defaultdict(int, self.terms)
        for key, value in polynomial(other).terms.items():
            result[key] += value
        return Polynomial(result)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return polynomial(other) - self

    def __mul__(self, other):
        result = defaultdict(int)
        for left, a in self.terms.items():
            for right, b in polynomial(other).terms.items():
                result[tuple(sorted(left + right))] += a * b
        return Polynomial(result)

    __rmul__ = __mul__


def polynomial(value):
    if isinstance(value, Polynomial):
        return value
    if isinstance(value, int):
        return Polynomial({(): value})
    raise TypeError(f"Expected an integer or polynomial, got {value!r}")


def variables(names):
    return [Polynomial({(name,): 1}) for name in names.split()]


def check(label, left, right):
    error = (polynomial(left) - right).terms
    if error:
        raise AssertionError(f"{label} leaves the terms {error}")
