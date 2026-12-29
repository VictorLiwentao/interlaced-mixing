"""Exact finite analogue of the conditioning argument, with rational coin biases.

Two windows of lengths 2 and 4 are clipped at one and two raw signs.
These integer cutoffs replace the real cutoffs of the infinite process.
The calculation tests the mixture step without rounding a probability.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def words(n):
    return list(product((-1, 1), repeat=n))


def mean(signs, t):
    def clipped(q, cap):
        total = sum(signs[i] for i in range(t - q, t))
        return max(-cap, min(cap, total))
    return (F(clipped(2, 1), 2) + F(clipped(4, 2), 8)) / 8


def distribution(means):
    probabilities = [prod((1 + y*m)/2 for y, m in zip(word, means))
                     for word in words(len(means))]
    if sum(probabilities) != 1 or min(probabilities) <= 0:
        raise ArithmeticError("not a full-support law")
    return probabilities


def tv(p, q):
    return sum(abs(a-b) for a, b in zip(p, q))/2


def average(laws):
    return [sum(column)/len(laws) for column in zip(*laws)]


def test(n):
    # The outputs at -1 and 0 and the outputs at n and n+1 use independent
    # uniforms. Given A[-5:0], the latter law averages over A[1:n].
    pasts = words(6)
    prior = []
    future = []
    for history in pasts:
        signs = dict(zip(range(-5, 1), history))
        prior.append(distribution([mean(signs, t) for t in (-1, 0)]))
        laws = []
        for continuation in words(n):
            signs.update(zip(range(1, n+1), continuation))
            laws.append(distribution([mean(signs, t) for t in (n, n+1)]))
        future.append(average(laws))
    unconditional = average(future)
    diameter = max(tv(u, v) for u in future for v in future)
    largest = F(0)
    # Any nonempty subset of the four observed past words is allowed.
    for event in range(1, 16):
        weights = [sum(p[j] for j in range(4) if event & (1 << j)) for p in prior]
        posterior = [sum(w*p for w, p in zip(weights, column))/sum(weights)
                     for column in zip(*future)]
        largest = max(largest, tv(posterior, unconditional))
    if not (largest <= diameter and (n != 5 or diameter == 0)):
        raise ArithmeticError("mixture bound or independence failed")
    print(f"gap {n}: maximum conditional TV = {largest}, input diameter = {diameter}")


if __name__ == "__main__":
    for gap in range(1, 6):
        test(gap)
