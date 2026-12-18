"""Exact checks for the frequency comparison and the cycle permutation."""
from fractions import Fraction as F
from itertools import product


def gram(cross):
    # Both exponents have degree at most two in each variable.
    # Three distinct values per coordinate suffice, by interpolation.
    for x, y, u in product([F(-2), F(0), F(3)], repeat=3):
        jump = -(u+1)**2/2 - ((x-u)**2+(y-u)**2)/4 + (x+y)/4
        kernel = -(u-(x+y-2)/4)**2 - F(1, 4) - (x*x+y*y)/8 - cross*(x-y)**2
        if jump != kernel:
            return False
    return True


def folded(n, broken=False):
    seq = [j for j in range(n) if not j % 2]
    rest = [j for j in range(n) if j % 2]
    seq.extend(rest if broken else reversed(rest))
    return (sorted(seq) == list(range(n)) and
            all(abs(seq[i] - seq[i-1]) <= 2 for i in range(n)))


def check():
    variance = F(1, 8)
    if not gram(variance/2) or not all(folded(n) for n in range(1, 257)):
        raise ValueError("comparison failed")
    print("PASS completed square and cycle edges")
    if gram(variance) or folded(12, True):
        raise ValueError("missed mutation")
    print("REJECT doubled variance and unreversed odds")


if __name__ == "__main__":
    check()
