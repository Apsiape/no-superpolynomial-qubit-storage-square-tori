"""Eliminate the frequency by a Schur complement. Use the inverse cycle map."""
from fractions import Fraction as Q


def eliminate(decay, shift_variance):
    # Twice the negative exponent as a precision matrix in u,x,y,1.
    def coefficient(i, j):
        def square(v):
            return v[i]*v[j]
        return (square((1, 0, 0, 1))
                + Q(square((-1, 1, 0, 0)) + square((-1, 0, 1, 0)), 2)
                - Q((i in (1, 2) and j == 3) or (j in (1, 2) and i == 3), 4))
    pivot = coefficient(0, 0)
    if pivot != 2:
        return False
    for i in range(1, 4):
        for j in range(1, 4):
            reduced = coefficient(i, j) - Q(coefficient(i, 0)*coefficient(0, j), pivot)
            sign = (0, 1, -1, 0)
            expected = shift_variance*sign[i]*sign[j]
            if i == j:
                expected += Q(1, 2) if i == 3 else 2*decay
            if reduced != expected:
                return False
    return True


def inverse_map(size, offset):
    positions = {}
    for label in range(size):
        k, parity = divmod(label, 2)
        position = size - offset - k if parity else k
        positions[position] = label
    if set(positions) != set(range(size)):
        return False
    for i, a in positions.items():
        for j, b in positions.items():
            if abs(a-b) > 2*min((i-j) % size, (j-i) % size):
                return False
    return True


if __name__ == "__main__":
    if not eliminate(Q(1, 8), Q(1, 8)):
        raise ArithmeticError("reduced form")
    for n in range(1, 128):
        if not inverse_map(n, 1):
            raise ArithmeticError("cycle metric")
    print("PASS reduced matrix and cycle distances")
    if eliminate(Q(1, 4), Q(1, 8)) or inverse_map(9, 2):
        raise ArithmeticError("missed mutation")
    print("REJECT doubled decay and shifted inverse")
