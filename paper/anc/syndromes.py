"""Check the five data qubits and the swap of four syndrome bits in Appendix F."""
from itertools import combinations, product

CHECKS = ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ")
ERRORS = ("IIIII",) + tuple("I" * i + p + "I" * (4 - i)
                            for i in range(5) for p in "XYZ")


def require(test, message):
    if not test:
        raise ValueError(message)


def sign_bit(a, b):
    return sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2


def syndrome(a, checks):
    return tuple(sign_bit(a, b) for b in checks)


def exchange(data, signs):
    return signs, data


def check(checks, swap):
    require(all(len(w) == 5 and set(w) <= set("IXYZ") for w in checks), "word")
    require(all(not sign_bit(x, y) for x, y in combinations(checks, 2)), "commutation")
    bits = set(product(range(2), repeat=4))
    labels = [syndrome(e, checks) for e in ERRORS]
    require(len(labels) == len(bits) and set(labels) == bits, "syndromes")
    # Independent check: every nonempty product is nonscalar, ignoring phase.
    for subset in range(1, 16):
        active = [w for i, w in enumerate(checks) if subset >> i & 1]
        require(any(sum(p in pair for p in col) % 2
                    for col in zip(*active) for pair in ("XY", "YZ")), "rank")
    for a, b in product(labels, repeat=2):
        c, d = swap(a, b)
        require(c == b and d == a and swap(c, d) == (a, b), "swap")
    require(all(swap(a, labels[0])[0] == (0,)*4 for a in labels), "reset")


if __name__ == "__main__":
    check(CHECKS, exchange)
    print("PASS 16 syndromes and 256 label pairs")
    for bad, swap, error in [(CHECKS[:-1] + CHECKS[:1], exchange, "syndromes"),
                             (CHECKS, lambda a, b: (b, b), "swap")]:
        try:
            check(bad, swap)
        except ValueError as problem:
            require(str(problem) == error, "unexpected failure")
            print("REJECT", problem)
        else:
            raise RuntimeError("mutation passed")

