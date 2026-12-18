"""Expand every coefficient of the two conditional record polynomials."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def adjust(m, prefix_product, mutant=False):
    return Q(1 - (m + 1 - int(mutant)) * prefix_product, 2)


def coefficient(m, retained, loss, precise, mutant):
    prefix = 1
    for s in retained:
        if s < loss:
            prefix *= 2 * int(s in precise)
    return adjust(m, prefix, mutant)


def test_records(m, mutant=False):
    # The mask labels the positions carrying the lower-precision error.
    # The other retained factors are the ideal u or v, lost ones retain d.
    sites = tuple(range(1, m + 1))
    acc = defaultdict(lambda: defaultdict(Q))
    for x, y in product(range(m + 1), repeat=2):
        shared = [i for i in sites if i != x and i != y]
        prob = Q(1, (m + 1) * (1 << len(shared)))
        for bits in product((0, 1), repeat=len(shared)):
            high = dict(zip(shared, bits))
            for side, own, other in ((0, x, y), (1, y, x)):
                retained = [i for i in sites if i != own]
                precise = {i for i in shared if high[i] == side}
                poly = {0: prob}
                for i in retained:
                    if i in precise:
                        continue
                    c = coefficient(m, retained, i, precise, mutant) if i == other else 1
                    poly.update({mask | (1 << (i - 1)): w * c
                                 for mask, w in poly.items()})
                for key, val in poly.items():
                    acc[side, own][key] += val
    for (side, loss), poly in acc.items():
        require(len(poly) == (1 << (m - bool(loss))), "missing monomial")
        require(all(value == int(mask == 0) for mask, value in poly.items()),
                "conditional polynomial")
    require(len(acc) == 2 * (m + 1), "missing record")


def all_prefixes(m):
    # Every prefix product equals 0 or 2**r. Exactly one of 2**r
    # assignments gives the nonzero value. Check all lengths at full m.
    baseline = adjust(m, 0)
    require(baseline == Q(1, 2), "zero prefix")
    bound = 1 + (m + 1) * 2**m
    observed_max = abs(baseline)
    for r in range(m):
        count = 1 << r
        selected = adjust(m, count)
        observed_max = max(observed_max, abs(selected))
        require(abs(selected) <= bound, "coefficient size")
        require(2 * (baseline - selected) == (m + 1) * count, "selected prefix")
        require((count - 1) * baseline + selected == -m * count * Q(1, 2),
                "mean coefficient")
    maximum = Q((m + 1) * (1 << (m - 1)) - 1, 2)
    require(observed_max == abs(selected) == maximum, "all-precise maximum")


def flag_test(mutant=False):
    # Condition on a unit of exterior weight. Check all scalar endpoints
    # for the relative comparisons, at and inside the stated range of z.
    for z in [Q(0), Q(1, 2**18), Q(1, 17), Q(1, 8)]:
        delta = 4 * z
        q = (1 - delta) / (1 + z)
        for ratio in [1 - z, 1, 1 + z]:
            require(1 - delta - q * ratio >= 0, "single survival")
            joint = q * ratio
            single = 1 - delta - joint
            rest = 1 - joint - 2 * single
            if mutant:
                rest = 0
            require(min(joint, single, rest) >= 0 and joint + 2 * single + rest == 1,
                    "exterior fill")
            require(joint + single == 1 - delta and single + rest == delta, "flags")


def reject(label, f):
    try:
        f()
    except ValueError as e:
        print("REJECT", label, "-", e)
        return
    raise RuntimeError("undetected change to " + label)


if __name__ == "__main__":
    for size in range(1, 7):
        test_records(size)
    all_prefixes(10000)
    flag_test()
    print("PASS both conditional polynomials m=1..6, all 10000 prefix lengths, flags")
    reject("coefficient", lambda: test_records(3, True))
    reject("double loss", lambda: flag_test(True))
