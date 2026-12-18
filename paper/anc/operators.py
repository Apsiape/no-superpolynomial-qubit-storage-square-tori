"""Independent full joint construction with exact sparse real matrices."""
from fractions import Fraction as F
from itertools import product


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def add(*terms):
    out = {}
    for weight, mat in terms:
        for rc, entry in mat.items():
            out[rc] = out.get(rc, 0) + weight * entry
    return {rc: val for rc, val in out.items() if val}


def kron(factors):
    # Binary row and column labels, as tuples.
    p = {((), ()): F(1)}
    for factor in factors:
        p = {(a + i, b + j): x * y for (a, b), x in p.items()
             for (i, j), y in factor.items()}
    return p


def trace_down(op, labels, keep):
    wanted = [labels.index(label) for label in keep]
    gone = [j for j, name in enumerate(labels) if name not in keep]
    ans = {}
    for (r, c), x in op.items():
        if all(r[k] == c[k] for k in gone):
            key = (tuple(r[k] for k in wanted), tuple(c[k] for k in wanted))
            ans[key] = ans.get(key, 0) + x
    return {ij: w for ij, w in ans.items() if w}


def positive(op, n):
    # Diagonal dominance certifies positivity on these examples.
    row = {i: F(0) for i in product((0, 1), repeat=n)}
    for (i, j), x in op.items():
        check(op.get((j, i), 0) == x, "symmetry")
        row[i] += x if i == j else -abs(x)
    check(min(row.values()) >= 0, "sector positivity")


def pauli(word):
    # Real Pauli tensor products in register order J, x, y.
    a = {}
    for col in product((0, 1), repeat=len(word)):
        dest = tuple(v ^ (w == "X") for v, w in zip(col, word))
        a[dest, col] = F((-1)**sum(v for v, w in zip(col, word) if w == "Z"))
    return a


def experiment(m, eps, mutation=""):
    sites = range(1, m + 1)
    records = range(m + 1)
    qbits = "Jxy"
    base = add((1, pauli("III")), (F(1, 8), pauli("XXZ")),
               (F(1, 8), pauli("ZZI")), (F(1, 8), pauli("XIZ")))
    env = trace_down(base, qbits, "J")
    ideal = {s: trace_down(base, qbits, "J" + s) for s in "xy"}
    # key = side at high precision. The error visible at J may be nonzero.
    joint = {s: add((1, base), (eps, pauli("III")),
                    (F(1, 256), pauli("ZIX" if s == "x" else "XXI"))) for s in "xy"}
    low = {s: add((1, trace_down(joint[o], qbits, "J" + s)), (-1, ideal[s]))
           for s, o in (("x", "y"), ("y", "x"))}
    for op in joint.values():
        positive(op, 3)
    J = [(i, "J") for i in sites]
    targetJ = kron([env] * m)
    marginal, target, live = {}, {}, {}
    for s, a in product("xy", records):
        live[s, a] = [(i, name) for i in sites for name in "J" + s
                      if name == "J" or i != a]
        target[s, a] = add((F(1, m + 1), kron([env if i == a else ideal[s] for i in sites])))
        marginal[s, a] = {}
    shared_exterior = {}
    for a, b in product(records, repeat=2):
        keep = [i for i in sites if i not in (a, b)]
        labels = [(i, name) for i in sites for name in qbits
                  if not (name == "x" and i == a or name == "y" and i == b)]
        weight = F(1, (m + 1)**2 * (2**len(keep)))
        for order in product("xy", repeat=len(keep)):
            orientation = dict(zip(keep, order))
            local = []
            for i in sites:
                if i == a == b:
                    mat = env
                elif i in keep:
                    mat = joint[orientation[i]]
                else:
                    s = "y" if i == a else "x"
                    earlier = [orientation[j] for j in keep if j < i]
                    c = F(1, 2)
                    if all(high == s for high in earlier):
                        c -= F((m + 1) * (2**len(earlier)), 2)
                        if mutation == "prefix" and earlier:
                            c += 1
                    mat = add((1, ideal[s]), (c, low[s]))
                    positive(mat, 2)
                local.append(mat)
            # Every joint sector is a tensor product of positive matrices.
            full = kron(local)
            for key in (("x", a), ("y", b)):
                part = trace_down(full, labels, live[key])
                marginal[key] = add((1, marginal[key]), (weight, part))
            shared_exterior = add((1, shared_exterior), (weight, trace_down(full, labels, J)))

    # High-precision error 2*eps*I relative to each ideal, bounded by 2*eps.
    z = m * 2**(m - 1) * (1 + (m + 1) * 2**m) * 2 * eps
    check(z < F(1, 8), "range")
    delta = 4 * z
    q = (1 - delta) / (1 + z)
    soloJ = {"x": {}, "y": {}}
    for key, S in marginal.items():
        T = target[key]
        if not eps:
            check(S == T, "record marginal")
        else:
            positive(add((1 + z, T), (-1, S)), len(live[key]))
            positive(add((1, S), (z - 1, T)), len(live[key]))
        solo = add((1 - delta, T), (-q, S))
        positive(solo, len(live[key]))
        check(add((1, solo), (q, S)) == add((1 - delta, T)), "survival")
        s = key[0]
        soloJ[s] = add((1, soloJ[s]), (1, trace_down(solo, live[key], J)))
    rest = add((1, targetJ), (-q, shared_exterior), (-1, soloJ["x"]), (-1, soloJ["y"]))
    positive(rest, m)
    if mutation == "fill":
        rest = {}
    for other in "xy":
        check(add((1, rest), (1, soloJ[other])) == add((delta, targetJ)), "loss")
    check(add((q, shared_exterior), (1, soloJ["x"]), (1, soloJ["y"]),
              (1, rest)) == targetJ, "exterior")


if __name__ == "__main__":
    perturb = F(1, 2**22)
    for size in (1, 2, 3):
        for err in (F(0), perturb):
            experiment(size, err)
    print("PASS full joint matrices, both traces and all flag sectors m=1..3")
    for variant, err in (("prefix", F(0)), ("fill", perturb)):
        try:
            experiment(2, err, variant)
        except ValueError as problem:
            print("REJECT", variant, "-", problem)
        else:
            raise RuntimeError("mutation passed")
