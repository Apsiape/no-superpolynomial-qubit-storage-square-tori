"""Unit-cube incidences, dual boundaries, and all translates of paired planes."""
from itertools import combinations, product


def demand(test, message):
    if not test:
        raise ValueError(message)


def torus(L, omit=False):
    axes = range(4)
    points = list(product(range(L), repeat=4))

    def shift(x, direction, sign=1):
        return tuple((v + sign * (d == direction)) % L for d, v in enumerate(x))

    def cells(degree):
        return [(x, a) for x in points for a in combinations(axes, degree)]

    def boundary(x, a):
        return {(base, tuple(i for i in a if i != d))
                for d in a for base in (x, shift(x, d))}

    def coboundary(x, a):
        return {(base, tuple(sorted(a + (d,)))) for d in axes if d not in a
                for base in (x, shift(x, d, -1))}

    edges, faces, cubes = (cells(dim) for dim in (1, 2, 3))
    stars = {e: coboundary(*e) for e in edges}
    checks = {c: boundary(*c) for c in cubes}
    if omit:
        checks[cubes[0]].remove(min(checks[cubes[0]]))
    for c, surface in checks.items():
        syndrome = set()
        for face in surface:
            syndrome ^= boundary(*face)
        demand(not syndrome, "cube has an open edge")
        demand(len(surface) == 6, "cube size")
    for f in faces:
        demand({e for e in edges if f in stars[e]} == boundary(*f), "edge syndrome")
        demand({c for c in cubes if f in checks[c]} == coboundary(*f), "dual syndrome")
    overlaps = {len(star & cube) for star in stars.values() for cube in checks.values()}
    demand(overlaps == {0, 2}, "star-cube parity")
    # Directions 0,1 in the program denote 1,2 in the text.
    primal = [{f for f in faces if f[1] == (0, 1) and f[0][2:] == w}
              for w in product(range(L), repeat=2)]
    dual = [{f for f in faces if f[1] == (0, 1) and f[0][:2] == w}
            for w in product(range(L), repeat=2)]
    for planes, tests in ((primal, stars), (dual, checks)):
        for plane in planes:
            demand(len(plane) == L**2, "plane size")
            demand(all(len(plane & t) % 2 == 0 for t in tests.values()), "open plane")
    demand(all(len(p & q) == 1 for p in primal for q in dual), "intersection")
    # A plane cutting a star across coordinate 0. Its two pieces each
    # anticommute with a cube check in the original copy.
    left = {f for f in faces if f[0][0] == 0}
    for x in points:
        if x[0] == 1:
            edge = (x, (1,))
            cube = (shift(x, 0, -1), (0, 1, 2))
            common = checks[cube] & stars[edge]
            demand(len(common & left) == len(common - left) == 1, "split star")


if __name__ == "__main__":
    for size in (3, 4):
        torus(size)
    print("PASS periodic checks, single faces, translated planes and split stars L=3,4")
    try:
        torus(3, omit=True)
    except ValueError as err:
        print("REJECT missing face -", err)
    else:
        raise RuntimeError("missing face passed")
