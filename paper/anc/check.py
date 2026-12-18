"""Exhaust the two oriented bond matrices and the open-chain spin term."""
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def transitions(rule, bond, a, b):
    if not (a, b)[bond["flag_site"]] & bond["flag_mask"]:
        return {}
    m = bond["spin_mask"]
    column = 2 * int(bool(a & m)) + int(bool(b & m))
    out = {}
    for row, col, value in rule["spin_hop_nonzero_row_column_value"]:
        if column == col:
            out[(a & ~m) | ((row >> 1) * m), (b & ~m) | ((row & 1) * m)] = value
    return out


def expected(axis, a, b):
    # Independent tensor-basis evaluation in the order in the text.
    bits = [list(format(site, "04b")) for site in (a, b)]
    k = 2 * axis
    if bits[0][k] != "1" or bits[0][k + 1] == bits[1][k + 1]:
        return {}
    bits[0][k + 1], bits[1][k + 1] = bits[1][k + 1], bits[0][k + 1]
    return {tuple(int("".join(word), 2) for word in bits): 1}


def check(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    require(set(data) == {"site_bits_most_significant_first", "energy_units",
                          "spin_hop_nonzero_row_column_value", "positive_bonds"}, "keys")
    require(data["site_bits_most_significant_first"] ==
            ["horizontal_flag", "horizontal_spin", "vertical_flag", "vertical_spin"], "order")
    require(data["energy_units"] == "beta H", "units")
    entries = data["spin_hop_nonzero_row_column_value"]
    require(all(len(t) == 3 and all(type(x) is int for x in t) for t in entries), "entries")
    require(sorted(entries) == [[1, 2, 1], [2, 1, 1]], "spin matrix")
    bonds = data["positive_bonds"]
    require(len(bonds) == 2, "bond count")
    total = 0
    for axis, bond in enumerate(bonds):
        require(set(bond) == {"step", "flag_mask", "spin_mask", "flag_site"}, "bond keys")
        require(bond["step"] == [[1, 0], [0, 1]][axis], "direction")
        require(all(type(bond[key]) is int for key in ("flag_site", "spin_mask", "flag_mask")),
                "types")
        require(bond["flag_site"] in (0, 1), "gate site")
        require(bond["flag_mask"] in (1, 2, 4, 8) and bond["spin_mask"] in (1, 2, 4, 8),
                "bit masks")
        matrix = [transitions(data, bond, a, b) for a in range(16) for b in range(16)]
        for col, outputs in enumerate(matrix):
            target = expected(axis, *divmod(col, 16))
            for row in range(256):
                dest = divmod(row, 16)
                value = outputs.get(dest, 0)
                require(value == target.get(dest, 0), f"axis {axis}, row {row}, column {col}")
                require(value == matrix[row].get(divmod(col, 16), 0), "Hermiticity")
                total += 1
    return total


def main():
    here = Path(__file__).resolve().parent
    if len(sys.argv) == 2:
        try:
            print("PASS", check(Path(sys.argv[1])), "bond entries")
        except (KeyError, ValueError, IndexError, OSError, TypeError) as exc:
            print("REJECT", exc)
            return 1
        return 0
    if len(sys.argv) != 1:
        raise SystemExit("usage: check.py [rule.json]")
    print("PASS", check(here / "rule.json"), "bond entries")
    try:
        check(here / "broken.json")
    except ValueError as exc:
        print("REJECT broken rule:", exc)
        return 0
    raise SystemExit("the negative control passed")


if __name__ == "__main__":
    sys.exit(main())
