"""Exact degree-eight MIS certificates and reproducible graph checks (Python 3.10+)."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement

UNIT = 100_000
C = Fraction(119949, UNIT)
WEIGHTS = (0, 0, 0, 66000, 79000, 88400, 95284, 98858, UNIT)
LOWER = (0, 0, 0, 65090, 78229, 89060, 96384, UNIT)
GAP = UNIT - WEIGHTS[7]
SCALE = 10**16
# Outward enclosures for inverse 100000th roots. Verified before use.
UPPER_ROOT = 9999981810369901
LOWER_ROOT = 9999982018173506
ALLOWANCE = (100000, 99740, 99787, 99844, 99914, 100000)


def require(condition, label):
    if not condition:
        raise ValueError(label)


def weight(d):
    return WEIGHTS[d] if d <= 8 else UNIT + (d - 8) * GAP


def marginal(d):
    return weight(d) - weight(d - 1)


@lru_cache(maxsize=None)
def power(root, exponent, upwards):
    """Scaled enclosure of (root / SCALE)**exponent via directed products."""
    if exponent == 0:
        return SCALE
    half = power(root, exponent // 2, upwards)
    bias = SCALE - 1 if upwards else 0
    square = (half * half + bias) // SCALE
    return (square * root + bias) // SCALE if exponent % 2 else square


def mass(drop):
    require(drop > 0, ("nonpositive branching drop", drop))
    return power(UPPER_ROOT, drop, True)


def edge_drops(common, private):
    k = len(common)
    m = 7 - k
    a = 2 * UNIT + sum(weight(i) - weight(i - 2) for i in common)
    a += sum(marginal(j) for j in private)
    b = 2 * UNIT + sum(weight(i) + max(0, i - k - 1) * GAP for i in common)
    b -= sum(weight(j + m - 1) - weight(j) for j in private)
    return a, b


def vertex_drops(d, degrees, exterior):
    return (weight(d) + sum(map(marginal, degrees)),
            weight(d) + sum(map(weight, degrees)) + exterior * GAP)


def verify():
    require(C < Fraction("1.19951") < Fraction("1.1996"), "target")
    require(power(UPPER_ROOT, UNIT, False) * C.numerator >= SCALE * C.denominator,
            "upper root")
    require(power(LOWER_ROOT, UNIT, True) * 1197 <= SCALE * 1000, "lower root")
    # Linear extension at degree eight reduces the two unbounded tests to these.
    require(all(marginal(i) >= marginal(i+1) >= GAP for i in range(3, 9)), "slopes")
    require(all(weight(i) >= i * GAP for i in range(3, 9)), "edge charges")
    require(all(weight(i) + weight(j) >= weight(i+j-2)
                for i in range(2, 9) for j in range(2, 9)), "fold")
    for i in range(3, 8):
        require(mass(weight(i)) <= power(LOWER_ROOT, LOWER[i], False), ("transfer", i))
    print("Exact roots, target, weights, folds and five degree-seven transfers passed.")

    def check(label, rows, before=UNIT, after=UNIT):
        largest, count = 0, 0
        for a, b in rows:
            total = after * mass(a) + UNIT * mass(b)
            require(total <= before * SCALE, (label, a, b, total))
            largest = max(largest, total)
            count += 1
        require(count > 0, label)
        print(f"{label}: {count} rows, max scaled mass {largest}/{before*SCALE}")

    check("general degree >=9", [(UNIT, 10 * UNIT)])
    check("weighted degree >=9", (vertex_drops(9, [i]*9, 0) for i in range(3, 10)))
    for k in (4, 5, 6):
        check(f"short edge k={k}", (edge_drops([i]*k, [j]*(14-2*k))
              for i in range(3, 9) for j in range(3, 9)))
    check("mixed degree eight", (vertex_drops(8, t, 8 + 3*t.count(8))
          for t in combinations_with_replacement(range(3, 9), 8) if t[0] < 8))
    for r in range(5):
        check(f"regular stage {r}", (vertex_drops(8, t, sum(i-4 for i in t))
              for t in combinations_with_replacement(range(8-r, 9), 8)
              if r == 0 or t[0] < 8), ALLOWANCE[r], ALLOWANCE[r+1])


if __name__ == "__main__":
    import argparse
    import time
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bounds-only", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    verify()
    from seven import verify_seven
    verify_seven()
    from six import verify_six
    verify_six()
    from five_audit import run as verify_five
    verify_five()
    from regular5 import check_mixed_five, check_regular_five
    check_regular_five()
    check_mixed_five()
    from four_audit import audit_lower
    audit_lower()
    from pentagon import audit_source
    audit_source()
    from five import W5
    from six import W6
    for table in (W5, W6, LOWER, WEIGHTS):
        exact_weights = tuple(Fraction(i, UNIT) for i in table)
        require(exact_weights[:3] == (0,0,0) and
                all(a<=b for a,b in zip(exact_weights,exact_weights[1:])) and
                all(w*UNIT==i for w,i in zip(exact_weights,table)), "rational weight table")
    from published_audit import run as audit_published
    audit_published()
    if not args.bounds_only:
        from graph_audit import run
        run()
    print(f"Verified in {time.perf_counter()-start:.2f} seconds")
