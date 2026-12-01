"""Arithmetic replay of Xiao--Nagamochi, arXiv:1312.6260, eqs. (4)--(46).

Tests the printed finite recurrence rows and the additional mixed degree-seven
rows from (27). Graph-theoretic derivations and pre-MIS-6 layers are separate.
"""
from itertools import combinations_with_replacement

from verify_bounds import SCALE, UNIT, power, require


PUBLISHED = {
    5: ((0, 0, 0, 50907, 82427, UNIT), 117366),
    6: ((0, 0, 0, 49969, 76163, 92401, UNIT), 118922),
    7: ((0, 0, 0, 65077, 78229, 89060, 96384, UNIT), 119698),
    8: ((0, 0, 0, 65844, 78844, 88027, 95345, 98839, UNIT), 119951),
}


def root_interval(numerator):
    # Find independent lower and upper witnesses, allowing for rounding in
    # the power enclosure. The integer loop never feeds a floating-point test.
    lo, hi = 0, SCALE
    while hi-lo > 1:
        mid = (lo+hi)//2
        if numerator*power(mid, UNIT, True) <= UNIT*SCALE:
            lo = mid
        else:
            hi = mid
    while numerator*power(hi, UNIT, False) < UNIT*SCALE:
        hi += 1
    return lo, hi


def table(d):
    weights, _ = PUBLISHED[d]
    g = weights[-1]-weights[-2]
    w = weights + tuple(UNIT+i*g for i in range(1, d+1))
    return w, [0]+[b-a for a,b in zip(w,w[1:])], g


def degree_six():
    w, dw, g = table(6)
    shift = 10647
    for i in range(3, 8):
        yield ("7", i), w[7]+7*dw[i]-shift, w[7]+7*w[i]+12*g-shift
    for i in range(3, 7):
        double = w[i]-w[i-2] if i > 3 else 2*w[3]
        yield ("8/9", i), 2*UNIT+4*double+2*g, 2*UNIT+4*w[i]+4*g
        for j in range(3, 7):
            if i == j == 6:
                yield ("10 shift",), UNIT+w[5]+3*double+3*g, 4*UNIT+w[5]+5*g+shift
                yield ("12 shift",), 2*UNIT+3*double+4*g, 5*UNIT+2*g+shift
                continue
            yield ("10/11", i, j), UNIT+w[5]+3*double+2*g+dw[j], (
                UNIT+w[5]+3*w[i]+(7 if i==6 else 3)*g-dw[j+1])
            yield ("12/13", i, j), 2*UNIT+3*double+4*dw[j], (
                2*UNIT+3*w[i]+(6 if i>=5 else 3)*g-4*dw[j+1])
    for t in combinations_with_replacement(range(3, 7), 6):
        a, b, e, h = (t.count(i) for i in range(3, 7))
        if h <= 3 and a+b >= 2:
            extra = min((12+h)*g, w[3]+6*g)
        elif h <= 3 or (h == 4 and a+b):
            extra = (6+e+2*h)*g
        elif h == 4:
            extra = 17*g
        elif h == 5:
            extra = (16+2*b+3*e)*g
        else:
            extra = 22*g
        yield ("16", t), UNIT+sum(dw[i] for i in t), UNIT+sum(w[i] for i in t)+extra


def degree_seven():
    w, dw, g = table(7)
    for i in range(3,9):
        yield ("21", i), w[8]+8*dw[i], w[8]+8*w[i]+14*g
    for i in range(3,8):
        double = w[i]-w[i-2] if i>3 else 2*w[3]
        yield ("22/23", i), 2*UNIT+5*double+2*g, 2*UNIT+5*w[i]+4*g
        for j in range(3,8):
            yield ("24/25", i, j), 2*UNIT+4*double+4*dw[j], (
                2*UNIT+4*w[i]+(8 if i==7 else 4)*g-4*dw[j+1])
    for t in combinations_with_replacement(range(3,8), 7):
        k = t.count(7)
        extra = 14+k if k<=5 else 22-2*t.count(3)-t.count(4) if k==6 else 26
        yield ("27", t), UNIT+sum(dw[i] for i in t), UNIT+sum(w[i] for i in t)+extra*g


def degree_eight():
    w, dw, g = table(8)
    for i in range(3,10):
        yield ("37", i), w[9]+9*dw[i], w[9]+9*w[i]+16*g
    for i in range(3,8):
        yield ("38", i), 2*UNIT+6*(w[i]-w[i-2])+2*g, 2*UNIT+6*w[i]+2*g
    for k in (4,5):
        m = 2*(7-k)
        for i in range(3,9):
            p = (5 if i==8 else 0) if k==5 else (8 if i==8 else 4 if i==7 else 0)
            for j in range(3,9):
                extra = (k+p)*g if i>3 else 4*dw[7]
                double = w[i]-w[i-2] if i>3 else 2*w[i]
                yield ("39-42", k,i,j), 2*UNIT+k*double+m*dw[j], (
                    2*UNIT+k*w[i]+extra-m*dw[j+1])
    for t in combinations_with_replacement(range(3,9), 8):
        k = t.count(8)
        yield ("43", t), UNIT+sum(dw[i] for i in t), (
            UNIT+sum(w[i] for i in t)+(16+2*k if k<8 else 36)*g)


def run():
    for d, rows in ((6,degree_six), (7,degree_seven), (8,degree_eight)):
        w, dw, g = table(d)
        raw, base = PUBLISHED[d]
        prev, oldbase = PUBLISHED[d-1]
        lo, hi = root_interval(base)
        oldlo, oldhi = root_interval(oldbase)
        violations = []
        ordered = []
        for label, a, b in rows():
            low = power(lo,a,False)+power(lo,b,False)
            high = power(hi,a,True)+power(hi,b,True)
            ordered.append((low, high, label))
            if high > SCALE:
                require(low > SCALE, ("ambiguous",d,label))
                violations.append(label)
        winner = max(ordered, key=lambda row: row[0])
        require(all(x is winner or x[1] < winner[0] for x in ordered), "max not separated")
        print(f"MIS-{d}: {len(ordered)} branching rows. Largest at {winner[2]}, "
              f"mass in [{winner[0]},{winner[1]}]/{SCALE}.")
        print("  Certified branching violations at the printed base:", violations)
        failed = []
        for i in range(3,d):
            if power(hi,raw[i],True) > power(oldlo,prev[i],False):
                require(power(lo,raw[i],False) > power(oldhi,prev[i],True), "ambiguous transfer")
                failed.append(i)
        strength = raw[3] - {6:6,7:18,8:26}[d]*g
        print(f"  Failed transfer degrees {failed}. Structural inequality slack {strength}/{UNIT}.")
        require(all(dw[i]>=dw[i+1] for i in range(3,d+1)) and dw[d-1]>=2*g,
                ("published marginal assumption",d))
        require(all(w[i]+w[j]>=w[i+j-2] for i in range(3,d+1) for j in range(3,d+1)),
                ("published fold", d))
    print("Numbers in this audit are exact rational enclosures for the displayed tables.")


if __name__ == "__main__":
    run()
