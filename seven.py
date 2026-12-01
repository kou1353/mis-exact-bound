"""Degree-seven structural selection and exact recurrence checks."""
from itertools import combinations_with_replacement
from verify_bounds import LOWER, SCALE, UNIT, power, require
from published_audit import PUBLISHED, root_interval


GAP7 = UNIT - LOWER[6]


def weight7(i):
    return LOWER[i] if i <= 7 else UNIT + (i-7)*GAP7


def dw7(i):
    return weight7(i)-weight7(i-1)


def vertex7(d, t, extra):
    return weight7(d)+sum(map(dw7,t)), weight7(d)+sum(map(weight7,t))+extra


def edge7(common, private):
    k = len(common)
    m = 6-k
    return (2*UNIT+sum(weight7(i)-weight7(i-2) for i in common)+sum(map(dw7,private)),
            2*UNIT+sum(weight7(i)+max(0,i-k-1)*GAP7 for i in common)
            -sum(weight7(j+m-1)-weight7(j) for j in private))


def threshold(t):
    k = t.count(7)
    if k == 7:
        return 25
    if k == 6:
        return {3:20, 4:21, 5:21, 6:22}[min(t)]
    floor = 14+k
    return floor+(sum(i-1 for i in t)-floor)%2


def boundary(g, v):
    outside = [g[u]-g[v]-{v} for u in g[v]]
    f = sum(map(len,outside))
    distinct = set().union(*outside)
    forced = set().union(*(s for s in outside if len(s)==1))
    return 2*f-len(distinct), forced


def line_blocks(g, sizes=(4,5)):
    """Recover two differently sized cliques through each line-graph vertex."""
    incidence = {}
    for v, neighbors in g.items():
        if len(neighbors) != sum(sizes)-2:
            return None
        x = min(neighbors)
        first = {x} | (neighbors & g[x])
        second = neighbors-first
        blocks = sorted((frozenset(first|{v}),frozenset(second|{v})), key=len)
        left,right = blocks
        if (len(left),len(right))!=sizes or any(first & g[y] for y in second):
            return None
        if any(not (block-{i} <= g[i]) for block in blocks for i in block):
            return None
        incidence.setdefault(left,{})[right]=v
    return incidence


def bipartite_matching(incidence):
    """Return a maximum matching indexed by its right endpoints."""
    matched = {}

    def augment(left, seen):
        for right in incidence[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in matched or augment(matched[right],seen):
                matched[right]=left
                return True
        return False

    for left in incidence:
        augment(left,set())
    return matched


def line_witness(incidence):
    """Decode a maximum bipartite matching."""
    matched = bipartite_matching(incidence)
    return {incidence[left][right] for right,left in matched.items()}


def verify_seven():
    lo, hi = root_interval(119700)
    oldlo, _ = root_interval(118922)
    w, g = weight7,GAP7
    require(18*g <= w(3) and all(w(i)>=(2*i-1)*g for i in range(3,8)),
            "multi-edge charges")
    require(all(dw7(i)>=dw7(i+1) for i in range(3,8)) and dw7(6)>=2*g, "slopes 7")
    require(all(w(i)+w(j)>=w(i+j-2) for i in range(2,8) for j in range(2,8)), "fold 7")
    require(all(w(i)+2*(7-i)*g >= 26*g for i in range(3,8)) and 2*w(3)>=26*g,
            "satellite loss")
    require(all(power(hi,w(i),True) <= power(oldlo,PUBLISHED[6][0][i],False)
                for i in range(3,7)), "degree six transfer")
    def check(label, rows):
        masses = []
        for a,b in rows:
            require(min(a,b)>0, label)
            masses.append(power(hi,a,True)+power(hi,b,True))
        require(max(masses)<=SCALE, (label,max(masses)))
        print(f"{label}: {len(masses)} rows, max scaled mass {max(masses)}/{SCALE}")
    check("MIS-7 high degree", (vertex7(8,[i]*8,0) for i in range(3,9)))
    for k in (4,5):
        check(f"MIS-7 short {k}", (edge7([i]*k,[j]*(12-2*k))
              for i in range(3,8) for j in range(3,8)))
    profiles = list(combinations_with_replacement(range(3,8),7))
    check("MIS-7 boundary", (vertex7(7,t,threshold(t)*g) for t in profiles))
    check("MIS-7 satellites", (vertex7(7,t,26*g) for t in profiles))
