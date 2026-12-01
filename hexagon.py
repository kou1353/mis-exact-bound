"""Finite local certificate for a cubic pivot in a graph of girth at least six."""
from functools import lru_cache
from itertools import combinations

from cubic import compress_centers, expand_centers
from five import CUBIC_OUT, W5, dynamic_mass, normalize, restore, weight5
from verify_bounds import SCALE, require


def patterns():
    """Non-singleton contacts on six level-two vertices, two in each branch."""
    sides = [p for n in (2,3) for p in combinations(range(6),n)
             if len({u//2 for u in p})==n]
    def extend(i, chosen, used, degrees):
        if i==len(sides):
            yield chosen
            return
        yield from extend(i+1,chosen,used,degrees)
        group = sides[i]
        pairs = set(combinations(group,2))
        if pairs.isdisjoint(used) and all(degrees[u]<2 for u in group):
            updated = degrees.copy()
            for u in group:
                updated[u]+=1
            yield from extend(i+1,chosen+(group,),used|pairs,updated)
    yield from extend(0,(),set(),[0]*6)


def fill_contacts(groups, capacities):
    contacts = list(groups)
    for u,limit in enumerate(capacities):
        contacts.extend([(u,)]*(limit-sum(u in p for p in groups)))
    return contacts


def compression_gain(contacts, weights, count):
    """Each contact is an endpoint, listed by the centers adjacent to it."""
    components = [{i} for i in range(len(contacts))]
    for z in range(count):
        a,b = (i for i,p in enumerate(contacts) if z in p)
        left = next(group for group in components if a in group)
        right = next(group for group in components if b in group)
        if left is not right:
            components.remove(right)
            left.update(right)
    gain = 0
    for group in components:
        t = sum(len(contacts[i]) for i in group)//2
        gain += sum(weight5(weights[i]) for i in group)
        if len(group)==t+1:
            gain -= weight5(sum(weights[i] for i in group)-2*t)
    return gain


@lru_cache(None)
def token_rows(ports):
    s,h = W5[3:5]
    base = CUBIC_OUT+h+4*s
    high = [tuple(i for i,p in enumerate(ports) if token in p) for token in (0,1)]
    high = [part for part in high if part]
    free = [2-len(p) for p in ports]
    result = []
    for mask in range(16):
        repeats = [(i//2,2+i%2) for i in range(4) if mask>>i&1]
        if any(sum(u in p for p in repeats)>free[u] for u in range(4)):
            continue
        low = fill_contacts(repeats,free)
        gain = compression_gain(low+high,[3]*len(low)+[4]*len(high),4)
        drop = s*len(low)+sum(h-weight5(4-len(p)) for p in high)
        if repeats and all(len(p)<=1 for p in high):
            drop += s if len(repeats)==1 else h
        result.append((base+gain,base+drop))
    return tuple(result)


def certificate():
    s = W5[3]
    rows = set()
    total = 0
    for pattern in patterns():
        contacts = fill_contacts(pattern,[2]*6)
        inc = 10*s+compression_gain(contacts,[3]*len(contacts),6)
        options = []
        for branch in range(3):
            others = [z for z in range(3) if z!=branch]
            ports = tuple(tuple(others.index(u//2) for u in group if u//2!=branch)
                          for center in (2*branch,2*branch+1) for group in contacts if center in group)
            pairs = token_rows(ports)
            worst = max(dynamic_mass(inc)+dynamic_mass(x)+dynamic_mass(y) for x,y in pairs)
            options.append((worst,pairs))
        worst,pairs = min(options)
        require(worst<=SCALE,"uncovered cubic hexagon profile")
        rows.update((inc,x,y) for x,y in pairs)
        total+=1
    require(total==2038,"hexagon profile count")
    # Keep minimal triples under coordinatewise comparison.
    frontier = []
    for row in sorted(rows):
        if not any(all(a<=b for a,b in zip(old,row)) for old in frontier):
            frontier.append(row)
    return total,sorted(rows),frontier


def general_hexagon_branch(g, without, measure, child, check_lift, audit, pivot=None):
    """Cubic, with no short squares/triangles and no pentagon within two of the pivot."""
    v = min(g) if pivot is None else pivot
    neighbors = g[v]
    second = set().union(*(g[z] for z in neighbors))-{v}
    inc = without(g,neighbors|{v})
    inc_core,inc_groups = compress_centers(inc,second)
    out = without(g,{v})
    core,first_groups = compress_centers(out,neighbors)
    original = len(g)*W5[3]
    inc_drop = original-measure(inc_core,weight5)
    for x in sorted(neighbors):
        ports = core[x]
        no_x = without(core,{x})
        skip,skip_groups = compress_centers(no_x,ports)
        with_x = without(core,ports|{x})
        leaves = {u for u in with_x if u not in neighbors and len(with_x[u])==1}
        taken = set().union(*(with_x[u] for u in leaves))|leaves
        remaining = without(with_x,taken)
        reduced,history = normalize(remaining,without,measure,audit)
        skip_drop = original-measure(skip,weight5)
        take_drop = original-measure(reduced,weight5)
        if sum(map(dynamic_mass,(inc_drop,skip_drop,take_drop)))>SCALE:
            continue
        use_v = expand_centers(child(inc_core,inc_drop),inc_groups)
        check_lift(inc,use_v)
        skip_x = expand_centers(child(skip,skip_drop),skip_groups)
        check_lift(no_x,skip_x)
        take_x = restore(child(reduced,take_drop),history,check_lift)|leaves
        check_lift(with_x,take_x)
        best = max((skip_x,take_x|{x}),key=len)
        check_lift(core,best)
        omit_v = expand_centers(best,first_groups)
        check_lift(out,omit_v)
        return max((use_v|{v},omit_v),key=len)
    raise AssertionError("no certified branch in cubic girth-six case")
