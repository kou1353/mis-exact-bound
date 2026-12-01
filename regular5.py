"""Finite neighborhood certificate for the complete five-regular branch case."""
from itertools import chain, combinations, combinations_with_replacement, permutations
from five import G5, W5, dynamic_mass
from verify_bounds import SCALE, UNIT, require


def check_regular_five():
    for k in (3,4,5):
        a = 2*UNIT+k*(UNIT-W5[3])+(10-2*k)*G5
        b = (k+2)*UNIT
        require(dynamic_mass(a)+dynamic_mass(b)<=SCALE,"regular five pair")
    require(dynamic_mass(UNIT+5*G5)+dynamic_mass(10*UNIT)<=SCALE,
            "regular five forced vertex")

    # At center 0, vertices 1 through 5 induce a path in order. At most
    # two exterior endpoints may be repeated if the center fails its test.
    internal = [(i,i+1) for i in range(1,5)]
    sizes = (3,2,2,2,3)
    indices = range(1,6)
    possible = [(i,j) for i,j in combinations(indices,2) if j-i!=2]
    survivors = []
    admissible = 0
    for repeats in chain([()],combinations(possible,1),combinations(possible,2)):
        contacts = list(repeats)
        for i,size in zip(indices,sizes):
            contacts.extend([(i,)]*(size-sum(i in pair for pair in repeats)))
        groups = [[z for z,attached in enumerate(contacts,6) if i in attached] for i in indices]
        fixed = [(0,i) for i in indices]+internal
        fixed += [(i,z) for i,group in zip(indices,groups) for z in group]
        variable = sorted({pair for group in groups for pair in combinations(group,2)})
        for mask in range(1<<len(variable)):
            selected = tuple(e for bit,e in enumerate(variable) if mask>>bit&1)
            g = [set() for _ in range(6+len(contacts))]
            for a,b in chain(fixed,selected):
                g[a].add(b)
                g[b].add(a)
            if any(len(s)>5 for s in g) or any(len(a&b)>2 for a,b in combinations(g,2)):
                continue
            admissible += 1
            def effective(i):
                f = 20-sum(len(g[u]&g[i]) for u in g[i])
                overlap = sum(len(row&g[i])>=2 for z,row in enumerate(g)
                              if z!=i and z not in g[i])
                return f>=14 or f>=12 and overlap>=3 or f>=10 and overlap>=5
            if not any(effective(i) for i in indices):
                survivors.append((repeats,selected))
    exceptional = (((2,3),(3,4)), ((6,7),(6,11),(7,12),(8,9),(8,10),
                                     (9,10),(13,14),(13,15),(14,15)))
    require(survivors==[exceptional] and admissible==12896,"regular-five classification")
    print(f"Five-regular path neighborhoods: {admissible} admissible projections, "
          "one residual projection covered by the degree-five proof.")


def mixed_shapes(k):
    degrees = [5]+[4]*k+[5]*(5-k)
    indices = range(1,6)
    seen = set()
    count = (20-k-(10+k%2))//2
    for edges in combinations(combinations(indices,2),count):
        shape = frozenset(edges)
        if shape in seen:
            continue
        sizes = [degrees[i]-1-sum(i in e for e in edges) for i in indices]
        if min(sizes)<2:
            continue
        for p in permutations(indices):
            if all(degrees[i]==degrees[j] for i,j in zip(indices,p)):
                seen.add(frozenset(tuple(sorted((p[i-1],p[j-1]))) for i,j in edges))
        yield degrees,shape,sizes


def check_mixed_five():
    general_pairs = []
    for d in (4,5):
        for k in range(3,d+1):
            for t in combinations_with_replacement(range(3,6),k):
                leaves = t.count(3)
                private = 5+d-2*k
                a = UNIT+W5[d]+sum(W5[i]-W5[i-2] for i in t)
                a += leaves*W5[3]+max(0,private-leaves)*G5
                b = UNIT-W5[5-k]+W5[d]-W5[d-k]+sum(W5[i] for i in t)
                if 1 in (d-k,5-k):
                    b += W5[3]
                if (d,k)==(5,3):
                    b += 2*G5
                general_pairs.append(dynamic_mass(a)+dynamic_mass(b))
    require(max(general_pairs)<=SCALE,"general nonadjacent pairs")
    print(f"Common pairs with second endpoint of degree four or five: {len(general_pairs)} "
          f"rows, largest upper mass {max(general_pairs)}/{SCALE}.")
    pair_rows = []
    for d in (3,4,5):
        for k in range(3,d+1):
            for profile in combinations_with_replacement([4] if d==3 else [4,5],k):
                out = UNIT+W5[d]+sum(W5[i]-W5[i-2] for i in profile)+(5+d-2*k)*G5
                take = UNIT-W5[5-k]+W5[d]-W5[d-k]+sum(W5[i] for i in profile)
                if 1 in (d-k,5-k):
                    take += W5[3]
                if d==3:
                    take += 2*G5
                pair_rows.append(dynamic_mass(out)+dynamic_mass(take))
    require(max(pair_rows)<=SCALE,"common triples without a degree-five/three edge")
    print(f"Mixed five common pairs: {len(pair_rows)} rows, largest upper mass {max(pair_rows)}/{SCALE}.")
    indices = range(1,6)
    thresholds = (((14,0),(12,3),(10,5)),((13,0),(11,2)),((12,0),(10,2)),
                  ((11,0),),((12,0),(10,1)),((10,0),))
    for k,expected in ((1,(5712,38)),(2,(1544,58)),(4,(32,0))):
        total = residual = 0
        for degrees,shape,sizes in mixed_shapes(k):
            repeat_options = [()]+([(p,) for p in combinations(indices,2)] if k!=4 else [])
            for repeats in repeat_options:
                contacts = list(repeats)
                for i,size in zip(indices,sizes):
                    contacts.extend([(i,)]*(size-sum(i in p for p in repeats)))
                groups = [[z for z,t in enumerate(contacts,6) if i in t] for i in indices]
                fixed = [(0,i) for i in indices]+list(shape)
                fixed += [(i,z) for i,group in zip(indices,groups) for z in group]
                bits = sorted({edge for group in groups for edge in combinations(group,2)})
                possible_low = range(len(repeats)) if repeats else range(len(contacts)) if k!=4 else ()
                for low in chain([None],((i,d) for i in possible_low for d in (3,4))):
                    ds = degrees + [5]*len(contacts)
                    if low is not None:
                        ds[6+low[0]] = low[1]
                    for mask in range(1<<len(bits)):
                        g = [set() for _ in ds]
                        for a,b in chain(fixed,(e for i,e in enumerate(bits) if mask>>i&1)):
                            g[a].add(b)
                            g[b].add(a)
                        if any(len(row)>d for row,d in zip(g,ds)):
                            continue
                        def forbidden(a,b):
                            if max(ds[a],ds[b])<5:
                                return False
                            q = len(g[a]&g[b])
                            return q>2 or (b in g[a] and (min(ds[a],ds[b])==3 or q>min(ds[a],ds[b])-3))
                        if any(forbidden(a,b) for a,b in combinations(range(len(g)),2)):
                            continue
                        total += 1
                        def succeeds(i):
                            neighbors = g[i]
                            f = sum(ds[u]-1-len(g[u]&neighbors) for u in neighbors)
                            hits = [len(row&neighbors) for row in g]
                            r = sum(hits[z]>0 and (hits[z]>1 or ds[z]<5)
                                    for z in range(len(g)) if z!=i and z not in neighbors)
                            low_count = sum(ds[u]==4 for u in neighbors)
                            return any(f>=a and r>=b for a,b in thresholds[low_count])
                        if any(succeeds(i) for i in indices if ds[i]==5):
                            continue
                        residual += 1
                        require(shape=={(1,2),(3,4),(3,5),(4,5)} and k<=2,
                                "unclassified mixed neighborhood")
        require((total,residual)==expected,"mixed classification count")
        print(f"Mixed degree five with {k} degree-four neighbors: {total} admissible "
              f"projections, {residual} residual edge-plus-triangle projections.")
