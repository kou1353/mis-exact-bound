"""Degree-five weights and witness-preserving separation at one or two vertices."""
from dataclasses import dataclass
from array import array
from itertools import combinations

from published_audit import root_interval
from cubic import compress_centers, expand_centers, short_rings
from seven import bipartite_matching
from verify_bounds import SCALE, UNIT, power, require

W5 = (0, 0, 0, 50750, 82426, UNIT, 150750, 174800, 197200)
G5 = UNIT - W5[4]
LARGE_SIDE = 26
ROOT5 = root_interval(117366)[1]
GRID = 10
GRID_ROOT = power(ROOT5,GRID,True)
GRID_MASS = array("Q",[SCALE])
FOLD_GAIN = 2*W5[3]-W5[4]
CUBIC_OUT = 4*W5[3]+3*FOLD_GAIN
CUBIC_IN = 10*W5[3]+6*FOLD_GAIN
TOKEN_OUT = W5[4]+4*W5[3]+FOLD_GAIN
TOKEN_IN = W5[4]+12*W5[3]


def weight5(i):
    return W5[i] if i <= 8 else W5[8] + (i-8)*G5


def dynamic_mass(drop):
    """Monotone upper enclosure used to select graph-dependent branches."""
    index = min(drop,32*UNIT)//GRID
    while len(GRID_MASS)<=index:
        GRID_MASS.append((GRID_MASS[-1]*GRID_ROOT+SCALE-1)//SCALE)
    return GRID_MASS[index]


def cubic_ball(g):
    """Find three distinct cubic levels and eight contacts below one first branch."""
    for v in g:
        seen = {v}
        layer = {v}
        for depth in range(3):
            if any(len(g[u])!=3 or g[u]&layer for u in layer):
                break
            following = set().union(*(g[u] for u in layer))-seen
            if len(following) != 3*2**depth:
                break
            seen.update(following)
            layer = following
        else:
            if any(len(g[u])!=3 for u in layer):
                continue
            inner = seen-layer
            level2 = inner-g[v]-{v}
            if any(g[a]&g[u]&layer for a in level2 for u in g[a]&layer):
                continue
            z = min(g[v])
            four = set().union(*(g[u]&layer for u in g[z]-{v}))
            contacts = [x for u in four for x in g[u]-level2]
            if (len(set(contacts))==8 and not (set(contacts)&(inner|four))
                    and all(len(g[x])==3 for x in contacts)):
                first = min(four)
                a,b = g[first]-level2
                if a in g[b]:
                    continue
                return v
    return None


def cubic_tree_branch(g, v, without, child, check_lift):
    """Group the first exclusion and the following branch on one folded token."""
    def fold_all(h, vertices):
        history = []
        for u in sorted(vertices):
            a,b = h[u]
            require(b not in h[a], "cubic tree children")
            old = h
            h = without(old,{u,a,b})
            h[u] = (old[a]|old[b])-{u,a,b}
            for x in h[u]:
                h[x].add(u)
            history.append((u,a,b,old))
        return h,history

    def lift(witness,history):
        for u,a,b,old in reversed(history):
            if u in witness:
                witness = (witness-{u})|{a,b}
            else:
                witness = witness|{u}
            check_lift(old,witness)
        return witness

    neighbors = g[v]
    level2 = set().union(*(g[u] for u in neighbors))-{v}
    inc,history = fold_all(without(g,neighbors|{v}),level2)
    use_v = {v} | lift(child(inc,CUBIC_IN),history)

    out,first_history = fold_all(without(g,{v}),neighbors)
    z = min(neighbors)
    second,history = fold_all(without(out,{z}),[min(out[z])])
    omit_z = lift(child(second,CUBIC_OUT+TOKEN_OUT),history)
    use_z = {z} | child(without(out,out[z]|{z}),CUBIC_OUT+TOKEN_IN)
    best = max((omit_z,use_z),key=len)
    check_lift(out,best)
    return max((use_v,lift(best,first_history)),key=len)


def four_center_gains():
    """Guarantees by edge count of the overlap graph, a subgraph of K2,2."""
    s = W5[3]
    path = [0]+[(t+1)*s-weight5(t+3) for t in range(1,5)]
    return (4*path[1],path[2]+2*path[1],min(2*path[2],path[3]+path[1]),path[4],4*s)


def hexagon_drops(overlaps):
    gains = four_center_gains()
    s,h = W5[3:5]
    base = CUBIC_OUT+h+4*s
    return (10*s+2*FOLD_GAIN+min(gains),base+gains[overlaps],
            base+(8-overlaps+int(overlaps>0))*s)


def hexagon_branch(g, edge, without, child, check_lift):
    v,x = edge
    neighbors = g[v]
    second = set().union(*(g[z] for z in neighbors))-{v}
    inc = without(g,neighbors|{v})
    inc_core,inc_groups = compress_centers(inc,second)
    out = without(g,{v})
    core,first_groups = compress_centers(out,neighbors)
    ports = core[x]
    no_x = without(core,{x})
    skip,skip_groups = compress_centers(no_x,ports)
    with_x = without(core,ports|{x})
    target = set().union(*(core[u] for u in ports))-{x}
    overlaps = 8-len(target)
    inc_drop,skip_drop,take_drop = hexagon_drops(overlaps)
    use_v = expand_centers(child(inc_core,inc_drop),inc_groups)
    check_lift(inc,use_v)
    skip_x = expand_centers(child(skip,skip_drop),skip_groups)
    check_lift(no_x,skip_x)
    if overlaps:
        leaf = next(u for u in sorted(target) if len(with_x[u])==1)
        reduced = without(with_x,with_x[leaf]|{leaf})
        take_x = child(reduced,take_drop)|{leaf}
        check_lift(with_x,take_x)
    else:
        take_x = child(with_x,take_drop)
    best = max((skip_x,take_x|{x}),key=len)
    check_lift(core,best)
    omit_v = expand_centers(best,first_groups)
    check_lift(out,omit_v)
    return max((use_v|{v},omit_v),key=len)


def bipartite_witness(g):
    """Find a maximum independent set by alternating reachability, if bipartite."""
    color = {}
    for start in g:
        if start in color:
            continue
        color[start] = 0
        frontier = [start]
        while frontier:
            u = frontier.pop()
            for v in g[u]:
                if v not in color:
                    color[v] = 1-color[u]
                    frontier.append(v)
                elif color[v] == color[u]:
                    return None
    left = {u for u in g if color[u] == 0}
    right = g.keys()-left
    matched = bipartite_matching({u:g[u] for u in left})
    reached_left = left-set(matched.values())
    reached_right = set()
    frontier = list(reached_left)
    while frontier:
        u = frontier.pop()
        for v in g[u]-reached_right:
            reached_right.add(v)
            mate = matched[v]
            if mate not in reached_left:
                reached_left.add(mate)
                frontier.append(mate)
    return reached_left | (right-reached_right)


def mixed_line_root(g):
    """Use the two maximal cliques of each degree-five vertex to certify a line graph."""
    blocks = {}
    for v,neighbors in g.items():
        if len(neighbors)!=5:
            continue
        x = min(neighbors)
        side = {x}|(neighbors&g[x])
        other = neighbors-side
        if sorted((len(side),len(other)))!=[2,3] or any(side&g[u] for u in other):
            return None
        for part in (side,other):
            if any(not (part-{u}<=g[u]) for u in part):
                return None
            block = frozenset(part|{v})
            blocks.setdefault(block,len(blocks))
    incidence = {v:[] for v in g}
    for block in blocks:
        for u in block:
            incidence[u].append(block)
    edges = {}
    for v,pair in incidence.items():
        if len(pair)!=2:
            return None
        a,b = pair
        if a&b!={v} or (a|b)-{v}!=g[v]:
            return None
        edges[v] = (blocks[a],blocks[b])
    return len(blocks),edges


def twin_or_funnel(g, without, child):
    """Eliminate degree-three twins or a short funnel and restore its witness."""
    seen = {}
    for v,neighbors in g.items():
        if len(neighbors)!=3:
            continue
        key = frozenset(neighbors)
        if key in seen:
            twins = {v,seen[key]}
            h = without(g,twins|neighbors)
            if any(g[x]&neighbors for x in neighbors):
                return "five adjacent twin neighbors",twins|child(h,2*W5[3])
            h[v] = set().union(*(g[x] for x in neighbors))-twins-neighbors
            for u in h[v]:
                h[u].add(v)
            result = child(h,2*W5[3])
            return "five folded twins",(result-{v})|neighbors if v in result else result|twins
        seen[key] = v
    for v,neighbors in g.items():
        if len(neighbors)!=3:
            continue
        for a in neighbors:
            b,c = neighbors-{a}
            if b not in g[c]:
                continue
            left = g[a]-{v}
            right = {b,c}
            if left & right:
                continue
            across = max(len(g[b]&left),len(g[c]&left))
            short = len(left)==2 and across>=1 or len(left)==3 and across>=2
            rim = left|right
            weighted = (len(left)==2 and all(len(g[u]) in (3,4) for u in rim)
                        and sum(len(g[u])==4 for u in rim)>=2)
            if not (short or weighted):
                continue
            h = without(g,{a,v})
            for x in left:
                h[x].update(right)
            for x in right:
                h[x].update(left)
            drop = 0 if short else 2*(2*W5[3]-W5[4]-G5)
            result = child(h,drop)
            label = "five short funnel" if short else "four weighted funnel"
            return label,result|({a} if result.isdisjoint(left) else {v})
    return None


@dataclass
class BranchChild:
    graph: dict
    drop: int
    history: list
    take: set
    refinement: list | None = None


def normalize(h, without, measure, audit, preferred=()):
    history = []
    priorities = iter(preferred)
    while h:
        v = next(priorities,None)
        while v is not None and (v not in h or len(h[v])>2):
            v = next(priorities,None)
        if v is None:
            v = min(h, key=lambda x: len(h[x]))
        if len(h[v]) > 2:
            break
        neighbors = sorted(h[v])
        old = h
        h = without(old, {v, *neighbors})
        fold = len(neighbors) == 2 and neighbors[0] not in old[neighbors[1]]
        if fold:
            a,b = neighbors
            h[v] = (old[a] | old[b]) - {v,a,b}
            for x in h[v]:
                h[x].add(v)
        history.append((v, neighbors if fold else None, old if audit else None))
        if audit:
            require(measure(h,weight5) <= measure(old,weight5), "five trial normalization")
    return h, history


def restore(witness, history, check_lift):
    for v,pair,old in reversed(history):
        if pair is None or v not in witness:
            witness.add(v)
        else:
            witness.remove(v)
            witness.update(pair)
        check_lift(old,witness)
    return witness


def shifted_choice(g,v,u,inc,take,a,b,label,without,measure,child,check_lift,audit):
    original = measure(g,weight5)
    h,history = normalize(without(g,{v}),without,measure,audit,preferred=(u,))
    if original-measure(h,weight5)>=a+G5:
        omit = child(h,a+G5)
    else:
        pivot = max(h,key=lambda x:len(h[x]))
        d = len(h[pivot])
        require(d>=6 and all(len(s)>=3 for s in h.values()),"five shifted high vertex")
        costs = [len(h[z]) for z in h[pivot]]
        high_out = weight5(d)+sum(weight5(i)-weight5(i-1) for i in costs)
        high_in = weight5(d)+sum(weight5(i) for i in costs)
        out = child(without(h,{pivot}),a+high_out)
        use = {pivot}|child(without(h,h[pivot]|{pivot}),a+high_in)
        omit = max((out,use),key=len)
        check_lift(h,omit)
        label += " shift"
    omit = restore(omit,history,check_lift)
    return label,max((omit,take|child(inc,b)),key=len)


def branch_cubic_neighbor(g, without, measure, child, check_lift, audit):
    original = measure(g,weight5)
    for v,neighbors in g.items():
        if len(neighbors)!=5:
            continue
        u = next((z for z in neighbors if len(g[z])==3 and g[z].isdisjoint(neighbors)),None)
        if u is None:
            continue
        degrees = [len(g[z]) for z in neighbors]
        a = UNIT+sum(weight5(i)-weight5(i-1) for i in degrees)
        b = UNIT+sum(weight5(i) for i in degrees)+10*G5
        inc = without(g,neighbors|{v})
        if original-measure(inc,weight5)<b:
            continue
        return shifted_choice(g,v,u,inc,{v},a,b,"five cubic neighbor",without,measure,child,check_lift,audit)
    return None


def confining_set(g,v):
    take = {v}
    gone = g[v]|take
    while True:
        for y in sorted(gone-take):
            if len(g[y]&take)!=1:
                continue
            exterior = g[y]-gone
            if not exterior:
                return None,None
            if len(exterior)==1:
                z, = exterior
                take.add(z)
                gone.update(g[z]|{z})
                break
        else:
            return take,gone


def confined_branch(g,without,measure,child,check_lift,audit):
    original = measure(g,weight5)
    for v,neighbors in g.items():
        if len(neighbors)!=5:
            continue
        take,gone = confining_set(g,v)
        if take is None:
            return "five closure deletion",child(without(g,{v}),UNIT)
        if len(take)==1:
            continue
        inc = without(g,gone)
        b = original-measure(inc,weight5)
        a = UNIT+sum(weight5(len(g[z]))-weight5(len(g[z])-1) for z in neighbors)
        if dynamic_mass(a)+dynamic_mass(b)<=SCALE:
            out = child(without(g,{v}),a)
            return "five closure",max((out,take|child(inc,b)),key=len)
        low = [z for z in neighbors if len(g[z])==3]
        if len(low)==1 and dynamic_mass(a+G5)+dynamic_mass(b)<=SCALE:
            return shifted_choice(g,v,low[0],inc,take,a,b,"five closure",
                                  without,measure,child,check_lift,audit)
    return None


def regular_four(g, without, measure, child):
    """Cover overlapping triangles by confinement and isolated triangles by exchange."""
    if not all(len(row)==4 for row in g.values()):
        return None
    h = W5[4]
    a = h+4*(h-W5[3])
    original = len(g)*h
    for v,neighbors in g.items():
        if any(len(neighbors&g[u])>=2 for u in neighbors):
            take,gone = confining_set(g,v)
            if take is None:
                return "four closure deletion",child(without(g,{v}),a)
            inc = without(g,gone)
            b = original-measure(inc,weight5)
            if dynamic_mass(a)+dynamic_mass(b)<=SCALE:
                omit = child(without(g,{v}),a)
                return "four closure",max((omit,take|child(inc,b)),key=len)
        triangle_edges = [(x,y) for x,y in combinations(neighbors,2) if x in g[y]]
        if len(triangle_edges)==1:
            # If an optimum omits all three pivots, the two remaining
            # neighbors of v form a clique. Exchange its selected member for v.
            pivots = sorted((neighbors-set(triangle_edges[0]))|{v})
            children = [without(g,g[u]|{u}) for u in pivots]
            drops = [original-measure(j,weight5) for j in children]
            if sum(map(dynamic_mass,drops))<=SCALE:
                best = max(({u}|child(j,d) for u,j,d in zip(pivots,children,drops)),key=len)
                return "four triangle exchange",best
    return None


def cubic_short_cycle(g, without, measure, child):
    """Fold a square of cubic vertices or branch at a cubic vertex in a triangle."""
    for a,neighbors in g.items():
        if len(neighbors)!=3:
            continue
        for b,d in combinations(neighbors,2):
            if d in g[b] or len(g[b])!=3 or len(g[d])!=3:
                continue
            for c in (g[b]&g[d])-neighbors-{a}:
                if len(g[c])!=3:
                    continue
                cycle = {a,b,c,d}
                left = (g[a]|g[c])-cycle
                right = (g[b]|g[d])-cycle
                common = left&right
                h = without(g,cycle|common)
                for u in left-common:
                    h[u].update(right-common)
                for u in right-common:
                    h[u].update(left-common)
                answer = child(h,4*(2*W5[3]-W5[4]))
                return "cubic square fold",answer|({a,c} if answer.isdisjoint(left) else {b,d})
    original = measure(g,weight5)
    for v,neighbors in g.items():
        if len(neighbors)!=3:
            continue
        for y,z in combinations(neighbors,2):
            if z not in g[y]:
                continue
            x, = neighbors-{y,z}
            for u,other in ((y,z),(z,y)):
                if len(g[u])!=3:
                    continue
                outside, = g[u]-{v,other}
                if outside in g[x]:
                    answer=child(without(g,{v,y,z}),3*W5[3])
                    return "four triangle deletion",answer|({v} if x not in answer else {u})
            h,j = without(g,neighbors|{v}),without(g,g[x]|{x})
            a,b = original-measure(h,weight5),original-measure(j,weight5)
            if dynamic_mass(a)+dynamic_mass(b)<=SCALE:
                return "cubic triangle funnel",max(({v}|child(h,a),{x}|child(j,b)),key=len)
    return None


def sparse_four(g, without, measure, child, check_lift, audit):
    """Branch at a degree-four vertex with disjoint second-neighbor sets."""
    s,h = W5[3:5]
    delta = h-s
    gain = 2*h-W5[6]
    for v,neighbors in g.items():
        if len(neighbors)!=4 or any(g[u]&neighbors for u in neighbors):
            continue
        exterior = [z for u in neighbors for z in g[u]-{v}]
        if len(set(exterior))!=len(exterior):
            continue
        low = sorted(u for u in neighbors if len(g[u])==3)
        k = len(low)
        if k==4 and not any(len(g[z])==3 for z in exterior):
            continue
        a = h+k*(s+gain)+(4-k)*delta
        b = (5-k)*h+k*s+(12-k)*delta+(s-delta if k==4 else 0)
        out,history = normalize(without(g,{v}),without,measure,audit,preferred=low)
        omit = restore(child(out,a),history,check_lift)
        take = {v}|child(without(g,neighbors|{v}),b)
        return "four distinct exterior",max((omit,take),key=len)
    return None


def certified_children(g, parent_measure, without, measure, audit):
    """Find a branch whose actual normalized children satisfy the rational bound."""

    def trial(source, first, second, priorities=((),())):
        result = []
        for (gone,take),order in zip((first,second),priorities):
            h, history = normalize(without(source, gone),without,measure,audit,preferred=order)
            drop = parent_measure - measure(h,weight5)
            require(drop > 0,"five trial drop")
            result.append(BranchChild(h,drop,history,take))
        return result

    def cost(children):
        return sum(dynamic_mass(subproblem.drop) for subproblem in children)

    degree = max(map(len,g.values()))
    if degree==3 and all(len(row)==3 for row in g.values()):
        for ring in short_rings(g):
            v,forward,back = ring[0],ring[1],ring[-1]
            ports = [next(iter(g[z]-set(ring))) for z in ring]
            if len(set(ports))!=len(ring):
                continue
            include_order = [ring[2],ring[-2],ports[1],ports[-1],*sorted(g[ports[0]]-{v})]
            children = trial(g,({v},set()),(g[v]|{v},{v}),([forward,back,ports[0]],include_order))
            omit,inc = children
            h = omit.graph
            if forward not in h:
                continue
            refined = trial(h,({forward},set()),(h[forward]|{forward},{forward}),(sorted(h[forward]),()))
            if dynamic_mass(inc.drop)+cost(refined)<=SCALE:
                omit.refinement = refined
                return "five two levels",children
    pending = []
    for v in g:
        if len(g[v]) != degree:
            continue
        for t in sorted(g.keys()-g[v]-{v}):
            common = g[v] & g[t]
            if len(common) >= 3:
                if len(g[t])==3:
                    inside = [(x,y) for x,y in combinations(common,2) if x in g[y]]
                    if len(inside)==1:
                        a, = common-set(inside[0])
                        answer = trial(g,(g[a]|{a},{a}),(g[t]|{t},{t}))
                        if cost(answer)<=SCALE:
                            return "five good funnel",answer
                answer = trial(g, ({v,t},set()), (common,set()))
                if cost(answer) <= SCALE:
                    return "five common pair",answer
        exterior = [g[u]-g[v]-{v} for u in g[v]]
        tips = set().union(*(s for s in exterior if len(s)==1))
        if any(not s for s in exterior) or any(g[z]&tips for z in tips):
            return "five unconfined", [BranchChild(without(g,{v}),weight5(len(g[v])),[],set())]
        take = tips | {v}
        gone = take.union(*(g[z] for z in take))
        answer = trial(g,({v},set()),(gone,take))
        if cost(answer) <= SCALE:
            return "five extended vertex" if tips else "five vertex",answer
        pending.append(answer)
    for children in pending:
        total = cost(children)
        for child in children:
            h = child.graph
            previous = dynamic_mass(child.drop)
            for v in h:
                include = (h[v]|{v},{v})
                alternatives = [({v},set())]
                if len(h[v]) == 3:
                    for a in h[v]:
                        b,c = h[v]-{a}
                        if b in h[c]:
                            alternatives.append((h[a]|{a},{a}))
                for first in alternatives:
                    improved = trial(h,first,include)
                    new = cost(improved)
                    if new < previous:
                        total += new-previous
                        previous = new
                        child.refinement = improved
                        if total <= SCALE:
                            return "five two levels",children
    return None


def find_cut(g):
    """Return a smallest side X, its entire boundary Z, and the remaining side."""
    for width in (1, 2):
        for corners in combinations(g, width):
            boundary = set(corners)
            unseen = g.keys() - boundary
            pieces = []
            while unseen:
                start = min(unseen)
                piece = {start}
                frontier = [start]
                unseen.remove(start)
                while frontier:
                    new = g[frontier.pop()] & unseen
                    unseen.difference_update(new)
                    frontier.extend(new)
                    piece.update(new)
                pieces.append(piece)
            if len(pieces) > 1:
                inside = min(pieces, key=len)
                require(all(g[u] & inside for u in corners), "minimal separator")
                return inside, corners, g.keys()-inside-boundary
    return None


def solve_cut(g, cut, induced, bounded_solve, child):
    """Callbacks solve an induced bounded side or a charged recursive child."""
    inside, corners, outside = cut
    states = [()] + [(u,) for u in corners]
    if len(corners) == 2 and corners[0] not in g[corners[1]]:
        states.append(corners)

    def permitted(side, state):
        return side.difference(*(g[u] for u in state))

    if len(inside) >= LARGE_SIDE:
        drop = LARGE_SIDE * W5[3]
        best = set()
        for state in states:
            left = child(induced(permitted(inside, state)), drop)
            right = child(induced(permitted(outside, state)), drop)
            best = max((best, set(state) | left | right), key=len)
        return "five large cut", best

    witnesses = {state: bounded_solve(induced(permitted(inside, state))) for state in states}
    baseline = len(witnesses[()])
    gain = {state: len(state)+len(witness)-baseline for state,witness in witnesses.items()}
    singles = [u for u in corners if gain[(u,)] == 1]
    both_only = len(corners) == 2 and not singles and gain.get(corners) == 1
    if both_only:
        token = corners[0]
        h = induced(outside)
        h[token] = (g[corners[0]] | g[corners[1]]) & outside
        for v in h[token]:
            h[v].add(token)
        label = "five cut merged pair"
    else:
        h = induced(outside | set(singles))
        if len(singles) == 2 and gain.get(corners) != 2:
            u,v = corners
            h[u].add(v)
            h[v].add(u)
        label = "five cut boundary"

    result = child(h, sum(weight5(len(g[v])) for v in inside))
    if both_only:
        selected = corners if token in result else ()
    else:
        selected = tuple(u for u in corners if u in result)
    return label, (result & outside) | set(selected) | witnesses[selected]
