"""Deterministic MIS witness solver and independent per-node audit."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
import sys

from verify_bounds import UNIT, edge_drops, require, vertex_drops, weight
from seven import GAP7, boundary, edge7, line_blocks, line_witness, threshold, vertex7, weight7
from six import G6, SHIFT, edge6, line_root, matching_witness, need, short_pair, vertex6, wt6
from five import bipartite_witness, branch_cubic_neighbor, certified_children, cubic_ball, cubic_short_cycle, cubic_tree_branch
from five import confined_branch, dynamic_mass, find_cut, mixed_line_root, normalize, regular_four, restore, solve_cut, sparse_four, twin_or_funnel, weight5
from matching import maximum_matching
from cubic import compress_centers, cubic_pivot, edge_outside_hexagons, expand_centers, near_pentagons, odd_low_path, short_rings
from five import hexagon_branch
from hexagon import general_hexagon_branch
from pentagon import DIAGRAMS, EXTRA_EXCHANGES, diagram_graph, inclusion_child, pentagon_step
from four import diamond_step, low_triangle_closure, square_branch, square_drop, square_or_common_pair


def graph(labels, edges):
    rows = {v: set() for v in labels}
    for x, y in edges:
        rows[x].add(y)
        rows[y].add(x)
    return rows


def without(g, gone):
    return {v: s - gone for v, s in g.items() if v not in gone}


def measure(g, wt=weight):
    return sum(wt(len(s)) for s in g.values())


def maximum_independent_set(adjacency):
    """Return (independence number, maximum set) for a simple undirected adjacency map."""
    labels = list(adjacency)
    index = {v:i for i,v in enumerate(labels)}
    rows = {i:{index[u] for u in adjacency[v]} for i,v in enumerate(labels)}
    if any(i in row or any(i not in rows[j] for j in row) for i,row in rows.items()):
        raise ValueError("expected a simple undirected graph")
    previous_limit = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(previous_limit,32*len(rows)+1024))
        selected = solve(rows)
    finally:
        sys.setrecursionlimit(previous_limit)
    return len(selected), {labels[i] for i in selected}


def oracle(g):
    """Enumerate independent subsets in increasing order with bit-mask filtering."""
    labels = sorted(g)
    index = {v: i for i, v in enumerate(labels)}
    rows = [sum(1 << index[x] for x in g[v]) for v in labels]
    best = 0

    def extend(prefix, pool):
        nonlocal best
        if prefix.bit_count() > best.bit_count():
            best = prefix
        while pool:
            if prefix.bit_count() + pool.bit_count() <= best.bit_count():
                return
            bit = pool & -pool
            pool ^= bit
            extend(prefix | bit, pool & ~rows[bit.bit_length()-1])

    def extend_with_cover(prefix, pool):
        nonlocal best
        if prefix.bit_count() > best.bit_count():
            best = prefix
        rest = pool
        order = []
        cover_size = 0
        while rest:
            # Each group is a clique in the input graph. An independent set
            # can use at most one of its vertices.
            available = rest
            cover_size += 1
            while available:
                bit = available & -available
                rest ^= bit
                order.append((bit,cover_size))
                available &= rows[bit.bit_length()-1]
        for bit,bound in reversed(order):
            if prefix.bit_count()+bound <= best.bit_count():
                return
            pool ^= bit
            extend_with_cover(prefix|bit,pool & ~rows[bit.bit_length()-1])

    search = extend if len(labels)<26 else extend_with_cover
    search(0, (1 << len(labels))-1)
    return {v for i, v in enumerate(labels) if (best >> i) & 1}


def evaluate_five_children(children,child,check_lift):
    def evaluate(subproblem):
        if subproblem.refinement is None:
            witness = child(subproblem.graph,subproblem.drop)
        else:
            witness = max(map(evaluate,subproblem.refinement),key=len)
            check_lift(subproblem.graph,witness)
        witness = restore(witness,subproblem.history,check_lift)
        return witness|subproblem.take
    return max(map(evaluate,children),key=len)


def solve(g, stats=None, mode="outer", stage=None):
    audit = stats is not None
    layer = "six" if mode == "six reserved" else mode if mode in ("five","six","seven") else "weighted"
    wt = {"five":weight5,"six":wt6,"seven":weight7,"weighted":weight}[layer]
    if audit:
        stats["calls"] += 1

    def finish(rule, witness):
        if audit:
            stats[rule] += 1
            require(witness <= g.keys() and all(witness.isdisjoint(g[v]) for v in witness),
                    ("witness", rule, g, witness))
            require(len(witness) == len(oracle(g)), ("optimum", rule, g, witness))
        return witness

    def child(h, drop, next_mode=None, next_stage=None):
        if audit:
            actual = (len(g)-len(h))*UNIT if mode == "outer" else measure(g,wt)-measure(h,wt)
            actual += SHIFT*((next_mode=="six reserved")-(mode=="six reserved"))
            require(actual >= drop, ("measure", mode, stage, drop, actual, g, h))
            # Add n/(n+1) to the unscaled measure. This strictly decreases
            # even when deleting a zero-weight vertex.
            require(actual*(len(g)+1)*(len(h)+1)+UNIT*(len(g)-len(h))>0,"strict child drop")
        return solve(h, stats, next_mode or layer, next_stage)

    def branch(v, drops, next_mode=None, next_stage=None):
        out = child(without(g, {v}), drops[0], next_mode, next_stage)
        inc = {v} | child(without(g, g[v] | {v}), drops[1], next_mode)
        return max((out, inc), key=len)

    if not g:
        return finish("empty", set())
    deg = {v: len(s) for v, s in g.items()}
    top = max(g, key=deg.get)
    if mode == "outer":
        if deg[top] >= 9:
            return finish("outer branch", branch(top, (UNIT, 10*UNIT), "outer"))
        return finish("enter weighted", solve(g, stats, "weighted"))

    if mode == "test leaf":
        # All entry points to this enumeration have a fixed size bound.
        require(len(g)<=382,"bounded enumeration limit")
        return finish("test leaf branch", branch(top, (0, 0), "test leaf"))

    def high_six():
        reserve=SHIFT if mode=="six reserved" else 0
        neighbors=g[top]
        ext=[g[u]-neighbors-{top} for u in neighbors]
        forced=set().union(*(s for s in ext if len(s)==1))
        if any(not s for s in ext) or any(g[z]&forced for z in forced):
            return finish("six high removable",child(without(g,{top}),wt(deg[top])-reserve))
        take=forced|{top}
        a,b=vertex6(deg[top],[deg[u] for u in neighbors],12*G6)
        out=child(without(g,{top}),a-reserve)
        inc=take | child(without(g,take.union(*(g[z] for z in take))),b-reserve)
        return finish("six high reserved" if reserve else "six high",max((out,inc),key=len))

    if mode=="six reserved":
        require(deg[top]>=7 and min(deg.values())>=3,"reserved high entry")
        return high_six()

    if stage is not None:
        v = next((x for x in g if deg[x] == 8 and
                  (stage == 0 or any(deg[u] < 8 for u in g[x]))), None)
        if v is None:
            require(0 < stage <= 4 and len(g) + stage <= 9*stage, "bounded terminal")
            # Enumerate using the executable exact leaf solver; constant order here.
            return finish("bounded regular terminal", solve(g, stats, "test leaf"))
        t = tuple(deg[u] for u in g[v])
        require(all(8-stage <= i <= 8 for i in t), "regular degree interval")
        drops = vertex_drops(8, t, sum(i-4 for i in t))
        return finish(f"regular {stage}", branch(v, drops, next_stage=stage+1 if stage<4 else None))

    low = min(g, key=deg.get)
    if deg[low] <= 1:
        return finish("isolated" if not g[low] else "leaf",
                      {low} | child(without(g, {low} | g[low]), 0))
    if deg[low] == 2:
        a, b = sorted(g[low])
        h = without(g, {a, b, low})
        if a in g[b]:
            return finish("simplicial pair", {low} | child(h, 0))
        h[low] = (g[a] | g[b]) - {low, a, b}
        for x in h[low]:
            h[x].add(low)
        answer = child(h, 0)
        return finish("fold", (answer-{low}) | {a, b} if low in answer else answer | {low})

    component = {top}
    frontier = [top]
    while frontier:
        new = g[frontier.pop()] - component
        component.update(new)
        frontier.extend(new)
    if len(component) < len(g):
        h = without(g, component)
        j = without(g, set(g)-component)
        return finish("components", child(h, measure(j,wt)) | child(j, measure(h,wt)))

    for v in g:
        if any(g[u] - {v} <= g[v] for u in g[v]):
            return finish("dominance", child(without(g, {v}), wt(deg[v])))

    if layer == "five":
        def check_lift(h,witness):
            if audit:
                require(witness <= h.keys() and len(witness)==len(oracle(h)) and
                        all(witness.isdisjoint(h[x]) for x in witness),"five lift")
        v = cubic_ball(g) if 22 <= len(g) and deg[top] <= 5 else None
        if v is not None:
            return finish("five cubic tree",cubic_tree_branch(g,v,without,child,check_lift))
        cut = find_cut(g) if deg[top] <= 5 else None
        if cut:
            name,result = solve_cut(g,cut,lambda s: without(g,g.keys()-s),
                                    lambda h: solve(h,stats,"test leaf"),child)
            return finish(name,result)
        bipartite = bipartite_witness(g)
        if bipartite is not None:
            return finish("five bipartite",bipartite)
        incidence = line_blocks(g,(3,4)) if deg[top] == 5 else None
        if incidence is not None:
            return finish("line five",line_witness(incidence))
        line = line_root(g,block_size=None)
        if line is not None:
            return finish("five general line graph",maximum_matching(*line))
        cubic = cubic_pivot(g) if deg[top]==3 else None
        if cubic and cubic[0]=="bounded":
            require(len(g)<=382,"cubic pentagonal diameter bound")
            return finish("bounded pentagonal cubic",solve(g,stats,"test leaf"))
        if cubic:
            edge = edge_outside_hexagons(g)
            if edge is not None:
                return finish("cubic edge outside hexagons",hexagon_branch(g,edge,without,child,check_lift))
            near = near_pentagons(g)
            if len(near)<len(g):
                pivot = min(g.keys()-near)
                result = general_hexagon_branch(g,without,measure,child,check_lift,audit,pivot)
                return finish("cubic far from pentagons" if near else "cubic hexagon overlaps",result)
            result = pentagon_step(g,without,measure,child,check_lift,audit)
            require(result is not None,"missing certified cubic pentagon branch")
            return finish(*result)
        line = mixed_line_root(g) if deg[top]==5 else None
        if line is not None:
            return finish("five triangle line graph",maximum_matching(*line))
        reduced = twin_or_funnel(g,without,child)
        if reduced is not None:
            return finish(*reduced)
        if len(g)<=9 and min(deg.values())==deg[top]==4:
            return finish("bounded five terminal",solve(g,stats,"test leaf"))
        if deg[top]<=4:
            result = cubic_short_cycle(g,without,measure,child)
            if result is not None:
                return finish(*result)
        if deg[top]==4:
            result = regular_four(g,without,measure,child)
            if result is None and min(deg.values())==3:
                result = low_triangle_closure(g,without,measure,child)
            if result is None and min(deg.values())==3:
                result = square_or_common_pair(g,without,measure,child,check_lift,audit)
            if result is None and min(deg.values())==3:
                result = sparse_four(g,without,measure,child,check_lift,audit)
            if result is None and min(deg.values())==3:
                result = diamond_step(g,without,measure,child,check_lift,audit)
            if result is not None:
                return finish(*result)
        if deg[top]==5:
            result = branch_cubic_neighbor(g,without,measure,child,check_lift,audit)
            if result is not None:
                return finish(*result)
            result = confined_branch(g,without,measure,child,check_lift,audit)
            if result is not None:
                return finish(*result)
        candidates = certified_children(g,measure(g,wt),without,measure,audit)
        if candidates:
            name,children = candidates
            return finish(name,evaluate_five_children(children,child,check_lift))
        require(deg[top]<=3 and len(g)<=8,"missing certified degree-five-layer branch")
        return finish("bounded five terminal",solve(g,stats,"test leaf"))

    cutoff = {"six":6,"seven":7,"weighted":8}[layer]
    if deg[top] > cutoff:
        if cutoff==6:
            return high_six()
        drops = vertex7 if cutoff==7 else vertex_drops
        return finish(f"weighted high {cutoff}", branch(top, drops(deg[top], [deg[i] for i in g[top]], 0)))
    if deg[top] < cutoff:
        if cutoff == 8:
            return finish("degree seven handoff", solve(g, stats, "seven"))
        if cutoff==7:
            return finish("degree six handoff", solve(g, stats, "six"))
        return finish("degree five handoff",solve(g, stats,"five"))

    if cutoff==6:
        pair=short_pair(g,deg)
        if pair is not None:
            x,y=pair
            common=g[x]&g[y]
            left,right=g[x]-common-{y},g[y]-common-{x}
            tips={}
            for u in sorted(common):
                if deg[u]==3:
                    z,=g[u]-{x,y}
                    if z in tips:
                        twins={u,tips[z]}
                        return finish("six twins",twins | child(without(g,twins|g[u]),0))
                    tips[z]=u
            a,b,bonus=edge6(deg[y],len(common),[deg[i] for i in common],
                            [deg[i] for i in left],[deg[i] for i in right])
            out=set(tips.values())|child(without(g,{x,y}|tips.keys()|set(tips.values())),a)
            h=without(g,{x,y}|common)
            for i in left:
                h[i].update(right)
            for j in right:
                h[j].update(left)
            reserve=bonus and measure(g,wt)-measure(h,wt)<b+bonus
            inc=child(h,b+bonus,"six reserved" if reserve else "six")
            inc=inc|({x} if inc.isdisjoint(left) else {y})
            return finish(f"six edge {deg[y]}/{len(common)}",max((out,inc),key=len))
        root=line_root(g)
        if root is not None:
            return finish("line six",matching_witness(*root))
        for v in g:
            if deg[v]!=6:
                continue
            t=tuple(deg[u] for u in g[v])
            bound=need(t)*G6
            score,forced=boundary(g,v)
            distance_two=set().union(*(g[u]-g[v]-{v} for u in g[v]))
            score+=sum(deg[z]<6 for z in distance_two)
            if score*G6>=bound:
                return finish("boundary six",branch(v,vertex6(6,t,bound)))
            if forced:
                require(sorted(t)==[4,6,6,6,6,6] and len(forced)==1,"six singleton exception")
                take=forced|{v}
                h=without(g,take.union(*(g[z] for z in take)))
                a,b=vertex6(6,t,bound)
                if measure(g,wt)-measure(h,wt)>=b:
                    out=child(without(g,{v}),a)
                    inc=take|child(h,b)
                    return finish("forced six",max((out,inc),key=len))
        raise ValueError(("missing degree-six pivot",g))

    for v in g:
        if deg[v] != cutoff:
            continue
        for u in sorted(g[v]):
            if u <= v or deg[u] != cutoff:
                continue
            common = g[v] & g[u]
            if len(common) < 4:
                continue
            k = len(common)
            require(k <= cutoff-2, "dominated pair")
            left = g[v] - common - {u}
            right = g[u] - common - {v}
            edge = edge7 if cutoff==7 else edge_drops
            drops = edge([deg[i] for i in common], [deg[j] for j in left|right])
            out = child(without(g, {u,v}), drops[0])
            h = without(g, {u,v} | common)
            for x in left:
                h[x].update(right)
            for y in right:
                h[y].update(left)
            inc = child(h, drops[1])
            inc = inc | ({v} if inc.isdisjoint(left) else {u})
            return finish(f"short {cutoff}/{k}", max((out, inc), key=len))

    if cutoff == 7:
        incidence = line_blocks(g)
        if incidence is not None:
            return finish("line seven",line_witness(incidence))
        for v in g:
            if deg[v] != 7:
                continue
            t = tuple(deg[u] for u in g[v])
            score, forced = boundary(g,v)
            if forced:
                if any(g[z] & forced for z in forced):
                    return finish("unconfined seven", child(without(g,{v}),wt(7)))
                take = forced|{v}
                removed = take.union(*(g[z] for z in take))
                out_drop, in_drop = vertex7(7,t,26*GAP7)
                out = child(without(g,{v}),out_drop)
                inc = take | child(without(g,removed),in_drop)
                return finish("forced seven",max((out,inc),key=len))
            if score >= threshold(t):
                return finish("boundary seven", branch(v,vertex7(7,t,threshold(t)*GAP7)))
        raise ValueError(("missing degree-seven pivot",g))

    for v in g:
        if deg[v] == 8 and any(deg[u] < 8 for u in g[v]):
            t = tuple(deg[u] for u in g[v])
            return finish("mixed eight", branch(v, vertex_drops(8, t, 8+3*t.count(8))))
    require(min(deg.values()) == 8, "regular entry")
    return finish("enter regular", solve(g, stats, stage=0, mode="weighted"))


def audit_hexagon_branches():
    patterns = [(), ((0,2),), ((0,2),(1,3)), ((0,2),(0,3)),
                ((0,2),(0,3),(1,2)), ((0,2),(0,3),(1,2),(1,3))]
    for first in patterns:
        for second in patterns:
            g = graph(range(14),[(0,i) for i in (1,2,3)]+
                      [(i,2*i+j) for i in (1,2,3) for j in (2,3)]+
                      [(i,2*i+j) for i in (4,5) for j in (2,3)])
            outside = []
            for centers,pattern in (([6,7,8,9],first),([10,11,12,13],second)):
                groups = [tuple(centers[i] for i in pair) for pair in pattern]
                for z in centers:
                    groups.extend([(z,)]*(2-sum(z in pair for pair in groups)))
                for ends in groups:
                    u = len(g)
                    g[u] = set(ends)
                    for z in ends:
                        g[z].add(u)
                    outside.append(u)
            hubs = (len(g),len(g)+1)
            g.update((u,set()) for u in hubs)
            for u in outside:
                for hub in hubs[:3-len(g[u])]:
                    g[u].add(hub)
                    g[hub].add(u)
            def check(h,w):
                require(w<=h.keys() and all(h[u].isdisjoint(w) for u in w) and
                        len(w)==len(oracle(h)),"hexagon lift")
            def child(h,drop):
                require(measure(g,weight5)-measure(h,weight5)>=drop>0,"hexagon measured drop")
                return oracle(h)
            check(g,hexagon_branch(g,(0,1),without,child,check))
    # Test blocked trees, a cycle and interacting components against every
    # independently chosen subset of the outside boundary.
    edges = [(0,4),(0,5),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),
             (4,6),(6,7),(8,10),(10,11),(4,12),(5,13),(7,14),(9,15)]
    for extra in ([],[(9,11),(16,11),(16,9)],[(16,9),(16,10)]):
        vertices = set(range(16))|{u for e in extra for u in e}
        base = graph(vertices,edges+extra)
        centers = {0,1,2,3}|({16} if extra else set())
        for mask in range(16):
            local = without(base,{12+i for i in range(4) if mask>>i&1})
            small,groups = compress_centers(local,centers)
            witness = expand_centers(oracle(small),groups)
            require(len(witness)==len(oracle(local)) and
                    all(local[u].isdisjoint(witness) for u in witness),"center compression boundary")
    print("Cubic hexagon branches: 36 pairs of local overlap patterns and 48 boundary cases passed.")


def audit_cubic_girth_six(stats):
    rng = Random(2038)
    count = 0
    for n,k in ((8,3),(9,3),(10,3),(11,3),(13,4),(14,6),(17,6)):
        if (n,k)==(9,3):
            base = graph(range(18),[(i,9+(i+j)%9) for i in range(9) for j in (0,1,3)])
        else:
            base = graph(range(2*n),[(i,(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]+
                         [(n+i,n+(i+k)%n) for i in range(n)])
        require(cubic_pivot(base) and all(len(ring)==6 for ring in short_rings(base)),"girth-six seed")
        solve(base,stats,"five")
        for trial in range(13):
            if trial:
                edges = []
                for u in base:
                    for z in sorted(base[u]):
                        if u<z:
                            bit = rng.randrange(2)
                            edges.extend([(2*u,2*z+bit),(2*u+1,2*z+1-bit)])
                g = graph(range(4*n),edges)
            else:
                g = base
            def check(h,w):
                require(w<=h.keys() and all(h[u].isdisjoint(w) for u in w) and
                        len(w)==len(oracle(h)),"general hexagon lift")
            def child(h,drop):
                require(measure(g,weight5)-measure(h,weight5)>=drop>0,"general hexagon measured drop")
                return oracle(h)
            check(g,general_hexagon_branch(g,without,measure,child,check,True))
            count+=1
    print(f"General cubic girth-six branch: {count} seeds and two-sheeted covers passed all child and lift checks.")
    n = 13
    edges = [(i,(i+1)%n) for i in range(n) if i not in (0,2)]+[(0,2),(1,3)]
    edges += [(i,n+i) for i in range(n)]+[(n+i,n+(i+3)%n) for i in range(n)]
    local = graph(range(2*n),edges)
    near = near_pentagons(local)
    require(near and 8 not in near and cubic_ball(local) is None,"local girth-six fixture")
    solve(local,stats,"five")


def audit_pentagon_diagrams(stats):
    for name,walks,choices in DIAGRAMS[2:]+EXTRA_EXCHANGES:
        core = diagram_graph(walks)
        names = sorted(core)
        edges = [(names.index(u),names.index(v)) for u in names for v in core[u] if u<v]
        ports = [names.index(u) for u in names for _ in range(3-len(core[u]))]
        m = len(ports)
        first = len(names)
        start = first+m
        edges.extend((start+i,start+(i+1)%(2*m)) for i in range(2*m))
        for j,u in enumerate(ports):
            edges.extend(((u,first+j),(first+j,start+j),(first+j,start+m+j)))
        host=graph(range(start+2*m),edges)
        require(cubic_pivot(host) is not None,"cubic diagram completion")
        def check(h,w):
            require(w<=h.keys() and all(h[u].isdisjoint(w) for u in w) and
                    len(w)==len(oracle(h)),("pentagon lift",name))
        def child(h,drop):
            require(0<drop<=measure(host,weight5)-measure(h,weight5),("pentagon drop",name))
            return solve(h,stats,"five")
        picked="edge" if name=="generic pentagon edge" else "easy" if name.startswith("HH") else name
        result=pentagon_step(host,without,measure,child,check,True,only=picked)
        require(result is not None,("uncovered source diagram",name))
        label,w=result
        stats[label]+=1
        check(host,w)
        if name.startswith("HH") or name=="PH2":
            # Check both designated singleton children even if an earlier pattern
            # happens to be present elsewhere in the completed cubic fixture.
            witnesses=[]
            for z in choices.split():
                take={names.index(z)}
                h,drop,lift=inclusion_child(host,take,without,measure,True)
                require(drop>=10*weight5(3),("hexagon singleton drop",name,z))
                witnesses.append(lift(child(h,drop),check))
            check(host,max(witnesses,key=len))
        if name=="PH2":
            label,w=pentagon_step(host,without,measure,child,check,True,only="exchange")
            stats[label]+=1
            check(host,w)
        if name=="generic pentagon edge":
            u,v=names.index("p"),names.index("q")
            for take,bound in (({u},578824),({v},578824),((host[u]|host[v])-{u,v},1015000)):
                h,drop,lift=inclusion_child(host,take,without,measure,True)
                require(drop>=bound,("generic pentagon drop",drop,bound))
                w=lift(oracle(h),check)
                require(take<=w and all(host[x].isdisjoint(w) for x in w),"generic pentagon witness")
    print(f"All {len(DIAGRAMS)-2+len(EXTRA_EXCHANGES)} cubic branching diagrams passed on completed graphs with independent witness and drop checks.")
    from pentagon_geometry import PS,PPP
    fixtures = [
        (PS+" iud",14,[(0,15),(2,12),(5,19),(6,10),(7,23),(9,17),(14,18),(11,21),(16,22),(13,20)]),
        (PPP+" apk",14,[(1,12),(2,19),(5,23),(8,18),(9,25),(11,21),(14,24),(17,13),(15,22),(16,20)]),
        (PPP,21,[(0,18),(1,23),(2,15),(5,11),(8,22),(9,30),(10,13),(27,31),(21,12),(29,17),
                 (25,16),(24,20),(28,19),(26,14)])]
    for walks,m,joins in fixtures:
        base=diagram_graph(walks)
        names=sorted(base)
        n=len(names)
        edges=[(names.index(u),names.index(v)) for u in names for v in base[u] if u<v]
        host=graph(range(n+m),edges+[(n+i,n+(i+1)%m) for i in range(m)]+joins)
        require(cubic_pivot(host) and all(len(r)==5 for r in short_rings(host)),"hexagon-free cubic fixture")
        if walks==PS+" iud":
            pair={names.index("e"),names.index("i")}
            near=pair.union(*(host[u] for u in pair))
            require(len(near.union(*(host[u] for u in near)))==14,"fourteen-vertex PS overlap")
        solve(host,stats,"five")


def audit_cubic_switches(stats):
    # The generalized Petersen graph G(10,2) has twelve pentagonal faces.
    # Keep each simple cubic switch which preserves girth five. Exercise the
    # pentagon decision even if a faster terminal could handle its host.
    rng=Random(13081351)
    host=graph(range(20),[(i,(i+1)%10) for i in range(10)]+
               [(i,10+i) for i in range(10)]+[(10+i,10+(i+2)%10) for i in range(10)])
    tested=set()
    with_hexagon=0
    for _ in range(4000):
        edges=[(u,v) for u in host for v in sorted(host[u]) if u<v]
        (a,b),(c,d)=rng.sample(edges,2)
        if rng.randrange(2):
            c,d=d,c
        if len({a,b,c,d})!=4 or c in host[a] or d in host[b]:
            continue
        proposal={u:row.copy() for u,row in host.items()}
        for u,v in ((a,b),(c,d)):
            proposal[u].remove(v)
            proposal[v].remove(u)
        for u,v in ((a,c),(b,d)):
            proposal[u].add(v)
            proposal[v].add(u)
        if cubic_pivot(proposal) is None:
            continue
        rings=list(short_rings(proposal))
        if not any(len(r)==5 for r in rings):
            continue
        host=proposal
        key=tuple(tuple(sorted(host[u])) for u in host)
        if key in tested:
            continue
        tested.add(key)
        with_hexagon+=any(len(r)==6 for r in rings)
        def check(h,w):
            require(w<=h.keys() and all(h[u].isdisjoint(w) for u in w) and
                    len(w)==len(oracle(h)),"switched cubic witness")
        def child(h,drop):
            require(0<drop<=measure(host,weight5)-measure(h,weight5),"switched cubic drop")
            return solve(h,stats,"five")
        result=pentagon_step(host,without,measure,child,check,True)
        require(result is not None,"switched cubic coverage")
        label,w=result
        check(host,w)
        stats[label]+=1
        if len(tested)==128:
            break
    require(len(tested)==128,"distinct switched cubic hosts")
    print(f"128 additional cubic girth-five hosts from degree-preserving switches passed, "
          f"including {with_hexagon} with hexagons.")


def run():
    stats = Counter()
    size,chosen=maximum_independent_set({"p":{"q"},"q":{"p","r"},"r":{"q"}})
    require((size,chosen)==(2,{"p","r"}) and maximum_independent_set({})==(0,set()),
            "public cardinality and witness")
    audit_hexagon_branches()
    audit_cubic_girth_six(stats)
    audit_pentagon_diagrams(stats)
    audit_cubic_switches(stats)
    count = 0
    for n in range(7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            solve(graph(range(n), (e for i,e in enumerate(edges) if mask >> i & 1)), stats)
            count += 1
    require(count == 33868, count)
    print(f"All {count} labeled graphs of orders 0 through 6 passed.")

    rng = Random(13126260)
    for i in range(2400):
        n = rng.randrange(10, 19)
        target = 6+i%4
        edges = [e for e in combinations(range(n), 2) if rng.randrange(n-1) < target]
        solve(graph(range(n), edges), stats)
    for n in range(6, 10):
        solve(graph(range(2*n), ((x, y) for x in range(n) for y in range(n, 2*n))), stats)
    for i in range(1200):
        n = rng.randrange(10,23)
        target = 3+i%3
        edges = [e for e in combinations(range(n),2) if rng.randrange(n-1)<target]
        solve(graph(range(n),edges),stats,"five")
    regular_rng = Random(119949)
    for i in range(400):
        d = 3+i%3
        n = regular_rng.choice((16,22,28,34))
        edges = {tuple(sorted((u,(u+j)%n))) for u in range(n) for j in range(1,d//2+1)}
        if d%2:
            edges.update((u,u+n//2) for u in range(n//2))
        for _ in range(9*n):
            first,second = regular_rng.sample(sorted(edges),2)
            a,b = first
            c,e = second
            if regular_rng.randrange(2):
                c,e = e,c
            p,q = tuple(sorted((a,c))),tuple(sorted((b,e)))
            if len({a,b,c,e})==4 and p not in edges and q not in edges:
                edges.difference_update((first,second))
                edges.update((p,q))
        solve(graph(range(n),edges),stats,"five")
    solve(graph(range(12), ((i,j) for i,j in combinations(range(12),2)
                            if i//4==j//4 or i%4==j%4)),stats,"five")
    solve(graph(range(9), ((i,j) for i,j in combinations(range(9),2)
                          if i//3==j//3 or i%3==j%3)),stats,"five")
    # Two K4,3 sides. Each singleton corner costs one on the first side.
    # Both corners together cost one there as well, forcing the merged token.
    edges = [(x,y) for offset in (2,9) for x in range(offset,offset+4)
             for y in range(offset+4,offset+7)]
    solve(graph(range(16),edges+[(0,2),(1,3),(0,9),(0,10),(1,11),(1,12)]),stats,"five")
    # Two cubes joined by a bridge, giving a single boundary vertex.
    edges = [(offset+i,offset+(i^bit)) for offset in (0,8) for i in range(8)
             for bit in (1,2,4) if i<(i^bit)]
    solve(graph(range(16),edges+[(0,8)]),stats,"five")
    # Large sides at the threshold, each the square of a 26-cycle.
    edges = [(offset+i,offset+(i+j)%26) for offset in (1,27) for i in range(26)
             for j in (1,2)]
    solve(graph(range(53),edges+[(0,1),(0,6),(0,27),(0,32)]),stats,"five")
    # A full cubic tree ball. Each four boundary vertices share two outside
    # neighbors. These coincidences occur beyond the region charged in the proof.
    edges = [(0,u) for u in (1,2,3)]
    for u in range(1,22):
        edges.extend(((u,2*u+2),(u,2*u+3)))
    edges.extend((v,46+2*((v-22)//4)+j) for v in range(22,46) for j in (0,1))
    solve(graph(range(58),edges),stats,"five")
    cage = graph(range(24),[(i,(i+1)%24) for i in range(24)]+
                 [(i,(i+(12,7,-7)[i%3])%24) for i in range(24)])
    require(cubic_ball(cage) is not None,"three cubic levels on 24 vertices")
    solve(cage,stats,"five")
    ladder = graph(range(12),[(i,(i+1)%12) for i in range(12)]+[(i,i+6) for i in range(6)])
    solve(ladder,stats,"five")
    # Replace each vertex of K5,5 or K6,6 by a cycle. Swap two port labels
    # in the latter graph to break the bipartite coloring of the expansion.
    for length,lower in ((5,(583796,583796,1034074)),(6,(636046,621944,932574))):
        offset=length**2
        edges=[(length*t+i,length*t+(i+1)%length) for t in range(2*length) for i in range(length)]
        for u in range(length):
            for v in range(length):
                port=1-v if length==6 and u==0 and v in (0,1) else v
                edges.append((length*u+port,offset+length*v+u))
        expansion=graph(range(2*offset),edges)
        name,(omit,inc)=certified_children(expansion,measure(expansion,weight5),without,measure,True)
        require(name=="five two levels" and len(omit.refinement)==2,"cycle expansion branch")
        drops=(inc.drop,*(j.drop for j in omit.refinement))
        require(all(d>=bound for d,bound in zip(drops,lower)),"cycle expansion measured drops")
        def checked_child(h,d):
            require(0<d<=measure(expansion,weight5)-measure(h,weight5),"cycle expansion child")
            return solve(h,stats,"five")
        def checked_lift(h,w):
            require(w<=h.keys() and all(h[u].isdisjoint(w) for u in w) and len(w)==len(oracle(h)),
                    "cycle expansion lift")
        witness=evaluate_five_children((omit,inc),checked_child,checked_lift)
        checked_lift(expansion,witness)
        stats[name]+=1
        solve(expansion,stats,"five")
    # Three 11-cycles with respective steps 1,2,3, joined by eleven triangles.
    edges = [(3*i+j,3*i+k) for i in range(11) for j,k in combinations(range(3),2)]
    edges.extend((3*i+k,3*((i+k+1)%11)+k) for i in range(11) for k in range(3))
    solve(graph(range(33),edges),stats,"five")
    for n in (9,11,12):
        solve(graph(range(n),((v,(v+i)%n) for v in range(n) for i in (1,2))),stats,"five")
    def capped_fixture(degrees, core):
        # Separate attachment vertices receive two well-separated neighbors
        # on an outer cycle. Their original weights and all folds are real.
        edges=list(core)
        ports=[]
        for v,d in enumerate(degrees):
            for _ in range(d-sum(v in edge for edge in core)):
                p=len(degrees)+len(ports)
                ports.append(p)
                edges.append((v,p))
        m=len(ports)
        start=len(degrees)+m
        edges.extend((start+i,start+(i+1)%(2*m)) for i in range(2*m))
        for i,p in enumerate(ports):
            edges.extend(((p,start+i),(p,start+m+i)))
        return graph(range(start+2*m),edges)

    def audit_square_case(local,label):
        def inspect(h,drop):
            require(measure(local,weight5)-measure(h,weight5)>=drop,"triangle-free square charge")
            return solve(h,stats,"five")
        def lift(h,witness):
            require(len(witness)==len(oracle(h)) and all(witness.isdisjoint(h[u]) for u in witness),
                    "triangle-free square lift")
        name,witness=square_or_common_pair(local,without,measure,inspect,lift,True)
        require(name==label,"triangle-free square case")
        lift(local,witness)
        solve(local,stats,"five")

    for k,l in ((0,1),(0,2),(1,1),(1,2),(2,2)):
        degrees=[3+(i<j) for j in (k,l) for i in (0,1)]
        local=capped_fixture(degrees,[(a,b) for a in (0,1) for b in (2,3)])
        audit_square_case(local,"four square")
    for d,k in ((3,3),(4,3),(4,4)):
        for high in range(k+1):
            degrees=[4,d]+[3+(i<high) for i in range(k)]
            local=capped_fixture(degrees,[(a,b) for a in (0,1) for b in range(2,k+2)])
            audit_square_case(local,"four triangle-free common pair")
        for high in range(2,k+1):
            degrees=[4,d]+[3+(i<high) for i in range(k)]
            core=[(a,b) for a in (0,1) for b in range(2,k+2)]+[(2,3)]
            local=capped_fixture(degrees,core)
            audit_square_case(local,"four common pair")
    for k in (1,2):
        core=[(a,b) for a in (0,1) for b in (2,3)]+[(2,4),(3,5),(4,5),(4,6),(5,6),(0,6)]
        local=capped_fixture([4,3+(k==2),3,3,3,3,3],core)
        exchange=2*weight5(3)-weight5(4)
        minimum=iter((square_drop(k,0)-exchange,square_drop(0,k)+2*exchange))
        def inspect_mates(h,drop):
            require(measure(local,weight5)-measure(h,weight5)==drop and drop>=next(minimum),
                    "adjacent square mates")
            return solve(h,stats,"five")
        def lift_mates(h,witness):
            require(len(witness)==len(oracle(h)) and all(witness.isdisjoint(h[u]) for u in witness),
                    "adjacent square mates optimum")
        witness=square_branch(local,{0,1},{2,3},without,measure,inspect_mates,lift_mates,True)
        require(witness is not None,"adjacent square mates branch")
        lift_mates(local,witness)
        solve(local,stats,"five")
    def check_shared_square(degrees,extra):
        core=[(a,b) for a in (0,1) for b in (2,3)]+extra
        local=capped_fixture(degrees,core)
        def inspect(h,drop):
            require(measure(local,weight5)-measure(h,weight5)>=drop,"shared square charge")
            return solve(h,stats,"five")
        def lift(h,witness):
            require(len(witness)==len(oracle(h)) and all(witness.isdisjoint(h[u]) for u in witness),
                    "shared square optimum")
        answer=square_branch(local,{0,1},{2,3},without,measure,inspect,lift,True)
        require(answer is not None,"shared square certified")
        lift(local,answer)
        solve(local,stats,"five")
    for z,w in ((3,3),(3,4),(4,3),(4,4)):
        for second_owner in (None,0,1):
            extra=[(2,4),(3,5),(0,4)]
            if second_owner is not None:
                extra.append((second_owner,5))
            check_shared_square([4,4,3,3,z,w],extra)
    check_shared_square([4,3,4,3,4,4],[(0,4),(2,4),(0,5),(2,5)])
    check_shared_square([4,4,4,3,3],[(0,4),(3,4)])
    check_shared_square([4,4,4,4,4],[(0,4),(3,4)])
    # Two cubic triangle vertices with adjacent outside neighbors.
    core=[(a,b) for a in (0,1) for b in (2,3)]+[(1,4),(3,4)]
    local=capped_fixture([4,3,4,3,4],core)
    solve(local,stats,"five")
    for j in (0,1,2):
        for high_mates in range(3-j):
            degrees=[4,4,3+(j>=1),3+(j==2),3,3]
            core=[(0,1),(0,2),(0,3),(1,2),(1,3),(0,4),(1,5)]
            for u in (2,3):
                for i in range(degrees[u]-2):
                    core.append((u,len(degrees)))
                    degrees.append(3+(degrees[u]==3 and u-2-j<high_mates))
            for edge in ([None,(4,5)] if j==0 else [None]):
                local=capped_fixture(degrees,core+([edge] if edge else []))
                def inspect_diamond(h,drop):
                    require(measure(local,weight5)-measure(h,weight5)>=drop,"diamond charge")
                    return solve(h,stats,"five")
                def lift_diamond(h,witness):
                    require(len(witness)==len(oracle(h)) and all(witness.isdisjoint(h[u]) for u in witness),
                            "diamond optimum")
                label,witness=diamond_step(local,without,measure,inspect_diamond,lift_diamond,True)
                require(label==("four diamond token" if edge else "four diamond"),"diamond fixture")
                lift_diamond(local,witness)
                stats[label]+=1
                solve(local,stats,"five")
    for count in range(5):
        core=list(combinations(range(4),2))+[(i,i+4) for i in range(4)]
        degrees=[4]*4+[3+(u>=count) for u in range(4)]
        if count==4:
            pairs=[(8,9),(8,10),(9,10),(8,11)]
            core.extend((4+i,z) for i,pair in enumerate(pairs) for z in pair)
            degrees.extend([3,3,3,3])
        local=capped_fixture(degrees,core)
        found=False
        for pivot in range(count or 4):
            take={pivot}|(set(range(4,8))-{4+pivot})
            inc=without(local,take.union(*(local[z] for z in take)))
            out,history=normalize(without(local,{pivot}),without,measure,True)
            mass=sum(dynamic_mass(measure(local,weight5)-measure(h,weight5)) for h in (out,inc))
            if mass<=10**16:
                found=True
                require(len(oracle(local))==max(len(oracle(out))+len(history),len(oracle(inc))+len(take)),
                        "four-clique optimum")
                break
        require(found,"four-clique branch")
        solve(local,stats,"five")
    for k in range(3):
        for j in range(4):
            for triangle in range(2):
                edges=[(0,1),(0,2),(1,2),(0,3),(3,4),(3,5),(3,6)]+([(4,5)] if triangle else [])
                degrees=[3,3+(k>=1),3+(k==2),4]+[3+(i<j) for i in range(3)]
                local=capped_fixture(degrees,edges)
                first=without(local,local[0]|{0})
                second=without(local,local[3]|{3})
                s,h=weight5(3),weight5(4)
                delta=h-s
                a=3*s+h+(5+2*k)*delta+(3-j)*(s-delta)
                b=h+4*s+(8+2*j-2*triangle)*delta+(2-k)*(s-delta)
                require(measure(local,weight5)-measure(first,weight5)>=a and
                        measure(local,weight5)-measure(second,weight5)>=b,"mixed funnel fixture drops")
                require(len(oracle(local))==1+max(len(oracle(first)),len(oracle(second))),
                        "mixed funnel optimum")
    local=capped_fixture([3,4,4,3,3,3],[(0,1),(0,2),(1,2),(0,3),(3,4),(3,5)])
    solve(local,stats,"five")
    for incompatible in (False,True):
        core=[(0,i) for i in (1,2,3,4)]+[(1,2),(1,5),(2,6)]
        if incompatible:
            core.append((5,6))
        local=capped_fixture([4,3,3,4,4,3,3],core)
        def checked_closure(h,drop):
            require(measure(local,weight5)-measure(h,weight5)>=drop,"low triangle closure drop")
            return solve(h,stats,"five")
        name,witness=low_triangle_closure(local,without,measure,checked_closure)
        require(name=="four triangle closure"+(" deletion" if incompatible else "") and
                len(witness)==len(oracle(local)) and all(witness.isdisjoint(local[u]) for u in witness),
                "low triangle closure optimum")
        stats[name]+=1
        solve(local,stats,"five")

    for k in (1,2):
        for cubic_ends in (0,1,2):
            owners=[u for j in range(3) for u in range(1,5) if j<3-(u in (1,2) or u>=5-k)]
            n=len(owners)
            start=5+n
            edges=[(0,u) for u in range(1,5)]+[(1,2)]
            edges += [(u,5+i) for i,u in enumerate(owners)]
            first_low=5-k
            low_ends=[i for i,u in enumerate(owners) if u==first_low][:cubic_ends]
            for i in range(n):
                edges += [(5+i,start+i),(5+i,start+n+i)]
                if i not in low_ends:
                    edges.append((5+i,start+(i+1)%n))
            edges += [(start+i,start+(i+1)%(2*n)) for i in range(2*n)]
            local=graph(range(start+2*n),edges)
            original=measure(local,weight5)
            out,_=normalize(without(local,{0}),without,measure,True,preferred=range(first_low,5))
            inc=without(local,{0,1,2,3,4})
            mass=dynamic_mass(original-measure(inc,weight5))
            if cubic_ends:
                mass+=dynamic_mass(original-measure(out,weight5))
            else:
                require(len(out[first_low])==6,"high triangle boundary token")
                mass+=sum(dynamic_mass(original-measure(without(out,gone),weight5))
                          for gone in ({first_low},out[first_low]|{first_low}))
            require(mass<=10**16,"high triangle boundary instance")
            solve(local,stats,"five")
    for k in range(5):
        owners = [u for j in range(3) for u in range(1,5) if j<3-(u<=k)]
        ring = range(len(owners))
        edges = [(0,u) for u in range(1,5)]+[(u,5+i) for i,u in enumerate(owners)]
        edges += [(5+i,5+(i+1)%len(ring)) for i in ring]
        edges += [(5+i,5+i+len(ring)//2) for i in range(1,len(ring)//2)]
        local = graph(range(5+len(ring)),edges)
        def inspect_child(h,drop):
            require(measure(local,weight5)-measure(h,weight5)>=drop,"four sparse child drop")
            return solve(h,stats,"five")
        def inspect_lift(h,witness):
            require(len(witness)==len(oracle(h)) and all(witness.isdisjoint(h[u]) for u in witness),
                    "four sparse lifted optimum")
        name,witness = sparse_four(local,without,measure,inspect_child,inspect_lift,True)
        require(name=="four distinct exterior","four sparse profile")
        inspect_lift(local,witness)
        solve(local,stats,"five")
    # Four root triangles linked to three degree-four hubs. The neighborhoods
    # of their triangle edges have a cross edge between their two star cliques.
    root_edges = [(3*i+j,3*i+k) for i in range(4) for j,k in combinations(range(3),2)]
    root_edges += [(3*i+j,12+j) for i in range(4) for j in range(3)]
    solve(graph(range(24),((i,j) for i,j in combinations(range(24),2)
                           if set(root_edges[i])&set(root_edges[j]))),stats,"five")
    for n in (5,10,17):
        edges = [(i,(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]
        edges += [(n+i,n+(i+2)%n) for i in range(n)]
        petersen = graph(range(2*n),edges)
        case,pivot = cubic_pivot(petersen)
        if n==17:
            require(case=="branch","cubic test pivot")
            out = without(petersen,{pivot})
            inc = without(petersen,petersen[pivot]|{pivot})
            require(odd_low_path(out) and odd_low_path(inc),"both cubic children fine")
            excess = lambda h: sum(max(0,len(row)-2) for row in h.values())
            require((excess(petersen)-excess(out),excess(petersen)-excess(inc))==(4,10),
                    "cubic bottleneck drops")
            require(len(oracle(petersen))==max(len(oracle(out)),1+len(oracle(inc))),
                    "cubic bottleneck optimum")
        else:
            require(case=="bounded","bounded cubic predicate")
        solve(petersen,stats,"five")
        if n==5:
            old_neighbors=sorted(petersen[0])
            truncated=without(petersen,{0})
            for i,u in enumerate(old_neighbors):
                truncated[10+i] = {10+(i+1)%3,10+(i+2)%3,u}
                truncated[u].add(10+i)
            solve(truncated,stats,"five")
    # Isolate the confining-set reserve from earlier separator and dominance
    # priorities. The two forced cubic vertices have just one outside support.
    edges = [(0,i) for i in range(1,6)]+list(combinations(range(1,5),2))
    edges += [(1,6),(2,6),(3,7),(4,7),(6,8),(7,8),(8,9),(5,17),(5,25)]
    edges += [(a,b) for start in (9,17,25) for a in range(start,start+4)
              for b in range(start+4,start+8)]
    probe = graph(range(33),edges)
    def checked_child(h,drop):
        require(measure(probe,weight5)-measure(h,weight5)>=drop,"closure probe drop")
        return solve(h,stats,"five")
    def checked_lift(h,witness):
        require(len(witness)==len(oracle(h)) and
                all(witness.isdisjoint(h[x]) for x in witness),"closure probe witness")
    name,witness = confined_branch(probe,without,measure,checked_child,checked_lift,True)
    require(name=="five closure shift","closure probe dispatch")
    checked_lift(probe,witness)
    stats[name]+=1
    # Line graph of K5,5 (two disjoint 4-cliques per open neighborhood).
    solve(graph(range(25), ((i,j) for i,j in combinations(range(25), 2)
                             if i//5 == j//5 or i%5 == j%5)), stats)
    residues = {i*i % 17 for i in range(1, 17)}
    solve(graph(range(17), ((i,j) for i,j in combinations(range(17), 2)
                             if (i-j) % 17 in residues)), stats)
    # Eight-regular complete multipartite graphs yield sharp common-neighbor counts.
    for width in (2, 4):
        vertices = range(8+width)
        solve(graph(vertices, ((i,j) for i,j in combinations(vertices,2)
                               if i//width != j//width)), stats)
    # The length-two path joins vertices with disjoint neighborhoods. Folding
    # its center creates a high-degree vertex inside the weighted phase.
    blocks = [(x+16*b,y+16*b) for b in range(2) for x in range(8) for y in range(8,16)]
    blocks = [e for e in blocks if e not in ((0,8),(16,24))]
    solve(graph(range(33), blocks + [(0,32),(16,32)]), stats)
    # Line graph of K4,5, whose neighborhood at every vertex is K3 plus K4.
    solve(graph(range(20), ((i,j) for i,j in combinations(range(20),2)
                              if i//5==j//5 or i%5==j%5)),stats)
    # Plant a K5 above a K5,5. The selected private vertices lie in the
    # same bipartition class, so the short-edge join creates degree seven.
    base_edges=list(combinations(range(5),2))+[(x,y) for x in range(5,10) for y in range(10,15)]
    for count in (1,2):
        arms=[0,0]+[1]*count+[2,2,3,3,4,4]
        solve(graph(range(15),base_edges+[(v,5+i) for i,v in enumerate(arms)]),stats)
    # Tight (4,6,6,6,6,6) neighborhood, all sixteen exterior incidences distinct.
    ext=[1]+[v for v in range(2,7) for _ in range(3)]
    edges=[(0,v) for v in range(1,7)]+[(v,1+v%6) for v in range(1,7)]
    edges += [(v,7+i) for i,v in enumerate(ext)]
    edges += [(7+i,15+(i+j)%8) for i in range(8) for j in range(5)]
    solve(graph(range(23),edges),stats)
    blocks=[(x+12*b,y+12*b) for b in range(2) for x in range(6) for y in range(6,12)]
    blocks=[e for e in blocks if e not in ((0,6),(12,18))]
    solve(graph(range(25),blocks+[(0,24),(12,24)]),stats,"six")
    for n in range(6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            edges={i:e for i,e in enumerate(pairs) if mask>>i&1}
            witness=matching_witness(n,edges)
            conflict=graph(edges,((i,j) for i,j in combinations(edges,2)
                                   if set(edges[i])&set(edges[j])))
            require(len(witness)==len(oracle(conflict)) and
                    all(witness.isdisjoint(conflict[i]) for i in witness),"matching audit")
            blossom = maximum_matching(n,edges)
            require(len(witness)==len(blossom) and
                    all(blossom.isdisjoint(conflict[i]) for i in blossom),"contraction audit")
    matching_rng = Random(18211)
    for n in (6,7,8,9,10,12):
        pairs = list(combinations(range(n),2))
        masks = range(1<<len(pairs)) if n==6 else (matching_rng.getrandbits(len(pairs)) for _ in range(800))
        for mask in masks:
            edges = {i:e for i,e in enumerate(pairs) if mask>>i&1}
            adj = graph(range(n),edges.values())
            @lru_cache(maxsize=None)
            def optimum(pool):
                if not pool:
                    return 0
                u = (pool & -pool).bit_length()-1
                rest = pool^(1<<u)
                return max([optimum(rest)]+[1+optimum(rest^(1<<v)) for v in adj[u] if rest>>v&1])
            answer = maximum_matching(n,edges)
            require(len(answer)==optimum((1<<n)-1) and
                    len({v for k in answer for v in edges[k]})==2*len(answer),"matching optimum")
    print("Odd-cycle contraction matched independent optima on all 32768 labeled order-six roots and 4000 seeded larger roots.")
    required = {"empty","outer branch","weighted high 8","enter weighted","test leaf branch",
                "isolated","leaf","simplicial pair","fold","components","dominance",
                "degree seven handoff","enter regular","mixed eight","bounded regular terminal",
                "degree six handoff","line seven","boundary seven","forced seven",
                "unconfined seven","weighted high 7",
                "six edge 5/3","six edge 6/3","six edge 6/4","six twins","line six",
                "six high","six high removable","six high reserved","boundary six","forced six",
                "degree five handoff","five cut merged pair","five cut boundary","five large cut",
                "five common pair","five vertex","five extended vertex","five unconfined",
                "five folded twins","five adjacent twin neighbors","five short funnel",
                "five good funnel","five cubic neighbor","five cubic neighbor shift",
                "five closure","five closure shift","five closure deletion",
                "line five","five general line graph","five bipartite","five cubic tree","cubic edge outside hexagons",
                "cubic hexagon overlaps","cubic far from pentagons","cubic pentagon edge","cubic cycle diagram",
                "cubic pentagon exchange","cubic hexagon exchange",
                "five triangle line graph",
                "bounded pentagonal cubic",
                "four triangle exchange","four closure","four closure deletion",
                "four distinct exterior",
                "four square","four triangle-free common pair","four common pair",
                "four weighted funnel",
                "four triangle deletion",
                "four diamond","four diamond token",
                "four triangle closure","four triangle closure deletion",
                "cubic square fold","cubic triangle funnel",
                "five two levels","bounded five terminal",
                *(f"short 8/{k}" for k in (4,5,6)), *(f"short 7/{k}" for k in (4,5)),
                *(f"regular {r}" for r in range(5))}
    require(required <= stats.keys(), ("uncovered rules", sorted(required-stats.keys())))
    print("2400 seeded general inputs, 1200 seeded lower-layer inputs, 400 regular inputs and structured inputs passed. Per-rule counts:")
    print(dict(sorted(stats.items())))
