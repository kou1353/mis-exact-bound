"""Exhaustive local geometry for cubic graphs of girth five."""
from itertools import combinations, product

from pentagon import EASY,HH2,HH3,PH2,check_diagram,diagram_graph,embeddings
from verify_bounds import require


PS = "abcdea baegihfb"
PPP = "abcdea edfghe hgijkh"


def short_cycles(g, length):
    result = set()
    for start in g:
        def visit(path):
            if len(path)==length:
                if start in g[path[-1]]:
                    result.add(frozenset(frozenset((u,v)) for u,v in zip(path,path[1:]+[start])))
                return
            for z in g[path[-1]]-set(path):
                if z>start:
                    visit(path+[z])
        visit([start])
    return result


def admissible(g, exclude_ps=False):
    if any(u in row or len(row)>3 for u,row in g.items()):
        return False
    if any(short_cycles(g,k) for k in (3,4)):
        return False
    if any(p&h for p in short_cycles(g,5) for h in short_cycles(g,6)):
        return False
    if exclude_ps:
        for p in short_cycles(g,5):
            for heptagon in short_cycles(g,7):
                common = p&heptagon
                if len(common)==2 and len(set().union(*common))==3:
                    return False
    return True


def identify(g, names):
    folded = {names.get(u,u):set() for u in g}
    for u,row in g.items():
        folded[names.get(u,u)].update(names.get(z,z) for z in row)
    return folded


def check_induced(g, exclude_ps=False):
    require(admissible(g,exclude_ps),"inconsistent cycle skeleton")
    for u,v in combinations(g,2):
        if v in g[u] or max(len(g[u]),len(g[v]))==3:
            continue
        g[u].add(v)
        g[v].add(u)
        require(not admissible(g,exclude_ps),"unexpected feasible chord")
        g[u].remove(v)
        g[v].remove(u)


def check_radius(walks, forced, threshold, merged_pair=None, valid=admissible,
                 absent=(), exception=None):
    g = diagram_graph(walks)
    s = set(forced)
    outcomes = [0,0]
    def visit():
        neighbors = s.union(*(g[x] for x in s))
        ball = neighbors.union(*(g[x] for x in neighbors))
        if len(ball)>=threshold:
            outcomes[0]+=1
            return
        pending = [x for x in neighbors if len(g[x])<3]
        if not pending:
            allowed = (merged_pair is not None and g[merged_pair[0]]&g[merged_pair[1]]) or (
                exception is not None and exception(g))
            require(allowed,
                    ("pentagon radius",walks,forced,len(ball)))
            outcomes[1]+=1
            return
        u = min(pending,key=lambda x:(x not in s,-len(g[x]),x))
        fresh = "#"+str(len(g))
        for v in list(g)+[fresh]:
            if v==fresh:
                g[v]=set()
            if u!=v and v not in g[u] and len(g[v])<3 and tuple(sorted((u,v))) not in absent:
                g[u].add(v)
                g[v].add(u)
                if valid(g):
                    visit()
                g[u].remove(v)
                g[v].remove(u)
            if v==fresh:
                del g[v]
    visit()
    return tuple(outcomes)


DOUBLE = "abcdea abfgea"
DOUBLE_PORTS = DOUBLE+" fp cq gr ds at"
SPECIAL = DOUBLE_PORTS+" pu us pv vw ws"
SINGLE = "abcdea cfhigdc"
SINGLE_PORTS = SINGLE+" ap bq fr hs it gu ev"
EASY_CORES = tuple(map(diagram_graph,(PH2,HH3,HH2)))
DOUBLE_CORE = diagram_graph(DOUBLE)


def contains(g, pattern):
    return len(g)>=len(pattern) and next(embeddings(g,pattern,induced=False),None) is not None


def girth_five(g):
    return (all(len(row)<=3 and u not in row for u,row in g.items())
            and not short_cycles(g,3) and not short_cycles(g,4))


def before_double(g):
    return girth_five(g) and not any(contains(g,core) for core in EASY_CORES)


def before_single(g):
    return before_double(g) and not contains(g,DOUBLE_CORE)


def extensions_on_labels(g,valid,pairs=None):
    """Complete every possible induced graph on the existing distinct labels."""
    if pairs is None:
        pairs = [(u,v) for u,v in combinations(g,2) if v not in g[u] and max(len(g[u]),len(g[v]))<3]
    def visit(i):
        if i==len(pairs):
            yield {u:row.copy() for u,row in g.items()}
            return
        yield from visit(i+1)
        u,v=pairs[i]
        if max(len(g[u]),len(g[v]))<3:
            g[u].add(v)
            g[v].add(u)
            if valid(g):
                yield from visit(i+1)
            g[u].remove(v)
            g[v].remove(u)
    yield from visit(0)


def complete_ports(walks, assignments, valid):
    """Expose every unused incidence of an old vertex, allowing identifications."""
    g=diagram_graph(walks)
    def visit(i):
        if i==len(assignments):
            yield from extensions_on_labels(g,valid)
            return
        u,fresh=assignments[i]
        if len(g[u])==3:
            yield from visit(i+1)
            return
        for v in list(g)+[fresh]:
            if v==fresh:
                g[v]=set()
            if v!=u and v not in g[u] and len(g[v])<3:
                g[u].add(v)
                g[v].add(u)
                if valid(g):
                    yield from visit(i+1)
                g[u].remove(v)
                g[v].remove(u)
            if v==fresh:
                del g[v]
    yield from visit(0)


def port_graph_agrees(host, required):
    return required.keys()<=host.keys() and all(host[u]&required.keys()==row for u,row in required.items())


def special_overlap(g):
    old=set("abcdefgpqrst")
    return any(len({u,v,w}-old)==3 and w in g[v]
               for u in g["p"]&g["s"] for v in g["p"]-{"f",u} for w in g["s"]-{"d",u})


def audit_intersections():
    easy_variants = []
    for walks,alts in EASY:
        core=diagram_graph(walks)
        variants=list(extensions_on_labels(core,girth_five))
        for h in variants:
            chords=[u+v for u,v in combinations(h,2) if v in h[u] and v not in core[u]]
            check_diagram(" ".join([walks,*chords]),alts)
        easy_variants.append(len(variants))
    # Orient one common edge of a pentagon and hexagon as ab in both cycles.
    union0=diagram_graph("abcdea abijkla")
    types=[0,0,0]
    for images in product(*[("c","d","e",u) for u in "ijkl"]):
        if len(set(images))<4:
            continue
        g=identify(union0,dict(zip("ijkl",images)))
        if not girth_five(g):
            continue
        if any(contains(g,core) for core in EASY_CORES):
            types[0]+=1
        elif contains(g,DOUBLE_CORE):
            types[1]+=1
        else:
            require(contains(g,diagram_graph(SINGLE)),"uncovered intersecting cycles")
            types[2]+=1
    require(types==[2,3,1] and easy_variants==[1,1,2],"intersection classes")
    doubles=0
    for g in complete_ports(DOUBLE,list(zip("fcgda","pqrst")),before_double):
        required=diagram_graph(DOUBLE_PORTS)
        require(g.keys()==required.keys() and all(required[u]<=g[u] for u in g),"double-pentagon ports")
        extras={frozenset((u,v)) for u in g for v in g[u]-required[u]}
        require(extras<={frozenset("rt"),frozenset("st")} or
                extras<={frozenset("pt"),frozenset("qt")},"double-pentagon orientation")
        doubles+=1
    singles=0
    for g in complete_ports(SINGLE,list(zip("abfhige","pqrstuv")),before_single):
        required=diagram_graph(SINGLE_PORTS)
        require(g.keys()==required.keys() and all(required[u]<=g[u] for u in g),"pentagon-hexagon ports")
        require(port_graph_agrees(g,diagram_graph(SINGLE+" ap fr gu")),"pentagon-hexagon witness core")
        singles+=1
    require((doubles,singles)==(7,45),"port variant count")
    special_core=diagram_graph(DOUBLE+" fp ds cq pu sw pv vw us")
    with_edge=diagram_graph(DOUBLE+" fp ds cq pu sw pv vw us wq")
    chord_states=set()
    for g in extensions_on_labels(diagram_graph(SPECIAL),before_double):
        chord_states.add("q" in g["w"])
        require(port_graph_agrees(g,with_edge if "q" in g["w"] else special_core),"special induced diagram")
    require(chord_states=={True,False},"special port chord alternatives")
    rows=[check_radius(DOUBLE_PORTS,"bdg",15,valid=before_double,absent=(("r","t"),("s","t"))),
          check_radius(DOUBLE_PORTS,"ps",15,valid=before_double,exception=special_overlap),
          check_radius(SPECIAL,"bp",15,valid=before_double,absent=(("q","w"),)),
          check_radius(SPECIAL,"cs",15,valid=before_double,absent=(("q","w"),)),
          check_radius(SINGLE_PORTS,"cgh",15,valid=before_single),
          check_radius(SINGLE_PORTS,"pru",15,valid=before_single)]
    require(all(a for a,b in rows) and [i for i,(_,b) in enumerate(rows) if b]==[1],"intersection radii")
    print(f"Intersecting pentagons and hexagons: orientations {types}, easy induced variants {easy_variants}, "
          f"port completions {doubles} and {singles}, six radius checks {rows}.")


def audit_geometry():
    check_induced(diagram_graph(PS))
    check_induced(diagram_graph(PS+" iud"))
    base = diagram_graph(PPP)
    for images in product(*[("a","b","c",u) for u in "ijk"]):
        if len(set(images))<3:
            continue
        fused = identify(base,dict(zip("ijk",images)))
        require(admissible(fused,True)==(images==tuple("ijk")),"three-pentagon intersections")
    check_induced(base,True)
    with_q = diagram_graph(PPP+" bq")
    for u in base.keys()-base["b"]-{"b"}:
        require(not admissible(identify(with_q,{"q":u}),True),"port of b outside core")
    check_induced(with_q,True)
    check_induced(diagram_graph(PPP+" apk"),True)
    cases = ((PS,"ei",15,"id"),(PS+" iud","bh",15,None),(PS+" iud","acgu",17,None),
             (PPP+" bq","ek",15,"ak"),(PPP+" bq","gq",15,None),
             (PPP+" apk","bi",15,None),(PPP+" apk","cfh",17,None))
    summary = [check_radius(*case) for case in cases]
    require(all(a for a,b in summary) and [i for i,(_,b) in enumerate(summary) if b]==[0,3],
            "two exceptional port identifications")
    print(f"Pentagons disjoint from hexagons: seven radius checks passed; terminal counts (adequate, exceptional) {summary}.")
    audit_intersections()
