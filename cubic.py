"""The cubic bottleneck step for a connected cubic graph of girth at least five."""
from itertools import combinations


def short_rings(g):
    """Enumerate each induced pentagon or hexagon once in a graph with integer labels."""
    for start in g:
        def visit(path):
            last = path[-1]
            if len(path)>2 and start in g[last]:
                if len(path)>=5 and path[1]<last:
                    yield path
                return
            if len(path)==6:
                return
            for u in sorted(g[last]):
                if u<=start or u in path or g[u].intersection(path[1:-1]):
                    continue
                yield from visit(path+(u,))
        yield from visit((start,))


def cubic_pivot(g):
    """Return None outside the case, or a bounded terminal / a fine-child pivot."""
    if not g or any(len(row)!=3 for row in g.values()):
        return None
    missing = None
    for v,neighbors in g.items():
        for x,y in combinations(neighbors,2):
            if y in g[x] or (g[x]&g[y])!={v}:
                return None
            if missing is None and not any((g[u]&g[y])-{v} for u in g[x]-{v}):
                missing = v
    return ("bounded",None) if missing is None else ("branch",missing)


def odd_low_path(h):
    """Find an odd component in the graph induced by degree-two vertices."""
    unseen={u for u in h if len(h[u])==2}
    while unseen:
        start=min(unseen)
        frontier=[start]
        component={start}
        unseen.remove(start)
        while frontier:
            following=h[frontier.pop()]&unseen
            unseen.difference_update(following)
            frontier.extend(following)
            component.update(following)
        if len(component)%2 and any(len(h[x]&component)<2 for x in component):
            return component
    return set()


def edge_outside_hexagons(g):
    """Given a cubic graph without triangles or squares, select an edge outside all hexagons."""
    covered = set()
    for ring in short_rings(g):
        if len(ring)==5:
            return None
        covered.update(frozenset((ring[i-1],u)) for i,u in enumerate(ring))
    return next(((v,x) for v in g for x in sorted(g[v]) if frozenset((v,x)) not in covered),None)


def near_pentagons(g):
    """Vertices at distance at most two from a pentagon in this cubic graph."""
    region = {u for ring in short_rings(g) if len(ring)==5 for u in ring}
    for _ in range(2):
        region |= set().union(*(g[u] for u in region))
    return region


def compress_centers(g, centers):
    """Compress independent degree-two centers by components of their subdivided edges."""
    centers = set(centers)
    endpoints = set().union(*(g[z] for z in centers))
    if centers & endpoints or any(len(g[z])!=2 for z in centers):
        raise ValueError("expected independent degree-two centers")
    groups = []
    pending = centers.copy()
    mapping = {u:u for u in g.keys()-centers-endpoints}
    while pending:
        picked = {min(pending)}
        ends = set()
        frontier = list(picked)
        while frontier:
            z = frontier.pop()
            for u in g[z]-ends:
                ends.add(u)
                more = (g[u]&centers)-picked
                picked.update(more)
                frontier.extend(more)
        pending.difference_update(picked)
        can_use_all = len(ends)==len(picked)+1 and all(g[u].isdisjoint(ends) for u in ends)
        token = min(picked) if can_use_all else None
        if token is not None:
            mapping.update((u,token) for u in ends)
        groups.append((token,picked,ends))
    h = {u:set() for u in mapping.values()}
    for u,image in mapping.items():
        h[image].update(mapping[v] for v in g[u] if v in mapping and mapping[v]!=image)
    return h,groups


def expand_centers(witness, groups):
    result = witness.copy()
    for token,centers,ends in groups:
        if token is not None and token in witness:
            result.remove(token)
            result.update(ends)
        else:
            result.update(centers)
    return result
