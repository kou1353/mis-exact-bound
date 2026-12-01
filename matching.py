"""Polynomial-space deterministic maximum matching by odd-cycle contraction."""

def edge(u,v):
    return (u,v) if u<v else (v,u)


def path_edges(path):
    return {edge(u,v) for u,v in zip(path,path[1:])}


def improve(g, matching):
    """Return a matching larger by one, or None if the current one is maximum."""
    mate = {x:y for u,v in matching for x,y in ((u,v),(v,u))}
    parent = {u:None for u in g if u not in mate}
    even = set(parent)
    queue = sorted(even)

    def to_root(u):
        path = [u]
        while parent[u] is not None:
            u = parent[u]
            path.append(u)
        return path

    while queue:
        x = queue.pop()
        for y in sorted(g[x]):
            if y not in parent:
                z = mate[y]
                parent[y],parent[z] = x,y
                even.add(z)
                queue.append(z)
                continue
            if y not in even:
                continue
            px,py = to_root(x),to_root(y)
            if px[-1] != py[-1]:
                path = list(reversed(px))+py
                return matching ^ path_edges(path)

            ancestors = set(py)
            base = next(v for v in px if v in ancestors)
            cycle = list(reversed(px[:px.index(base)+1])) + py[:py.index(base)]
            blossom = set(cycle)
            # Expose the base by switching the even-length stem; cardinality
            # stays fixed. No edge matching the cycle to its exterior remains.
            switched = matching ^ path_edges(to_root(base))
            token = max(g)+1
            contracted = {u:set() for u in (g.keys()-blossom)|{token}}
            originals = {}
            for u,neighbors in g.items():
                for v in neighbors:
                    if v <= u:
                        continue
                    a = token if u in blossom else u
                    b = token if v in blossom else v
                    if a != b:
                        contracted[a].add(b)
                        contracted[b].add(a)
                        originals.setdefault(edge(a,b),(u,v))
            outside = {e for e in switched if e[0] not in blossom and e[1] not in blossom}
            improved = improve(contracted,outside)
            if improved is None:
                return None
            lifted = {originals[e] for e in improved}
            exposed = next((u for e in lifted for u in e if u in blossom),base)
            index = cycle.index(exposed)
            chain = cycle[index+1:]+cycle[:index]
            lifted.update(edge(u,v) for u,v in zip(chain[::2],chain[1::2]))
            return lifted
    return None


def maximum_matching(order, edge_labels):
    """Return original edge labels of a maximum matching in a simple graph."""
    g = {u:set() for u in range(order)}
    labels = {}
    for label,(u,v) in edge_labels.items():
        g[u].add(v)
        g[v].add(u)
        labels[edge(u,v)] = label
    matching = set()
    while True:
        following = improve(g,matching)
        if following is None:
            return {labels[e] for e in matching}
        matching = following
