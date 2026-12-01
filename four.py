"""Square and common-neighbor branches under the degree-five measure."""
from itertools import combinations

from five import W5, confining_set, dynamic_mass, normalize, restore, weight5
from verify_bounds import SCALE


def low_triangle_closure(g,without,measure,child):
    """At a quartic vertex on a triangle with two cubic vertices, extend the include case."""
    original=measure(g,weight5)
    for v,neighbors in g.items():
        if len(neighbors)!=4:
            continue
        low={u for u in neighbors if len(g[u])==3}
        if not any(g[u]&low for u in low):
            continue
        take,gone=confining_set(g,v)
        a=W5[4]+len(low)*W5[3]+(4-len(low))*(W5[4]-W5[3])
        if take is None:
            return "four triangle closure deletion",child(without(g,{v}),a)
        inc=without(g,gone)
        b=original-measure(inc,weight5)
        if dynamic_mass(a)+dynamic_mass(b)<=SCALE:
            omit=child(without(g,{v}),a)
            return "four triangle closure",max((omit,take|child(inc,b)),key=len)
    return None


def square_drop(removed_high, kept_high):
    s,h = W5[3:5]
    delta = h-s
    exchange = s-delta
    gain = 2*h-W5[6]
    return (4*s+(removed_high+kept_high)*delta+(2+removed_high)*delta
            +(2-kept_high)*s+kept_high*gain+(2*exchange if kept_high<2 else 0))


def triple_drops(d,k,high):
    s,h = W5[3:5]
    delta = h-s
    total = h+W5[d]+k*s+high*delta
    incidence = (k+high)*(s//3) if high else k*delta
    return (total+(4+d-2*k)*delta+(k-high)*s,
            total+(s if k==3 else 0)+incidence)


def general_triple_drops(d,k,high):
    s,h=W5[3:5]
    delta=h-s
    low=k-high
    total=h+W5[d]+k*s+high*delta
    private=4+d-2*k
    overlap=min(private,low) if d==4 else 0
    extra=(s-delta if high==2 else delta if high==3 else 0) if d==3 else 0
    return (total+low*s+(private-overlap)*delta,
            total+private*s+(low-overlap)*delta+extra)


def square_branch(g, left, right, without, measure, child, check_lift, audit):
    """Try the two normalized children of an induced square and test their combined cost."""
    for low,high in ((left,right),(right,left)):
        if not (all(len(g[u])==3 for u in low) and all(len(g[u])==4 for u in high)):
            continue
        mates=set().union(*(g[u]-high for u in low))
        if len(mates)!=2 or not all(g[u]&high for u in mates):
            continue
        s,h=W5[3:5]
        free={u for u in high if g[u].isdisjoint(mates)}
        first=without(g,low|high|mates)
        total=2*(s+h)
        if not free or any(g[u]&mates for u in mates):
            return low|child(first,total+2*s)
        chosen=free|mates
        second=without(g,chosen.union(*(g[u] for u in chosen)))
        return max((low|child(first,total+2*h),chosen|child(second,total+4*s)),key=len)
    original=measure(g,weight5)
    def plan(deleted, kept):
        forced = {u for u in kept if len(g[u])==3}
        mates = set().union(*(g[u]-deleted for u in forced))
        high = kept-forced
        graph = without(g,deleted|forced|mates)
        graph,history = normalize(graph,without,measure,audit,preferred=sorted(high))
        return graph,history,original-measure(graph,weight5),forced,deleted
    plans=[plan(left,right),plan(right,left)]
    if sum(dynamic_mass(drop) for _,_,drop,_,_ in plans)>SCALE:
        return None
    def exclude(graph,history,drop,forced,deleted):
        answer = forced|restore(child(graph,drop),history,check_lift)
        if audit:
            check_lift(without(g,deleted),answer)
        return answer
    return max((exclude(*step) for step in plans),key=len)


def square_or_common_pair(g, without, measure, child, check_lift, audit):
    triangular={v for v,neighbors in g.items() if any(neighbors&g[u] for u in neighbors)}
    squares=[]
    for v,t in combinations(g,2):
        common = g[v]&g[t]
        if len(common)<2 or t in g[v]:
            continue
        for b,d in combinations(common,2):
            if d not in g[b] and min(v,t)<min(b,d) and any(len(g[u])==4 for u in (v,t,b,d)):
                squares.append(({v,t},{b,d}))
        if len(common)==2:
            continue
        if len(g[v])<len(g[t]):
            v,t = t,v
        # Cubic twins are reduced before this rule.
        if len(g[v])<4:
            continue
        pair = {v,t}
        low = {u for u in common if len(g[u])==3}
        mates = set().union(*(g[u]-pair for u in low))
        if len(mates)!=len(low) or common&mates:
            continue
        first=without(g,pair|low|mates)
        second=without(g,pair|g[v]|g[t])
        clean=pair.isdisjoint(triangular)
        bounds=triple_drops if clean else general_triple_drops
        a,b=bounds(len(g[t]),len(common),len(common-low))
        if not clean:
            original=measure(g,weight5)
            if original-measure(first,weight5)<a or original-measure(second,weight5)<b:
                continue
        omit = low|child(first,a)
        take = pair|child(second,b)
        if audit:
            check_lift(without(g,pair),omit)
            check_lift(without(g,common),take)
        label="four triangle-free common pair" if clean else "four common pair"
        return label,max((omit,take),key=len)
    for left,right in squares:
        result=square_branch(g,left,right,without,measure,child,check_lift,audit)
        if result is not None:
            return "four square",result
    return None


def diamond_step(g,without,measure,child,check_lift,audit):
    """Try the two cases of an induced diamond with quartic adjacent centers."""
    original=measure(g,weight5)
    for u,neighbors in g.items():
        if len(neighbors)!=4:
            continue
        for v in neighbors:
            common=neighbors&g[v]
            if v<=u or len(g[v])!=4 or len(common)!=2:
                continue
            x,y=common
            if x in g[y]:
                continue
            p,=neighbors-common-{v}
            q,=g[v]-common-{u}
            centers={u,v}
            core=centers|common
            low={z for z in common if len(g[z])==3}
            mates=set().union(*(g[z]-centers for z in low))
            rim=mates|{p,q}
            if len(low)==2 and len(rim)==4 and any(g[z]&rim for z in rim):
                h=without(g,core)
                h[u]=set(mates)
                for z in mates:
                    h[z].add(u)
                answer=child(h,2*(W5[4]+W5[3]))-{u}
                peripherals={z for z in common if g[z].isdisjoint(answer)}
                available=[peripherals]+[{z} for z in centers if g[z].isdisjoint(answer)]
                return "four diamond token",answer|max(available,key=len)
            first=without(g,centers|low|mates)
            first,history=normalize(first,without,measure,audit,preferred=sorted(common-low))
            second=without(g,core)
            second[p].add(q)
            second[q].add(p)
            a,b=(original-measure(h,weight5) for h in (first,second))
            if dynamic_mass(a)+dynamic_mass(b)>SCALE:
                continue
            omit=low|restore(child(first,a),history,check_lift)
            take=child(second,b)
            if audit:
                check_lift(without(g,centers),omit)
            return "four diamond",max((omit,take|({u} if p not in take else {v})),key=len)
    return None
