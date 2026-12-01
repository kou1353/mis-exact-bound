"""Degree-six weights, local branching, and the 4-regular line-graph terminal."""
from itertools import combinations_with_replacement
from published_audit import PUBLISHED, root_interval
from verify_bounds import SCALE, UNIT, power, require

W6 = PUBLISHED[6][0]
G6 = UNIT-W6[5]
SHIFT = 10647


def wt6(i):
    return W6[i] if i<=6 else UNIT+(i-6)*G6


def dw6(i):
    return wt6(i)-wt6(i-1)


def vertex6(d,t,extra):
    return wt6(d)+sum(map(dw6,t)), wt6(d)+sum(map(wt6,t))+extra


def need(t):
    six = t.count(6)
    if six == 6:
        return 22
    if six == 5 and min(t) in (4,5):
        return 18 if min(t)==4 else 19
    if six == 4 and t.count(5)==2:
        return 17
    floor = sum(3 if i==6 else 2 if i==5 else 1 for i in t)
    return floor+(sum(i-1 for i in t)-floor)%2


def edge6(d,k,common,left,right):
    m,n = 5-k,d-1-k
    a = UNIT+wt6(d)+sum(wt6(i)-wt6(i-2)+(W6[3] if i==3 else 0) for i in common)
    a += sum(map(dw6,left))+sum(map(dw6,right))
    b = UNIT+wt6(d)+sum(wt6(i)+G6*max(1,i-k-1,2 if k==3 and
                            (i==6 or (d==6 and i==5)) else 0) for i in common)
    b -= sum(wt6(i+n-1)-wt6(i) for i in left)+sum(wt6(i+m-1)-wt6(i) for i in right)
    shift = SHIFT if k==3 and all(i==6 for i in (*common,*left,*right)) else 0
    return a,b,shift


def short_pair(g,deg):
    # A 6/6 pair with four common neighbors takes precedence over a 6/5
    # pair with three. Both precede a 6/6 pair with three common neighbors.
    options = []
    for x in g:
        if deg[x]!=6:
            continue
        for y in g[x]:
            if deg[y]<5 or (deg[y]==6 and y<x):
                continue
            k=len(g[x]&g[y])
            if k>=3:
                require(k<=deg[y]-2,"six dominated")
                priority = 0 if k==4 else 1 if deg[y]==5 else 2
                options.append((priority,x,y))
    return min(options)[1:] if options else None


def line_root(g, block_size=3):
    """Recover a simple root when every open neighborhood is two disjoint cliques."""
    labels = {}
    edges = {}
    for v,neigh in g.items():
        if not neigh or (block_size is not None and len(neigh)!=2*block_size):
            return None
        x=min(neigh)
        side={x}|(neigh & g[x])
        other=neigh-side
        if not other or (block_size is not None and len(side)!=block_size) or any(g[y]&side for y in other):
            return None
        pair=[]
        for s in (side,other):
            if any(not (s-{y} <= g[y]) for y in s):
                return None
            block=frozenset(s|{v})
            pair.append(labels.setdefault(block,len(labels)))
        edges[v]=tuple(pair)
    return len(labels),edges


def matching_number(order,edges):
    """Inclusion-exclusion over fixed vertex pairs; polynomial working space."""
    pairs=(order+1)//2
    adj=[set() for _ in range(2*pairs)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    counts=[0]*(pairs+1)
    for mask in range(1,1<<pairs):
        allowed=[i for i in range(2*pairs) if mask>>(i//2)&1]
        path=[0]*(pairs+1)
        cycle=[0]*(pairs+1)
        # State is the entry endpoint of the final visited fixed pair.
        for start in allowed:
            ways={start:1}
            for length in range(1,pairs+1):
                path[length]+=sum(ways.values())
                cycle[length]+=sum(n for u,n in ways.items() if start in adj[u^1])
                following={}
                for u,n in ways.items():
                    for v in adj[u^1]:
                        if mask>>(v//2)&1:
                            following[v]=following.get(v,0)+n
                ways=following
        # Count ordered sequences of path/cycle words by visits and edges.
        dp=[[0]*(pairs+1) for _ in range(pairs+1)]
        dp[0][0]=1
        for used in range(pairs):
            for selected in range(used+1):
                count=dp[used][selected]
                if count:
                    for size in range(1,pairs-used+1):
                        dp[used+size][selected+size-1]+=count*path[size]
                        dp[used+size][selected+size]+=count*cycle[size]
        sign=(-1)**(pairs-mask.bit_count())
        for e in range(pairs+1):
            counts[e]+=sign*dp[pairs][e]
    if not pairs:
        return 0
    require(min(counts)>=0 and counts[0]>0,"matching coefficients")
    return max(i for i,n in enumerate(counts) if n)


def matching_witness(order,edges):
    kept=edges.copy()
    optimum=matching_number(order,kept.values())
    for label in edges:
        drop=kept.pop(label)
        if matching_number(order,kept.values())<optimum:
            kept[label]=drop
    require(len(kept)==optimum,"matching self-reduction")
    return set(kept)


def verify_six():
    _,hi=root_interval(118922)
    lo5,_=root_interval(117366)
    require(118922**4 >= 2*UNIT**4 and 2*G6>=SHIFT,"line or shift")
    require(all(wt6(i)>=2*i*G6 for i in range(3,7)) and dw6(5)>=2*G6,"charges six")
    require(all(dw6(i)>=dw6(i+1)>=G6 for i in range(3,7)), "six slopes")
    require(all(wt6(i)+wt6(j)>=wt6(i+j-2) for i in range(2,7) for j in range(2,7)),"six fold")
    require(2*wt6(3)>=12*G6 and wt6(7)>=12*G6 and
            all(wt6(j)+2*(7-j)*G6>=12*G6 for j in range(3,7)), "six high satellite")
    require(all(power(hi,wt6(i),True)<=power(lo5,PUBLISHED[5][0][i],False)
                for i in range(3,6)), "degree five transfer")
    def check(label,rows):
        count,largest=0,0
        for a,b in rows:
            require(min(a,b)>0,label)
            largest=max(largest,power(hi,a,True)+power(hi,b,True))
            count+=1
        require(largest<=SCALE,(label,largest))
        print(f"{label}: {count} rows, max scaled mass {largest}/{SCALE}")
    check("MIS-6 high with shift",((wt6(7)+7*dw6(i)-SHIFT,
              wt6(7)+7*wt6(i)+12*G6-SHIFT) for i in range(3,8)))
    for d,k in ((6,4),(5,3),(6,3)):
        def rows():
            for group in combinations_with_replacement(range(3,7),k):
                for left in combinations_with_replacement(range(3,7),5-k):
                    for right in combinations_with_replacement(range(3,7),d-1-k):
                        a,b,bonus=edge6(d,k,group,left,right)
                        yield a,b+bonus
        check(f"MIS-6 short {d}/{k}",rows())
    check("MIS-6 boundary",(vertex6(6,t,need(t)*G6) for t in
                            combinations_with_replacement(range(3,7),6)))
