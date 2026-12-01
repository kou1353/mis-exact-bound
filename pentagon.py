"""Issac--Jaiswal cycle exchanges checked against an arbitrary exterior."""
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import re

from cubic import compress_centers, expand_centers
from five import W5, dynamic_mass, normalize, restore, weight5
from verify_bounds import SCALE, require


# A word denotes a walk; consecutive letters specify its edges. The solver
# checks the induced pattern. Outside neighbors are arbitrary subject to degree.
DIAGRAMS = (
    ("pentagon", "abcdea", "ac ad bd be ce"),
    ("hexagon", "abcdefa", "ace bdf ad be cf"),
    ("PH2", "abcdea abfghea", "b f"),
    ("PP2", "abcdea abfgea fp ds", "f bdg ps"),
    ("PP2 reflected", "abcdea abfgea gr cq", "g efc qr"),
    ("PP2 special", "abcdea abfgea fp ds cq pu sw pv vw us", "u bp cs"),
    ("PP2 special edge", "abcdea abfgea fp ds cq pu sw pv vw us wq", "f b"),
    ("PH1", "abcdea cfhigdc ap fr gu", "f cgh pru"),
    ("PS2", "abcdea baegihfb", "a ei bh"),
    ("PPP", "abcdea edfghe hgijkh bq", "h ek gq"),
    ("PPP special", "abcdea edfghe hgijkh bq apk", "h ekb gq"),
    ("PS2 shared port", "abcdea baegihfb iud", "i bh acgu"),
    ("PPP shared port", "abcdea edfghe hgijkh apk", "g bi cfh"),
    ("generic pentagon edge", "pqrstp pa qb", "p q rtab"),
)

# These are non-induced skeletons. The two singleton exchanges are
# valid even when additional edges join their unsaturated vertices.
PH2 = "abcdea abfghea"
HH3 = "fabc fedc fghc"
HH2 = "abcdefa bhe cif"
EASY = ((PH2,"b f"),(HH3,"f c"),(HH2+" dg","d g"))
EXTRA_EXCHANGES = (("HH3",HH3,"f c"),("HH2",HH2+" dg","d g"),
                   ("HH2 with chord",HH2+" dg ag","d g"))
AUDITED = DIAGRAMS + EXTRA_EXCHANGES


def diagram_graph(walks):
    g = {v:set() for word in walks.split() for v in word}
    for word in walks.split():
        for u,v in zip(word,word[1:]):
            g[u].add(v)
            g[v].add(u)
    return g


def check_diagram(walks, alternatives):
    g = diagram_graph(walks)
    names = sorted(g)
    bit = {u:1<<i for i,u in enumerate(names)}
    closed = [bit[u]+sum(bit[v] for v in g[u]) for u in names]
    full = (1<<len(names))-1
    ports = [u for u in names if len(g[u])<3]
    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        x = mask&-mask
        return max(alpha(mask-x),1+alpha(mask&~closed[x.bit_length()-1]))
    branches = []
    for word in alternatives.split():
        require(all(g[u].isdisjoint(word) for u in word),"diagram independent branch")
        gone = set(word).union(*(g[u] for u in word))
        branches.append((word,sum(bit[u] for u in names if u not in gone)))
    for mask in range(1<<len(ports)):
        blocked = {u for i,u in enumerate(ports) if mask>>i&1}
        free = full-sum(bit[u] for u in blocked)
        score = max(len(word)-sum(3-len(g[u]) for u in word if u in blocked)+alpha(free&rest)
                    for word,rest in branches)
        require(score>=alpha(free),("diagram boundary exchange",walks,blocked))
    return 1<<len(ports)


def audit_source():
    states = sum(check_diagram(walks,alts) for name,walks,alts in AUDITED)
    source = (Path(__file__).parent/"lean"/"Pentagons.lean").read_text(encoding="utf-8")
    table = source.split("def diagrams :",1)[1].split("def opt :",1)[0]
    masks = re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",table)
    require(len(masks)==len(AUDITED),"Lean diagram count")
    for (_,walks,alts),(neighbors,branches) in zip(AUDITED,masks):
        g = diagram_graph(walks)
        names = sorted(g)
        bits = {u:1<<i for i,u in enumerate(names)}
        require(list(map(int,neighbors.split(",")))==[sum(bits[z] for z in g[u]) for u in names]
                and list(map(int,branches.split(",")))==[sum(bits[z] for z in word) for word in alts.split()],
                "Lean diagram labels")
    x_cases = ((12,),(16,24),(18,22),(20,20))
    rows = [(8,10),(10,10),(8,12),(6,14),(10,16,18)]
    rows.extend(x+(16,16) for x in x_cases)
    rows.extend(x+y+(26,) for i,x in enumerate(x_cases) for y in x_cases[i:])
    factor = Fraction(10821,10000)
    worst,row = max((sum(factor**(-d) for d in r),r) for r in rows)
    require(len(rows)==19 and worst<1 and row==(16,24,16,16),"Issac--Jaiswal arithmetic")
    require(Fraction(1084657,1000000)-factor==Fraction(2557,1000000),"source handoff gap")
    s,h = W5[3:5]
    e = 2*s-h
    gains = [4*e,3*s-W5[5]+2*e,2*(3*s-W5[5]),4*s-W5[6]+e,5*s-W5[7],3*s]
    m = min(gains)
    require(m==71324,"four isolated centers")
    weighted = [(10*s,10*s),(10*s,16*s,16*s),(10*s,16*s,18*s),
                (10*s+e,10*s,26*s),(10*s+m,10*s+m,20*s)]
    require(all(min(r)>0 and sum(map(dynamic_mass,r))<=SCALE for r in weighted),"adapted source rows")
    print(f"Pentagon reconstruction: {len(AUDITED)} induced diagram exchanges, {states} exterior states; "
          f"all {len(rows)} printed integer rows pass 1.0821, largest mass at {row}, "
          f"upper numerator {(worst.numerator*SCALE+worst.denominator-1)//worst.denominator}/{SCALE}.")
    print(f"Five adapted rows passed with upper numerators "
          f"{[sum(map(dynamic_mass,row)) for row in weighted]} over {SCALE}.")
    from pentagon_geometry import audit_geometry
    audit_geometry()


def embeddings(host, pattern, induced=True):
    """Enumerate embeddings, optionally enforcing absence of additional core edges."""
    order = [max(pattern,key=lambda u:len(pattern[u]))]
    while len(order)<len(pattern):
        candidates = pattern.keys()-set(order)
        order.append(max(sorted(candidates),key=lambda u:(len(pattern[u]&set(order)),len(pattern[u]))))
    def visit(found,used):
        if len(found)==len(order):
            yield found.copy()
            return
        u = order[len(found)]
        attached = [found[z] for z in pattern[u] if z in found]
        pool = host.keys() if not attached else set.intersection(*(host[v] for v in attached))
        for v in sorted(pool-used):
            if len(host[v])>=len(pattern[u]) and (not induced or
                    all((z in pattern[u])==(found[z] in host[v]) for z in found)):
                found[u] = v
                yield from visit(found,used|{v})
                del found[u]
    yield from visit({},set())


def inclusion_child(g, take, without, measure, audit):
    gone = take.union(*(g[u] for u in take))
    base = without(g,gone)
    h = base
    suppressed = base
    path = None
    groups = []
    if len(take)==1:
        low = {u for u in base if len(base[u])==2}
        edges = [(u,v) for u in low for v in base[u]&low if u<v]
        if len(edges)==1:
            a,b = edges[0]
            p, = base[a]-{b}
            q, = base[b]-{a}
            require(p!=q and q not in base[p],"two-center path in girth five")
            h = without(base,{a,b})
            h[p].add(q)
            h[q].add(p)
            suppressed = h
            path = a,b,p
            low -= {a,b}
        isolated_centers = {u for u in low if h[u].isdisjoint(low)}
        if isolated_centers:
            h,groups = compress_centers(h,isolated_centers)
    reduced,history = normalize(h,without,measure,audit)
    drop = len(g)*W5[3]-measure(reduced,weight5)
    def lift(witness,check):
        w = restore(witness,history,check)
        w = expand_centers(w,groups)
        if path:
            check(suppressed,w)
            a,b,p = path
            w.add(b if p in w else a)
        check(base,w)
        return w|take
    return reduced,drop,lift


def pentagon_step(g, without, measure, child, check, audit, only=None):
    cache = {}
    def attempt(sets):
        children = []
        mass = 0
        for picked in sets:
            key = frozenset(picked)
            if key not in cache:
                cache[key] = inclusion_child(g,set(key),without,measure,audit)
            sub = cache[key]
            mass+=dynamic_mass(sub[1])
            if mass>SCALE:
                return None
            children.append(sub)
        return max((lift(child(h,drop),check) for h,drop,lift in children),key=len)
    if only in (None,"edge","exchange"):
        for u in g:
            for v in sorted(z for z in g[u] if u<z):
                private = (g[u]|g[v])-{u,v}
                blocked = set().union(*(g[z] for z in private))
                exchanged = any(g[t]<=blocked|(g[p]-{q}) for p,q in ((u,v),(v,u))
                                for t in blocked-g[p]-private-{u,v})
                if exchanged and only!="edge":
                    witness=attempt(({u},{v}))
                    require(witness is not None,"pentagon singleton mass")
                    return "cubic pentagon exchange",witness
                if only=="exchange":
                    continue
                w = attempt(({u},{v},private))
                if w is not None:
                    return "cubic pentagon edge",w
    if only in (None,"easy"):
        for walks,alts in EASY:
            for mapping in embeddings(g,diagram_graph(walks),induced=False):
                w=attempt([{mapping[z]} for z in alts.split()])
                require(w is not None,"two cubic inclusions must pass")
                return "cubic hexagon exchange",w
    for name,walks,alternatives in DIAGRAMS[2:-1]:
        if only not in (None,name):
            continue
        for mapping in embeddings(g,diagram_graph(walks)):
            w = attempt([{mapping[x] for x in word} for word in alternatives.split()])
            if w is not None:
                return "cubic cycle diagram",w
    return None
