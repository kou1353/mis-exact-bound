"""Arithmetic audit of the degree-five Kyoto technical report (2013-003)."""
from itertools import combinations_with_replacement
from verify_bounds import UNIT, SCALE, power, require
from published_audit import root_interval
from five import CUBIC_IN, CUBIC_OUT, LARGE_SIDE, TOKEN_IN, TOKEN_OUT, W5, dynamic_mass, weight5


def rows(w):
    # Weights use a common denominator chosen by the caller. The displayed
    # high-degree rows only use w6 beyond the first five entries.
    u=w[5]
    s=w[3]
    d=w[4]-s
    g=u-w[4]
    diff=lambda i:w[i]-w[i-1]
    yield "16", w[6]+6*g-g, w[6]+6*(2*s-g)+s+3*g-g
    yield "17", u+5*s+2*g, u+5*s+2*(2*s-g)
    yield "18", u+w[4]+3*s+2*(u-s), s+3*w[4]+u+2*g
    yield "19", w[4]+u+9*g, u+w[4]+4*(2*s-g)+s
    for t in combinations_with_replacement(range(3,6),3):
        count=t.count(3)
        twice=sum(w[i]-w[i-2] for i in t)
        removed=sum(w[i] for i in t)
        yield ("20",t), 2*u+4*g+twice+count*(s-g), 2*u+2*g+removed
        yield ("21",t), u+w[4]+2*g+twice+max(count*s,g), u+w[4]+s+removed
        for tips in combinations_with_replacement(range(3,6),count):
            yield ("22",t,tips), u+s+2*g+twice+sum(w[i] for i in tips), (
                u+s+removed+max(sum(diff(i) for i in tips),sum(i-2 for i in t)*g))
    effective=[[(14,0),(12,3),(10,5)],[(13,0),(11,2)],[(12,0),(10,2)],
               [(11,0)],[(12,0),(10,1)],[(10,0)]]
    for t in combinations_with_replacement(range(3,6),5):
        a=u+sum(diff(i) for i in t)
        b=u+sum(w[i] for i in t)
        if 3 not in t:
            k=t.count(4)
            # Use each distinct (outgoing edges, repeated/low endpoints)
            # threshold directly, so simplifications using (7) are unnecessary.
            for f,h in effective[k]:
                yield ("23 effective",t,f,h), a, b+f*g+h*(d-g)
            exterior={0:w[4]+2*s+4*g,1:3*s+4*g,5:2*s+5*g}.get(k,2*s+6*g)
            yield ("23 forced",t),a,b+exterior
        else:
            yield ("23 shift",t),a+g,b+min(10*g,2*s+5*g)
            if t.count(3)>=2:
                yield ("23 no shift",t),a,b+2*s+6*g


def run():
    w=(0,0,0,50906,82426,UNIT,150905)
    lo,hi=root_interval(117367)
    g=UNIT-w[4]
    d=w[4]-w[3]
    print(f"Degree-five (7) slack multiplied by 9: {5*d-9*g}/{UNIT}; "
          f"(8) upper slack: {52500-3*g}/{UNIT}")
    failed=[]
    for label,a,b in rows(w):
        lower=power(lo,a,False)+power(lo,b,False)
        upper=power(hi,a,True)+power(hi,b,True)
        if upper>SCALE:
            require(lower>SCALE,("ambiguous",label))
            failed.append((label,lower,upper))
    print(f"Direct degree-five endpoint rows outside base 1.17367: {failed}")
    # A candidate for the missing layer. Its degree-3 and degree-4 weights
    # lie below the interface already paid for in the six-layer analysis.
    # The cut proof using 0.175 and the shape/exhaustiveness arguments are
    # not consequences of the following arithmetic.
    w=W5
    g=UNIT-w[4]
    weight=weight5
    def marginal(i):
        return weight(i)-weight(i-1)
    require(all(g<=marginal(i)<=w[3] for i in range(3,10)) and
            9*g<=5*marginal(4) and w[3]<=3*g and w[3]>2*g,"candidate slopes")
    require(all(weight(i)+marginal(i)>=2*w[3] for i in range(3,10)),"degree losses")
    require(all(weight(i)+weight(j)>=weight(i+j-2) for i in range(2,9) for j in range(2,9)),
            "candidate fold")
    require(all(weight(i)>=(i-2)*g for i in range(2,9)),"unbounded folding tail")
    require(all(weight(i)+weight(j)-weight(min(5,i+j-2))>=g
                for i in range(3,6) for j in range(3,6)),"low output fold reserve")
    require(all(w[3]+weight(i)-weight(i+1)>=g for i in (3,4)),"low fold shift")
    require(all(weight(i+2)-weight(i)<=w[4] for i in range(3,10)),"short funnel join")
    lo,hi=root_interval(117366)
    require(8*power(hi,LARGE_SIDE*w[3],True)<=SCALE,"large separator")
    grouped = (CUBIC_IN, CUBIC_OUT+TOKEN_OUT, CUBIC_OUT+TOKEN_IN)
    cost = sum(power(hi,i,True) for i in grouped)
    require(cost<=SCALE,"cubic tree branch")
    print(f"Cubic three-level neighborhood: drops {grouped}/{UNIT}, mass at most {cost}/{SCALE}.")
    # The degree-four paper's weighted internal bound, rounded up to 1.1376.
    lo4,_=root_interval(113760)
    for i,h in ((3,62225),(4,UNIT)):
        require(power(hi,w[i],True)<=power(lo4,h,False),("MIS-4 handoff",i))
    hi_rows=[]
    for i in range(3,10):
        a=w[6]+6*marginal(i)-g
        b=w[6]+6*weight(i)-g
        hi_rows.append((("high without distance-two charges",i),a,b))
    table=[*rows(w),*hi_rows]
    maximum,label=max((power(hi,a,True)+power(hi,b,True),str(label)) for label,a,b in table)
    require(maximum<=SCALE,"candidate degree-five arithmetic")
    bound = max(dynamic_mass(a)+dynamic_mass(b) for _,a,b in table)
    require(bound<=SCALE,"monotone row enclosures")
    print(f"Monotone lookup on the same 108 rows: largest upper mass {bound}/{SCALE}.")
    require(all(min(a,b)>0 for _,a,b in table),"positive-cost rows")
    require(w[3]<=50907 and w[4]<=82427,"H5 interface")
    print(f"Candidate MIS-5: {len(table)} positive-cost branching rows, "
          f"largest upper mass {maximum}/{SCALE} at {label}.")
    closure=[]
    edge_unit=w[3]//3
    require(all(weight(i)-weight(i-j)>=j*edge_unit
                for i in (3,4,5) for j in range(i+1)),"closure incidence charge")
    for t in combinations_with_replacement(range(3,6),5):
        low=t.count(3)
        mid=t.count(4)
        a=UNIT+sum(marginal(i) for i in t)+(g if low==1 else 0)
        b=UNIT+sum(weight(i) for i in t)
        closure.append(dynamic_mass(a)+dynamic_mass(b+5*w[3]))
        for p in (1,2,3):
            for q in range(1,5-p):
                if q==1 and low==0 and mid<2:
                    continue
                zmin=w[4] if q==2 and low==mid==0 else w[3]
                touched=min(5,2*p,mid if q==1 and low==0 else 5)
                extra=p*zmin+q*w[3]+2*(5-touched+(q if p==1 else 0))*edge_unit
                closure.append(dynamic_mass(a)+dynamic_mass(b+extra))
    require(max(closure)<=SCALE,"confining-set exterior charges")
    print(f"Confining sets: {len(closure)} rows, largest upper mass {max(closure)}/{SCALE}.")
    h=w[4]
    delta=h-w[3]
    quartic=[(h+4*delta,5*h+12*delta),(5*h+2*delta,5*h),(6*h,6*h)]
    quartic_mass=max(dynamic_mass(a)+dynamic_mass(b) for a,b in quartic)
    require(h>=2*delta and quartic_mass<=SCALE,"triangle-free four-regular coverage")
    print(f"Triangle-free four-regular pivots: 3 rows, largest upper mass {quartic_mass}/{SCALE}.")
    a=h+4*delta
    extra_rows=[(a,10*h),(a,8*h+8*(h//4)),(a,9*h+2*delta), (5*h+10*delta,)*3]
    regular_mass=max(sum(map(dynamic_mass,row)) for row in extra_rows)
    require(all(weight(4)-weight(4-j)>=j*(h//4) for j in range(5)) and
            regular_mass<=SCALE,"remaining four-regular rows")
    print(f"Four-regular triangles: 4 additional rows, largest upper mass {regular_mass}/{SCALE}.")
    gain=2*h-w[6]
    require(all(weight(i)+weight(j)-weight(i+j-2)>=gain
                for i in (3,4) for j in (3,4)),"distinct folds")
    rows_sparse=[(h+k*(w[3]+gain)+(4-k)*delta,
                  (5-k)*h+k*w[3]+(12-k)*delta+(w[3]-delta if k==4 else 0)) for k in range(5)]
    sparse_mass=max(dynamic_mass(a)+dynamic_mass(b) for a,b in rows_sparse)
    require(sparse_mass<=SCALE,"degree-four distinct exterior rows")
    print(f"Mixed quartic graphs of girth at least five: 5 rows, largest upper mass {sparse_mass}/{SCALE}.")
    from four import general_triple_drops, square_drop, triple_drops
    exchange=w[3]-delta
    require(delta>=exchange and all(weight(i)+weight(j)-weight(i+j-2-r)>=gain+r*exchange
                for i in (3,4) for j in (3,4) for r in range(3)),"square fold incidence")
    squares=[(square_drop(k,l),square_drop(l,k)) for k in range(3) for l in range(k,3) if k+l]
    exceptional_squares=[(square_drop(0,k)+2*exchange,square_drop(k,0)-exchange) for k in (1,2)]
    triples=[triple_drops(d,k,q) for d,k in ((3,3),(4,3),(4,4)) for q in range(k+1)]
    general=[general_triple_drops(d,k,q) for d,k in ((3,3),(4,3),(4,4)) for q in range(k+1)]
    for label,cases in (("mixed squares",squares),("common pairs",triples),("adjacent square mates",exceptional_squares)):
        ceiling=max(dynamic_mass(a)+dynamic_mass(b) for a,b in cases)
        require(ceiling<=SCALE and min(min(row) for row in cases)>0,"triangle-free degree four")
        print(f"Triangle-free degree four, {label}: {len(cases)} rows, largest upper mass {ceiling}/{SCALE}.")
    ceiling=max(dynamic_mass(a)+dynamic_mass(b) for a,b in general)
    require(ceiling<=SCALE and min(min(row) for row in general)>0,"degree-four general triples")
    print(f"Degree-four common pairs with triangles: {len(general)} rows, largest upper mass {ceiling}/{SCALE}.")
    for i,j in combinations_with_replacement((3,4),2):
        for o in range(3):
            saved=weight(i)+weight(j)-weight(i+j-2-o)
            require(saved>=gain+o*delta+(exchange-gain if o==1 else 0),"overlapping square fold")
            for r in range(3):
                require(weight(i)+weight(j)-weight(i+j-2-o-r)>=o*delta+r*exchange,
                        "overlapping square fold with mate hits")
    p,q=square_drop(0,2),square_drop(2,0)
    side=lambda k,l: 4*w[3]+2*(k+l)*delta+(2-l)*w[3]+l*gain
    shared=[(side(1,2),side(2,1)),(side(2,2),side(2,2)),
            (square_drop(1,1)-gain,)*2,(2*w[3]+4*h,6*w[3]+2*h),
            (p+exchange,q-exchange),(p+2*exchange-gain,q-delta),(p+2*exchange-gain,q-2*exchange)]
    ceiling=max(dynamic_mass(a)+dynamic_mass(b) for a,b in shared)
    require(ceiling<=SCALE and min(min(row) for row in shared)>0,"all induced square rows")
    print(f"Induced squares with triangles on their edges: {len(shared)} additional rows, largest upper mass {ceiling}/{SCALE}.")
    for i,j in combinations_with_replacement((3,4),2):
        for o in range(3):
            for r in range(3):
                if (i,j,o,r)!=(3,3,2,2):
                    require(weight(i)+weight(j)-weight(i+j-2-o-r)>=gain+o*delta+r*exchange,
                            "diamond folded attachments")
    s=w[3]
    diamonds=[(4*h+2*delta+2*gain,4*h+4*delta)]
    for high in range(3):
        a=2*h+4*s+2*delta+high*delta+(4+high)*(s//2)
        b=2*h+2*s+2*delta+(2-high)*exchange
        diamonds.append((a,b))
    for high in (0,1):
        diamonds.append((3*h+2*s+2*delta+gain+2*exchange+high*delta,
                         3*h+s+3*delta+(1-high)*exchange))
    cliques=[]
    for low in range(5):
        count=4 if low==4 else 7-low if low else 6
        cliques.append((h+4*delta+(exchange if low else 0)+(gain if low==4 else 0),
                        8*h-low*delta+count*s))
    for label,cases in (("induced diamonds",diamonds),("four-cliques",cliques)):
        ceiling=max(dynamic_mass(a)+dynamic_mass(b) for a,b in cases)
        require(ceiling<=SCALE and min(min(row) for row in cases)>0,"quartic clique coverage")
        print(f"Degree-four {label}: {len(cases)} rows, largest upper mass {ceiling}/{SCALE}.")
    short_mass=dynamic_mass(8*w[3])+dynamic_mass(10*w[3])
    require(short_mass<=SCALE and 2*w[3]>h and max(h-w[3],UNIT-h)<=delta,"cubic short cycles")
    print(f"Cubic triangle funnel: upper mass {short_mass}/{SCALE}; cubic square fold: positive drop {4*(2*w[3]-h)}/{UNIT}.")
    s=w[3]
    exchange=s-delta
    funnel_costs=[]
    for k in range(3):
        for j in range(4):
            for triangle in range(2):
                first=3*s+h+k*delta+(5+k)*delta+(3-j)*exchange
                second=h+4*s+j*delta+(8+j-2*triangle)*delta+(2-k)*exchange
                funnel_costs.append(dynamic_mass(first)+dynamic_mass(second))
    require(max(funnel_costs)<=SCALE and s-delta>g,"mixed triangle funnels")
    print(f"Cubic triangle with a degree-four outside neighbor: 24 rows, largest upper mass {max(funnel_costs)}/{SCALE}.")
    closure_costs=[]
    for low in (2,3,4):
        a=h+low*s+(4-low)*delta
        b=(5-low)*h+low*s
        for extra in (7*s,5*s+6*(s//3),6*s+2*delta):
            closure_costs.append(dynamic_mass(a)+dynamic_mass(b+extra))
    border_costs=[]
    for k in (1,2):
        a=h+k*(s+gain)+(4-k)*delta
        b=(5-k)*h+k*s+(10-k)*delta
        for saving,extra in ((2*s-h-gain,2*exchange),(s+h-UNIT-gain,exchange),(w[6]-w[5],0)):
            border_costs.append(dynamic_mass(a+saving)+dynamic_mass(b+extra))
        for t in combinations_with_replacement(range(3,7),6):
            border_costs.append(dynamic_mass(b)+dynamic_mass(a+w[6]+sum(marginal(i) for i in t))
                                +dynamic_mass(a+w[6]+sum(weight(i) for i in t)+g))
    for label,charges in (("two cubic triangle neighbors",closure_costs),("high triangle boundary",border_costs)):
        require(max(charges)<=SCALE,label)
        print(f"Mixed degree four, {label}: {len(charges)} rows, largest upper mass {max(charges)}/{SCALE}.")
    s=w[3]
    e=2*s-h
    out=4*s+3*e
    for length,row in [(5,(10*s+4*e,out+h+delta+3*s+3*e,out+2*h+12*s)),
                       (6,(13*s+4*e-UNIT,out+h+4*s+4*e,out+h+11*s+delta))]:
        enclosed=sum(map(dynamic_mass,row))
        require(0<min(row) and enclosed<=SCALE and s+h-UNIT>=e,"cycle-factor row")
        print(f"Cubic cycle expansion of length {length}: drops {row}/{UNIT}, upper mass {enclosed}/{SCALE}.")
    from five import four_center_gains, hexagon_drops
    require(min(four_center_gains())==4*s-weight(6)+e,"minimum four-center saving")
    hex_rows=[hexagon_drops(j) for j in range(5)]
    ceiling=max(sum(power(hi,i,True) for i in row) for row in hex_rows)
    require(ceiling<=SCALE and min(map(min,hex_rows))>0,"edge outside hexagons")
    print(f"Cubic edge outside hexagons: 5 grouped rows, largest upper mass {ceiling}/{SCALE}.")
    from hexagon import certificate
    count,rows6,frontier=certificate()
    require(frontier==[(612000,612000,894426),(612000,647976,843676),(612000,812000,812000),
                       (616972,624598,881824),(616972,633874,862750),(616972,748648,831074),
                       (710500,710500,710500)],"Lean hexagon frontier")
    largest=max(sum(power(hi,i,True) for i in row) for row in rows6)
    require(largest<=SCALE and min(map(min,rows6))>0,"all hexagon rows")
    print(f"Cubic girth six: {count} radial patterns, {len(rows6)} grouped triples, {len(frontier)} minimal triples, maximum upper mass {largest}/{SCALE}.")
    require(power(hi,s,True)*1084657<=SCALE*1000000,"direct cubic handoff")
    print("Direct cubic handoff comparison at 1084657/1000000 passed.")


if __name__=="__main__":
    run()
