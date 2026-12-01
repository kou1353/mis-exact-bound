"""Arithmetic of the published degree-four and cubic recurrences; structural coverage is separate."""
from fractions import Fraction
from itertools import combinations_with_replacement

from published_audit import root_interval
from verify_bounds import SCALE, UNIT, power, require


def audit_lower():
    cubic = Fraction(1083506,1000000)
    vectors = ((14,20,16,22),(10,16,24,30),(4,24,30),(8,16,22),
               (10,14,20),(6,18,24),(8,10),(6,12))
    masses = [sum(cubic**(-i) for i in row) for row in vectors]
    require(max(masses)<=1 and vectors[masses.index(max(masses))]==(6,12),"cubic rows")
    root = root_interval(113760)[1]
    require(power(root,62225,True)*cubic.numerator<=SCALE*cubic.denominator,
            "quartic-to-cubic transfer")
    print("Eight cubic grouped rows pass at 1.083506. The largest is (6,12); "
          "the degree-four transfer at weight 62225/100000 passes.")

    s,h,five,six = 62225,UNIT,139374,177150
    weights = (0,0,0,s,h,five,six)
    delta = h-s
    beta = min(2*s-h,s+h-five,2*h-six)
    def weight(i):
        return weights[i] if i<=6 else six+(i-6)*delta
    def dw(i):
        return weight(i)-weight(i-1)
    require(all(delta<=dw(i)<=s for i in range(5,8)) and
            all(weight(i)+weight(j)>=weight(i+j-2) for i in range(2,7) for j in range(2,7)),
            "degree-four marginal/fold constraints")
    def mass(a,b):
        require(min(a,b)>0,"positive degree-four drops")
        return power(root,a,True)+power(root,b,True)

    # At fixed weights, the largest permissible reserve for each earlier
    # branch is best for all later branches that use it.
    def reserve(cases,cap):
        lo,hi=0,cap+1
        require(all(mass(a,b)<=SCALE for a,b in cases),"unshifted reserve donors")
        while hi-lo>1:
            mid=(lo+hi)//2
            if all(mass(a-mid,b-mid)<=SCALE for a,b in cases):
                lo=mid
            else:
                hi=mid
        return lo

    one = [(6*s+five+2*delta,8*s+five),(six+6*delta,six-2*h+16*s)]
    two = [(five+sum(dw(i) for i in t),five+sum(weight(i) for i in t)+2*h+2*delta)
           for t in combinations_with_replacement((3,4,5),5)]
    three = [(10*h-5*s-k*delta,7*h-2*s+k*(2*s-h)) for k in range(4)]
    r1=reserve(one,h)
    r2=reserve(two,min(delta,r1))
    r3=reserve(three,h)
    four=[(4*h,15*h-10*s),(4*h-2*s+beta+2*delta,15*h-10*s),
          (4*h-2*s+beta+r1,15*h-10*s),(4*h-2*s+beta+r2,14*h-8*s)]
    r4=reserve(four,h)
    rows=[]
    def record(label,a,b):
        rows.append((label,a,b))
    for label,cases,r in (("8/9",one,r1),("10",two,r2),("13",three,r3),("36/38/39/40",four,r4)):
        for a,b in cases:
            record(label,a-r,b-r)
    record(11,5*h+2*s,6*h-2*s)
    for k in range(4):
        record(12,7*h-s-k*delta,7*h-3*s+k*(2*s-h))
    for i in range(3):
        for j in (1,2):
            first=(2+i+j)*h+(5-2*i-j)*s
            record(14,first+(beta if i==0 else 0),
                   (4+2*i+j)*h+(2-2*i-2*j)*s+(2-j)*beta)
            if i<2:
                record(16,first,2*h+6*s)
    record(15,6*h-s,6*h-s)
    for e in (0,1):
        record(17,3*h+4*s+e*delta,5*h+(1-e)*(4*s-2*h))
    for k in (0,1):
        record(18,(2+k)*h+(4-2*k)*s+2*beta,(5+2*k)*h+(2-2*k)*s)
    # Use the two lower bounds derived in the text immediately above (19).
    record(19,4*h+2*beta,6*h+2*s)
    record(20,2*h+6*s,2*h+6*s)
    record(21,4*h+s+2*beta,3*h+5*s)
    record(22,8*h-4*s+s-delta,6*h-2*s+2*beta)
    record(23,8*h-4*s,6*h-2*s+2*beta+r2)
    record(24,h+4*s+4*beta,9*h-4*s)
    record(25,2*h+2*s+3*beta,11*h-6*s)
    record(26,3*h+2*s,11*h-6*s)
    record(27,3*h+2*beta,7*h+2*s)
    record(28,3*h+2*beta+r1,11*h-6*s)
    for k in (1,2):
        record(29,3*h+2*beta+(k+1)*delta,(9+k)*h-(2+2*k)*s)
    record(30,3*h+2*beta+r2,9*h-2*s)
    record(31,4*h,13*h-8*s)
    record(32,4*h-2*s+beta,11*h-4*s+2*beta)
    record(33,4*h-2*s+beta+2*delta,13*h-8*s)
    record(34,4*h-2*s+beta+r1,13*h-8*s)
    record(35,4*h-2*s+beta+r2,12*h-6*s)
    record(37,4*h-2*s+beta,13*h-6*s)
    record(41,5*h-2*s,15*h-10*s)
    record(42,5*h-4*s+r3,15*h-10*s)
    record(43,5*h-4*s,16*h-10*s+beta)
    record(44,5*h-4*s+min(delta,r3),17*h-12*s)
    record(45,5*h-4*s+r4,17*h-12*s)
    failures=[(label,a,b,mass(a,b)) for label,a,b in rows if mass(a,b)>SCALE]
    require(not failures,("degree-four rows",failures))
    print(f"Degree-four recurrence audit: {len(rows)} rows pass with reserves "
          f"{(r1,r2,r3,r4)}/{UNIT}, beta {beta}/{UNIT}.")


if __name__=="__main__":
    audit_lower()
