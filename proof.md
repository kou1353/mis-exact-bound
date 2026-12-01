# Maximum Independent Set in deterministic polynomial space

**Theorem.** A maximum independent set and its cardinality in a simple
undirected graph on $n$ vertices can be computed deterministically in
$O^*((119949/100000)^n)$ time and polynomial space. The upper layer
groups five consecutive exclusions in a degree-eight regular component.
In the lowest layer, cubic graphs of girth five admit certified branches
both when pentagons meet hexagons and when all such cycles are disjoint.
Girth is the length of a shortest cycle. The proof proceeds by successive
implications and discharges them in the section “Completion of the degree
hierarchy”. H4 is an optional comparison with an earlier degree-four analysis.

**Published comparison.** Xiao and Nagamochi state the internal general bound
$1.19951$ in §§3 and 6.2, and round it upwards to $1.1996$ in Theorem 2. They
identify the all-degree-eight neighborhood as a bottleneck in §11. The proposed
base is $2/100000$ below the internal bound and $11/100000$ below the headline.
A search of 2024–2026 literature, repeated on December 1, 2026, did not identify a faster
published deterministic polynomial-space bound for arbitrary graphs. [Original
paper](https://arxiv.org/pdf/1312.6260) · [Journal version](https://doi.org/10.1016/j.ic.2017.06.001)

## The general bound from the degree-seven layer

Let $G$ be a finite simple undirected graph. Write $N(v)$ for its open
neighborhood, $N[v]=N(v)\cup\{v\}$, and $d(v)=|N(v)|$. An independent set
contains no adjacent pair. Its largest possible size is $\alpha(G)$.

**Intermediate bound H.** On maximum degree at most seven there is a deterministic polynomial-space
algorithm taking $O^*(1.1970^{\nu(G)})$ time, where $\nu$ is the sum of the
degree-seven weights in the table. Given H, there is a deterministic
polynomial-space algorithm taking $O^*(c^n)$ time for a largest independent
set on an arbitrary $n$-vertex graph. A size-only implementation of H also
suffices. On a degree-seven leaf a witness can be recovered by successively
testing whether deletion of a vertex preserves the optimum. If so, delete it.
Otherwise keep it and delete its closed neighborhood. Monotone weights bound
every such call by the cost bound at the original leaf.

Every weight in the table is its integer entry divided by $U=100000$.

|Degree|0|1|2|3|4|5|6|7|8|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Upper layer $w$|0|0|0|66000|79000|88400|95284|98858|100000|
|Degree-seven layer $h$|0|0|0|65090|78229|89060|96384|100000| |

Write $g=1142/U$, $w_{8+t}=1+tg$ for $t\ge0$,
$D_i=w_i-w_{i-1}$, and $\mu(G)=\sum_v w_{d(v)}$.
The finite table gives $D_i\ge g$ for $i\ge3$ and $w_i\ge ig$ for $i\ge3$,
using the linear tail. In particular a vertex initially of degree $i\ge3$
losing $s\le i$ incident edges loses at least $sg$ in weight. If its final
degree is at least two, sum the marginals. Otherwise use $w_i\ge ig$.
Also $w_i+w_j\ge w_{i+j-2}$ for $i,j\ge2$. This is a finite check when
both are at most eight. For $i\ge8$ the right side is $w_i+(j-2)g$, and
$w_j\ge(j-2)g$ also holds for $j=2$.

## Algorithm and witnesses

Initially use the vertex count as the measure. While the maximum degree is at
least nine, branch on a maximum-degree vertex $v$. Use $G-v$ when excluding
$v$, or $G-N[v]$ when including $v$. Add $v$ to the latter witness and choose
the larger result. These two cases partition independent sets. Drops in vertex
count are at least $(1,10)$. Switch permanently to the weighted phase when the
maximum degree is at most eight. At the switch $\mu(G)\le|V(G)|$.

In the weighted phase apply the following simplifications before branching.

* For a vertex with at most one neighbor, include it and remove its closed
  neighborhood. An optimum omitting it can replace its only possible selected
  neighbor by it. The same proof applies to a degree-two vertex with adjacent
  neighbors.
* For a degree-two vertex $v$ with distinct nonadjacent neighbors $a,b$, remove
  all three and introduce one vertex $z$ adjacent to their surviving neighbors
  in $N(a)\cup N(b)$. An optimum containing just one of $a,b$ can replace
  it by $v$. An optimum containing neither can include $v$. The two resulting
  possibilities are thus $v$ alone, or both $a,b$. In the folded graph these
  correspond to omitting or taking $z$. Lifting adds one to cardinality in
  each case. Take lowest degree first, so $d(a),d(b)\ge2$. The new degree is
  at most $d(a)+d(b)-2$, and all surviving old degrees weakly decrease. The
  folding inequality proves nonincrease of $\mu$.
* Solve disconnected components separately and unite the witnesses. Both
  cardinality and measure add. In a connected graph with $N[u]\subseteq N[v]$
  for adjacent distinct $u,v$, delete $v$. An optimum containing $v$ can
  replace it by $u$. The minimum degree at this step is three. Deletion loses
  at least $w_{d(v)}$.

For a strictly decreasing scalar on graph-changing calls, add $n/(n+1)$ to
each unscaled phase measure, including at the one-step reserved child.
The added term lies in $[0,1)$ and decreases strictly with each vertex
deletion or contraction. Thus every already proved branching drop remains
valid, and a simplification of zero weight still has a positive drop. At a
phase handoff compare log capacities in the same base and discard a constant
unit of phase rank; successive handoffs have decreasing integer ranks.
Entry into the regular-stage subroutine is part of the grouped branch.
These bounded additive terms affect the running-time bound only by a constant.

An empty instance returns the empty set. Unary simplifications can be processed
in a loop. They strictly reduce vertex count even when they cost zero weighted
measure. Every genuine branching child below has strictly positive weighted
drop. All choices can use the least available vertex label as a tie breaker.

If the weighted maximum degree $d$ exceeds eight, use the same vertex branch
with drops $a=w_d+\sum_{u\in N(v)}D_{d(u)}$ and
$b=w_d+\sum_{u\in N(v)}w_{d(u)}$. Contributions from distance two can be
discarded. For bounding the branching sum, retain nine neighbors, replace
the center weight by $w_9$, and truncate neighbor degrees above nine to nine.
The resulting componentwise lower bounds hold since all discarded terms are
nonnegative and the tail has constant marginal. Convexity, as proved below,
reduces these sums to the seven homogeneous neighbor cases. When the maximum
degree is below eight, use H. Degreewise the verifier checks
$1.1970^{h_i}\le c^{w_i}$, hence $1.1970^{\nu(G)}\le c^{\mu(G)}$.

### Short edges

At maximum degree eight, if adjacent degree-eight vertices $x,y$ have $k\ge4$
common neighbors, choose such a pair. After dominance $k\le6$ since $k=7$
gives identical closed neighborhoods. Write $K=N(x)\cap N(y)$ and
$A=N(x)\setminus N[y]$, $B=N(y)\setminus N[x]$. Each private side has
$m=7-k$ vertices. One child deletes $x,y$. In the second child delete
$x,y,K$ and add every missing edge between $A$ and $B$. The first child covers
solutions containing neither endpoint. In the second child every independent
set misses one entire private side, so can add that side's endpoint. Conversely,
removing its endpoint from any independent set containing $x$ or $y$ yields
a feasible set of the second child. Add one to that child's optimum.

With $i_z=d(z)$ for $z\in K$ and $j_z=d(z)$ on $A\cup B$, valid drops are

$$
a=2+\sum_K(w_{i_z}-w_{i_z-2})+\sum_{A\cup B}D_{j_z},
$$
$$
b=2+\sum_K\left(w_{i_z}+\max(0,i_z-k-1)g\right)
 -\sum_{A\cup B}(w_{j_z+m-1}-w_{j_z}).
$$

The first formula counts the lost incident edges directly. In the second
child each common neighbor has at most $2+(k-1)$ neighbors among $K,x,y$.
Charge at least $g$ for each remaining incident edge. At a private vertex
of original degree $j$, deleting its endpoint and adding at most $m$ edges
leaves degree at most $J=j+m-1$ **before** accounting for losses to $K$.
For $s$ such losses the final degree is at most $J-s$. Thus the loss at that
vertex is at least $sg-(w_J-w_j)$. Other surviving vertices satisfy the
ordinary lost-edge charge. This also handles overlapping external
neighborhoods and already-present join edges. In particular, when $k=4$
the possible private degree increase is **two**.

### A mixed neighborhood

Suppose there is no short edge and the connected graph of maximum degree eight
is nonregular. A path between the degree classes gives a degree-eight vertex
$v$ adjacent to a lower-degree vertex. Choose one. Write $t$ for the eight
neighbor degrees and $k_8$ for the count equal to eight. Every neighbor $u$
has at least one neighbor outside $N[v]$, since otherwise $N[u]\subseteq N[v]$.
Every degree-eight neighbor has at least four there, since at most three neighbors
are common with $v$. The number of edges from $N(v)$ to distance two is at
least $8+3k_8$. Ordinary vertex branching thus has drops at least

$$
a=1+\sum_{i\in t}D_i,\qquad
b=1+\sum_{i\in t}w_i+(8+3k_8)g .
$$

### Five consecutive exclusions in a regular component

It remains to handle connected 8-regular graphs with no short edge. Branch on
any vertex. Return immediately to the ordinary weighted algorithm on its
include child. On the exclude child, postpone all simplifications and choose
a surviving degree-eight vertex with a deficient neighbor. Repeat, returning
each include child to the ordinary algorithm. After the fifth decision, also
return the final exclude child to the ordinary algorithm. This groups up to
six leaves into one branching step.

Let $r=0,\ldots,4$ count previous exclusions. Every surviving degree is at
least $8-r$. All adjacent pairs in the original component have at most three
common neighbors. Deletion preserves this bound, including on edges whose
endpoints have now lost degree. Thus a surviving neighbor of degree $i$ has
at least $i-4$ neighbors outside the new pivot's closed neighborhood. For
its eight neighbor degrees $t$, the drops at this stage are at least

$$
a=1+\sum_{i\in t}D_i,\qquad b=1+\sum_{i\in t}(w_i+(i-4)g).
$$

At $r=0$ only eight copies of degree eight occur. At $r>0$, if any degree-eight
vertex remains, some such vertex has a deficient neighbor. Otherwise the set
of surviving degree-eight vertices would have no edge to its complement in the
original connected graph. Indeed those vertices have lost no neighbor to the
deleted vertices either. If no degree-eight vertex remains, the $r$ excluded
vertices dominate the original graph, so its initial order was at most $9r\le36$.
Solve the remaining constant-order graph directly at this terminal.

Put $(F_0,\ldots,F_5)=(100000,99740,99787,99844,99914,100000)/100000$.
For all admissible $t$, the verifier checks

$$F_{r+1}c^{-a}+c^{-b}\le F_r.$$

Unrolling these five inequalities bounds the branching sum of the grouped
step by one since $F_0=F_5=1$. A constant-order terminal can be charged one
leaf at its stage. There are surviving vertices (the original order is at
least nine, and $r\le4$), of degree at least four. Even a single such vertex
has $F_r c^{w_4}>1$; for example $w_4>1/2$, $F_r>99/100$ and
$(99/100)^2 c>1$. Thus the terminal also respects the unrolling. The benefit
comes from the exclusion descendants, even in a regular graph whose initial
boundary has only 32 outgoing edges.

## Exact arithmetic and size of the recursion

For two affine drop functions of type frequencies the weighted branching sum
$P c^{-a}+Q c^{-b}$, with $P,Q\ge0$, is convex. More explicitly, each
exponential of a convex combination is a weighted geometric mean, at most
the corresponding weighted arithmetic mean. For a fixed multiplicity,
arbitrary degrees in a group are therefore bounded by its homogeneous
endpoints. For two separate groups, take the product of their empirical type
distributions. This proves sufficiency of homogeneous common and homogeneous
private degrees for short edges. For mixed and regular-boundary branches one
can mark one deficient neighbor and homogenize the other seven. The Python
verifier also checks every degree multiset directly for those two rules.

For an exponent $a=k/U$, use scale $S=10^{16}$ and integer
$q=9999981810369901$. The verifier proves $(q/S)^U\ge1/c$ and bounds
$c^{-a}$ from above by an upper enclosure for $(q/S)^k$. Similarly it uses
$p=9999982018173506$ satisfying $(p/S)^U\le1/1.1970$ and lower enclosures
for the handoff comparison. To bound a product of upper (lower) scaled
endpoints $x,y$, use $\lceil xy/S\rceil$ ($\lfloor xy/S\rfloor$).
All operands are nonnegative. Starting at $S$ for exponent zero and using
binary squaring proves the enclosure by induction on the exponent. Each final
comparison is an integer cross-product. No logarithm or floating-point
root is needed.

At a branching node assign capacity $c^\mu$, or $F_rc^\mu$ at an intermediate
regular stage. Each ordinary branch and grouped branch distributes at most its
capacity among its children. Sequential reductions and phase switches also do
not increase it. Component decomposition solves all pieces independently. For
an explicit polynomial factor attach vertex count to each nonempty piece's
capacity. The sums of the component counts equal the parent count and each
component's measure is at most the parent's. Equivalently, allow marked units
of mass for the original vertex budget, using $\max(1,n)$ for empty children.
The nonempty component split then preserves the sum bound and a branching
child's budget is at most its parent's. Unary processing has polynomial
length because each reduction or branch removes vertices, with at most a
constant number of intervening phase changes per level. Tree work is bounded
by summing the capacities by depth, multiplying by polynomial work per node,
including the polynomial factor for H at its leaves. Depth-first evaluation
uses polynomial space. This proves the stated implication.

## A degree-seven algorithm conditional on degree six

**H6.** Suppose MIS on maximum degree six has a deterministic polynomial-space
solver taking $O^*(1.18922^{\mu_6})$ time with degree weights
$(0,0,0,49969,76163,92401,100000)/U$. Under this hypothesis we now prove H.
Use the row $h$ as weights, with linear extension of slope $g_7=3616/U$ at
degrees above seven. Below, $g$ denotes this slope. Let $P=1.1970$.
Apply the unary reductions, component split and dominance already proved above
with these weights. Use the same ordinary branch at degree at least eight,
with the eight homogeneous terms test in place of the nine-neighbor test.
At maximum degree below seven transfer to H6. At maximum degree seven,
branch on any edge between degree-seven vertices with $k\ge4$ common
neighbors. Dominance gives $k\le5$. The formulas for a short edge hold with
$m=6-k$ and weights $h$. All the contraction, marginal, branching and
transfer inequalities for these steps are checked by `seven.py`.

Consider a connected graph of minimum degree three and maximum degree seven
with no such short edge. For a degree-seven center $v$, write $t$ for its
neighbor degrees, $k$ for the number of sevens, $f$ for its outgoing edge count
from $N(v)$, $s$ for the number of distinct vertices hit, and $E=2f-s$.
Define the integer threshold $T(t)$ as follows.

* For $k\le5$, take the least integer at least $14+k$ of the same parity as
  $\sum_{i\in t}(i-1)$.
* For $k=6$, use $20,21,21,22$ when the one deficient neighbor has degree
  $3,4,5,6$, respectively.
* For $k=7$, use $25$.

A surviving vertex of degree $i$ losing $j\ge1$ edges loses at least
$(2j-1)g$. If its final degree is at least two, the first marginal is at
least $g$ and the next ones at least $2g$. If it falls below two use the
checked inequality $h_i\ge(2i-1)g$ for $3\le i\le7$. Summing over the $s$
vertices proves a loss of at least $Eg$ outside $N[v]$. Thus $E\ge T(t)$
is sufficient for the ordinary vertex branch. All 330 neighbor multisets
satisfy the branching inequality with drops $1+\sum D_i$ and
$1+\sum h_i+T(t)g$, where here $D_i=h_i-h_{i-1}$.

**Forced vertices in an include branch.** For each neighbor $u$ whose only
neighbor outside $N[v]$ is $z$, collect $z$ into a set $Z$. An optimum
containing $v$ while omitting $z$ can exchange $v$ for $u$. Hence either
some optimum omits $v$ or every optimum contains $v$ and all of $Z$.
If $Z$ contains an edge, deleting $v$ preserves the optimum.
Otherwise for nonempty $Z$, the two children exclude $v$ or take $Z\cup\{v\}$
and delete its closed neighborhood. Use an additional include drop of $26g$.
Two distinct vertices of $Z$, or a single $z$ with a neighbor outside $N[v]$,
delete at least two vertices outside $N[v]$, costing $2h_3\ge26g$.
In the remaining case $Z=\{z\}$, all $j=d(z)$ neighbors of $z$ are in $N(v)$.
Each of the other $7-j$ neighbors of $v$ sends at least two edges outside
$N[v]$ to vertices different from $z$, by dominance and uniqueness of $Z$.
Charging the full weight $h_j$ at $z$ and $g$ per such edge gives at least
$h_j+2(7-j)g\ge26g$, checked for every $j$. The 330 satellite rows pass.

**Existence in nonregular graphs.** Suppose no forced case applies at any
degree-seven vertex. Every neighbor sends at least two edges outward and
degree-seven neighbors send at least three. The identity
$f=\sum_{i\in t}(i-1)-2e(G[N(v)])$ gives the required parity. Every vertex
with $k\le5$ therefore qualifies. Suppose all degree-seven vertices have
at least six degree-seven neighbors. By connectedness there is a degree-seven
vertex $v$ with a single deficient neighbor $u$ of degree $i$. For $i=3,4$
the bound $f\ge20$ and parity suffice. If $i=5$ and the pivot fails, then
$f=20$ and $f=s$. For $i=6$ failure implies $f=21$ and $f=s$. Here equality
$f=s$ means each distance-two vertex touches exactly one neighbor of $v$.
If $u$ has no neighbor in $N(v)$ then $f\ge18+i-1$, already sufficient.
Otherwise choose a neighbor $x$ of $u$ in $N(v)$. This $x$ has degree seven
and its unique deficient neighbor is also $u$. Vertex $x$ sends either three
or four edges outward at $v$, since the other five degree-seven neighbors
send at least fifteen and $u$ sends at least two. In $N(x)$ the vertices
inside $N[v]$ and outside it form groups of sizes three and four. There is no
edge across the groups because $f=s$ and $v$ has no distance-two neighbor
adjacent to itself. Hence $e(G[N(x)])\le\binom32+\binom42=9$. Consequently
$f_x\ge36+i-1-18=i+17$, sufficient for both $i=5$ and $i=6$.

**Existence in regular graphs.** Assume all vertices have degree seven and
$E<25$ everywhere. Each open neighborhood has maximum internal degree three.
The identity $f=42-2e$ now forces every such neighborhood to have nine or
ten edges. If some has ten, it has at least six neighbors of internal degree
three, since its internal degree sum is twenty. Here $f=22$ and $f-s\le2$.
For each distance-two vertex hit $j\ge2$ times, at most $j\le2(j-1)$
neighbors participate in that collision. At most four neighbors can participate
in any collision. Choose a collision-free internal-degree-three neighbor $x$.
Its neighborhood again splits into a four-set inside $N[v]$ and a three-set
outside with no cross edges. It must have at least nine edges, so both sets
are cliques. Therefore $x$ with its three common neighbors with $v$ forms a
four-clique inside $N(v)$. All four vertices have reached their internal
degree limit. Three other vertices can add at most three edges, making ten
impossible. Thus all neighborhoods have nine edges. Now $f=24$ and $f=s$
everywhere. At least one neighbor has internal degree three by the internal
degree sum of eighteen. Apply the same partition argument. Each neighborhood
is exactly the disjoint union of a four-clique and a three-clique.

**Terminal and its witness.** In a graph with that neighborhood property,
each vertex belongs to exactly two maximal cliques, one of size four and
one of size five. Every incident edge belongs to a unique one of them.
Two such cliques therefore meet in at most one vertex. Make the cliques of
each size one side of a bipartite graph, with one edge for each original
vertex joining its two cliques. Two original vertices are adjacent exactly
when their edges share an endpoint. Thus largest independent sets are maximum
matchings of this bipartite graph. Recover the cliques directly from the two
complete components of each open neighborhood. For completeness, start with an
empty matching and add left vertices one at a time. Search alternating paths
from each newly added vertex to an unmatched right vertex, and flip a path
when found. Adding a left vertex can increase the optimum by at most one.
If a larger matching exists, its symmetric difference with the old matching
has an augmenting path. Such a path starts at the new vertex, since otherwise
the old matching was suboptimal before insertion. This proves the invariant
and polynomial running time. The implementation recognizes this terminal
before scanning pivots. This exhausts the degree-seven cases and proves H
from H6.

## A degree-six algorithm conditional on degree five

**H5.** Assume a deterministic polynomial-space solver taking
$O^*(1.17366^{\mu_5})$ time with weights $(0,0,0,50907,82427,100000)/U$.
We derive H6. In this section write $w$ for the H6 weights, extend them above
six by slope $g=7599/U$, and put $\sigma=10647/U$. Apply the same unary
simplifications, connected-component decomposition and dominance rule as
above. All folding and transfer comparisons are checked with these weights.
The following structural rules are specific to this layer.

**High vertices.** At minimum degree three and maximum degree $d\ge7$, choose
a maximum-degree vertex $v$. Before branching, delete $v$ if it dominates
a neighbor in the sense $N[u]\subseteq N[v]$, or if the set of forced exterior
vertices contains an edge. Otherwise use the forced-vertex rule from the
degree-seven proof, also allowing its forced set to be empty. The include
child loses at least $12g$ outside $N[v]$. With no forced vertices at least
$2d$ edges leave $N(v)$. Two extra deleted vertices cost at least $2w_3$.
The remaining single-forced-vertex case costs $w_j+2(d-j)g$ as before.
For $j\ge7$, $w_j\ge12g$, and the cases $3\le j\le6$ pass at $d=7$.
Both branches can give up $\sigma$ of their otherwise certified drop and
still meet the branching inequality, by checking seven retained neighbors
homogeneous of degree $i=3,\ldots,7$. Vertices of higher degree can be
truncated to degree seven in that bound. A unary deletion of $v$ can give
up the same amount. This reserve is used only in the exceptional join below.

**Short edges.** The ordered list of eligible pairs, written as endpoints'
degrees and common-neighbor count, is $(6,6,4),(6,5,3),(6,6,3)$. Choose the
earliest available type. Larger intersection sizes imply dominance. Put
$x$ at degree six, $d=d(y)$, $k=|K|$, $m=|A|=5-k$, $p=|B|=d-1-k$
with $K,A,B$ defined for $x,y$ as above. A degree-three common neighbor $u$
has a third neighbor $z_u$ outside both closed neighborhoods, by dominance.
If two such tips coincide, the two degree-three vertices are independent twins
with the same three neighbors. Two of those neighbors are adjacent ($x,y$),
so at most two of the three can occur in any independent set. Replace them by
the twins, deleting both twins and their three neighbors, with offset two.
Otherwise, after deleting $x,y$, the degree-three common vertices are leaves
with distinct supports. Include them all and delete their supports. In the
exclude drop charge an extra $w_3$ per support in addition to the common
vertices' lost weight. The join child and witness rule are as above.

For a common vertex of degree $i$, let $l_i$ be the maximum of $1$, $i-k-1$,
and also $2$ when $k=3$ and either $i=6$ or $(d,i)=(6,5)$.
At least one edge leaves the deleted set from each common vertex by
dominance. The trivial count is $i-k-1$. In a three-common-neighbor branch,
a degree-six common vertex sharing at least four neighbors with $x$ would
have triggered the earlier type. A degree-five common vertex sharing at
least three neighbors with $x$ would likewise have triggered an earlier
type when $d=6$. These facts give the claimed two-edge lower bound.
Let $i_u=d(u)$ and use the following drops.

$$a=w_6+w_d+\sum_{u\in K}(w_{i_u}-w_{i_u-2}+[i_u=3]w_3)
              +\sum_{u\in A\cup B}D_{i_u}.$$
$$b=w_6+w_d+\sum_{u\in K}(w_{i_u}+l_{i_u}g)
 -\sum_{u\in A}(w_{i_u+p-1}-w_{i_u})-\sum_{u\in B}(w_{i_u+m-1}-w_{i_u}).$$

The directed edge charges have the same proof as for degree eight, with
the appropriate opposite-side size for each private vertex. The verifier
checks **every** degree multiset in the three groups separately. It uses
$(a,b)$ except when $k=3$ and all common and private vertices have degree
six. In each of these two exceptional profiles it checks $(a,b+\sigma)$.

Here is why that reserve is available. Each common vertex then has at least
two edges leaving $K\cup\{x,y\}$. If the three common vertices miss an
internal edge their total outgoing count is at least eight instead of six,
giving $2g\ge\sigma$ outright. A preexisting cross edge between private
sides also improves the projected loss by at least $2g$, charging its two
endpoints. These charges can be made together with the lost edges to $K$ by
starting from the projected degree, as in the degree-eight calculation. If
neither improvement occurs, $K$ is a triangle and every cross edge is new.
No private vertex on the $x$ side touches $K$, since that would give an
earlier degree-six pair with four common neighbors. This also applies on
the $y$ side for $d=6$. For $d=5$ its sole private vertex touching $u\in K$
would yield $N[y]\subseteq N[u]$, already reduced. Hence the join creates
a degree-seven private vertex. Any other survivor dropping below degree three
adds at least $\sigma$ to the charged loss. Indeed such a survivor outside
the private sides loses only edges to $K$. Its full weight $w_i\ge2ig$
exceeds its charged loss of at most $ig$ by at least $3g$. Private vertices
in this last case have degree at least six. Thus either the measured drop is
already $b+\sigma$, or one can execute the high-vertex step immediately in
the child with minimum degree at least three. In the latter case assign that
child measure $\mu-\sigma$ for this one step. Both its outgoing drops were
checked with the reserve subtracted. Subsequent nodes use ordinary measure.

**Vertex selection.** After short edges, every degree-six neighbor of a
degree-six pivot has at least three outgoing edges, every degree-five
neighbor at least two, and every other neighbor at least one. With neighbor
degrees $t$, sum these three respective bounds and round upward to the
parity of $\sum_{i\in t}(i-1)$ to obtain $L(t)$. This bounds $f$ from below.
As above write $s$ for the number of distinct endpoints and let $q$ count the
endpoints of degree less than six. The exterior loss is at least
$(2f-s+q)g$. At a lower-degree endpoint *all* nonzero marginals from degree
three onwards are at least $2g$, and $w_i\ge2ig$ covers drops below two.
At degree six the first loss is charged at $g$. The proof checks the
ordinary vertex row with the following threshold in place of $L(t)$ at
four exceptional profiles, using $L(t)$ at all others.

|Sorted $t$|$L$|Required exterior loss in units of $g$|
|---|---:|---:|
|$4,6,6,6,6,6$|16|18|
|$5,5,6,6,6,6$|16|17|
|$5,6,6,6,6,6$|17|19|
|$6,6,6,6,6,6$|18|22|

In the first profile the only problematic value is $f=16$ by parity.
The degree-four neighbor then sends one edge, forcing its endpoint $z$ in
the include case. If at least three edges go to $z$, the repeat count alone
suffices. Otherwise the extra loss beyond the $f$ single-edge charges is at
least $w_3-2g\ge2g$ from deleting $z$. Thus this profile always has a
qualifying ordinary or forced branch.

It remains to prove that the last three profiles cannot fail at every pivot
except for a solvable regular component. Suppose all pivots fail. At a
degree-six center with one or two deficient neighbors all those neighbors
have degree five. The internal neighborhood graph has maximum degree two.
It must have six edges, since otherwise $f$ increases by at least two over
its tabulated minimum. Thus every vertex in this neighborhood has internal
degree two. With two deficient neighbors, failure implies $f-s=q=0$. Take
one deficient neighbor $u$ and one of its two exterior neighbors $z$. Then
$z$ has degree six and has the deficient neighbor $u$, so every vertex of
$N(z)$ has internal degree two. Yet $u$ can have at most one neighbor inside
$N(z)$, its other exterior neighbor, by the absence of repetitions. This
excludes the two-deficient case. With one deficient neighbor, failure implies
$(f-s)+q\le1$. At least one of its two exterior vertices $z$ has degree six.
For $u$ to have internal degree two at $z$, at least one of its two neighbors
internal at the original pivot must also touch $z$. Hence $f-s\ge1$ and
$q=0$. Both exterior vertices now have degree six, and both require a
repetition. This is incompatible with $(f-s)+q\le1$. Connectedness therefore
leaves only the regular case.

In the six-regular case every internal neighborhood graph has maximum degree
two and five or six edges, since four or fewer already give $f\ge22$. At
five edges $f=20$ and failure allows at most one repetition. The neighborhood
is a six-vertex path, a five-cycle with an isolated vertex, a four-cycle
with an edge, or a triangle with a three-vertex path. This list follows
by decomposing a graph of maximum degree two into paths and cycles, with
exactly one path component here, counting an isolated vertex as a path.
In the first three cases choose a walk $u_1u_2xu_4u_5$ of four consecutive
edges, closing up only if it is the four-cycle. At $x$ the neighborhood
contains $v,u_2,u_4$ on the inside and three outside. The two internal
neighbors $u_2,u_4$ are nonadjacent. At most one can touch one of those
outside vertices, by the repeat bound at $v$. Hence at least one has internal
degree one at $x$, so $N(x)$ has at most five edges. Thus $f_x\ge20$.
The ends $u_1,u_5$ each touch $v$ and an internal neighbor of $x$. If they
coincide they touch three neighbors of $x$. Either way $f_x-s_x\ge2$, giving
the required 22. In the triangle-plus-path case choose an endpoint $x$ of
the path that shares no exterior neighbor with its middle vertex. At most
one endpoint could share one, since there is only one repeat. The neighborhood
of $x$ has an isolated edge and four other vertices, so to reach five edges
those four must be a cycle. The preceding four-cycle argument now applies.

Thus all neighborhoods have six edges. These are six-cycles or two disjoint
triangles. For a six-cycle labeled successively $1,\dots,6$, consider the
neighborhoods at $2$ and $5$. All their internal degrees must be two. At
$2$, both $1$ and $3$ already touch $v$ and must also touch some exterior
neighbor of $2$ since $1$ and $3$ are nonadjacent. Similarly $4,6$ share
exterior neighbors with $5$. Assign one exterior vertex to witness each
of the four pairs $12,23,45,56$. These four pairs form a forest. A witness
touched $j$ times can account for at most $j-1$ assigned forest edges.
Therefore $f-s\ge4$ and $f+(f-s)\ge22$. This leaves precisely the terminal
where all neighborhoods consist of two disjoint triangles.

**Line-graph terminal without a matching theorem.** Recover each maximal
four-clique from a triangle of a vertex neighborhood and that vertex.
Each original vertex belongs to exactly two cliques, and they meet in only
that vertex. The clique incidence graph $J$ is simple and 4-regular, with
one edge per original vertex as in the degree-seven construction. Here $J$
need not be bipartite. For $N=|V(J)|$ and $n=|E(J)|$ we have $n=2N$.
The following deterministic polynomial-space maximum matching algorithm
takes $O^*(2^{\lceil N/2\rceil})$, which fits because
$118922^4>2\cdot100000^4$. This bound is used only on this terminal.

Pad $J$ with an isolated vertex if needed, and partition the vertices into
$b=\lceil N/2\rceil$ fixed pairs. A visit to a pair enters at one endpoint
and exits at the other. Form oriented words of visits, using edges of $J$
from each exit to the next entry. A path word of length $l$ records $l-1$
edges. A cycle word also requires and records an edge from its last exit
to its first entry. It records $l$ edges. For each subset of allowed pairs
count ordered sequences of such words with exactly $b$ visits and each
possible number of recorded edges. Repetitions are allowed in this count.
For each starting entry, a walk DP indexed by length and current entry counts
all path words and, by testing the closing edge, all cycle words. A second
DP appends a word, adding its visit and edge counts. Both DPs have polynomial
size and the integers have polynomial bit length. For example all sequences
with $b$ visits have at most $(2N+2)^b4^b$ encodings before testing edges.

Sum the counts with sign $(-1)^{b-|S|}$ over the allowed pair subsets $S$.
Inclusion-exclusion cancels each sequence missing a pair. A surviving sequence
visits all pairs exactly once and its recorded edges form a matching because
each entry and exit is used at most once. Conversely the union of any matching
with the fixed pairs decomposes into alternating paths and cycles, allowing a
doubled edge when the matching uses a fixed pair. Orient and order the components
to obtain a counted sequence. Thus the largest edge count with positive
coefficient is the matching number. Duplicate encodings have positive
multiplicity and do not affect this test. To recover a witness, try deleting
each edge, retaining the deletion whenever the matching number stays the same.
Every edge of the final graph is necessary and hence belongs to every maximum
matching in it. Its edge set is the desired witness. This completes the
degree-six implication from H5.

## Audit of the published upper layers

Section 8 of the original paper uses the inequality $18(w_7-w_6)\le w_3$.
With its printed weights the left side is $65088/100000$ and the right side
is $65077/100000$. The failed inequality is a property of that certificate.
The certificate above raises $h_3$ and uses all seven-neighbor multisets.
The published recurrence (27) has a second issue at five degree-seven and
two degree-six neighbors. Its normalized mass is strictly above one even at
the paper's printed base. Parity raises the no-satellite lower bound of
19 boundary edges to 20 in this case. [Equations
(19) and (34)](https://arxiv.org/pdf/1312.6260#page=22)

The separate `published_audit.py` checks the displayed degree-six recurrence
endpoints and degree profiles, the degree-seven profile bound before its
relaxation, and the degree-eight recurrence system. The largest degree-six
branch is the shifted special case after (10). For degree eight the largest
ordinary branch has eight degree-eight neighbors. The degree-seven transfer
in (45) fails at the exact printed degree-eight weights and base. The new
upper layer uses a different weight table and checks that transfer directly.
In the replacement degree-six layer the verifier separately checks 3,360
short-edge rows, including heterogeneous degree patterns. [Degree-five primary paper](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2013/2013-003.pdf)

The exact maximizing pairs of drops at the respective printed bases are
$(286709,541043)/U$ in degree six, $(132728,861472)/U$ in degree seven,
and $(109288,941796)/U$ in degree eight. For each layer the lower mass
enclosure of this row strictly exceeds every other row's upper enclosure.
The degree-eight row is equation (43) at eight degree-eight neighbors.
Its first drop is $1+8(1-w_7)$ and its second is $9+36(1-w_7)$.
The five-step proof replaces this single regular-neighborhood estimate.

The stage allowances can be synthesized for fixed weights by setting
$F_5=1$ and taking the maximum of $F_{r+1}c^{-a(t)}+c^{-b(t)}$
over the allowed profiles at each preceding stage. Feasibility amounts
to $F_0\le1$ together with the other upper-layer constraints. Joint
search at fixed $c$ may use variables $w_i$ and $\log F_r$: after
division by $F_r$, each stage constraint is a sum of exponentials
of affine functions of those variables with upper bound one. The tables
above are explicit rational feasible witnesses. The verification of
their feasibility is independent of a numerical optimizer.

## A degree-five algorithm conditional on degree four

**H4.** Suppose MIS on maximum-degree-four graphs takes deterministic
polynomial-space time $O^*(1.13760^{\mu_4})$ with weights
$(0,0,0,62225,U)/U$. This section derives H5. Every accepted lower-layer
step is also valid below maximum degree five. At that boundary one may
instead invoke H4 as soon as desired.

Use base $B=117366/U$ and weights $p_i$, in units of $1/U$, given by
$(0,0,0,50750,82426,U,150750,174800,197200)$ for degrees zero to eight.
Extend above eight with constant marginal $g=17574/U$. Write $s=p_3$,
$h=p_4$, $\lambda=\sum_v p_{d(v)}$. The first six weights fit
under the interface H5. Direct finite checks give monotone weights,
$g\le p_i-p_{i-1}\le s$ for $i\ge3$, and $p_{i+j-2}\le p_i+p_j$ for
$i,j\ge2$. For the last inequality it suffices to test $i,j\le8$ and
$p_j\ge(j-2)g$ for $2\le j\le8$, since the tail is linear.
Apply the same isolated-vertex, leaf, simplicial, degree-two fold, component,
and dominance rules as above.

If two degree-three vertices have the same three neighbors, they are
nonadjacent. In an optimum using at most two of those neighbors, replace
them with the twins; if one twin was already selected the other can be added.
When the neighborhood contains an edge, delete the twins and the neighborhood
and restore both twins. When the neighborhood is independent, replace the
five vertices by one token adjacent to all the neighborhood's outside
neighbors. Taking the token restores all three neighbors, and omitting it
restores the twins. Both lifts add two to the represented optimum. For original
neighbor degrees $i,j,k$ the token has degree at most $i+j+k-6$; applying
the two-vertex folding inequality twice bounds its weight by $p_i+p_j+p_k$.
The other surviving degrees weakly decrease. Both rules lose at least $2s$.

For a triangle $vbc$ with $N(v)=\{a,b,c\}$, suppose $a$ has no edge to
$b,c$. Some optimum uses $v$ or $a$ by exchanging the sole possible member
of $\{b,c\}$ for $v$ whenever both endpoints are absent. Delete $v,a$ and
join $A=N(a)\setminus\{v\}$ completely to $\{b,c\}$. An independent set
in the new graph misses one side of the join and lifts by adding the
corresponding endpoint. Conversely removing the chosen endpoint from a
canonical optimum leaves an independent set in the new graph. When $|A|=2$
and any cross edge exists, at most one vertex per side can increase degree,
each by at most one. The removed weight $2s$ covers both increases. When
$|A|=3$ and at least two old cross edges meet the same vertex in $\{b,c\}$,
at most one member of $A$ can increase, by one, and only the other member
of $\{b,c\}$ can increase, by at most two. The checked marginal bounds
$p_{i+1}-p_i\le s$ and $p_{i+2}-p_i\le h$ cover both with the removed
weight $s+h$. This reduction strictly shrinks the graph.

**A separator of size at most two.** In a connected graph of minimum degree
three and maximum degree at most five, enumerate cut vertices, then pairs of
vertices. For the first separator $Z$ let $X$ be a smallest component of $G-Z$
and $Y$ the rest. Each member of $Z$ has a neighbor in $X$, by minimality of
the separator and connectedness. For each independent $S\subseteq Z$, the
best solution with boundary $S$ has size

$$|S|+\alpha(X-N(S))+\alpha(Y-N(S)).$$

There are at most four such states and witnesses concatenate. If $|X|\ge26$,
then $|Y|\ge26$ as well. Each of the at most eight recursive calls removes
one entire side of original weight at least $26s$. Remaining degrees weakly
decrease. Both verifiers establish $8B^{-26s}\le1$.

Suppose $|X|\le25$. Solve the four bounded subproblems on $X$ by enumeration
and save their witnesses. Put $a=\alpha(X)$ and
$L(S)=a-\alpha(X-N(S))$. These integer losses are nonnegative and monotone.
The benefit of selecting $S$, relative to the empty state, is $|S|-L(S)$.
A state having benefit no larger than that of a subset can be discarded,
since the subset permits every exterior solution that the larger state permits.
Keep precisely the singleton corners of benefit one. Two such corners may be
used together exactly when the pair is independent and has benefit two.
Otherwise join them by an edge. There is one further possibility. If both
singletons are discarded and the independent pair has benefit one, keep a
single token adjacent to the union of their neighbors in $Y$. Selecting it
represents the pair. To see this exhausts the possibilities, benefit two for
the pair requires both singleton losses to be zero. Benefit one for the pair
is matched by any retained singleton it contains. All other pair benefits are
matched by the empty state. This calculation is formalized in
$\texttt{DegreeFive.cutStates}$ for each outside availability pattern.
Losses above two all give the same maximum with the empty-state benefit.

Delete $X$, solve the represented instance, and restore the selected corners
and their saved witness on $X$. Its optimum is the represented optimum plus
$a$. A retained singleton loses at least one incident edge to $X$, paying
for a possible added edge to the other corner. A joint token has degree at
most $d(u)+d(v)-2$ and costs at most the sum of the corner weights. Degrees
in $Y$ weakly decrease. Thus the one recursive call drops at least the
original weight of $X$. This proof requires neither a ratio between the
weights of the two sides nor a rounded decimal charge for a cut.

**A cubic neighborhood with three levels.** Suppose the breadth-first
levels at distances one, two and three from $v$ have sizes $3,6,12$,
respectively, and all vertices through level three have degree three.
Assume the first two levels have no internal edges. The level sizes imply
that each noncentral vertex in these levels and in level three has a
unique parent. Require also that the two children of any level-two vertex
are nonadjacent. Fix the first level-one vertex $z$ by label and let $Q$
be its four descendants in level three. The two contacts of each member
of $Q$ other than its parent must give eight distinct degree-three
vertices outside $Q$ and the first two levels and center. Contacts may
lie elsewhere in level three. The two contacts of the first vertex of
$Q$ must be nonadjacent.

Let $e=2s-h$. On including $v$, delete $N[v]$. The four removed vertices
cost $4s$. Six level-two vertices lose weight $s$ apiece. Fold all six,
using their disjoint pairs of children. Each pair was originally worth
$2s$ and its token ultimately costs at most $h$, including when other
pairs have edges to it. No other surviving old degree increases. The
total drop is at least $b=10s+6e$.

On excluding $v$, the center and its three newly degree-two neighbors
lose $4s$ in total. Fold all three, giving drop $a=4s+3e$. Each new token
has four distinct degree-three neighbors in level three. Branch on one
token $z$ immediately. Excluding it costs $h+4s$, and one of those four
neighbors can be folded with its two cubic contacts for at least $e$
extra. Including $z$ costs $h+4s$ for its closed neighborhood and another
$8s$ from the eight distinct contacts. Those in other first branches
still have degree three, since their unique old parent was replaced by
one token. Shared contacts beyond this neighborhood
can only reduce a folded token's degree. The three final drops, in units
of $1/U$, are $(621944,564722,951648)$. Both verifiers bound their total
mass by $9920990762952543/10^{16}$. Lifting the second decision and then
the first uses the degree-two exchange already proved. Every cubic graph
of girth at least seven satisfies these hypotheses. Collisions of two
tree paths through level three give cycles of length at most six. For
the additional test within one first branch the tree distance between
two of the four members of $Q$ is at most four. Adjacency or a shared
contact would close a cycle of length at most six. The two contacts of
one member cannot be adjacent because that would form a triangle. This
covers the initial branch for all cubic graphs of girth at least seven.

**Bipartite terminals.** Two-color the graph. Find a maximum bipartite
matching by the augmenting-path argument used in the degree-seven layer.
From unmatched left vertices reach across unmatched edges to the right
and matched edges back to the left. Every reached right vertex is matched,
by maximality of the matching size. Its mate is reached. The complement of
the reached left vertices together with the reached right vertices, i.e.
$(L\setminus R_L)\cup R_R$, covers all edges: a reached left vertex has
every neighbor reached on the right, including its own mate if it has one.
Each matched edge pays for exactly one cover member; no unmatched vertex is
in the cover. Thus its complement is maximum independent, since any vertex
cover uses at least one endpoint of each matched edge. The implementation
also recognizes degree-five line graphs whose two maximal cliques through
each vertex have sizes three and four. The same incidence and matching
proof as in the degree-seven layer gives a polynomial terminal.

More generally, if every open neighborhood is the disjoint union of two
nonempty cliques, each incident edge belongs to exactly one maximal clique.
The two cliques through a vertex are recovered by adding it to the two
components. Distinct maximal cliques cannot share an edge. The resulting
simple root graph has one vertex for each maximal clique and one edge for
each input vertex. Independent sets correspond exactly to matchings of the
root. The following polynomial procedure also works when the root is
nonbipartite. [Edmonds' contraction theorem and a formal proof](https://doi.org/10.1007/s10817-026-09747-y)

Given a matching $M$, root a forest at every uncovered vertex. Scan the
neighbors of vertices at even depth. At an unseen neighbor, add it and then
its matched partner as the next two levels. The partner exists since all
free vertices were roots; the partner is unseen since the forest already
contains matched vertices in pairs. An edge between even vertices in
different trees joins two root paths into a simple augmenting path. Flip
its edges and return. If the search ends without an even–even edge, no
augmenting path exists. Along any such path, even positions would stay
even in the forest: every neighbor of an even vertex is odd and each odd
vertex's matched partner is even. The last vertex would be odd and matched.
Any larger matching would give an augmenting path by symmetric difference.

An edge between even vertices of the same tree closes an odd cycle $C$.
Their lowest common ancestor $b$ is even, since an odd vertex has only
one child. Switch matching status on the even-length root-to-$b$ path.
This preserves cardinality and exposes $b$. The other vertices of $C$
are matched around the cycle. Contract $C$ to a free vertex and recursively
seek one improvement of the outside matching. To prove this decision is
exact, consider an augmenting path of the switched matching in the original
graph. If it meets $C$, at least one free endpoint lies outside $C$.
From that end, truncate the path at its first visit to $C$. The entering
edge is unmatched, so contraction gives an augmenting path. A disjoint
path survives unchanged. Conversely any improved matching after contraction
lifts: choose an original representative of each edge, leave its contact in
$C$ available, and pair up the remaining vertices along the cycle. If no
contact is used, leave $b$ available. This restores exactly
$(|C|-1)/2$ edges, the same number lost at contraction. Each improvement
increases cardinality by one. Each contraction within its search decreases
the order by at least two. Rebuilding the forest and graph at each step
therefore uses polynomial time and space.

**Branches checked on their actual children.** For a maximum-degree
vertex $v$ and a nonneighbor $t$ with at least three common neighbors $K$,
try deleting $\{v,t\}$ or deleting $K$. Every solution using $v$ or $t$
misses $K$, so one child attains the optimum. Also try omitting $v$ or
including it together with its extending grandchildren, using the exchange
proved above. If $v$ is removable, its deletion suffices. In each candidate
child, apply degree-zero, degree-one and degree-two rules until the minimum
degree is at least three or the graph is empty. Calculate each resulting
drop in $\lambda$ exactly. Accept the branch when all drops are positive
and the upper enclosures for their $B$-masses sum to at most one. There
are polynomially many trials. Each uses polynomial time and space. Store
the reduction history to lift the better witness on return. To make acceptance
monotone in the measured drop, let $Q$ enclose $B^{-10/U}$ from above in
units of $1/S$ and put $T_0=S$, $T_{i+1}=\lceil T_i Q/S\rceil$. The
integer sequence is nonincreasing since $Q\le S$. For a drop $d/U$ use
$T_{\lfloor\min(d,32U)/10\rfloor}/S$ as the upper bound. Clipping and
rounding down the exponent both preserve this direction. The finite rows
used to justify selection pass with these same enclosures.

When no individual branch passes, try one more decision in either or both
normalized children of a vertex branch. Besides the usual include/exclude
choice, try taking $u$ or taking $a$ when $N(u)=\{a,b,c\}$ and $bc$ is
an edge. An optimum missing both $u$ and $a$ uses at most one of $b,c$;
replace that vertex by $u$, or add $u$ if both are absent. This establishes
coverage for this choice. Each possible grouped step has at most four
children. Test the sum against one using their total drops from the first
parent. Optimizing these costs separately on each side is valid since the
costs add. The trial count stays polynomial. Instances of at most eight
vertices left after this test cost a constant by direct enumeration.

This test always accepts a vertex step when the maximum degree is at least
six and no earlier step is used. With $D_i=p_i-p_{i-1}$ it suffices to bound
the drops $p_6+6D_i-g$ and $p_6+6p_i-g$ at homogeneous neighbor degrees
$3\le i\le9$. Convexity then applies to any six neighbors, degrees above
nine have the same marginal, and every other incident vertex can be
omitted from the lower bound. Forced inclusions increase the deletion
set, and the normalizations weakly decrease weight. In the remaining
three-connected graphs at degree five the specific coverage arguments follow.

### Coverage at a five-regular node

On every connected five-regular graph, the solver can take a certified step.
Its children can be irregular. Their running-time analysis is a separate
induction obligation.

First suppose a nonadjacent pair has $k\ge3$ common neighbors. Trying this
pair gives drops at least $2+k(1-s)+(10-2k)g$ and $k+2$. In the second
child the two vertices fall to degree at most two. All three rows $k=3,4,5$
pass. In the remaining case, every distance-two vertex has at most two
neighbors in the pivot's open neighborhood. If adjacent vertices have three
or more common neighbors, an endpoint is removable by dominance or it has an
extending grandchild. Taking that grandchild also removes at least three of
its neighbors outside the pivot's closed neighborhood. Thus the include
child costs at least ten and the exclude child at least $1+5g$. This row also
passes; incompatible forced vertices give a unary deletion. We may now
assume **every pair of distinct vertices has at most two common neighbors**.

For a pivot $v$, write $f=20-2e(G[N(v)])$ and let $r$ count
distance-two vertices hit twice. The exterior loss in its include branch
equals $fg+r(D_4-g)$, since a single hit costs $g$ and a double hit costs
$g+D_4$. By the certified regular rows a pivot succeeds if $(f,r)$ is at
least one of $(14,0),(12,3),(10,5)$ coordinatewise.
If no such vertex exists, every open neighborhood has maximum degree two
and four or five edges. The possibilities are $C_5$, $P_5$, a triangle plus
an edge, or $C_4$ plus an isolated vertex. The last gives three common
neighbors for opposite cycle vertices, including the pivot. In the
absence of $P_5$, two vertices with neighborhoods of different remaining
types cannot be adjacent. The $C_5$ endpoint has two common neighbors
with the other endpoint and these are nonadjacent. At the triangle-plus-edge
endpoint there is either one common neighbor or two adjacent common neighbors.
If all neighborhoods are triangle plus edge the line-graph terminal applies.
If all are $C_5$, the two endpoints of each edge in $N(v)$ have a second
common neighbor outside $N[v]$. These five witnesses are distinct by the
two-common-neighbor bound at $v$. Hence $(f,r)=(10,5)$.

It remains to consider a pivot $0$ whose neighbors induce the path $1$ to
$5$ in order. It has $f=12$. If it fails, at most two outside vertices
attach twice to the path. Record each as an unordered pair of path indices.
They cannot attach to indices two apart, since these already share $0$ and
the intervening path vertex. The same pair cannot appear twice either, since
the two indices already share $0$. Complete the five groups of outside
contacts to sizes $(3,2,2,2,3)$ with distinct singleton contacts. This
enumerates every possible incidence pattern, up to relabeling. Number repeated
contacts lexicographically starting at $6$, then singleton contacts by their
path index. For each pattern, enumerate subsets of the possible edges joining
two contacts in the same group. Together with the required path and incidence
edges these determine *all* internal edges of each $N(i)$, $1\le i\le5$.
The recorded graph also supplies lower bounds on $r_i$: any already recorded
outside vertex receiving two edges from $N(i)$ remains such a vertex in the
full graph. This last inference uses that all five neighbors of $i$ are
already known. Discard any pattern with a recorded degree above five or
more than two witnessed common neighbors for any pair.

The finite loop in the verifier enumerates 12,896 surviving labeled
projections before the pivot test. Exactly one lacks a qualifying pivot
among $1,\ldots,5$ on this information. Its repeated contacts are
$6=(2,3)$ and $7=(3,4)$. Its extra same-group edges are
$67,\,6\,11,\,7\,12$ and the two triangles on $8,9,10$ and $13,14,15$.
Here endpoints separated by a thin space are individual vertex numbers.
To make the output independent of this notation, the following rows give
the known neighbors needed to finish.

|Vertex|Known neighbors|
|---|---|
|2|0, 1, 3, 6, 11|
|3|0, 2, 4, 6, 7|
|4|0, 3, 5, 7, 12|
|6|2, 3, 7, 11|
|7|3, 4, 6, 12|

Let $x$ be the remaining neighbor of $6$. It cannot be any of the full
vertices $0,\ldots,5$. It cannot be $12$ since then $3,12$ would have
three common neighbors. The pair $7,11$ cannot be adjacent: $3,11$ would
share $2,6,7$. If $x$ is adjacent to $7$, vertex $3$ has five repeated
contacts $1,5,11,12,x$ and succeeds. Otherwise $x$ misses $7$.
If $x$ is adjacent to $11$, vertex $2$ has $f=12$ and three repeated
contacts $4,7,x$ and succeeds. Otherwise the only internal edges of $N(6)$
are $\{2,3\},\{2,11\},\{3,7\}$. Indeed $x$ cannot be adjacent to $2$ or
$3$, whose neighborhoods are full. Thus $f_6=14$. This proves the regular
case, including all extensions of the exceptional projection.

### Mixed degrees without a degree-five/three edge or a forced neighbor

There is also a certified step for every connected maximum-degree-five graph
satisfying the following two conditions. No degree-five vertex is adjacent
to a degree-three vertex. At every degree-five pivot every neighbor sends at
least two edges outside its closed neighborhood. Assume minimum degree at
least three, as ensured by simplification.

First handle a nonadjacent pair $v,t$ with $d(v)=5$, $d(t)=d$ and
$k\ge3$ common neighbors $K$. Each common neighbor has degree four or five.
Write $i_u=d(u)$. Deleting both endpoints costs at least
$1+p_d+\sum_K(p_{i_u}-p_{i_u-2})+(5+d-2k)g$. The last term counts the
distinct private neighbors. Deleting $K$ costs at least
$1-p_{5-k}+p_d-p_{d-k}+\sum_K p_{i_u}$. If either endpoint becomes a leaf,
its sole surviving neighbor must also disappear in the leaf normalization,
giving another $s$ from a vertex outside $K,v,t$. In detail, a leaf can
disappear before its turn only by deletion with its support; if its support
is deleted first, its weight has already been captured. If $d=3$, all three
members of $K$ have degree four because they touch both a degree-three and a
degree-five vertex. There is at most one edge in $K$, since a member adjacent
to both others would have closed neighborhood containing $N[t]$. Consequently
at least four edges from $K$ go beyond $K,v,t$. Any two give a further
total loss of at least $2g$: if both hit one vertex it loses at least
$2g$, including a degree-three vertex dropping below two. These drops pass
for every $d,k$ and common-degree multiset. Thus we may henceforth exclude
nonadjacent pairs with a degree-five endpoint and three common neighbors.
Together with the outgoing-edge assumption, this means every
pair involving a degree-five vertex has at most two common neighbors. For an
adjacent pair with endpoint of degree four the bound is one.

At pivot $v$, let $k$ count its degree-four neighbors. Count in $r$ each
distance-two endpoint that has degree at most four or is hit twice, counting
an endpoint only once. With $D_4=h-s$, exterior loss is at least
$fg+r(D_4-g)$. A low single hit costs at least $D_4$. A double hit
at degree five costs $g+D_4$. At degrees three and four a double hit costs
the full vertex weight, at least $g+D_4$. The following pairs $(f,r)$
therefore suffice, by the vertex rows of the exact certificate.

|$k$|Sufficient pairs|
|---|---|
|0|$(14,0),(12,3),(10,5)$|
|1|$(13,0),(11,2)$|
|2|$(12,0),(10,2)$|
|3|$(11,0)$|
|4|$(12,0),(10,1)$|
|5|$(10,0)$|

Since $f\ge10$ and $f\equiv k\bmod2$, the cases $k=3,5$ always succeed.
Suppose no pivot succeeds. A pivot with $k=1,2,4$ must have respectively
$f=11,10,10$ and $r\le1,1,0$. The five-vertex neighborhood enumeration
can now use the same method as for $P_5$ with the following changes.
Give indices $1,\ldots,k$ degree four, the rest degree five. Enumerate all
internal graphs with $(20-k-f)/2$ edges, requiring at least two outgoing
contacts at each index. Retain one representative modulo permutations
preserving degree. Each exterior contact has a singleton attachment or,
if $r$ permits it, one repeated attachment to distinct indices. Mark at
most one contact as low, assigning it degree three or four. If there is
both a repeated and a low contact they must coincide. Enumerate all edges
within each contact group, reject degrees above their assigned values and
violations of the three structural hypotheses witnessed by recorded edges.
For every degree-five index, all its neighbors, their degrees, and the
edges internal to its neighborhood are now known. Use its exact $f$ and
the lower bound on $r$ from its recorded distance-two contacts.

|$k$|Admissible projections|Projections surviving all five index tests|
|---|---:|---:|
|1|5,712|38|
|2|1,544|58|
|4|32|0|

The checker tests a further property of **every** surviving projection:
the center neighborhood is the edge $12$ and the triangle $345$.
In particular every degree-five vertex adjacent to a lower vertex has
neighborhood $K_2\sqcup K_3$, with its lower neighbors in the $K_2$.
At most one exterior contact at such a vertex is low or repeated.

Consider next a degree-five pivot with $k=0$. As in the regular proof its
neighborhood is $C_5$, $P_5$ or $K_2\sqcup K_3$. For a $P_5$ pivot $v$,
each interior path vertex shares two **nonadjacent** neighbors with $v$.
It cannot be a mixed vertex, whose only incident edges with two common
neighbors have those common neighbors in a clique. Each path endpoint
shares one neighbor with $v$. If it were mixed, its $K_2$ side would
consist of $v$ and that common neighbor, both degree five. Neither side
could contain its required lower neighbor. Thus all five path vertices
have $k=0$, and all the distance-two contacts have degree five. The $P_5$
enumeration and residual proof above apply. In the residual projection
the last neighbor $x$ of vertex $6$ could now have degree four. In the
last case this only changes $f_6=14$ at $k=0$ to $f_6=13$ at $k=1$;
both qualify. Degree three for $x$ is excluded by adjacency to $6$.
Hence there are no $P_5$ vertices under the failure assumption. A $C_5$
vertex cannot touch a mixed or pure $K_2\sqcup K_3$ vertex by the same
two-nonadjacent-common-neighbors argument. Connectedness leaves only the
all-$C_5$ component already handled, or all degree-five neighborhoods
equal to $K_2\sqcup K_3$.

To finish, recover a line graph even when a low vertex has extra edges
across its neighborhood cliques. Let $u$ have degree four and neighbor
$v$ of degree five. Write $N(u)=\{v,a,x,y\}$ where $a$ is the other
member of the $K_2$ containing $u$ in $N(v)$. The contacts $x,y$ are
outside $N[v]$. Since at most one is low, name a degree-five one $x$.
The mixed vertex $x$ has exactly one common neighbor with $u$, either
$a$ or $y$. If it is $a$, then $x$ is a repeated contact at $v$. Thus
$y$ has degree five, is not adjacent to $a$, and cannot be adjacent to
$x$ since $x,u$ already share $a$. But $y,u$ would then share nobody,
contrary to the $K_2$ at the mixed vertex $y$. Hence $xy$ is an edge
and $xa$ is absent. The neighbors of $u$ partition into the edges $va$
and $xy$, each with a high endpoint. Each edge together with $u$ is the
unique three-clique through its low–high edge, by the common-neighbor
bound. The only possible extra edge in $N(u)$ is $ay$; when present,
$a,y$ must both be low because each high endpoint already has its unique
common neighbor with $u$.

Every other low neighbor of $u$ lies in one of these two triangles with
a high neighbor. In particular it too has degree four, and the set of
degree-five vertices and their neighbors is closed under adjacency.
Connectedness covers the whole component. Collect the two maximal cliques
through every high vertex. Each low vertex belongs to precisely its two
triangles just identified, one for each neighboring pair at that vertex.
Every vertex therefore belongs to two collected blocks and they partition
its incident edges. Using blocks as root vertices and input vertices as
root edges gives a simple root with exactly the input adjacencies as edge
intersections. The implementation checks those identities and solves the root
by the odd-cycle contraction matching algorithm. A low-only triangle can
produce the extra $ay$ edge locally without changing any root adjacencies.
This proves coverage under the two stated hypotheses. Small separators,
twins and short funnels may of course take precedence.

### Common pairs involving a degree-three neighbor

Allow arbitrary degree-three neighbors again. For the nonadjacent pair
$v,t$ with $d(v)=5$, $d(t)=d$, $k=|K|\ge3$, each degree-three common
neighbor $u$ has one further neighbor $z_u$ outside $K$; otherwise its
closed neighborhood is contained in that of $z_u$. The $z_u$ are distinct
by the twin reduction. In the child deleting $v,t$, each $u$ is a leaf.
Processing leaves before folds removes every support $z_u$. If another
leaf removes the support first, it already pays the charge. Put $\ell$
equal to the number of these supports. When $d=4,5$ the exclude drop is
at least
$$1+p_d+\sum_K(p_{i_u}-p_{i_u-2})+\ell s+\max(0,5+d-2k-\ell)g.$$
This subtracts all possible overlaps between supports and private neighbors.
For the second child use the previously given loss from $v,t,K$ and the
leaf bonus if $d-k=1$ or $5-k=1$. For $(d,k)=(5,3)$ add $2g$ from
edges leaving $K$ beyond $K,v,t$. There are at least two such edges:
if $K$ has no internal edge it sends at least three. If it has one edge
or is a path, each internal-degree-one endpoint must send an edge by
dominance against its neighbor in $K$. In a triangle with at most one
outgoing edge, two members have the same closed neighborhood. Even when
the two edges hit one vertex the loss covers $2g$. All profiles pass.

For $d=3$, let $K=N(t)$. It has at most one internal edge by dominance.
If it has one, write that edge as $bc$ and its remaining member as $a$.
Vertices $b,c$ have degree at least four by dominance against one another.
Vertex $a$ also has degree at least four: if it had degree three then
$a$–$t$–$\{b,c\}$ would be a short funnel, since $v$ touches $b,c$.
Some optimum includes $a$ or $t$, by the funnel exchange. On taking $a$,
delete $a,v,t$ and at least two other neighbors of $a$ outside $K$.
Both $b,c$ lose at least two edges. This costs
$1+h+3s+2(1-s)$ since $p_i-p_{i-2}\ge1-s$ for $i=4,5$. On taking $t$,
the deletion costs $s+3h$, the degree-two remnant of $v$ loses one unit
of weight, and the two outside neighbors of $a$ each lose at least $g$.
These are the two drops of the verified funnel row.

If $K$ is independent, none of the tips $z_u$ can be adjacent to $v$.
Otherwise $u,v,z_u$ form a triangle and the opposite endpoint $t$ has
degree three; both other neighbors of $t$ are joined to $v$, making it
a short funnel. Thus the two private neighbors of $v$ are disjoint from
the tips. For the first child the drop is at least
$1+s+2g+\sum_K(p_{i_u}-p_{i_u-2})+\sum_u p_{d(z_u)}$, with the last
sum over degree-three common vertices. For the other child the drop is
at least $1+s+\sum_K p_{i_u}$ plus the greater of
$\sum_u D_{d(z_u)}$ and $\sum_K(i_u-2)g$. The first term uses distinct
tips; the second charges all outgoing edges of the independent $K$.
These charges hold even at a degree-three exterior vertex: if it lost
three edges, its neighborhood would be $K$, making it a twin of $t$.
All other exterior degrees cover their entire incident charge. The rows
for this case are precisely the profile-and-tip rows (22) in the verifier.
Thus any nonadjacent common triple with a degree-five endpoint is covered.

### Cubic neighbors and confining sets

Write $A=1+\sum_{u\in N(v)}D_{d(u)}$ and $I=1+\sum_{u\in N(v)}p_{d(u)}$
for the basic exclusion and inclusion costs of a degree-five pivot.
Suppose a degree-three neighbor $u$ will have two neighbors of degree
at least three in $G-v$. Process this degree-two vertex first. Adjacent
neighbors pay at least $2s$ in their deletion. Otherwise their degrees
$i,j$ are in $[3,5]$. If the token has degree at most five, the additional
drop is at least $g$: bound its degree by $\min(5,i+j-2)$ and check the
six unordered pairs. If the token has higher degree, the fold never
increases weight. Complete the low-degree normalizations. If the last
high vertex disappears, that step pays at least $g$ in ordinary weight.
A surviving vertex dropping from high to low pays a marginal of at least
$g$; all other terms, including the fold term, are nonnegative. A deleted
high vertex also pays this amount, including when it is an endpoint of a
fold with a low output token, since $p_6-p_5\ge g$. Hence either the total
exclusion drop reaches $A+g$ or a high vertex remains at minimum degree
three. In the latter case immediately branch there. The high-vertex rows
reserve $g$ from both child drops, so the complete exclusion subtree costs
at most $B^{-(A+g)}$ times the parent capacity. The implemented three-leaf
step charges its actual high-degree drops relative to the original parent.

When some degree-five vertex touches a degree-three vertex, prioritize
one such pivot for the existence proof. If it has no extending child,
each neighbor has at least two outgoing edges. Common triples have been
handled, so no exterior endpoint receives more than two. The inclusion
drop is at least $I+10g$. Each degree-three neighbor has both remaining
neighbors outside $N[v]$, and its exclusion has the reserve just proved.
The row $(A+g,I+10g)$ passes for every such profile.

If an extending child exists, begin with $S=\{v\}$. Whenever
$y\in N(S)$ sees exactly one member $s'\in S$, inspect its neighbors
outside $N[S]$. If none exist, delete $v$. If there is just one, add
that vertex to $S$ and continue. Otherwise try the next eligible $y$.
Each addition preserves independence. For soundness, if $v$ is absent
from any optimum, the exclude branch already attains the answer. Under
the other possibility every optimum contains $v$. Inductively, if all
of $S$ is mandatory, an optimum omitting the sole exterior vertex can
replace $s'$ by $y$, a contradiction. The zero-exterior case gives the
same contradiction unconditionally. Thus the two witnesses sought are
an optimum excluding $v$ or an optimum containing $S$. When closure ends
with $|S|>1$, every vertex meeting exactly one member of $S$ has at least
two neighbors outside $N[S]$.

Set $Z=S\setminus\{v\}$, $H=N[S]\setminus N[v]$, $p=|Z|$,
$q=|H\setminus Z|$, and $m=16916/U$. Every surviving endpoint of degree
three, four or five losing $j$ edges pays at least $jm$, by the incidence
table. Every $z\in Z$ touches at most two original pivot neighbors by
the no-common-triple property. Its other neighbors are in $H\setminus Z$.
Thus $p,q\ge1$. If $|H|\ge5$ the additional inclusion cost beyond $I$
is already $5s$. Otherwise $p+q\le4$. Let $k_3,k_4$ count the original
neighbors of degrees three and four. If $k_3=0$ in this part of the
existence proof, take this pivot only when **no** degree-five vertex
touches a degree-three vertex anywhere: otherwise the argument uses
one of those incident pivots instead. Under that global assumption, for
$q=1$ each $z$ necessarily has degree three and has two degree-four
contacts in $N(v)$, so $k_4\ge2$. For $q=2$ and $k_3=k_4=0$, every
$z$ touches at least one degree-five neighbor of $v$ and has weight at
least $h$. In all other small cases its weight is at least $s$.

Let $J$ upper-bound the number of original neighbors touched by $Z$:
use $\min(5,2p,k_4)$ if $q=1,k_3=0$, and $\min(5,2p)$ otherwise.
At least $5-J$ neighbors see just $v$ in $S$. If $p=1$, each of the
$q$ deleted outside neighbors also sees just one member of $S$.
These are distinct sources of at least two outgoing edges each. With
$z_{\min}=h$ in the exceptional $q=2,k_3=k_4=0$ case and $s$ elsewhere,
an additional certified cost is
$$E=p z_{\min}+qs+2\big(5-J+[p=1]q\big)m.$$
For $k_3=1$, the sole degree-three neighbor becomes the only degree-two
vertex after deleting $v$, so both its neighbors have degree at least
three and the exclusion reserve applies. For other profiles no reserve
is needed. The 141 rows for $|H|\ge5$ and the six possible small shapes
verify the drops $(A+[k_3=1]g,I+E)$, with $E=5s$ in the large case.
The executable can use the unshifted cost whenever it already passes.

This exhausts maximum degree five. Given H4, the transfer for degrees
three and four bounds the cost of a lower call by $B^\lambda$. The same
capacity and polynomial-space induction as in the higher layers gives
H5 under H4. The following sections replace H4 by a weaker cubic
hypothesis using the same degree-five weights.

### Complete coverage of a four-regular node under the degree-five weights

Assume the connected graph is four-regular. Instances of order at most
nine can be solved by direct enumeration. Write $D=h-s$, $a=h+4D$.
If nonadjacent vertices share three or four neighbors, branch by removing
the pair or removing its common neighbors. An independent set containing
either endpoint omits all common neighbors. Removing the pair drops every
common neighbor to weight zero, and every private contact loses $D$.
Removing the common neighbors drops both endpoints to weight zero.
This gives $(5h+2D,5h)$ and $(6h,6h)$. Hence assume every nonadjacent
pair has at most two common neighbors. After deleting any $N[v]$ an
exterior vertex loses at most two edges, each paying at least $D$ because
$h\ge2D$. When $N(v)$ is independent there are twelve outgoing edges,
giving the ordinary vertex branch $(a,5h+12D)$.

Suppose two adjacent vertices have at least two common neighbors. Start
the degree-five confining-set procedure at one endpoint $v$. The other
endpoint has at most one neighbor outside $N[v]$. If an exchange proves
$v$ removable, a unary child suffices. Otherwise closure yields $|S|>1$.
Indeed the available extension stays eligible until either it is selected
or another extension has already increased $|S|$. With
$H=N[S]\setminus N[v]$, every new member of $S$ has at most two of its
four neighbors in $N(v)$, by the nonadjacent-pair condition. It has at
least two neighbors in $H\setminus S$, so $|H|\ge3$.

* If $|H|\ge5$, inclusion costs at least $10h$.
* If $|H|=3$, there is just one new member $z$ of $S$ and there are two
  other new vertices. At least two original neighbors do not see $z$.
  They and the two new neighbors see just one member of $S$ apiece.
  When closure stops, each has at least two edges going outside $N[S]$.
  An exterior vertex losing $j=0,\ldots,4$ edges pays at least
  $j\lfloor Uh/4\rfloor/U$ by the weight table. Inclusion costs at least
  $8h+8\lfloor Uh/4\rfloor/U$.
* If $|H|=4$, $N[S]$ has nine vertices. Connectedness and order at least
  ten force an outgoing edge. The cut size is even because all degrees
  are even, so there are at least two outgoing edges. If their exterior
  ends coincide, that vertex pays $h\ge2D$. Otherwise each pays at least
  $D$. Inclusion costs at least $9h+2D$.

The exclusion child costs $a$ in each of these three rows. All pass.
It remains to handle graphs in which each $N(v)$ induces a matching.
The empty matching was handled above. If every matching consists of two
edges, each vertex lies in two triangles, and every graph edge belongs
to one triangle. Use triangles as root vertices and each original vertex
as the root edge between its two triangles. The triangles cannot share
two vertices, as their common edge would then lie in two triangles.
Adjacency in the original graph is exactly incidence at a root vertex.
The matching routine therefore supplies a maximum independent set.

Otherwise take $v$ for which $N(v)$ contains just one edge $yz$, and
write $x,b$ for its two other neighbors. Each of $vx,vb$ lies in no
triangle. Each of $x,b$ itself has a nonempty matching neighborhood,
and that matching cannot use its neighbor $v$. Among the three remaining
neighbors at most one matching edge fits. Thus each of $v,x,b$ lies in
exactly one triangle. Some maximum independent set contains at least one
of $v,x,b$. If an optimum omitted all three, its only possible neighbors
of $v$ would be $y,z$, of which at most one is selected. Replace the
selected neighbor by $v$, or add $v$ if neither is selected. Consequently
it suffices to try three inclusions and take the largest witness. Each
closed neighborhood emits ten edges and costs at least $5h+10D$.
The three-way inequality $3B^{-(5h+10D)}\le1$ is verified in Python and
Lean. The algorithm may try this rule earlier whenever its directly
measured children pass. This proves coverage at every four-regular node.
Its children can have mixed degrees; those cases are analyzed below.

### Mixed degrees three and four without triangles or 4-cycles

In a connected graph of minimum degree three and maximum degree four,
let $v$ have degree four, with $k$ neighbors of degree three. Suppose
the four neighbors are independent and the sets $N(u)\setminus\{v\}$
over these neighbors are disjoint. These hypotheses hold at every
degree-four vertex when the girth is at least five. Put
$F=2h-p_6=14102/U$. This is at most $p_i+p_j-p_{i+j-2}$ for every
$i,j\in\{3,4\}$. In the exclusion child, process the $k$ new degree-two
vertices first, before doing any other reductions. Their pairs of
endpoints are disjoint and outside $N[v]$. Each pair is removed.
If adjacent there is no token; otherwise both endpoints are replaced
by one token of degree at most the sum of their *original* degrees
minus two. Earlier folds cannot increase the degree of an old vertex.
They cannot touch another center or add an edge between two old
endpoints. Thus each center still has its two own endpoints at the
instant it is processed. Comparing the total weight of the original
disjoint pairs with the final surviving tokens yields at least $kF$,
even when endpoints from different pairs are adjacent. Every other old
vertex has weakly smaller degree. The exclusion drop is therefore at
least $h+k(s+F)+(4-k)D$.

In the inclusion child, $5-k$ degree-four and $k$ degree-three vertices
are removed. Exactly $12-k$ distinct exterior vertices lose one edge,
each paying at least $D$. If $k=4$, require at least one degree-three
exterior vertex and add $s-D$ to the drop. The resulting five rows for
$k=0,\ldots,4$ all pass. For girth at least five the only case left
would have every degree-four vertex with four cubic neighbors, and all
vertices at distance two from every degree-four vertex again of degree
four. Starting from a degree-four vertex and using connectedness shows
that every edge joins a cubic vertex to a degree-four vertex. The graph
is bipartite and the matching terminal applies. Hence the executable
covers every mixed node of girth at least five.

### Mixed degrees three and four with squares and no triangles

First handle a pair sharing $k\ge3$ neighbors $K$. The endpoints are
nonadjacent. Cubic twins have already been removed. One endpoint has
degree four and the other degree $d\in\{3,4\}$. Write $j$ for the number
of degree-four vertices in $K$, and put $W=h+p_d+ks+jD$. A vertex
outside $K$ adjacent to just one endpoint is called private here. There
are $4+d-2k$ private vertices, none adjacent to $K$ by triangle-freeness.
The vertices of $K$ are independent for the same reason.

Either both endpoints are omitted or all of $K$ is omitted. In the
first child all of $K$ has weight zero. Each cubic member is a leaf and
may be taken, deleting its sole remaining neighbor. These $k-j$ mates
are distinct since a repeated mate would make two cubic vertices twins.
They are disjoint from the private vertices. Each mate pays at least $s$,
and each private vertex pays at least $D$. The total drop is at least
$W+(4+d-2k)D+(k-j)s$. In the second child either endpoint has at most
one remaining neighbor and they are nonadjacent. Both may be taken
simultaneously by exchanging away their private neighbors. Deleting the
endpoints and $K$ accounts for $W$. If $k=3$, at least one private
vertex is deleted and pays $s$. There are $k+j$ edges from $K$ to
vertices other than the two endpoints. Their far ends are outside the
private vertices. The incidence bound from the degree-five proof pays
at least $(k+j)\lfloor Us/3\rfloor/U$. If $j=0$ all these ends are
distinct mates and each pays at least $D$. The 13 rows over
$(d,k)=(3,3),(4,3),(4,4)$ have maximum upper mass
$9841570590647799/10^{16}$.

Now assume no pair shares three neighbors. Choose a 4-cycle with
opposite pairs $A,B$. It has no chord. Its four sets of exterior
neighbors are pairwise disjoint. Adjacent cycle vertices sharing an
exterior neighbor would form a triangle; opposite vertices would have
a third common neighbor. A cycle of four cubic vertices admits the
unary square fold below. Otherwise write $k,l$ for the numbers of
degree-four vertices in $A,B$, respectively, and put $E=s-D$.
Branch by omitting $A$ or omitting $B$. Every member of $A$ is adjacent
to every member of $B$, so these two cases cover every independent set.

Consider omitting $A$. All four cycle vertices immediately have weight
zero or are gone. This pays $4s+(k+l)D$. The $2+k$ exterior neighbors
of $A$ each pay at least $D$. Simultaneously take the $2-l$ cubic
members of $B$, now leaves, deleting their distinct exterior mates.
This costs at least $(2-l)s$. Each of the $l$ other members of $B$ is
now degree two and can be folded. The corresponding exterior endpoint
pairs are disjoint from one another and from the mates. They consist
of vertices of original degrees $i,j\in\{3,4\}$. They pay at least
$F=2h-p_6$ each. Compare their original weight with an eventual token
of degree at most $i+j-2$. None of the specified operations removes
another center or its two endpoints. Edges between endpoints in
different pairs can only reduce the token degrees.

When at least one mate was removed, there is an additional payment
of $2E$. With just one mate, it has at least two distinct neighbors
outside the cycle. Each hit at a previously charged exterior neighbor
of $A$ pays at least $E$ in addition to $D$, since the target loses
at least two edges and has original weight at least $s$. An ordinary
exterior vertex pays at least $D\ge E$. For $r\le2$ hits at the two
endpoints of the remaining fold, the new token has degree at most
$i+j-2-r$. The finite table gives $p_i+p_j-p_{i+j-2-r}\ge F+rE$.
With two mates, no fold remains. If the mates are adjacent, each has
another exterior neighbor and these two neighbors are distinct by
triangle-freeness. If nonadjacent, one mate alone has two distinct
exterior neighbors. These targets again pay at least $E$ apiece
beyond any earlier charge. A mate cannot see a second cycle vertex,
by disjointness of the original exterior sets.

Thus the branch drops are $P(k,l),P(l,k)$, where
$$P(k,l)=4s+(k+l)D+(2+k)D+(2-l)s+lF+[l<2]\,2E.$$
The five unordered pairs with $k+l>0$ all pass, with maximum upper
mass $9977963218406290/10^{16}$ at $(0,1)$. The Python fixtures test
both children at each of these five patterns and at each of the 13
common-neighbor patterns. This case, the cubic square fold, and the
girth-at-least-five argument cover every triangle-free mixed node.

### Common neighbors and square branches when triangles are present

The preceding square argument also works for every induced square
whose exterior attachment sets are pairwise disjoint, in an arbitrary
mixed graph. The only use of triangle-freeness beyond that disjointness
was to get two distinct targets when both leaf mates are deleted. Let
the omitted side $A$ have $k=1$ or $2$ quartic vertices and let the
retained side be cubic. The only possible obstruction is two adjacent
cubic mates $z_1,z_2$ whose third neighbors coincide at $x$.
If $x$ is outside the previously charged exterior neighbors of $A$,
its loss is at least $s\ge2E$. If $x$ is quartic and among those
neighbors, its loss beyond $D$ is $s\ge2E$. Otherwise $x$ is cubic
and attaches to one member $a$ of $A$. When $a$ is cubic, the cycle
through $a$, either member $b$ of $B$, its mate, and $x$ is an induced
all-cubic square. The cubic square fold applies. When $a$ is quartic
the current branch still pays $P(k,0)-E$. In the reverse branch each
of $z_1,z_2$ loses at least $s$ instead of the charged $D$.
Neither can be a target of another mate charged there: its entire
neighborhood is its own member of $B$, the other mate, and $x$.
Thus this branch pays $P(0,k)+2E$. The two resulting rows pass.
The executable can try any induced square. It chooses the cubic
vertices on the retained side after deletion of the other side, then
normalizes the graph and checks the actual two-child mass before recursing.

All nonadjacent pairs with at least three common neighbors can also
be handled in a reduced mixed graph, even when a triangle touches
the pair. Continue to write $K$ for the $k$ common neighbors, $j$
for the number of quartic vertices therein, $L=k-j$ for the number
of cubic vertices, and $R=4+d-2k$ for the number of private neighbors.
If a cubic member of $K$ is adjacent to another member, that other
vertex dominates it in the neighborhood-inclusion sense: its closed
neighborhood contains the entire closed neighborhood of the cubic
vertex. The dominance rule already applies. Thus all $L$ cubic members
have exterior mates. Repeated mates give cubic twins. In the branch
omitting the endpoints, take all these cubic leaves. In the branch
omitting $K$, take both endpoints. Their only remaining neighbors
are private and can be exchanged away. With $W=h+p_d+ks+jD$, the
two costs are at least
$$W+Ls+(R-u)D,\qquad W+Rs+(L-u)D+J.$$
For two quartic endpoints use $u=\min(R,L)$ and $J=0$. This reserves
for every possible overlap between the mates and the private neighbors.

For $d=3$ write $v$ for the quartic endpoint, $t$ for the cubic
endpoint, and $q$ for the sole private neighbor of $v$. No cubic
member $z$ of $K$ can have mate $q$ after short funnels are removed.
Indeed $v,q$ are adjacent, and both other neighbors of $t$ are in
$K$ and touch $v$. Thus $z$ with outside neighbor $t$ is a short
funnel. Hence $u=0$. For $j\le1$, use $J=0$. For $j=2$ the quartic
members of $K$ must have some exterior contact different from $q$.
If they are nonadjacent, each requires two exterior contacts. If
adjacent, each requires one, and making both contacts $q$ gives the
same closed neighborhood to both, triggering dominance. A contact
different from $q$ pays at least $D$ if new and at least $E$ beyond
its previous charge if it was the sole cubic mate. Use $J=E$.
For $j=3$, $K$ contains at most one internal edge: two edges on
three vertices would make their common endpoint's closed neighborhood
contain $N[t]$. The three quartic members therefore have at least
four exterior edges altogether. At most three end at $q$, and a
remaining contact pays $J=D$. The 13 rows cover all three degree and
codegree combinations. This proof only uses the two local dominance
tests, twins, the short funnel, and the stated degree constraints.

In particular, an unresolved mixed graph cannot have two nonadjacent
vertices with three common neighbors. Every 4-cycle in such a graph
must have an edge in a triangle. Indeed a chord gives such a triangle
directly. In a chordless square an exterior vertex shared by opposite
vertices would give a third common neighbor; one shared by adjacent
vertices forms a triangle on their edge. Pairwise disjoint attachments
were handled above.

### Cubic graphs with a triangle or a 4-cycle

First consider an induced cycle $a,b,c,d,a$ of four degree-three vertices
in any current graph of maximum degree at most four. Write $L,R$ for
the exterior neighbors of $\{a,c\}$ and $\{b,d\}$, respectively. Each
has size at most two. Some optimum contains one entire opposite pair.
If an optimum contains only one cycle vertex, its opposite can be
included by removing at most its one selected exterior neighbor. If it
contains no cycle vertex, remove the selected elements of $L$ and
insert both $a,c$. An optimum already containing two cycle vertices
contains an opposite pair. These exchanges preserve optimality.

Delete the cycle and $L\cap R$. Join all pairs between $L\setminus R$
and $R\setminus L$. An optimum in the desired form projects to an
independent set in the new graph, since it avoids one of $L,R$.
Conversely every new independent set misses one side and can add the
corresponding pair. Hence the operation reduces the optimum by exactly
two and recovers a witness. Each of at most four surviving boundary
vertices loses at least one edge and gains at most two. Its net weight
increase is at most $D$, since its original degree is three or four
and $p_5-h\le D$. Other surviving vertices cannot gain weight. The
drop is at least $4(s-D)=4(2s-h)>0$. A 4-cycle in a cubic graph with
a chord already has an adjacent pair with equal closed neighborhoods,
so dominance applies.

Now suppose the connected cubic graph has a triangle and no 4-cycle.
Distinct triangles cannot share an edge, as their union would contain
a 4-cycle. Nor can they share just one vertex, as that would require
four incident edges. If every vertex belongs to a triangle, each open
neighborhood consists of an edge and an isolated vertex. The earlier
line-graph routine recovers the root using the triangles and the
remaining edges as its cliques. Otherwise some triangle vertex $v$
has a triangle-free neighbor $x$ by connectedness. The two other
neighbors of $v$ are adjacent. An optimum omitting both $v$ and $x$
can include $v$ by replacing at most one selected neighbor. Branch on
including $v$ or $x$. Their closed neighborhoods have four and six
outgoing edges, respectively. The absence of 4-cycles ensures distinct
exterior endpoints for each separate neighborhood. At every endpoint
the degree drops from three to two, so the complete drops are $8s$ and
$10s$. Their normalized mass is at most one. This proves a valid first
step at every cubic graph containing a triangle or a 4-cycle. It also
applies to any mixed instance where the directly measured funnel passes.

### Mixed triangles with a cubic vertex

Let $v$ be a cubic triangle vertex, let $y,z$ be its neighbors in the
triangle, and let $x$ be its third neighbor. An optimum contains $v$
or $x$ after at most one exchange, since $y,z$ are adjacent. If $x$
is cubic and $L=N(x)\setminus\{v\}$ is disjoint from $R=\{y,z\}$,
delete $v,x$ and join $L$ completely to $R$. The optimum drops by one.
Indeed a solution containing $v$ avoids $R$, and one containing $x$
avoids $L$. Either projects to the new graph, and every new independent
set misses at least one side and restores the corresponding vertex.
If the four boundary vertices have degrees three or four and at least
two have degree four, the gain at each boundary vertex is at most one
degree. Thus total added weight is at most $2D+2g$ and the net drop
is at least $2s-2D-2g=3000/U$. This also holds when some of the join
edges already exist.

Suppose instead $x$ has degree four and neither $x$ nor $v$ belongs to
a 4-cycle. Write $k$ for the number of quartic vertices among $y,z$,
$j$ for the number among the three other neighbors of $x$, and $t$
for the number of edges among those three. The edge $vx$ lies in no
triangle. Indeed an edge from $x$ to either $y$ or $z$ would give a
4-cycle through the other one. The three other neighbors of $x$ induce
at most one edge, since two incident edges would again give a 4-cycle.
Every exterior edge of each closed neighborhood has its own exterior
endpoint for that neighborhood. On including $v$, $5+k$ such edges
leave $N[v]$, of which at least $3-j$ end at cubic vertices on the
other side of $x$. On including $x$, $8+j-2t$ edges leave $N[x]$,
of which at least $2-k$ end at the cubic members of $\{y,z\}$.
The resulting row is
$$\left(3s+h+kD+(5+k)D+(3-j)E,\quad
        h+4s+jD+(8+j-2t)D+(2-k)E\right),\qquad E=s-D.$$
All 24 rows for $0\le k\le2$, $0\le j\le3$, $0\le t\le1$ pass.
The fixtures use both values of $t$ at every degree pattern and verify
the two actual drops and the optimum. Consequently in a graph without
4-cycles, any triangle with exactly two quartic vertices gives a
certified step: its cubic vertex either has a quartic outside neighbor
or the unary join pays for itself. Also, if every quartic vertex in a
mixed graph without 4-cycles lies outside all triangles, the
distinct-exterior argument applies at every quartic vertex. Its sole
global exception is bipartite and is covered by matching. These two
observations further restrict the mixed graphs still requiring proof.

We now complete the mixed case when there is no 4-cycle. First let a
quartic vertex $v$ have two adjacent cubic neighbors $y,z$. Each of
$y,z$ has one exterior neighbor, respectively $b,c$. These are distinct
and nonadjacent: a shared neighbor gives a square through $v$, and an
edge $bc$ gives the square $b,y,z,c,b$. Compute the full confining set
$S$ of $v$ by the exchange procedure above. Either $v$ is removable
or $b,c\in S$. For example, $y$ has only $v$ in $S$ unless $b$ also
belongs to $S$, because $z$ is adjacent to $v$. At termination $y$
cannot have at most one exterior neighbor and still see just $v$.

Put $H=N[S]\setminus N[v]$, $P=S\setminus\{v\}$, $T=H\setminus P$,
and write $p,q$ for the sizes of $P,T$. Each $u\in P$ touches at most
one original neighbor of $v$, since two such contacts make a square.
It has at least two neighbors in $T$. The contact sets in $T$ of any two
members of $P$ meet in at most one vertex, again by absence of squares.
In particular $p\ge2$, $q\ge3$, and $|H|\ge5$.

* For $|H|\ge7$, deletion of $H$ alone costs at least $7s$.
* For $|H|=6$, $p\le3$. At least one original neighbor of $v$ sees
  just $v$ in $S$ and has at least two distinct exterior neighbors
  outside $N[S]$ at termination. Each loses at least $D$. The extra
  inclusion cost is at least $6s+2D$.
* For $|H|=5$, $p=2,q=3$. At least two original neighbors see just $v$,
  and at least two vertices of $T$ see just one member of $P$: all
  members of $T$ touch $P$ and at most one touches both. Each such
  vertex sends at least two edges outside $N[S]$. Charging only six
  of these edges at $\lfloor Us/3\rfloor/U$ suffices.

With $k=2,3,4$ cubic neighbors of $v$, exclusion costs
$h+ks+(4-k)D$ and inclusion costs $(5-k)h+ks$ plus the applicable
extra. All nine rows pass. This handles every triangle with one
quartic vertex. The two-quartic case was proved above.

It remains to consider graphs in which all triangles are homogeneous
in degree. If there is no quartic triangle, the distinct-exterior
argument handles every quartic pivot or gives a bipartite terminal.
Otherwise take the set of quartic vertices lying on triangles. A
quartic vertex outside the set adjacent to this set has independent
neighbors, no repeated exterior ends, and fewer than four cubic
neighbors. It already gives the distinct-exterior branch. Assume no
such edge exists. Connectedness and the presence of cubic vertices
give a vertex $v$ in the set adjacent to a cubic vertex. Its neighborhood
contains exactly one edge, the one in its quartic triangle. Any second
edge would either give a square or be in a mixed triangle through $v$.
Each cubic neighbor outside the triangle is itself triangle-free,
since otherwise its own triangle has a quartic outside neighbor and
the 24-row funnel argument applies.

Write $k=1,2$ for the number of cubic neighbors of $v$. Around $v$
there are $10-k$ distinct exterior contacts. On exclusion fold the $k$
new degree-two vertices. The endpoint pairs are disjoint, outside
$N[v]$, and nonadjacent within each pair. The resulting basic costs are
$$a=h+k(s+F)+(4-k)D,\qquad b=(5-k)h+ks+(10-k)D.$$
If one pair consists of two cubic endpoints, its saving exceeds $F$
by $2s-h-F$ and the two cubic exterior contacts add $2E$ in inclusion.
If a pair is mixed, the corresponding bonuses are $s+h-1-F$ and $E$.
If all pairs are quartic but some final token has degree below six,
the exclusion saving increases by at least $p_6-p_5$. These three
binary rows pass at each $k$.

Otherwise every token has degree six. Once the designated folds are
performed there are no remaining vertices below degree three. An old
vertex cannot have lost two neighbors to the same contraction, since
that would give a square through the fold center. The other original
neighbors of $v$ were quartic and now have degree three. Contraction
keeps the graph connected: $G-v$ was connected by the preceding
separator test. Moreover the original two-level neighborhood alone
has $1+4+(10-k)$ vertices, so the folded exclusion child still has at
least eight vertices after losing $1+2k$. For a degree-six token $u$
there is therefore an edge leaving $N[u]$. Its exterior endpoint costs
at least $g$ in the inclusion of $u$. With $d_1,\ldots,d_6\in[3,6]$
the degrees of its neighbors, the three leaves have drops at least
$$b,\qquad a+p_6+\sum_i(p_{d_i}-p_{d_i-1}),\qquad
  a+p_6+\sum_i p_{d_i}+g.$$
There are 84 multisets at each $k$. The verifier checks all 168 rows
and the six preceding binary rows. The implemented two-level search
tries this pivot and token if no earlier certified branch has succeeded.
There are no singleton extensions at $v$, since each neighbor has at
least two exterior contacts. At the intermediate graph the only
degree-two vertices are the designated centers until they are folded,
as the no-square property prevents an old exterior vertex from losing
two contacts to the same token. Thus the normalizations in that search
realize the estimated drops. This proves coverage of every mixed node
without a 4-cycle, including graphs containing both cubic and quartic
triangles. The residual mixed case requires a triangle and a 4-cycle
in the same connected input.

### Every induced square in a mixed graph

Assume the earlier common-pair and cubic-square rules have been
exhausted. Use opposite pairs $A,B$ of an induced square. No exterior
vertex can touch both members of one pair, so shared exterior contacts
are shared only across a square edge. We already handled disjoint
attachments. The two square children still omit $A$ and $B$ respectively.
In the child omitting $A$, a surviving quartic center folds its two
distinct endpoints. If $o\le2$ of these were also adjacent to $A$,
the eventual token has degree at most $i+j-2-o$, in terms of their
original degrees $i,j$. The table gives
$$p_i+p_j-p_{i+j-2-o}\ \ge\ F+oD+[o=1](E-F).$$
Thus the fold and earlier charge to shared endpoints are simultaneously
valid. For a cubic center whose mate was also adjacent to $A$, charge
only the mate's weight. This potentially costs $D$ relative to counting
both contributions. Even allowing this loss at every cubic center and
ignoring all outgoing mate edges gives the drop
$$Q(k,l)=4s+2(k+l)D+(2-l)s+lF.$$
The rows $(Q(k,l),Q(l,k))$ pass for $(1,2),(2,2)$. This handles all
squares with at least three quartic vertices.

If a triangle shares a square edge $uv$ and $u$ is cubic, denote its
other cycle neighbor by $w$. The other square neighbor of $v$ touches
both $w$ and $v$. If $w$ is cubic, the funnel centered at $u$ with
outside neighbor $w$ is short. Its two sides are disjoint since a
shared triangle tip touching $w$ as well would be a third common
neighbor for the opposite pair $v,w$. If the shared edge has *two*
cubic ends, their respective outside neighbors on the square are
distinct and adjacent. The whole triangle may then be deleted with
offset one: every independent set outside the triangle leaves at
least one of these two cubic vertices available, and at most one
triangle vertex is ever used. The deleted weight is at least $3s$.
These rules cover every shared attachment on a square with just one
quartic vertex. In fact between the cubic endpoints of the shared
edge, or by using the other cubic square neighbor of its cubic end
when the edge touches the sole quartic vertex, one of the two rules
necessarily applies.

When two quartic vertices are consecutive, a shared low-low edge is
covered by triangle deletion, and a shared high-low edge gives the
short funnel just described. This leaves sharing only on the high-high
edge. In each child the one deleted mate still has at least two
distinct exterior neighbors. When $r$ of its edges hit the folded
endpoint pair, the degree upper bound is now $i+j-2-o-r$. The table
gives $p_i+p_j-p_{i+j-2-o-r}\ge oD+rE$ for $0\le o,r\le2$.
For this bound give up the fold saving $F$ in each branch; all the
other charges used in $P(1,1)$ still apply. Two children of cost
$P(1,1)-F$ pass.

Finally let $A$ be two opposite quartic vertices and $B$ the two
cubic ones. Each member of $B$ has exactly one exterior mate. If both
mates are shared, an optimum exists containing all of $B$ or one
quartic vertex together with both mates. To see this, extend a
singleton of $B$ by exchanging away at most one mate. When both
quartic vertices are selected neither mate is selected, so replace
the two quartic vertices by $B$. When just one quartic vertex is
selected, if at most one mate is selected, exchange both for $B$.
The empty square case also admits $B$ by replacing at most two mates.
The exceptional optimum must use a quartic vertex free of both mates.
If there is no such vertex, or the mates are adjacent, the $B$ child
alone suffices. Otherwise both mates attach to the other quartic
vertex. Including $B$ deletes the square and both mates, and its
two distinct contacts at the free quartic vertex lose at least $D$
apiece. Including the free quartic vertex and both mates deletes the
square, both mates, and both contacts. The row is $(2s+4h,6s+2h)$.

If just one mate $z$ is shared, call the other $w$, and put
$p=P(0,2), q=P(2,0)$. In the child omitting $B$, the fold at the
quartic vertex incident to $z$ has $o=1$; its bonus is at least
$E-F$. The unshared mate $w$ adds $E$ if cubic. In the child omitting
$A$, before charging any outgoing edges of the mates the bound is
$q-D-2E$ plus $D$ for each quartic mate. If $w$ is quartic it has
at least two distinct exterior contacts besides $z$, giving $2E$,
and the original $(p,q)$ passes. If $w$ is cubic and $z$ quartic,
one exterior contact at $w$ suffices, giving $(p+E,q-E)$. For two
nonadjacent cubic mates, $w$ gives two distinct contacts and the row
is $(p+2E-F,q-D)$. For adjacent cubic mates $w$ has a single other
neighbor $t$ outside the square. If this vertex has no earlier charge,
or is quartic, its additional payment is at least $D$. The row is
$(p+2E-F,q-2E)$. Otherwise $t$ is a previously charged cubic contact
at a quartic vertex. If that vertex is the one adjacent to $z$, it
forms an induced square with $z,w,t$. If it is the other quartic
vertex, it forms an induced square with its cubic square neighbor
attached to $w$, and $w,t$. Both are squares with a single quartic
vertex, already handled. The absence of the diagonals follows from
the stated cubic neighborhoods and $w$ being unshared. This exhausts
all induced squares.

### Diamonds, four-cliques, and the direct cubic handoff

Any square with a chord induces either a diamond ($K_4$ minus one
edge) or $K_4$. In a diamond let $u,v$ be the adjacent vertices in its
two triangles, and let $x,y$ be the nonadjacent vertices. Both $u,v$
must be quartic, since a cubic one gives closed-neighborhood dominance.
They have one private neighbor apiece, $p,q$, which are distinct after
dominance. No exterior vertex touches both $x,y$ after the common-pair
rules. A cubic peripheral vertex's mate also cannot be $p$ or $q$:
its closed neighborhood would be contained in the corresponding
center's. Write $j$ for the number of quartic vertices among $x,y$.

One branch omits $u,v$. Take the cubic leaves among $x,y$ and fold
the remaining degree-two centers. The other deletes the diamond, joins
$p,q$ by an edge, and restores whichever of $u,v$ has its private
neighbor omitted. Every solution containing one center projects to
the join, every solution of the join lifts by one, and solutions
omitting both centers are covered in the first branch. For the join
child both private neighbors lose their center edge before at most
one new edge is added. Hence every one of the $2+j$ distinct exterior
contacts at $x,y$ pays at least $D$, including a contact at $p$ or $q$.

* If $j=2$, the row is $(4h+2D+2F,4h+4D)$. Each omitted center
  has one private contact. The shared-fold table above pays the
  corresponding $D$ together with the fold saving even at a contact
  involved in a fold.
* If $j=1$, let $t=0,1$ indicate whether the sole cubic peripheral
  vertex's mate is quartic. Its weight is $s+tD$. It touches at
  least two distinct exterior vertices besides its peripheral vertex.
  Each can pay $E$ beyond earlier charges. At a folded pair the
  required joint payment is $F+oD+rE$, using the notation above.
  The finite table gives this payment except when $i=j'=3$ are the
  two endpoint degrees and $o=r=2$. In that exception the endpoints
  are $p,q$, both cubic, touching the quartic peripheral vertex and
  the cubic peripheral vertex's mate. The two endpoints cannot be
  adjacent because all three of their neighbors are accounted for.
  Nor can the quartic peripheral vertex touch the mate, which would
  be a third common neighbor of $x,y$. These four vertices form an
  induced square. Otherwise the row is
  $(3h+2s+2D+F+2E+tD,\ 3h+s+3D+(1-t)E)$.
* If $j=0$, let $X,Y$ be the respective mates of $x,y$. All four
  boundary vertices $p,q,X,Y$ are distinct. If they span any edge,
  replace the diamond by a token adjacent only to $X,Y$. For fixed
  outside choices, let $m$ count the selected mates. The local optimum
  is the larger of $2-m$ and the indicator that at least one of $p,q$
  is omitted. Because the four boundary vertices cannot all be
  selected, this equals $1+[m=0]$. The token realizes the indicator;
  restoring a best feasible choice among the peripheral vertices or
  one center adds exactly one to a token optimum. The token has
  weight zero and the surviving weights do not increase.
  If the boundary is independent, let $t$ count the quartic mates.
  In the omission branch the two mates have $4+t$ outgoing edges to
  surviving vertices other than $p,q$. At most two end at one vertex,
  so each pays at least $\lfloor Us/2\rfloor/U$. In the join branch
  each cubic mate pays $s$. The row is
  $(2h+4s+2D+tD+(4+t)\lfloor Us/2\rfloor/U,\
    2h+2s+2D+(2-t)E)$.

For $K_4$, every clique vertex is quartic after dominance. Their four
exterior mates are distinct, again by dominance. If two mates are
adjacent, the one-step forced set at either of the two other clique
vertices contains both; the unconfined deletion applies. Otherwise
the mates are independent. After induced squares, diamonds and
common triples have been covered, **any two nonadjacent vertices
have at most one common neighbor**: two common neighbors with or
without their joining edge yield an induced diamond or square.
Consequently the sets of outward neighbors of the four mates meet
pairwise in at most one vertex.

Let $t$ be the number of cubic mates. Branch on a clique vertex
whose own mate is cubic when $t>0$. Its three clique neighbors force
their respective mates in the inclusion branch. That branch deletes
the clique, all four mates, and the union of those three outward
sets. For $t=0$ the union has size at least $9-3=6$. For $1\le t\le3$
it has size at least $7-t$, by subtracting at most one for each pair.
For $t=4$ the four outward sets are distinct two-element sets. Some
three have union of size at least four. Otherwise fix two distinct
sets: their union has size three, and every other set must lie in
those same three elements, which admit only three distinct pairs.
Choose the pivot corresponding to the omitted fourth set. Now the
exclusion creates a degree-two vertex at its own mate, with two
endpoints of original degree at least three, saving at least $F$.
The five rows have costs
$$h+4D+[t>0]E+[t=4]F,\qquad 8h-tD+n_t s,\qquad
(n_0,n_1,n_2,n_3,n_4)=(6,6,5,4,4).$$
The pivot search tries every clique vertex; any earlier accepted step
also satisfies its own mass certificate.

These cases exhaust maximum degree four: the four-regular case,
the mixed case without a square, and each possible induced graph on
the vertices of a square. Recursion may continue at higher degree
after a fold, where the degree-five layer's existing steps apply.
Thus H4 can be bypassed entirely. Use the same $B,\lambda$ measure
throughout, and supply a deterministic polynomial-space cubic witness
solver only where the earlier certified cubic steps run out. A cubic
node of order $n$ has $\lambda=sn$, and the rational enclosure
certifies $1084657/1000000\le B^s$. Such a subroutine on connected
cubic inputs of girth five suffices for H5 and therefore for
the general base $119949/100000$. Alternatively, it suffices to continue
the same weighted recursion on every such cubic input. The following
sections establish this latter condition. They make no assumption about
the running time of an external cubic solver.

### Cubic graphs with an edge outside the hexagons

Let the input be cubic with girth at least six and let $vx$ be an edge
on no 6-cycle. The following three-child rule applies even if each of
$v$ and $x$ lies on several 6-cycles. Enumerating cycles of lengths at
most six and then screening the edges takes polynomial time.

First consider independent degree-two vertices called centers. Make
a multigraph with one edge per center, joining its two neighbors.
Different connected components have disjoint sets of endpoints.
In a component with $t$ centers and endpoint set $P$, any solution
using a proper subset $Q$ of $P$ can use at most $t$ vertices of this
component, counting original endpoints and centers together. Root a
spanning tree at a vertex outside $Q$. Assign each selected endpoint
to its parent edge. These distinct edges index centers that cannot be
selected. Taking all $t$ centers always realizes the bound, independently
of the outside. If all endpoints are selected the contribution is $|P|$.
Thus the only possible gain over $t$ is one, when the component is a
tree and all its endpoints are independent and available. Replace such
a tree by a token whose conflicts are the union of the endpoints'
outside conflicts. Discard all other components of the multigraph.
For simultaneous replacements, carry edges between represented
endpoint sets to edges between their tokens. Add $t$ to the value
for each component. A selected token lifts to all its endpoints and
an unselected or absent token lifts to all its centers. This proves
both directions for the value and reconstructs the witness.

For a tree of $t$ centers with originally cubic endpoints, at most
$3(t+1)-2t=t+3$ edges leave the endpoints after the centers disappear.
Its saving beyond the zero-weight centers is at least
$P_t=(t+1)s-p_{t+3}$. Endpoint adjacency preventing token creation or
duplicate contacts with another component can only improve the saving.
A cycle of four centers with four cubic endpoints saves $4s$.
Write $e=P_1=2s-h$, where $h=p_4$.

One configuration occurs twice. Four centers fall in two pairs.
Centers in the same pair have disjoint endpoint sets, a center in
one pair shares at most one endpoint with any center of the other,
and no endpoint occurs three times. Form a graph on the four centers
with an edge for each shared endpoint. It is a subgraph of $K_{2,2}$.
If it has $j=0,1,2,3,4$ edges, respective lower bounds for the
component savings are

$$
q_0=4P_1,\quad q_1=P_2+2P_1,\quad
q_2=\min(2P_2,P_3+P_1),\quad q_3=P_4,\quad q_4=4s .
$$

Indeed the two overlaps for $j=2$ are either disjoint or incident.
Three overlaps form a path through all four centers, and four form
a cycle. A path of $t$ centers has $t+1$ original endpoints. The
minimum over the five cases is $m=P_3+P_1=71324/U$.

The neighbors of $v$ each have two further neighbors. These six
level-two vertices are distinct and independent, since a coincidence
or an adjacency would create a cycle of length at most five. Each
has two distinct further neighbors. Within any one branch of $v$,
the four further neighbors are distinct by the absence of 4-cycles.
None in the $x$ branch is shared with either other branch, by the
choice of $vx$. Including $v$ and deleting $N[v]$ now saves $10s$.
Use the six level-two vertices as centers. The two in the $x$ branch
each save $e$. The remaining four fit the configuration just classified.
In particular two centers sharing two endpoints would make a 4-cycle
in the original graph. The first child therefore saves $I=10s+2e+m$.

Excluding $v$ instead, compress its three neighbors. Each of the three
tokens has four distinct neighbors, there are no token-token edges,
and no other vertex loses degree. These claims follow respectively from
the absence of 4-cycles inside a branch, the absence of 5-cycles, and
the distinctness of the four contacts of each token. This saves
$a=4s+3e$. Branch on the token $A$ representing the two level-two
vertices below $x$. Its four neighbors $D$ are cubic, two descended
from each represented vertex. They are distinct, with no edges among
them: an edge within a pair would make a triangle and an edge across
the pairs a 5-cycle through $x$. No vertex in $D$ touches either other
token, since that would give a 6-cycle through $vx$.

When $A$ is excluded, its four neighbors become independent degree-two
centers. Their endpoints are cubic. Within a pair any shared endpoint
would give a 4-cycle through the original common parent. Two centers
sharing both endpoints also give a 4-cycle; neither of these arguments
involves a token. It follows that the four-center table applies here
as well. For $j$ overlaps the total saving is $a+h+4s+q_j$.

When $A$ is included, the $8-j$ distinct ends of the eight edges out
of $D$ each lose their entire cubic weight. If $j>0$, a shared end
$b$ loses two edges and is now a leaf. Its remaining neighbor lies
outside all $8-j$ ends. Indeed, $b$ touches one member of each pair
in $D$. If another end adjacent to $b$ touches one of these same
members, they make a triangle. Otherwise it touches a sibling of one
of them, giving a 5-cycle through their original common parent. All
these vertices and edges can be read in the original graph because
none of the ends is a token. Thus the remaining neighbor lost no edge
in this deletion and has weight at least $s$, including when it is
one of the other tokens. Taking the leaf and deleting its neighbor
gains at least another $s$. The third child saves
$a+h+(12-j+\mathbf1_{j>0})s$.

The five triples of drops, in units of $1/U$, are

| $j$ | Include $v$ | Exclude $v,A$ | Exclude $v$, include $A$ |
|---:|---:|---:|---:|
| 0 | 616972 | 621944 | 951648 |
| 1 | 616972 | 636046 | 951648 |
| 2 | 616972 | 616972 | 900898 |
| 3 | 616972 | 624598 | 850148 |
| 4 | 616972 | 748648 | 799398 |

All have mass below one at $B$, checked with outward rational rounding
in both verifiers. Searching for the edge, compressing components and
restoring their witnesses all take polynomial time and space. This
leaves only cubic graphs containing pentagons or, at girth six, graphs
in which every edge belongs to a 6-cycle, subject to the other rules.

### All overlaps in cubic graphs of girth at least six

We now remove the restriction on the edge $vx$. Choose any vertex $v$.
Label its six level-two vertices $0,\ldots,5$ in branch pairs $(0,1)$,
$(2,3)$, $(4,5)$. Each has two edges to level three. A vertex at level
three is described by the subset of these six vertices adjacent to it.
No subset uses two vertices of a pair, since they have a common parent.
No two subsets share two vertices, by the absence of 4-cycles. Each
label occurs exactly twice. These conditions include all identifications
of distance-three vertices, including a vertex meeting all three
branches. Edges within level three can be ignored when upper-bounding
the degree of a compression token. If such an edge prevents a token,
its removal saves the entire weight of its endpoint set.

For any list of contacts, one per endpoint and listing the centers it
meets, define $F$ as follows. Partition the endpoints by joining the
two touching each center. Within one part $P$ let $t$ be the number of
centers joining endpoints in $P$. For endpoint degrees $d_i$ charge
$\sum_{i\in P}p_{d_i}$. If $|P|=t+1$ subtract
$p_{\sum_{i\in P}d_i-2t}$. Sum over the parts. The compression proof
above establishes this lower bound even when endpoints from different
parts are adjacent. Thus including $v$ saves $I=10s+F$ with six centers
and all contact degrees three. Excluding $v$ leaves three nonadjacent
quartic tokens and otherwise cubic degrees, saving $a=4s+3e$ as above.

For the next pivot $A$, try each of the three tokens in turn. The four
neighbors $D_0,\ldots,D_3$ of $A$ fall into sibling pairs as before.
They are distinct independent cubic vertices. Each has two remaining
contacts after $A$ is excluded. Some are known quartic tokens: for each
of the other original branches met by $D_i$, record its token as a
contact. This is an ordinary edge with no multiplicity, since $D_i$
cannot be adjacent to two level-two vertices of the same branch. The
remaining contacts are cubic. A repeated cubic contact joins two
$D_i$ from opposite pairs; a third hit or two shared cubic contacts between
the same two $D_i$ would give a 4-cycle in the original graph. Thus
all repeated cubic contacts form a subgraph of $K_{2,2}$, subject to
the number of free contacts at each $D_i$. Let $j$ be its number of
edges, $l$ the number of distinct cubic contacts, and $k_b$ the number
of $D_i$ touching each of the other two tokens $b$.

Put $b_0=a+h+4s$. Excluding $A$ saves $X=b_0+F$, using the four
centers $D_i$ and degrees three and four on their respective contacts.
Including $A$ saves at least

$$Y=b_0+ls+\sum_{b}(h-p_{4-k_b})+L.$$

Use $L=0$ if $j=0$ or if either $k_b\ge2$. Otherwise $L=s$ when
$j=1$, and $L=h$ when $j\ge2$. Here is the proof of the latter two
charges. After deleting $N[A]$ each repeated cubic contact is a leaf.
No such leaf is adjacent to any other cubic contact, by the triangle
or 5-cycle argument of the previous section. Hence all these leaves
can be selected simultaneously. Their mates are uncharged cubic
vertices or tokens of remaining degree at least three, since
$k_b\le1$. One mate pays $s$, and two distinct mates pay at least
$2s\ge h$. A single quartic mate also pays $h$.

Suppose there is a single remaining mate $M$ of current degree three.
If $j=2$, the third edge of $M$ leads down a path on which every
internal degree-two vertex has zero weight. Before removal of $M$ the
only leaves are the two at $M$. Following its third edge without
backtracking must reach a vertex of degree at least three: a return
to $M$ would need a second nonleaf edge at $M$, and a path cannot
enter a cycle of degree-two vertices. Deleting $M$ and repeatedly
taking a new leaf at the path end deletes that final vertex or removes
an incident edge from it. Its degree before this operation is three
or four, so this contributes at least $h-s$. These are the mandatory
minimum-degree steps inside normalization. If $j=3$, two of the three
repeated contacts share a $D_i$ because three edges of $K_{2,2}$
cannot be a matching. They cannot have the same ordinary mate by
the absence of 4-cycles. If their common mate is a token of current
degree three, it lost one contact to some $D_i$. Let $p$ be the
original level-two endpoint of that token adjacent to this $D_i$.
No repeated contact can be adjacent to $p$: it touches one member of
each sibling pair in $D$, which gives a triangle with this $D_i$ or
a 5-cycle via its sibling's original parent. All three leaves would
therefore touch the other original endpoint of the token, which only
had two free incident edges. This is impossible. A common cubic mate
for four leaves is excluded by degree. This proves all the charges.

The following finite enumeration completes the case split. Its loop
limits are independent of the input graph. The implementation is in
`hexagon.py`, and `verify_bounds.py` runs it on every invocation.

1. Take the twelve pairs and eight triples meeting different branches
   among the six labels. Include or exclude each, retaining partial
   choices in which no label occurs more than twice and no pair occurs
   in two contacts. Fill every unused slot by a singleton contact.
   This yields 2,038 labeled configurations. Completeness follows by
   taking the actual nonsingleton contacts of any graph.
2. For each of the three choices of $A$, read the two contacts for
   each of its two level-two vertices. These are its four $D_i$.
   Record each contact's other branch indices to obtain the incident
   high tokens. Enumerate all 16 subsets of the four cross-pairs of
   the $D_i$. Discard only subsets exceeding a port's free capacity.
   Fill its other slots with distinct cubic singleton contacts.
3. Evaluate $(I,X,Y)$ by the formulas above. For each $A$ take the
   maximum of the grid upper mass over its allowed subsets. Pick a
   token minimizing this maximum, breaking ties lexicographically by
   its list of $(X,Y)$. For every configuration the minimum is below
   one. The union for the chosen tokens has 173 distinct triples.
   Ordering them by coordinatewise comparison leaves the following
   seven minimal triples, in units of $1/U$.

| Include $v$ | Exclude both | Exclude $v$, include $A$ |
|---:|---:|---:|
|612000|612000|894426|
|612000|647976|843676|
|612000|812000|812000|
|616972|624598|881824|
|616972|633874|862750|
|616972|748648|831074|
|710500|710500|710500|

The Python verifier checks each triple and the frontier. Lean checks
the seven frontier inequalities, positivity, and the marginal used in
the path argument. Monotonicity extends these inequalities to all
dominated triples. In the actual graph the algorithm can simply try
each $A$ and take the first passing three-child branch. The proof
ensures existence even when the unused parts of the graph make the
tested branch more favorable. The children and lifts are precisely
vertex choices, center compressions, taking leaves and ordinary
normalization. All preliminary trials use polynomial time and space.
This proves the recursive step for every connected cubic graph of
girth at least six.

**Localization to graphs with pentagons.** Suppose the girth is five.
The same proof applies to a pivot $v$ if no vertex at distance at most
two from $v$ belongs to any pentagon. Indeed the exclusions of
5-cycles used above concern an edge between level-two vertices
(cycle through $v$), an edge between opposite sibling pairs inside
$D$ (cycle through $x$), or an adjacency forbidden using two
siblings in $D$ (cycle through their common level-two parent).
Every other exclusion uses a triangle or 4-cycle. The hanging path
argument only uses degrees. The verifier enumerates pentagons and
expands their vertex union by two edge steps to select such a pivot
when one exists. A rewired 26-vertex generalized Petersen graph
exercises this branch with actual pentagons elsewhere.

Consequently, in every remaining cubic instance all vertices are at
distance at most two from some pentagon. The radius-two neighborhood
of a pentagon has at most $5+5+10=20$ vertices, so there are at
least $n/20$ distinct pentagons. A maximal family of vertex-disjoint
pentagons has at least $n/80$ members. Indeed every pentagon meets a
chosen one, and its vertices have distance at most two from that
intersection. Distance-four neighborhoods of the chosen pentagons
therefore cover the graph, and each has size at most
$5+5+10+20+40=80$. The following branches apply to these remaining inputs.

### Issac–Jaiswal pentagon rules and their weighted reconstruction

**Source status and numerical compatibility.** The last full text of
arXiv:1308.1351 is v3 (2015). The authors withdrew it on June 17, 2022
after discovering an error in their case analysis. The notice does
not identify the case. Its claimed input class includes every
connected cubic leaf. A valid deterministic polynomial-space witness
algorithm with the claimed time would discharge our handoff because
$10821/10000+2557/10^6=1084657/10^6\le B^s$. If only the cardinality
were returned, the vertex-deletion self-reduction at the beginning
of this proof would stay subcubic and cost a polynomial factor.
The independently reconstructed steps below use our own measure.
[Withdrawal and version history](https://arxiv.org/abs/1308.1351) ·
[Last full manuscript](https://arxiv.org/pdf/1308.1351v3)

The $\eta$ used in v3 is the sum of the positive degree excesses
over two. Initially $\eta=n$ on a cubic graph. If an intermediate
fold creates a vertex of degree four, $\eta$ charges two to that vertex
while $\lambda$ charges $h$ in this project. Thus replacing a drop
in $\eta$ mechanically by the same multiple of $s$ requires proof.
For the numerical audit only, take the four expansions of an $X$-child
in §2.23: $(12),(16,24),(18,22),(20,20)$. The five ordinary rows are
$(8,10),(10,10),(8,12),(6,14),(10,16,18)$. Appending $(16,16)$ to
each expansion supplies four more rows. Concatenating two expansions
and $(26)$, up to swapping the expansions, supplies ten more. For
each row with maximal entry $m$, Python and Lean check
$\sum_i 10000^{d_i}10821^{m-d_i}<10821^m$. The largest mass at the
claimed base is attained by $(16,24,16,16)$ and is at most
$9993892871113207/10^{16}$. These computations verify the numerical
recurrences; the reported bug concerns the structural case analysis.

**Local exchanges (v3 Lemmas 23–26).** On an induced cycle in a cubic
graph choose a maximum independent set with maximum intersection
with the cycle. If three consecutive vertices are absent, add their
middle vertex and remove its at most one selected outside neighbor.
This preserves optimality and increases the intersection. The
restriction to the cycle is therefore maximal there. On a pentagon
it consists of one of the five nonadjacent pairs. On a hexagon it is
either an opposite pair or an alternating triple. For an edge $uv$
of a cubic graph of girth at least five, let $S$ be the four other
neighbors of its endpoints. They are distinct and independent.
There is an optimum containing $u$, one containing $v$, or one
containing all of $S$, with the alternatives interpreted as an
inclusive disjunction. Indeed if no optimum can contain either
endpoint, both private neighbors of each endpoint must belong to
every optimum; otherwise exchanging its at most one selected
neighbor for the endpoint contradicts the assumption.

Including any vertex $u$ saves precisely $10s$ before normalization,
because the radius-two ball has ten distinct vertices. If the directed
two-edge path $u,v,w$ belongs to no pentagon then $w$ becomes an
isolated vertex of the subgraph induced by the six degree-two
vertices of $G-N[u]$. Its two remaining neighbors are distinct
nonadjacent cubic vertices. Folding these alone gives an additional
$e=2s-h$. This gives a direct local replacement for one use of an
$X$-child. In particular $(10s+e,10s,26s)$ passes at $B$; the raw
$(10s,10s,26s)$ does not. The other adapted rows checked explicitly
are $(10s,10s)$, $(10s,16s,16s)$, $(10s,16s,18s)$, and the
three-child bound for a single pentagon derived below.

The following are the actual upper enclosures used by the Python branch
test. Drops in the first column are in units of $1/100000$. Divide the
second column by $10^{16}$ for the upper bound on the total mass at
$B=117366/100000$. Lean checks the same five inequalities using its
separately rounded binary-power enclosures.

| Integer drops | Upper numerator |
|---|---:|
| 507500, 507500 | 8873660433218656 |
| 507500, 812000, 812000 | 9886202664434768 |
| 507500, 812000, 913500 | 9477476460339051 |
| 526574, 507500, 1319500 | 9949121061934686 |
| 578824, 578824, 1015000 | 9884536198827255 |

Figure 13 has cycles $abcdea$ and $abfghea$. If neither $b$ nor $f$
can occur in an optimum, the edge argument forces $a,c,g$ as well
as the third neighbor of $f$. Thus $d,h$ are absent. Exchanging
$a,c$ for $b,e$ contradicts the assumption: $e$ has neighbors
$a,d,h$, and $b$ has neighbors $a,c,f$. This proves Lemma 28 with
**maximum** cardinality, including when additional edges outside
these neighborhoods are present. The two singleton branches each
save $10s$. The implementation detects the same exchange whenever
two forced neighbors of an endpoint can be replaced by the endpoint
and another independent vertex all of whose neighbors are forced
absent or removed in the exchange.

**An independent finite proof for the diagram exchanges.** An induced
core $K$ of a cubic host gives each vertex $i$ exactly
$r_i=3-d_K(i)$ contacts outside the core. Fix the outside part $T$
of any optimum. Let $F$ consist of the vertices of $K$ with no neighbor
in $T$. The optimum uses $\alpha(K[F])$ vertices of $K$. To force an
independent set $A\subseteq K$, remove from $T$ all neighbors of $A$,
at a cost of at most $\sum_{i\in A-F}r_i$. Add $A$ and an optimum of
$K[F-N_K[A]]$. Thus the alternatives $\mathcal A$ cover an optimum
in every host if for every choice of the blocked ports

$$
\alpha(K[F])\ \le\
\max_{A\in\mathcal A}\left(|A|-\sum_{i\in A-F}r_i+
                   \alpha(K[F-N_K[A]])\right).
$$

Outside vertices shared by ports only lower the actual exchange
cost. The finite check computes $\alpha(M)$ by taking the maximum
of the include and exclude cases at the first vertex of $M$ and
uses zero on the empty set. The table uses consecutive letters for
edges in a walk, and each alternative is a set of letters. An
embedding requires distinct labels and precisely the listed induced
edges. Additional port coincidences must be handled separately.

| v3 lemma or case | Walks defining the induced core | Alternatives |
|---|---|---|
| 24 | abcdea | ac, ad, bd, be, ce |
| 23 | abcdefa | ace, bdf, ad, be, cf |
| 28 | abcdea, abfghea | b, f |
| 36 | abcdea, abfgea, fp, ds | f, bdg, ps |
| 37 | abcdea, abfgea, gr, cq | g, efc, qr |
| 42 | abcdea, abfgea, fp, ds, cq, pu, sw, pv, vw, us | u, bp, cs |
| 48 | preceding walks plus wq | f, b |
| 51 | abcdea, cfhigdc, ap, fr, gu | f, cgh, pru |
| 72 | abcdea, baegihfb | a, ei, bh |
| 76 | abcdea, edfghe, hgijkh, bq | h, ek, gq |
| 78 | preceding walks plus apk | h, ekb, gq |
| new shared exterior vertex, Fig. 24 | abcdea, baegihfb, iud | i, bh, acgu |
| new shared exterior vertex, Fig. 25 | abcdea, edfghe, hgijkh, apk | g, bi, cfh |
| 25 on a pentagon edge | pqrstp, pa, qb | p, q, rtab |
| 29, three common path edges between hexagons | fabc, fedc, fghc | f, c |
| 30, two disjoint common edges between hexagons | abcdefa, bhe, cif, dg | d, g |
| Same case with chord ag | abcdefa, bhe, cif, dg, ag | d, g |

Python and Lean check all 1,016 exterior states of the 17 induced cores. Python also checks
that its walk and alternative encodings reproduce the exact masks in
Lean. These checks establish witness coverage for the specified
induced cores. The solver enumerates their embeddings and measures
the actual normalized children before recursing. For the class below
we additionally prove that some branch necessarily passes.

**Pentagons disjoint from all hexagons.** For an
independent forced set $A$, write $B_2(A)$ for its closed radius-two
neighborhood. Immediately after deleting $N[A]$, the decrease is
$s|B_2(A)|$. Remove leaves and isolated vertices first. The resulting
subcubic graph has an even number of cubic vertices, by the handshaking
lemma. The original cubic order is even as well. Thus an odd lower
bound on $|B_2(A)|$ can be rounded up to the next even integer before
multiplication by $s$. Further ordinary folds preserve this decrease.
This argument supplies parity in the actual measure without tracking
original vertex labels through newly created high-degree tokens.

First suppose a pentagon and a 7-cycle share exactly two adjacent
edges. Their union is the nine-vertex Figure 24 skeleton in the table:
a shared vertex of two cycles in a cubic graph must meet a shared edge.
No additional core chord is possible when pentagons and hexagons are disjoint;
the finite chord check below proves this. For the branch $ei$ the
radius-two count is at least 15 unless $i,d$ share a neighbor $u$.
Reflection gives the corresponding alternative for $bh$. In the
ordinary case, the two counts round up to 16 and the singleton
$a$ pays 10. In the exceptional case the ten-vertex core with $iud$
is induced. The new alternatives $i,bh,acgu$ have radius-two lower
bounds $10,15,17$, respectively. The charged row is therefore
$(10s,16s,18s)$. The reflected exceptional case is identical after
renaming. This proof also covers the source's good-pair selection
without requiring it.

The coincidence matters: in the 24-vertex cubic Figure 24 fixture
in the verifier, $u$ is also the external neighbor of $d$. The graph
has girth five, no hexagon, and $|B_2(\{e,i\})|=14$. Thus the
radius-two count alone cannot justify 15 in this local configuration.
The manuscript's $\beta$ includes subsequent reductions. This
example is not a counterexample to the full $\beta$ statement or
an identification of the authors' withdrawal case.

Next suppose the preceding pentagon–7-cycle pair is absent and
a pentagon shares two nonadjacent edges with other pentagons.
Any two distinct pentagons here share at most one edge: their
symmetric difference in a cubic graph is a disjoint union of cycles,
and two or more common edges would leave at most six edges, an even
number possible at girth five only via a hexagon sharing pentagon edges. Choose the core
of Figure 25 with the three walks in the table. The two outer
pentagons meet the central pentagon on $de$ and $gh$. All eleven
core labels are distinct, the core is induced, and the third
neighbor $q$ of $b$ lies outside and introduces no extra core
chord. A finite check for these assertions is given below. For the
source alternatives $h,ek,gq$ the last radius is at least 15, and
the middle one is at least 15 unless $a,k$ share a neighbor $p$.
The ordinary row is $(10s,16s,16s)$. In the exceptional case
the induced core with $apk$ admits $g,bi,cfh$, with radii at
least $10,15,17$. This proves the stated bounds for both cases.

Here are explicit instructions for reproducing the finite geometry
calculations, implemented in `pentagon_geometry.py`. All tests
enumerate simple paths and graph incidences on a bounded number of
vertices; they require no graph library or external classification.

* For the three-pentagon core, each of $i,j,k$ is either its own new
  vertex or a vertex in $\{a,b,c\}$. Enumerate the injective assignments.
  Discard loops, degree above three, a triangle, a 4-cycle,
  a hexagon sharing an edge with a pentagon, and any 5-cycle and 7-cycle sharing precisely two adjacent
  edges. The only surviving assignment uses three new vertices.
  Apply the same exclusions to every possible extra core chord and
  to each identification of $q$ with an old vertex other than $b$
  or its known neighbors. None passes. The single-extra-edge check
  suffices for chords: every excluded configuration persists after
  additional edges. For the two exceptional cores verify each possible
  chord in the same fashion. For Figure 24 omit the exclusion involving a 7-cycle.
* To verify a radius bound $k$, start with the required skeleton.
  If the current radius-two set of $A$ has at least $k$ vertices, stop
  successfully. Otherwise choose an unsaturated vertex in $N[A]$.
  Add one edge to each possible unsaturated nonneighbor in turn, or
  to a fresh vertex. Exclude loops, triangles, 4-cycles and any hexagon
  sharing an edge with a pentagon. Once $N[A]$ is saturated, all of $B_2(A)$ has been found.
  A lower count may terminate only with the explicitly named common
  neighbor. Every actual completion follows one of these choices.
  Termination follows because $N[A]$ has size at most $4|A|$ and
  all its vertices have degree at most three. Each retained edge
  completes an available slot of a vertex in this bounded set.
* In the order $ei$ (Figure 24), $bh,acgu$ (its exceptional core),
  $ek,gq$ (Figure 25 with $bq$), and $bi,cfh$ (Figure 25 with $apk$),
  the terminal counts (adequate, exceptional) are
  $(1,1),(1,0),(12,0),(3,1),(5,0),(2,0),(5,0)$.

Finally suppose no pentagon has two nonadjacent shared edges. Pick
any pentagon. Its shared edges lie among at most two adjacent ones,
so some cycle edge $uv$ has both endpoints on exactly this one
pentagon. This follows because an intersection at a cubic vertex
forces a shared edge. For either singleton $u$ or $v$ the six
vertices of degree two after inclusion have exactly one internal
edge, one for each pentagon through the chosen vertex. Its ends
form the internal vertices $a,b$ of a path $p,a,b,q$. The two
outside endpoints are distinct and nonadjacent by girth. Delete
$a,b$ and join $p,q$. A witness selecting $p$ takes $b$, and
otherwise takes $a$. An old set selecting both endpoints may
exchange $p$ for $a$; if it selects at most one it uses at most
one internal vertex. The offset is one and both exterior degrees
are preserved. Compress the four independent remaining centers.
For $t$ tree edges the saving is at least $P_t=(t+1)s-p_{t+3}$.
The four-edge partition gives the five possibilities $4P_1$,
$P_2+2P_1$, $2P_2$, $P_3+P_1$, $P_4$. A cyclic component saves
at least $3s$: there are no loops or parallel edges in the endpoint
multigraph, by girth before the path suppression. Each other component
has nonnegative saving. Hence the additional drop is always at least
$m=71324/U$.

For the third branch take the four private neighbors $S$ of $u,v$.
Their eight other incidences meet seven distinct outside vertices
$O$. One common contact across the two sides corresponds to the
unique pentagon through $uv$; a common contact within a side would
give a 4-cycle. There are no edges in $O$. Such an edge gives a
triangle at a private parent, a different pentagon through its
endpoint $u$ or $v$, or a hexagon through $uv$, according to its
two parent incidences. The $3\cdot7-8=13$ remaining edges of $O$
therefore go to fresh vertices. At most two can meet each new
vertex: two contacts from the same side give a 4-cycle when they
have the same private parent and a 6-cycle otherwise. Hence
$|B_2(S)|\ge 6+7+\lceil13/2\rceil=20$. By Lemma 25's exchange,
the row is $(10s+m,10s+m,20s)$, certified at $B$. In this argument
only hexagons through $u$ or $v$ need to be absent. It also proves
the branch on many graphs containing hexagons elsewhere.

These three cases cover every cubic input of girth five whose pentagons
are disjoint from its hexagons.

### When a pentagon meets a hexagon

A common vertex of two cycles in a graph of maximum degree three
has two incident edges from each cycle, so at least one is shared.
Orient a shared edge as $ab$ in both cycles. Write the first cycle
as $abcdea$ and the second as $abijkla$ before vertex identifications.
Each of $i,j,k,l$ is either its own fresh label or one of $c,d,e$.
The four images must be distinct. Reject a loop, a degree greater
than three, a triangle, or a square in the union. The surviving
second walks and subgraphs already forced by their edges are

| Second walk after identifications | Forced subgraph |
|---|---|
| abcdkla, abcjkea, abijdea | Two pentagons sharing a two-edge path, PP2 |
| abcjkla, abijkea | The pentagon–hexagon diagram of Lemma 28, PH2 |
| abijkla | A pentagon and hexagon sharing one edge, PH1 |

The entries can be checked by the four nested choices above (at most
$4^4$ trials), allowing further chords in the host. Lean independently
constructs both cycles for every choice. It checks degrees and tests
that adjacent vertices have no common neighbor and that nonadjacent
vertices have at most one. These conditions exclude precisely triangles
and squares. The six surviving base-four codes, with the choice for
$i$ as the least significant digit and fresh as digit three, are
$159,188,191,244,252,255$. First, anywhere
in the graph, use a PH2, a theta consisting of three internally disjoint
three-edge paths ($fabc,fedc,fghc$), or the skeleton $abcdefa,bhe,cif$.
In the last skeleton $d$ has a third neighbor $g$ outside its eight
labels. The other labels are saturated or would make a triangle or
square with $d$. Enumerate chords between nonsaturated labels of each
skeleton, including $dg$ for the last. The respective lists of admissible
chord sets are $\{\varnothing\}$, $\{\varnothing\}$ and
$\{\varnothing,\{ag\}\}$. The induced exchange table proves the two
singleton alternatives in each case, including both choices for $ag$.
There are also short direct proofs of the last two exchanges. In the
theta, if neither pole can occur in an optimum, any optimum must use
at least two neighbors of each pole, since it could otherwise include
that pole by exchanging at most one vertex. The three disjoint edges
$ab,ed,gh$ allow at most three of these six neighbors. In the last
skeleton, if neither $d$ nor $g$ can occur, the edge exchange forces
$c,e$. Their neighbors exclude $b,f,h,i$. We may include $a$ by
exchanging at most its third neighbor. Then replace $a,c,e$ with
$b,d,f$. Every neighbor of the new triple was removed or already absent,
including $g$. This produces an optimum containing $d$, a contradiction.
Each singleton saves $10s$. Hence all three skeletons can now be excluded
as ordinary subgraphs even when testing a partially exposed graph.

**Two pentagons.** Write PP2 as $abcdea,abfgea$. Expose the third
incidence at $f,c,g,d,a$, in that order, calling a newly exposed
vertex $p,q,r,s,t$, respectively. At each step try every old
nonsaturated nonneighbor as well as one new vertex. If an earlier
step saturated the chosen vertex, skip it. Then independently try
adding or omitting each possible chord between nonsaturated distinct
labels. At every addition reject a graph with girth below five,
maximum degree above three, or a previously excluded skeleton.
Every cubic completion appears on this tree, up to the names of fresh
vertices. Rejections persist upon adding edges. For PP2 exactly seven
induced graphs survive. All twelve labels are distinct. The only extra
edges form a subset of $\{rt,st\}$ or of $\{pt,qt\}$. Reflection
interchanges these pairs, so choose the orientation with $rt,st$ absent.

The induced alternatives are $f,bdg,ps$. Apply the radius enumeration
above to $bdg$ with $rt,st$ absent and to $ps$ even without these
two restrictions. In every completion $|B_2(bdg)|\ge15$. For $ps$
either $|B_2(ps)|\ge15$ or there are three distinct vertices
$u,v,w$ outside the twelve labels with edges $pu,us,pv,vw,ws$.
In the former case parity gives $(10s,16s,16s)$.
In the latter, expose all chords on these fifteen distinct labels,
using the same exclusions. On the thirteen labels
$a,b,c,d,e,f,g,p,q,s,u,v,w$, the resulting induced diagram consists
of the required edges and at most $wq$. With $wq$, use the two
singletons $f,b$. Without $wq$, use $u,bp,cs$. Each of the last two
sets has radius-two count at least 15, as verified below. Both choices
therefore have certified weighted rows.

**One shared edge.** In the absence of the preceding skeletons,
the orientation table forces PH1. Write it as $abcdea,cfhigdc$.
Expose the ports $ap,bq,fr,hs,it,gu,ev$ by the same procedure.
Additionally reject a partial graph containing PP2, since that case
has already been handled wherever it occurs. Exactly 45 completions
on the exposed labels survive. All sixteen labels are distinct.
In each case the induced subgraph on the two cycles and $p,r,u$
has precisely the displayed cycle edges and $ap,fr,gu$. Its alternatives
are $f,cgh,pru$. For the last two, radius-two counts are at least 15
in every permissible extension. The row is $(10s,16s,16s)$.

For reproducibility, each radius check starts from the full port
skeleton for its case, prior to optional chords. It expands all unused
incidences in $N[A]$ exactly as in the disjoint case. It tests only
the explicitly forbidden chords and hereditary subgraphs stated above.
In an exceptional terminal of the $ps$ check it tries all common
neighbors $u$ of $p,s$ and all $v\in N(p)-\{f,u\}$ and
$w\in N(s)-\{d,u\}$, accepting the exception only if $vw$ exists
and $u,v,w$ are distinct and fresh. Thus an exception specifies an
actual subgraph of every completion of that terminal. The entire
calculation is implemented in the two finite routines
**audit_intersections** and **check_radius**.

| Starting skeleton and forced set | Adequate terminals | Exceptional terminals |
|---|---:|---:|
| PP2 with ports, $bdg$, excluding $rt,st$ | 3 | 0 |
| PP2 with ports, $ps$ | 435 | 32 |
| PP2 with $u,v,w$, $bp$, excluding $wq$ | 1 | 0 |
| PP2 with $u,v,w$, $cs$, excluding $wq$ | 6 | 0 |
| PH1 with ports, $cgh$ | 4 | 0 |
| PH1 with ports, $pru$ | 20 | 0 |

### Completion of the degree hierarchy

Every cubic graph of girth five has a pentagon. Either some pentagon
meets a hexagon, or all pentagons are disjoint from all hexagons.
The two preceding sections exhaust these possibilities. They prove the
existence of an applicable witness-preserving branch whose actual
normalized children meet the weighted bound. The solver enumerates
the constant-size connected diagrams by choosing successive neighbors
of already assigned vertices. Each trial costs polynomial time and
space, and a trial recurses only after the sum of its child masses
passes. Any earlier accepted sound branch satisfies the same bound.
The triangle, square, higher-girth, and fixed-size terminal arguments
therefore exhaust the cubic layer.

Together with the mixed and regular degree-four arguments, this
establishes continued recursion at base $B$ with measure $\lambda$
throughout the degree-five layer, including its higher-degree fold
children. This proves H5. The degree-six implication proves H6, the
degree-seven implication proves H, and the degree-eight and vertex-count
layers give the theorem for arbitrary input. The terminals consist of
bounded enumeration, polynomial algorithms, and the degree-six
line-graph algorithm whose $O^*(2^{\lceil N/2\rceil})$ cost was
charged explicitly to the degree-six capacity. Each selected child and its witness lift can be evaluated
depth first. There are polynomially many trial graphs per level and
polynomially many levels. The algorithm therefore uses polynomial
space. This proof does not use the fine-instance transitions of the
withdrawn manuscript.

### Cubic graphs built from a factor of cycles

Suppose the vertices of a cubic graph are partitioned into cycles of
length at least five. Contract each cycle to a vertex, keeping the
remaining edges. Assume this produces a simple triangle-free graph.
This gives a second explicit branching rule at girth six and covers
an infinite girth-five subclass. The algorithm can locate the branch
without receiving the partition. Any simple cycle using edges between
the parts projects to a closed trail of distinct edges in the contracted
graph. That trail uses at least four edges, and the cycle uses at least
one internal edge between successive crossing edges, since the crossing
edges form a matching. Hence every cycle shorter than eight is one of
the given parts. If every part has length at least seven the preceding
cubic neighborhood argument applies.

Choose a part of length $l=5$ or $6$, write its vertices $v_i$ in cyclic
order, and let $x_i$ be the unique outside neighbor of $v_i$. Write
$x_i^{+j},x_i^{-j}$ for vertices $j$ positions in either direction
around the part of $x_i$. Simplicity makes the parts containing the $x_i$
distinct. An outward edge at $x_i^{+1}$ or $x_i^{-1}$ cannot return to
the central part or to any other part of an $x_j$, by simplicity and
triangle-freeness of the contracted graph. The outward edges of these
two vertices of the same part enter distinct further parts. In
particular, $x_i^{+2}$ and $x_i^{-2}$ are distinct, and the exterior
neighbors specified below are all distinct wherever separate payments
are used.

Set $e=2s-h$, $a=4s+3e$. Excluding $v_0$ makes $v_1,v_{-1},x_0$
degree two. Fold these three vertices first. The three contracted pairs
are $(v_2,x_1)$, $(v_{-2},x_{-1})$, and $(x_0^{+1},x_0^{-1})$.
Each gives one degree-four token, respectively $A,B,C$. No other
vertex loses degree. Indeed each pair has four distinct exterior
neighbors after its center disappears. Between two different pairs
the only possible edge is $v_2v_{-2}$ when $l=5$. Thus the drop is
$a$. Immediately branch on $A$.

In the original inclusion of $v_0$, the deletion costs $10s$ before
folds. Four of the six degree-two vertices are $x_1,x_{-1},x_0^{+1},
x_0^{-1}$. Their endpoint pairs are disjoint, cubic originally and
nonadjacent within each pair, giving at least $4e$. The remaining
two degree-two vertices are $v_2,v_{-2}$. For $l=5$ they are adjacent
and no further saving is needed. Folding $v_2$ removes $v_{-2}$ and
$x_2$ and gives a token of degree at most three. For $l=6$ the two
degree-two vertices form the path $x_2,v_2,v_3,v_{-2},x_{-2}$.
Process its two centers first. The three original cubic endpoints
$x_2,v_3,x_{-2}$ become one token of degree at most five, saving at
least $3s-1$. All these reductions leave the four designated pairs
disjoint from this path. Endpoint comparisons use original weights
and final token upper bounds as in the disjoint-fold argument above.

* For $l=5$, the neighbors of $A$ are $B,x_2,x_1^{+1},x_1^{-1}$.
  Excluding $A$ costs $h+D+3s$ before folds. The last three neighbors
  now have disjoint pairs of cubic endpoints, giving at least $3e$.
  Including $A$ deletes two tokens and three cubic vertices. The three
  surviving neighbors of $B$ are $x_{-2},x_{-1}^{+1},x_{-1}^{-1}$.
  The remaining three deleted neighbors each have two surviving
  neighbors. These nine are distinct cubic vertices, giving an
  inclusion cost of $2h+12s$.
* For $l=6$, the neighbors of $A$ are $v_3,x_2,x_1^{+1},x_1^{-1}$.
  Excluding $A$ costs $h+4s$. The latter three again give at least
  $3e$ by folding. The pair at $v_3$ is $B,x_3$, with combined
  original weight $h+s$ and token weight at most one, saving
  $h+s-1\ge e$. Including $A$ costs $h+4s$ for the deleted vertices.
  The eight exterior ends are $B,x_3,x_2^{+1},x_2^{-1},x_1^{+2},
  x_1^{-2}$ and the two outward neighbors of $x_1^{+1},x_1^{-1}$.
  Only $B$ is a degree-four token. This gives $h+11s+D$ in total.

The three drops from the original graph, multiplied by $U$, are
$(583796,583796,1034074)$ for a pentagon and $(636046,621944,932574)$
for a hexagon. Their normalized masses are at most
$9762584808847449/10^{16}$ and $9551700346148432/10^{16}$,
respectively. The routine enumerates induced cycles of these two
lengths, tries these folds in the stated order, and accepts when the
actual three-leaf mass passes. The two decisions are ordinary vertex
inclusion/exclusion and use the already established fold lifts. This
proves the step for every graph with the stated cycle partition.
Replacing each vertex of $K_{5,5}$ or $K_{6,6}$ by one cycle gives
the two explicit regression graphs. The latter uses a transposition
of two ports at one root vertex.

**Arithmetic of the source recurrences.** At the printed degree-five
weights $p_3=0.50906$, $p_4=0.82426$, the slacks $5D_4-9D_5$ and
$0.525-3D_5$ in conditions (7) and (8) of the technical report are
$-566/U$ and $-222/U$. The directly enumerated endpoint recurrences
from (16)–(23) nevertheless pass at $1.17367$. With the replacement
weights above the 108 rows in the candidate table pass at $B$, including
the high-degree rows without distance-two charges. The largest upper mass
is $9996819394461380/10^{16}$, for one degree-four and four degree-five
neighbors with $(f,g_v)=(11,2)$ in the notation of that paper. Transferring
from weights $(0,0,0,0.62225,1)$ at base $1.1376$ also passes. The
arithmetic alone does not establish the structural hypotheses of those
rows or the weighted algorithm below that transfer. [Degree-five analysis](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2013/2013-003.pdf) · [Degree-four analysis, §6.3](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2013/2013-002.pdf)

## Audit of the published degree-four and cubic arithmetic

For the degree-four analysis use weights $(0,0,0,62225,U,139374,177150)/U$
with tail slope $37775/U$. The fold saving $\beta$ is the minimum of
$2w_3-w_4$, $w_3+w_4-w_5$, and $2w_4-w_6$, giving $22850/U$ here.
With the report's seven-decimal weights the same minimum is $0.2285015$;
the numerical value printed in §6.3 is $0.22571$. Integer bisection gives
the four rational reserves $(74685,29740,73704,25579)/U$. All 75 rows
corresponding to (8)–(45) pass in Python and Lean at $1.13760$.

For (18) and (19) the audit uses the individual drops derived on page 20:
the two folds in the first child give **positive** additional drop
$2\beta$. At $k=2$ the drops are $4w_4+2\beta$ and $6w_4+2w_3$.
The displayed (19), read literally, has drops $4w_4$ and
$6w_4+2w_3-2\beta$. At the audit weights its normalized mass is at least
$10139338318572361/10^{16}$. Replacing the
parentheses in a display by the preceding graph argument still requires
that argument to be valid in every case where the algorithm uses it. The
published conditions belong to the optional H4 comparison. The general
theorem above uses the direct degree-four case analysis. [Degree-four report, p. 20](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2013/2013-002.pdf#page=20)

For the cubic base $1083506/1000000$ the eight final grouped recurrences in
the cubic analysis pass by direct integer powers. The largest is $(6,12)$
with normalized mass at most $9999990983068093/10^{16}$.
The same cubic base is at most $1.13760^{62225/U}$, so the degree-four
transfer passes. The direct cubic handoff above bypasses these published
degree-four recurrences. The numerical check of the published cubic
rows still requires a structural proof to yield a self-contained solver.
[Cubic report, §5](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2012/2012-002.pdf#page=17)

### A cubic pivot and a bounded terminal

Let $G$ be connected and 3-regular with girth at least five. A wedge is a
two-edge path $x,v,y$. Either $|V(G)|\le382$ or some wedge lies on no
5-cycle. To prove this, suppose every wedge lies on a 5-cycle and take a
geodesic $v_0,\ldots,v_8$ if one exists. For $1\le j\le7$, write $u_j$
for the unique neighbor of $v_j$ outside this path. A chord would shorten
the geodesic. For $i=2,4,6$ the 5-cycle through $v_{i-1},v_i,v_{i+1}$
must join one of $v_{i-2},u_{i-1}$ to one of $v_{i+2},u_{i+1}$ by an
edge. An edge from $v_{i-2}$ to either choice gives a path of length at
most two to $v_{i+1}$, whose geodesic distance is three. An edge from
$u_{i-1}$ to $v_{i+2}$ analogously shortens the distance from $v_{i-1}$.
Thus $u_{i-1}u_{i+1}$ is an edge in each case. The resulting walk
$v_1,u_1,u_3,u_5,u_7,v_7$ has length five, contradicting distance six.
The diameter is at most seven. The breadth-first layers about one vertex
then contain at most $1+3\sum_{j=0}^6 2^j=382$ vertices in total.
Ordinary exact enumeration on this terminal takes constant time with
respect to the original input size.

Otherwise choose a wedge $x,v,y$ lying on no 5-cycle. Excluding $v$
makes three degree-two vertices, all isolated in the subgraph induced by
degree-two vertices. Including $v$ and deleting $N[v]$ makes six distinct
degree-two vertices, two descended from each neighbor of $v$. Distinctness
uses the girth bound. Within each pair an edge would form a triangle.
An edge from the pair at $x$ to the pair at $y$ would complete a 5-cycle
through the chosen wedge. Thus this induced graph is bipartite with
sides of sizes two and four, with maximum degree two. Each cycle and
each path on an even number of vertices uses equal numbers from both
sides. The unequal side sizes force a path component on an odd number
of vertices, possibly a singleton. Its two ends attach to degree-three
vertices, allowing the same attachment at both ends of a nonsingleton
path. This gives either a path with an odd number of internal degree-two
vertices or a cycle with just one vertex of degree three. Both children
therefore have a fine local structure in the sense of the cubic analysis.
The two decreases in $\sum_u\max(0,d(u)-2)$ are exactly four and ten.
The raw $(4,10)$ row exceeds unit mass at the cubic base. Using it in
the running-time bound requires the separate transitions out of a fine
instance. The algorithm proved here uses this wedge test for the bounded
terminal and handles the other inputs by the weighted branches proved above.

The Python entry point `graph_audit.maximum_independent_set(adjacency)`
accepts a mapping from each vertex to its neighbors and returns both the
cardinality and a maximum set in the original labels.
Run `python verify_bounds.py` from this directory and `lake build` from
`lean`. The graph harness compares witnesses and optimum cardinalities against
independent subset enumeration at each call, and checks the drop charged to
each charged child. The finite-sample tests concern correctness of the
implemented rules. The all-size estimate uses the inequalities
and case analysis above.

## Verification transcripts

Full exact arithmetic and graph checks, run on Windows with Python 3.12.6. The printed failures in the historical tables are the reproduced defects in the published coefficients discussed above. The replacement certificate passes.

```text
python verify_bounds.py
Exact roots, target, weights, folds and five degree-seven transfers passed.
general degree >=9: 1 rows, max scaled mass 995881239489246100000/1000000000000000000000
weighted degree >=9: 7 rows, max scaled mass 978405459919802800000/1000000000000000000000
short edge k=4: 36 rows, max scaled mass 999025694938900200000/1000000000000000000000
short edge k=5: 36 rows, max scaled mass 936791070600549900000/1000000000000000000000
short edge k=6: 36 rows, max scaled mass 887899912365429600000/1000000000000000000000
mixed degree eight: 1286 rows, max scaled mass 999885395356764100000/1000000000000000000000
regular stage 0: 1 rows, max scaled mass 999853881505245219440/1000000000000000000000
regular stage 1: 8 rows, max scaled mass 997385607926528209346/997400000000000000000
regular stage 2: 44 rows, max scaled mass 997850915256144091352/997870000000000000000
regular stage 3: 164 rows, max scaled mass 998422345310058332412/998440000000000000000
regular stage 4: 494 rows, max scaled mass 999124387947724400000/999140000000000000000
MIS-7 high degree: 6 rows, max scaled mass 9848735566428877/10000000000000000
MIS-7 short 4: 25 rows, max scaled mass 9597909196268337/10000000000000000
MIS-7 short 5: 25 rows, max scaled mass 8993059445799985/10000000000000000
MIS-7 boundary: 330 rows, max scaled mass 9999485193305925/10000000000000000
MIS-7 satellites: 330 rows, max scaled mass 9986163232322233/10000000000000000
MIS-6 high with shift: 5 rows, max scaled mass 9854677878959496/10000000000000000
MIS-6 short 6/4: 560 rows, max scaled mass 9192062970331519/10000000000000000
MIS-6 short 5/3: 800 rows, max scaled mass 9999989323089665/10000000000000000
MIS-6 short 6/3: 2000 rows, max scaled mass 9946330600610024/10000000000000000
MIS-6 boundary: 84 rows, max scaled mass 9999984296721118/10000000000000000
Degree-five (7) slack multiplied by 9: -566/100000; (8) upper slack: -222/100000
Direct degree-five endpoint rows outside base 1.17367: []
Cubic three-level neighborhood: drops (621944, 564722, 951648)/100000, mass at most 9920990762952543/10000000000000000.
Monotone lookup on the same 108 rows: largest upper mass 9996860248959649/10000000000000000.
Candidate MIS-5: 108 positive-cost branching rows, largest upper mass 9996819394461380/10000000000000000 at ('23 effective', (4, 5, 5, 5, 5), 11, 2).
Confining sets: 141 rows, largest upper mass 9981320500013258/10000000000000000.
Triangle-free four-regular pivots: 3 rows, largest upper mass 9966560818267695/10000000000000000.
Four-regular triangles: 4 additional rows, largest upper mass 9908888756993078/10000000000000000.
Mixed quartic graphs of girth at least five: 5 rows, largest upper mass 9966560818267695/10000000000000000.
Triangle-free degree four, mixed squares: 5 rows, largest upper mass 9977963218406290/10000000000000000.
Triangle-free degree four, common pairs: 13 rows, largest upper mass 9841570590647799/10000000000000000.
Triangle-free degree four, adjacent square mates: 2 rows, largest upper mass 9812476140264248/10000000000000000.
Degree-four common pairs with triangles: 13 rows, largest upper mass 9934301762861725/10000000000000000.
Induced squares with triangles on their edges: 7 additional rows, largest upper mass 9954587910058904/10000000000000000.
Degree-four induced diamonds: 6 rows, largest upper mass 9922869369939422/10000000000000000.
Degree-four four-cliques: 5 rows, largest upper mass 9865605841245183/10000000000000000.
Cubic triangle funnel: upper mass 9656682919421545/10000000000000000; cubic square fold: positive drop 76296/100000.
Cubic triangle with a degree-four outside neighbor: 24 rows, largest upper mass 9256129494232933/10000000000000000.
Mixed degree four, two cubic triangle neighbors: 9 rows, largest upper mass 9969409051459802/10000000000000000.
Mixed degree four, high triangle boundary: 174 rows, largest upper mass 9971172936106313/10000000000000000.
Cubic cycle expansion of length 5: drops (583796, 583796, 1034074)/100000, upper mass 9762584808847449/10000000000000000.
Cubic cycle expansion of length 6: drops (636046, 621944, 932574)/100000, upper mass 9551700346148432/10000000000000000.
Cubic edge outside hexagons: 5 grouped rows, largest upper mass 9964902663047107/10000000000000000.
Cubic girth six: 2038 radial patterns, 173 grouped triples, 7 minimal triples, maximum upper mass 9894176400831674/10000000000000000.
Direct cubic handoff comparison at 1084657/1000000 passed.
Five-regular path neighborhoods: 12896 admissible projections, one residual projection covered by the degree-five proof.
Common pairs with second endpoint of degree four or five: 71 rows, largest upper mass 9980212248073625/10000000000000000.
Mixed five common pairs: 25 rows, largest upper mass 9995248588620128/10000000000000000.
Mixed degree five with 1 degree-four neighbors: 5712 admissible projections, 38 residual edge-plus-triangle projections.
Mixed degree five with 2 degree-four neighbors: 1544 admissible projections, 58 residual edge-plus-triangle projections.
Mixed degree five with 4 degree-four neighbors: 32 admissible projections, 0 residual edge-plus-triangle projections.
Eight cubic grouped rows pass at 1.083506. The largest is (6,12); the degree-four transfer at weight 62225/100000 passes.
Degree-four recurrence audit: 75 rows pass with reserves (74685, 29740, 73704, 25579)/100000, beta 22850/100000.
Pentagon reconstruction: 17 induced diagram exchanges, 1016 exterior states; all 19 printed integer rows pass 1.0821, largest mass at (16, 24, 16, 16), upper numerator 9993892871113207/10000000000000000.
Five adapted rows passed with upper numerators [8873660433218656, 9886202664434768, 9477476460339051, 9949121061934686, 9884536198827255] over 10000000000000000.
Pentagons disjoint from hexagons: seven radius checks passed; terminal counts (adequate, exceptional) [(1, 1), (1, 0), (12, 0), (3, 1), (5, 0), (2, 0), (5, 0)].
Intersecting pentagons and hexagons: orientations [2, 3, 1], easy induced variants [1, 1, 2], port completions 7 and 45, six radius checks [(3, 0), (435, 32), (1, 0), (6, 0), (4, 0), (20, 0)].
MIS-6: 125 branching rows. Largest at ('10 shift',), mass in [9999989321931829,9999989323089665]/10000000000000000.
  Certified branching violations at the printed base: []
  Failed transfer degrees []. Structural inequality slack 4375/100000.
MIS-7: 366 branching rows. Largest at ('27', (6, 6, 7, 7, 7, 7, 7)), mass in [10001654787708887,10001654788572058]/10000000000000000.
  Certified branching violations at the printed base: [('27', (6, 6, 7, 7, 7, 7, 7))]
  Failed transfer degrees []. Structural inequality slack -11/100000.
MIS-8: 1371 branching rows. Largest at ('43', (8, 8, 8, 8, 8, 8, 8, 8)), mass in [9999850626391208,9999850627167589]/10000000000000000.
  Certified branching violations at the printed base: []
  Failed transfer degrees [7]. Structural inequality slack 35658/100000.
Numbers in this audit are exact rational enclosures for the displayed tables.
Cubic hexagon branches: 36 pairs of local overlap patterns and 48 boundary cases passed.
General cubic girth-six branch: 91 seeds and two-sheeted covers passed all child and lift checks.
All 15 cubic branching diagrams passed on completed graphs with independent witness and drop checks.
128 additional cubic girth-five hosts from degree-preserving switches passed, including 128 with hexagons.
All 33868 labeled graphs of orders 0 through 6 passed.
Odd-cycle contraction matched independent optima on all 32768 labeled order-six roots and 4000 seeded larger roots.
2400 seeded general inputs, 1200 seeded lower-layer inputs, 400 regular inputs and structured inputs passed. Per-rule counts:
{'boundary seven': 32, 'boundary six': 105, 'bounded five terminal': 69, 'bounded pentagonal cubic': 5, 'bounded regular terminal': 1, 'calls': 266110, 'components': 13, 'cubic cycle diagram': 11, 'cubic edge outside hexagons': 1, 'cubic far from pentagons': 1, 'cubic hexagon exchange': 3, 'cubic hexagon overlaps': 4, 'cubic pentagon edge': 88, 'cubic pentagon exchange': 52, 'cubic square fold': 159, 'cubic triangle funnel': 167, 'degree five handoff': 516, 'degree seven handoff': 1087, 'degree six handoff': 868, 'dominance': 13613, 'empty': 53149, 'enter regular': 3, 'enter weighted': 39695, 'five adjacent twin neighbors': 45, 'five bipartite': 63, 'five closure': 97, 'five closure deletion': 128, 'five closure shift': 1, 'five common pair': 437, 'five cubic neighbor': 666, 'five cubic neighbor shift': 138, 'five cubic tree': 6, 'five cut boundary': 13, 'five cut merged pair': 1, 'five extended vertex': 94, 'five folded twins': 79, 'five general line graph': 132, 'five good funnel': 13, 'five large cut': 1, 'five short funnel': 1201, 'five triangle line graph': 1, 'five two levels': 2, 'five unconfined': 13, 'five vertex': 154, 'fold': 21023, 'forced seven': 156, 'forced six': 1, 'four closure': 15, 'four closure deletion': 9, 'four common pair': 24, 'four diamond': 7, 'four diamond token': 3, 'four distinct exterior': 10, 'four square': 71, 'four triangle closure': 1, 'four triangle closure deletion': 1, 'four triangle deletion': 11, 'four triangle exchange': 112, 'four triangle-free common pair': 27, 'four weighted funnel': 281, 'isolated': 29955, 'leaf': 61843, 'line five': 1, 'line seven': 1, 'line six': 2, 'mixed eight': 180, 'outer branch': 3977, 'regular 0': 3, 'regular 1': 3, 'regular 2': 3, 'regular 3': 2, 'regular 4': 2, 'short 7/4': 112, 'short 7/5': 30, 'short 8/4': 70, 'short 8/5': 53, 'short 8/6': 13, 'simplicial pair': 27500, 'six edge 5/3': 225, 'six edge 6/3': 26, 'six edge 6/4': 78, 'six high': 2, 'six high removable': 1, 'six high reserved': 1, 'six twins': 2, 'test leaf branch': 7404, 'unconfined seven': 94, 'weighted high 7': 1, 'weighted high 8': 5}
Verified in 96.48 seconds
```

Clean build from a new directory containing only the eight Lean sources, the toolchain file and the Lake configuration. All ten input files matched the workspace copies by SHA-256.

```text
lean --version
lake build
Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
info: mis: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
ℹ [2/10] Built DegreeEight (17s)
info: DegreeEight.lean:128:0: 'DegreeEight.strictMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DegreeEight.lean:129:0: 'DegreeEight.rootEnclosures' does not depend on any axioms
info: DegreeEight.lean:130:0: 'DegreeEight.transfers' does not depend on any axioms
info: DegreeEight.lean:131:0: 'DegreeEight.highWeight' does not depend on any axioms
info: DegreeEight.lean:132:0: 'DegreeEight.slopeTable' does not depend on any axioms
info: DegreeEight.lean:133:0: 'DegreeEight.foldTable' does not depend on any axioms
info: DegreeEight.lean:134:0: 'DegreeEight.unweighted' does not depend on any axioms
info: DegreeEight.lean:135:0: 'DegreeEight.weightedHigh' does not depend on any axioms
info: DegreeEight.lean:136:0: 'DegreeEight.shortEdges' does not depend on any axioms
info: DegreeEight.lean:137:0: 'DegreeEight.mixed' does not depend on any axioms
info: DegreeEight.lean:138:0: 'DegreeEight.regularFirst' does not depend on any axioms
info: DegreeEight.lean:139:0: 'DegreeEight.regularBoundary' does not depend on any axioms
info: DegreeEight.lean:140:0: 'DegreeEight.includeVertex' does not depend on any axioms
info: DegreeEight.lean:141:0: 'DegreeEight.joinSides' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3/10] Built Enclosures (50s)
info: Enclosures.lean:59:0: 'DegreeEight.composeEnclosures' depends on axioms: [propext, Quot.sound]
info: Enclosures.lean:60:0: 'DegreeEight.powerEnclosure' depends on axioms: [propext, Quot.sound]
info: Enclosures.lean:81:0: 'DegreeEight.gridStepLe' depends on axioms: [propext, Quot.sound]
info: Enclosures.lean:82:0: 'DegreeEight.gridEncloses' depends on axioms: [propext, Quot.sound]
ℹ [4/10] Built Reductions (50s)
info: Reductions.lean:69:0: 'MISReductions.dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Reductions.lean:70:0: 'MISReductions.foldToken' depends on axioms: [propext]
ℹ [5/10] Built DegreeSeven (50s)
info: DegreeSeven.lean:57:0: 'DegreeSeven.enclosures' does not depend on any axioms
info: DegreeSeven.lean:58:0: 'DegreeSeven.sixTransfer' does not depend on any axioms
info: DegreeSeven.lean:59:0: 'DegreeSeven.interfaceWeights' does not depend on any axioms
info: DegreeSeven.lean:60:0: 'DegreeSeven.finiteCharges' does not depend on any axioms
info: DegreeSeven.lean:61:0: 'DegreeSeven.twoSatellites' does not depend on any axioms
info: DegreeSeven.lean:62:0: 'DegreeSeven.fold' does not depend on any axioms
info: DegreeSeven.lean:63:0: 'DegreeSeven.high' does not depend on any axioms
info: DegreeSeven.lean:64:0: 'DegreeSeven.edges' does not depend on any axioms
info: DegreeSeven.lean:65:0: 'DegreeSeven.allProfiles' depends on axioms: [propext]
info: DegreeSeven.lean:66:0: 'DegreeSeven.profileRows' depends on axioms: [propext, Quot.sound]
ℹ [6/10] Built DegreeSix (164s)
info: DegreeSix.lean:62:0: 'DegreeSix.enclosures' does not depend on any axioms
info: DegreeSix.lean:63:0: 'DegreeSix.transfer' does not depend on any axioms
info: DegreeSix.lean:64:0: 'DegreeSix.interfaceWeights' does not depend on any axioms
info: DegreeSix.lean:65:0: 'DegreeSix.charges' does not depend on any axioms
info: DegreeSix.lean:66:0: 'DegreeSix.constants' does not depend on any axioms
info: DegreeSix.lean:67:0: 'DegreeSix.fold' does not depend on any axioms
info: DegreeSix.lean:68:0: 'DegreeSix.high' does not depend on any axioms
info: DegreeSix.lean:69:0: 'DegreeSix.edges64' does not depend on any axioms
info: DegreeSix.lean:70:0: 'DegreeSix.edges53' does not depend on any axioms
info: DegreeSix.lean:71:0: 'DegreeSix.edges63' does not depend on any axioms
info: DegreeSix.lean:72:0: 'DegreeSix.boundary' does not depend on any axioms
ℹ [7/10] Built DegreeFive (31s)
info: DegreeFive.lean:268:0: 'DegreeFive.roots' does not depend on any axioms
info: DegreeFive.lean:269:0: 'DegreeFive.transfer' does not depend on any axioms
info: DegreeFive.lean:270:0: 'DegreeFive.slopes' does not depend on any axioms
info: DegreeFive.lean:271:0: 'DegreeFive.fold' does not depend on any axioms
info: DegreeFive.lean:272:0: 'DegreeFive.lowFoldReserve' does not depend on any axioms
info: DegreeFive.lean:273:0: 'DegreeFive.tailFoldSlack' does not depend on any axioms
info: DegreeFive.lean:274:0: 'DegreeFive.largeCut' does not depend on any axioms
info: DegreeFive.lean:275:0: 'DegreeFive.cubicTree' does not depend on any axioms
info: DegreeFive.lean:276:0: 'DegreeFive.high' does not depend on any axioms
info: DegreeFive.lean:277:0: 'DegreeFive.regularPairs' does not depend on any axioms
info: DegreeFive.lean:278:0: 'DegreeFive.regularForced' does not depend on any axioms
info: DegreeFive.lean:279:0: 'DegreeFive.triangleFreeFourRegular' does not depend on any axioms
info: DegreeFive.lean:280:0: 'DegreeFive.remainingFourRegular' does not depend on any axioms
info: DegreeFive.lean:281:0: 'DegreeFive.sparseFour' does not depend on any axioms
info: DegreeFive.lean:282:0: 'DegreeFive.cubicShortCycle' does not depend on any axioms
info: DegreeFive.lean:283:0: 'DegreeFive.lowTriangleClosure' does not depend on any axioms
info: DegreeFive.lean:284:0: 'DegreeFive.highTriangleBoundary' does not depend on any axioms
info: DegreeFive.lean:285:0: 'DegreeFive.mixedTriangleFunnels' does not depend on any axioms
info: DegreeFive.lean:286:0: 'DegreeFive.triangleFreeSquares' does not depend on any axioms
info: DegreeFive.lean:287:0: 'DegreeFive.triangleFreeTriples' does not depend on any axioms
info: DegreeFive.lean:288:0: 'DegreeFive.adjacentSquareMates' does not depend on any axioms
info: DegreeFive.lean:289:0: 'DegreeFive.sharedSquareFolds' does not depend on any axioms
info: DegreeFive.lean:290:0: 'DegreeFive.sharedSquareRows' does not depend on any axioms
info: DegreeFive.lean:291:0: 'DegreeFive.generalQuarticTriples' does not depend on any axioms
info: DegreeFive.lean:292:0: 'DegreeFive.diamondFold' does not depend on any axioms
info: DegreeFive.lean:293:0: 'DegreeFive.diamondRows' does not depend on any axioms
info: DegreeFive.lean:294:0: 'DegreeFive.diamondTokenPay' does not depend on any axioms
info: DegreeFive.lean:295:0: 'DegreeFive.fourCliqueRows' does not depend on any axioms
info: DegreeFive.lean:296:0: 'DegreeFive.directCubicHandoff' does not depend on any axioms
info: DegreeFive.lean:297:0: 'DegreeFive.cubicHexagons' does not depend on any axioms
info: DegreeFive.lean:298:0: 'DegreeFive.edgeOutsideHexagons' depends on axioms: [propext]
info: DegreeFive.lean:299:0: 'DegreeFive.cubicCycleExpansion' does not depend on any axioms
info: DegreeFive.lean:300:0: 'DegreeFive.mixedPairs' does not depend on any axioms
info: DegreeFive.lean:301:0: 'DegreeFive.cutFunnelPairRows' does not depend on any axioms
info: DegreeFive.lean:302:0: 'DegreeFive.commonPairs' does not depend on any axioms
info: DegreeFive.lean:303:0: 'DegreeFive.generalPairs' does not depend on any axioms
info: DegreeFive.lean:304:0: 'DegreeFive.vertexRows' does not depend on any axioms
info: DegreeFive.lean:305:0: 'DegreeFive.confinementRows' does not depend on any axioms
info: DegreeFive.lean:306:0: 'DegreeFive.incidence' does not depend on any axioms
info: DegreeFive.lean:307:0: 'DegreeFive.cutStates' does not depend on any axioms
ℹ [8/10] Built LowerAudit (313s)
info: LowerAudit.lean:63:0: 'LowerAudit.enclosureAndHandoff' does not depend on any axioms
info: LowerAudit.lean:64:0: 'LowerAudit.slopeAndFold' does not depend on any axioms
info: LowerAudit.lean:65:0: 'LowerAudit.quarticRows' does not depend on any axioms
info: LowerAudit.lean:66:0: 'LowerAudit.cubicBound' does not depend on any axioms
ℹ [9/10] Built Pentagons (313s)
info: Pentagons.lean:100:0: 'PentagonAudit.sourceArithmetic' does not depend on any axioms
info: Pentagons.lean:101:0: 'PentagonAudit.adaptedRows' does not depend on any axioms
info: Pentagons.lean:102:0: 'PentagonAudit.diagramExchanges' depends on axioms: [propext]
info: Pentagons.lean:103:0: 'PentagonAudit.allIntersectingOrientations' depends on axioms: [propext]
info: Pentagons.lean:104:0: 'PentagonAudit.evenDropRoundsUp' depends on axioms: [propext, Quot.sound]
Build completed successfully (10 jobs).
Clean build elapsed seconds 578.15
```

All 90 requested axiom reports appeared. Their union was Classical.choice, Quot.sound, propext. The eight Lean sources contained zero whole-word occurrences of `sorry`, `admit`, `axiom`, `native_decide`.
