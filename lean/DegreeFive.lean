import DegreeSix
namespace DegreeFive
open DegreeEight

set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
def wt : Nat → Nat
  | 0 | 1 | 2 => 0 | 3 => 50750 | 4 => 82426 | 5 => unit
  | 6 => 150750 | 7 => 174800 | k+8 => 197200 + k*17574
def dw (i : Nat) := wt i-wt (i-1)
def g := dw 5
def s := wt 3
def root5 : Nat := 9999983987305693
def root4 : Nat := 9999987107930303
def upper (k : Nat) := power true root5 24 k
def ok (a b : Nat) : Bool :=
  decide (0<a ∧ a<2^24 ∧ 0<b ∧ b<2^24 ∧ upper a + upper b ≤ scale)
theorem roots :
    scale*unit ≤ power false root5 24 unit *117366 ∧
    power true root4 24 unit *113760 ≤ scale*unit := by decide
theorem transfer :
    upper (wt 3) ≤ power false root4 24 62225 ∧
    upper (wt 4) ≤ power false root4 24 unit ∧
    ∀ i : Fin 6, wt i.val ≤ DegreeSix.five i.val := by decide
theorem slopes : 9*g ≤ 5*dw 4 ∧ s ≤ 3*g ∧ 2*g<s ∧
    ∀ i : Fin 7, let j := i.val+3
    g≤dw j ∧ dw j≤s ∧ 2*s≤wt j+dw j ∧ wt (j+2)-wt j≤wt 4 := by decide
theorem fold : (∀ i j : Fin 7, wt (i.val+j.val+2) ≤ wt (i.val+2)+wt (j.val+2)) ∧
    ∀ i : Fin 2, g+wt (i.val+4) ≤ s+wt (i.val+3) := by decide
theorem lowFoldReserve : ∀ i j : Fin 3,
    g+wt (min 5 (i.val+j.val+4)) ≤ wt (i.val+3)+wt (j.val+3) := by decide
theorem tailFoldSlack : ∀ i : Fin 7, i.val*g ≤ wt (i.val+2) := by decide
theorem largeCut : 26*s < 2^24 ∧ 8*upper (26*s) ≤ scale := by decide
theorem cubicTree :
    (let gain := 2*s-wt 4
     let a := 4*s+3*gain
     let b := 10*s+6*gain
     let a' := wt 4+4*s+gain
     let b' := wt 4+12*s
     0 < min b (min (a+a') (a+b')) ∧ max b (max (a+a') (a+b')) < 2^24 ∧
     upper b + upper (a+a') + upper (a+b') ≤ scale) := by decide
theorem high : ∀ i : Fin 7, let j := i.val+3
    ok (wt 6+6*dw j-g) (wt 6+6*wt j-g) = true := by decide
theorem regularPairs : ∀ i : Fin 3, let k := i.val+3
    ok (2*unit+k*(unit-s)+(10-2*k)*g) ((k+2)*unit) = true := by decide
theorem regularForced : ok (unit+5*g) (10*unit) = true := by decide
theorem triangleFreeFourRegular :
    2*dw 4≤wt 4 ∧ ok (wt 4+4*dw 4) (5*wt 4+12*dw 4) ∧
    ok (5*wt 4+2*dw 4) (5*wt 4) ∧ ok (6*wt 4) (6*wt 4) := by decide
theorem remainingFourRegular :
    (let h := wt 4
     let d := dw 4
     let a := h+4*d
     (∀ j : Fin 5, j.val*(h/4) ≤ h-wt (4-j.val)) ∧
     ok a (10*h) ∧ ok a (8*h+8*(h/4)) ∧ ok a (9*h+2*d) ∧
     0<5*h+10*d ∧ 5*h+10*d<2^24 ∧ 3*upper (5*h+10*d)≤scale) := by decide
theorem sparseFour :
    (let h := wt 4
     let d := dw 4
     let gain := 2*h-wt 6
     (∀ i j : Fin 2, gain+wt (i.val+j.val+4)≤wt (i.val+3)+wt (j.val+3)) ∧
     ∀ k : Fin 5, ok (h+k.val*(s+gain)+(4-k.val)*d)
       ((5-k.val)*h+k.val*s+(12-k.val)*d+(if k.val=4 then s-d else 0)) = true) := by decide
theorem cubicShortCycle : dw 5≤dw 4 ∧ 0<4*(2*s-wt 4) ∧ ok (8*s) (10*s) := by decide
theorem lowTriangleClosure : ∀ i : Fin 3, let k := i.val+2
    let a := wt 4+k*s+(4-k)*dw 4
    let b := (5-k)*wt 4+k*s
    [7*s,5*s+6*(s/3),6*s+2*dw 4].all (fun x => ok a (b+x)) = true := by decide
def highTriangleRow (k : Nat) : Bool :=
  let h := wt 4
  let d := dw 4
  let gain := 2*h-wt 6
  let e := s-d
  let a := h+k*(s+gain)+(4-k)*d
  let b := (5-k)*h+k*s+(10-k)*d
  ok (a+(2*s-h-gain)) (b+2*e) && ok (a+(s+h-unit-gain)) (b+e) &&
    ok (a+(wt 6-unit)) b &&
    ((List.range 7).all fun th => (List.range (7-th)).all fun fo =>
      (List.range (7-th-fo)).all fun fi =>
        let si := 6-th-fo-fi
        let x := a+wt 6+th*dw 3+fo*dw 4+fi*dw 5+si*dw 6
        let y := a+wt 6+th*s+fo*h+fi*unit+si*wt 6+dw 5
        decide (0<b ∧ 0<x ∧ 0<y ∧ max b (max x y)<2^24 ∧ upper b+upper x+upper y≤scale))
theorem highTriangleBoundary : highTriangleRow 1 && highTriangleRow 2 := by decide
theorem mixedTriangleFunnels :
    dw 5+dw 4<s ∧ ∀ k : Fin 3, ∀ j : Fin 4, ∀ t : Fin 2,
      let d := dw 4
      let e := s-d
      ok (3*s+wt 4+k.val*d+(5+k.val)*d+(3-j.val)*e)
         (wt 4+4*s+j.val*d+(8+j.val-2*t.val)*d+(2-k.val)*e) = true := by decide
def squareDrop (k l : Nat) :=
  let d := dw 4
  4*s+(k+l)*d+(2+k)*d+(2-l)*s+l*(2*wt 4-wt 6)+(if l<2 then 2*(s-d) else 0)
theorem triangleFreeSquares :
    s-dw 4≤dw 4 ∧ (∀ i j r : Fin 3, i.val<2 → j.val<2 →
      (2*wt 4-wt 6)+r.val*(s-dw 4)+wt (i.val+j.val+4-r.val) ≤ wt (i.val+3)+wt (j.val+3)) ∧
    ∀ k l : Fin 3, 0<k.val+l.val → ok (squareDrop k.val l.val) (squareDrop l.val k.val) = true := by decide
theorem triangleFreeTriples :
    ([(3,3),(4,3),(4,4)] : List (Nat × Nat)).all (fun (d,k) =>
      (List.range (k+1)).all fun q =>
        let w := wt 4+wt d+k*s+q*dw 4
        ok (w+(4+d-2*k)*dw 4+(k-q)*s)
           (w+(if k=3 then s else 0)+(if q=0 then k*dw 4 else (k+q)*(s/3)))) = true := by decide
theorem adjacentSquareMates : ∀ i : Fin 2, let k := i.val+1
    ok (squareDrop 0 k+2*(s-dw 4)) (squareDrop k 0-(s-dw 4)) = true := by decide
theorem sharedSquareFolds : ∀ i j : Fin 2, ∀ o r : Fin 3,
    let f := 2*wt 4-wt 6
    let e := s-dw 4
    let w := wt (i.val+3)+wt (j.val+3)
    let token := i.val+j.val+4-o.val
    wt token+f+o.val*dw 4+(if o.val=1 then e-f else 0)≤w ∧
    wt (token-r.val)+o.val*dw 4+r.val*e≤w := by decide
theorem sharedSquareRows :
    (let h := wt 4
     let d := dw 4
     let e := s-d
     let f := 2*h-wt 6
     let side := fun (k l : Nat) => 4*s+2*(k+l)*d+(2-l)*s+l*f
     let p := squareDrop 0 2
     let q := squareDrop 2 0
     [(side 1 2,side 2 1),(side 2 2,side 2 2),(squareDrop 1 1-f,squareDrop 1 1-f),
      (2*s+4*h,6*s+2*h),(p+e,q-e),(p+2*e-f,q-d),(p+2*e-f,q-2*e)].all
        (fun (a,b) => ok a b) = true) := by decide
theorem generalQuarticTriples :
    ([(3,3),(4,3),(4,4)] : List (Nat × Nat)).all (fun (d,k) =>
      (List.range (k+1)).all fun q =>
        let low := k-q
        let privateCount := 4+d-2*k
        let overlap := if d=4 then min privateCount low else 0
        let extra := if d=3 then (if q=2 then s-dw 4 else if q=3 then dw 4 else 0) else 0
        let w := wt 4+wt d+k*s+q*dw 4
        ok (w+low*s+(privateCount-overlap)*dw 4)
           (w+privateCount*s+(low-overlap)*dw 4+extra)) = true := by decide
theorem diamondFold : ∀ i j : Fin 2, ∀ o r : Fin 3,
    (i.val=0 ∧ j.val=0 ∧ o.val=2 ∧ r.val=2) ∨
    wt (i.val+j.val+4-o.val-r.val)+(2*wt 4-wt 6)+o.val*dw 4+r.val*(s-dw 4)
      ≤ wt (i.val+3)+wt (j.val+3) := by decide
theorem diamondRows :
    (let h := wt 4
     let d := dw 4
     let e := s-d
     let f := 2*h-wt 6
     ok (4*h+2*d+2*f) (4*h+4*d) ∧
     (∀ z : Fin 3, ok (2*h+4*s+2*d+z.val*d+(4+z.val)*(s/2))
                      (2*h+2*s+2*d+(2-z.val)*e) = true) ∧
     ∀ z : Fin 2, ok (3*h+2*s+2*d+f+2*e+z.val*d) (3*h+s+3*d+(1-z.val)*e) = true) := by decide
theorem diamondTokenPay : ∀ p q x y : Bool, (p && q && x && y)=false →
    max (if p && q then 0 else 1) ((if x then 0 else 1)+(if y then 0 else 1))
      = 1+(if x || y then 0 else 1) := by decide
theorem fourCliqueRows : ∀ i : Fin 5,
    let k := i.val
    let d := dw 4
    let count := if k=4 then 4 else if k=0 then 6 else 7-k
    ok (wt 4+4*d+(if k>0 then s-d else 0)+(if k=4 then 2*wt 4-wt 6 else 0))
       (8*wt 4-k*d+count*s) = true := by decide
theorem directCubicHandoff : upper s*1084657≤scale*1000000 := by decide
def hexagonFrontier : List (List Nat) :=
  [[612000,612000,894426],[612000,647976,843676],[612000,812000,812000],
   [616972,624598,881824],[616972,633874,862750],[616972,748648,831074],
   [710500,710500,710500]]
theorem cubicHexagons : wt 4≤2*s ∧ wt 4=s+dw 4 ∧ dw 4≤s ∧
    hexagonFrontier.all (fun row => row.all (fun x => decide (0<x ∧ x<2^24))
      && decide ((row.map upper).sum≤scale)) = true := by decide
def fourCenterGains : List Nat :=
  let path := fun t => (t+1)*s-wt (t+3)
  [4*path 1,path 2+2*path 1,min (2*path 2) (path 3+path 1),path 4,4*s]
theorem edgeOutsideHexagons :
    let e := 2*s-wt 4
    let m := 4*s-wt 6+e
    let base := 4*s+3*e+wt 4+4*s
    fourCenterGains.all (fun x => decide (m≤x)) = true ∧
    ∀ j : Fin 5,
      let row := [10*s+2*e+m,base+fourCenterGains[j.val]!,
                  base+(8-j.val+(if j.val>0 then 1 else 0))*s]
      row.all (fun x => decide (0<x ∧ x<2^24)) = true ∧ (row.map upper).sum≤scale := by decide
theorem cubicCycleExpansion :
    (let h := wt 4
     let e := 2*s-h
     let a := 4*s+3*e
     let d := dw 4
     let rows := [[10*s+4*e,a+h+d+3*s+3*e,a+2*h+12*s],
                  [13*s+4*e-unit,a+h+4*s+4*e,a+h+11*s+d]]
     e+unit≤s+h ∧ rows.all (fun row => row.all (fun i => decide (0<i ∧ i<2^24))
       && decide ((row.map upper).sum≤scale)) = true) := by decide
theorem mixedPairs : ∀ di ki low : Fin 6, let d := di.val
    let k := ki.val
    let m := low.val
    (3≤k ∧ k≤d ∧ m≤k ∧ (d=3 → m=k)) →
    ok (unit+wt d+m*(wt 4-wt 2)+(k-m)*(wt 5-wt 3)+(5+d-2*k)*g)
       (unit-wt (5-k)+(wt d-wt (d-k))+m*wt 4+(k-m)*wt 5+
        (if d-k=1 ∨ 5-k=1 then s else 0)+(if d=3 then 2*g else 0)) = true := by decide
theorem cutFunnelPairRows :
    ok (wt 6+6*g-g) (wt 6+6*(2*s-g)+s+3*g-g) ∧
    ok (unit+5*s+2*g) (unit+5*s+2*(2*s-g)) ∧
    ok (unit+wt 4+3*s+2*(unit-s)) (s+3*wt 4+unit+2*g) ∧
    ok (wt 4+unit+9*g) (unit+wt 4+4*(2*s-g)+s) := by decide
def profiles : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, low => ((List.range (6-low)).map (·+low)).flatMap fun i =>
    (profiles n i).map (i :: ·)
def common (t : List Nat) : Bool :=
  let k := t.count 3
  let twice := (t.map (fun i => wt i-wt (i-2))).sum
  let removed := (t.map wt).sum
  ok (2*unit+4*g+twice+k*(s-g)) (2*unit+2*g+removed) &&
  ok (unit+wt 4+2*g+twice+max (k*s) g) (unit+wt 4+s+removed) &&
  (profiles k 3).all fun tips =>
    ok (unit+s+2*g+twice+(tips.map wt).sum)
       (unit+s+removed+max (tips.map dw).sum ((t.map (·-2)).sum*g))
theorem commonPairs : (profiles 3 3).all common = true := by decide
def generalPair (d k : Nat) (t : List Nat) : Bool :=
  let leaves := t.count 3
  let a := unit+wt d+(t.map (fun i => wt i-wt (i-2))).sum+
           leaves*s+(5+d-2*k-leaves)*g
  let b := unit-wt (5-k)+(wt d-wt (d-k))+(t.map wt).sum+
           (if d-k=1 ∨ 5-k=1 then s else 0)+(if d=5 ∧ k=3 then 2*g else 0)
  ok a b
theorem generalPairs : [(4,3),(4,4),(5,3),(5,4),(5,5)].all (fun (d,k) =>
      (profiles k 3).all (generalPair d k)) = true := by decide
def effective : Nat → List (Nat × Nat)
  | 0 => [(14,0),(12,3),(10,5)] | 1 => [(13,0),(11,2)] | 2 => [(12,0),(10,2)]
  | 3 => [(11,0)] | 4 => [(12,0),(10,1)] | _ => [(10,0)]
def branch (t : List Nat) : Bool :=
  let k := t.count 3
  let a := unit+(t.map dw).sum
  let b := unit+(t.map wt).sum
  if k=0 then
    let m := t.count 4
    let exterior := match m with
      | 0 => wt 4+2*s+4*g | 1 => 3*s+4*g | 5 => 2*s+5*g | _ => 2*s+6*g
    ((effective m).all fun (f,h) => ok a (b+f*g+h*(dw 4-g))) && ok a (b+exterior)
  else ok (a+g) (b+min (10*g) (2*s+5*g)) && (k<2 || ok a (b+2*s+6*g))
theorem vertexRows : (profiles 5 3).all branch = true := by decide

def confined (t : List Nat) : Bool :=
  let low := t.count 3
  let mid := t.count 4
  let a := unit+(t.map dw).sum+(if low=1 then g else 0)
  let b := unit+(t.map wt).sum
  ok a (b+5*s) && ([(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)] : List (Nat × Nat)).all
    fun (p,q) =>
      if q=1 ∧ low=0 ∧ mid<2 then true else
      let zmin := if q=2 ∧ low=0 ∧ mid=0 then wt 4 else s
      let touched := min (min 5 (2*p)) (if q=1 ∧ low=0 then mid else 5)
      ok a (b+p*zmin+q*s+2*(5-touched+(if p=1 then q else 0))*(s/3))
theorem confinementRows : (profiles 5 3).all confined = true := by decide
theorem incidence : ∀ i j : Fin 6, 3≤i.val → j.val≤i.val →
    j.val*(s/3) ≤ wt i.val-wt (i.val-j.val) := by decide

/-- Losses on a bounded side may be saturated at two. For any externally
available subset of the corners, the token construction preserves the best
profit over the empty boundary state. -/
theorem cutStates (lossU lossV lossBoth : Fin 3) (pairOk availableU availableV : Bool)
    (monotone : max lossU.val lossV.val ≤ lossBoth.val) :
    (let useU := availableU && lossU.val==0
     let useV := availableV && lossV.val==0
     let availablePair := pairOk && availableU && availableV
     let original := max (if useU || useV then 1 else 0)
                         (if availablePair then 2-lossBoth.val else 0)
     let merged := lossU.val>0 && lossV.val>0 && lossBoth.val==1
     let represented := if availablePair && merged then 1
                        else if useU && useV && availablePair && lossBoth.val==0 then 2
                        else if useU || useV then 1 else 0
     original = represented) := by
  revert monotone availableV availableU pairOk lossBoth lossV lossU
  decide

#print axioms roots
#print axioms transfer
#print axioms slopes
#print axioms fold
#print axioms lowFoldReserve
#print axioms tailFoldSlack
#print axioms largeCut
#print axioms cubicTree
#print axioms high
#print axioms regularPairs
#print axioms regularForced
#print axioms triangleFreeFourRegular
#print axioms remainingFourRegular
#print axioms sparseFour
#print axioms cubicShortCycle
#print axioms lowTriangleClosure
#print axioms highTriangleBoundary
#print axioms mixedTriangleFunnels
#print axioms triangleFreeSquares
#print axioms triangleFreeTriples
#print axioms adjacentSquareMates
#print axioms sharedSquareFolds
#print axioms sharedSquareRows
#print axioms generalQuarticTriples
#print axioms diamondFold
#print axioms diamondRows
#print axioms diamondTokenPay
#print axioms fourCliqueRows
#print axioms directCubicHandoff
#print axioms cubicHexagons
#print axioms edgeOutsideHexagons
#print axioms cubicCycleExpansion
#print axioms mixedPairs
#print axioms cutFunnelPairRows
#print axioms commonPairs
#print axioms generalPairs
#print axioms vertexRows
#print axioms confinementRows
#print axioms incidence
#print axioms cutStates
end DegreeFive
