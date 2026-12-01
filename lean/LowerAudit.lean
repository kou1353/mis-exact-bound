import DegreeFive
namespace LowerAudit
open DegreeEight
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

def root4 : Nat := 9999987107930305
def h : Int := 100000
def s : Int := 62225
def w5 : Int := 139374
def w6 : Int := 177150
def d := h-s
def b : Int := 22850
def r1 : Int := 74685
def r2 : Int := 29740
def r3 : Int := 73704
def r4 : Int := 25579
def w : Nat → Int
  | 0 | 1 | 2 => 0 | 3 => s | 4 => h | 5 => w5 | n+6 => w6+(n:Int)*d
def dw (i : Nat) := w i-w (i-1)
def ok (a c : Int) : Bool := decide (0<a ∧ a<2^24 ∧ 0<c ∧ c<2^24 ∧
    power true root4 24 a.toNat + power true root4 24 c.toNat ≤ scale)
theorem enclosureAndHandoff :
    scale*unit ≤ power false root4 24 unit *113760 ∧
    power true root4 24 62225 *1083506 ≤ 1000000*scale := by decide
theorem slopeAndFold :
    b = min (2*s-h) (min (s+h-w5) (2*h-w6)) ∧
    r2 ≤ min r1 d ∧ (∀ i : Fin 3, d≤dw (i.val+5) ∧ dw (i.val+5)≤s) ∧
    ∀ i j : Fin 5, w (i.val+j.val+2) ≤ w (i.val+2)+w (j.val+2) := by decide
def rows : List (Int × Int) := [
    (6*s+w5+2*d-r1,8*s+w5-r1),(w6+6*d-r1,w6-2*h+16*s-r1),
    (5*h+2*s,6*h-2*s),(6*h-s,6*h-s),(4*h+2*b,6*h+2*s),
    (2*h+6*s,2*h+6*s),(4*h+s+2*b,3*h+5*s),
    (8*h-4*s+s-d,6*h-2*s+2*b),(8*h-4*s,6*h-2*s+2*b+r2),
    (h+4*s+4*b,9*h-4*s),(2*h+2*s+3*b,11*h-6*s),(3*h+2*s,11*h-6*s),
    (3*h+2*b,7*h+2*s),(3*h+2*b+r1,11*h-6*s),(3*h+2*b+r2,9*h-2*s),
    (4*h,13*h-8*s),(4*h-2*s+b,11*h-4*s+2*b),(4*h-2*s+b+2*d,13*h-8*s),
    (4*h-2*s+b+r1,13*h-8*s),(4*h-2*s+b+r2,12*h-6*s),(4*h-r4,15*h-10*s-r4),
    (4*h-2*s+b,13*h-6*s),(4*h-2*s+b+2*d-r4,15*h-10*s-r4),
    (4*h-2*s+b+r1-r4,15*h-10*s-r4),(4*h-2*s+b+r2-r4,14*h-8*s-r4),
    (5*h-2*s,15*h-10*s),(5*h-4*s+r3,15*h-10*s),(5*h-4*s,16*h-10*s+b),
    (5*h-4*s+min d r3,17*h-12*s),(5*h-4*s+r4,17*h-12*s)]
def parameters : List (Int × Int) :=
  ((DegreeFive.profiles 5 3).map fun t =>
    (w5+(t.map dw).sum-r2,w5+(t.map w).sum+2*h+2*d-r2)) ++
  (([0,1,2,3] : List Int).flatMap fun k => [
    (7*h-s-k*d,7*h-3*s+k*(2*s-h)),(10*h-5*s-k*d-r3,7*h-2*s+k*(2*s-h)-r3)]) ++
  (([0,1,2] : List Int).flatMap fun i => ([1,2] : List Int).flatMap fun j =>
    let a := (2+i+j)*h+(5-2*i-j)*s
    [(a+(if i=0 then b else 0),(4+2*i+j)*h+(2-2*i-2*j)*s+(2-j)*b)] ++
      (if i<2 then [(a,2*h+6*s)] else [])) ++
  (([0,1] : List Int).flatMap fun k => [
    (3*h+4*s+k*d,5*h+(1-k)*(4*s-2*h)),
    ((2+k)*h+(4-2*k)*s+2*b,(5+2*k)*h+(2-2*k)*s)]) ++
  (([1,2] : List Int).map fun k => (3*h+2*b+(k+1)*d,(9+k)*h-(2+2*k)*s))
theorem quarticRows : (rows++parameters).length=75 ∧
    (rows++parameters).all (fun (a,c) => ok a c) = true := by decide
def cubicRows : List (List Nat) :=
  [[14,20,16,22],[10,16,24,30],[4,24,30],[8,16,22],[10,14,20],[6,18,24],[8,10],[6,12]]
theorem cubicBound : cubicRows.all (fun row =>
    let k := row.foldl max 0
    decide ((row.map (fun i => 1000000^i*1083506^(k-i))).sum ≤ 1083506^k)) = true := by decide
#print axioms enclosureAndHandoff
#print axioms slopeAndFold
#print axioms quarticRows
#print axioms cubicBound
end LowerAudit
