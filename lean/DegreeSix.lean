import DegreeSeven
namespace DegreeSix
open DegreeEight
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
def g : Nat := 7599
def shift : Nat := 10647
def wt : Nat → Nat
  | 0 | 1 | 2 => 0 | 3 => 49969 | 4 => 76163 | 5 => 92401
  | k+6 => unit+k*g
def dw (i : Nat) := wt i-wt (i-1)
def five : Nat → Nat
  | 3 => 50907 | 4 => 82427 | 5 => unit | _ => 0
def root6 : Nat := 9999982670252014
def root5 : Nat := 9999983987305691
def upper (k : Nat) := power true root6 24 k
def ok (a b : Nat) : Bool :=
  decide (0<a ∧ a<2^24 ∧ 0<b ∧ b<2^24 ∧ upper a + upper b ≤ scale)
theorem enclosures :
    scale*unit ≤ power false root6 24 unit *118922 ∧
    power true root5 24 unit *117366 ≤ scale*unit := by decide
theorem transfer : ∀ i : Fin 3, upper (wt (i.val+3)) ≤ power false root5 24 (five (i.val+3)) := by decide
theorem interfaceWeights : ∀ i : Fin 7, wt i.val = DegreeSeven.six i.val := by decide
theorem charges : ∀ i : Fin 4, let d := i.val+3
    2*d*g ≤ wt d ∧ g ≤ dw d ∧ dw (d+1) ≤ dw d ∧ (d≤5 → 2*g ≤ dw d) ∧
    12*g ≤ wt d + 2*(7-d)*g := by decide
theorem constants : 12*g ≤ 2*wt 3 ∧ 12*g ≤ wt 7 ∧ shift ≤ 2*g ∧
    2*unit^4 < 118922^4 := by decide
theorem fold : ∀ i j : Fin 5, wt (i.val+j.val+2) ≤ wt (i.val+2)+wt (j.val+2) := by decide
theorem high : ∀ i : Fin 5, ok (wt 7+7*dw (i.val+3)-shift)
    (wt 7+7*wt (i.val+3)+12*g-shift) = true := by decide
def profiles : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, low => ((List.range (7-low)).map (·+low)).flatMap fun i =>
    (profiles n i).map (i :: ·)
def charge (d k i : Nat) : Nat :=
  max (max 1 (i-(k+1))) (if k=3 ∧ (i=6 ∨ (d=6 ∧ i=5)) then 2 else 0)
def edge (d k : Nat) (common left right : List Nat) : Bool :=
  let commonOut := (common.map (fun i => wt i-wt (i-2) + (if i=3 then wt 3 else 0))).sum
  let a := unit+wt d+commonOut+(left.map dw).sum+(right.map dw).sum
  let gross := unit+wt d+(common.map (fun i => wt i+charge d k i*g)).sum
  let cost := (left.map (fun i => wt (i+(d-1-k)-1)-wt i)).sum+
              (right.map (fun i => wt (i+(5-k)-1)-wt i)).sum
  let bonus := if k=3 && (common++left++right).all (·==6) then shift else 0
  decide (cost<gross) && ok a (gross-cost+bonus)
def edgeTable (d k : Nat) : Bool :=
  (profiles k 3).all (fun c => (profiles (5-k) 3).all (fun l =>
    (profiles (d-1-k) 3).all fun r => edge d k c l r))
theorem edges64 : edgeTable 6 4 = true := by decide
theorem edges53 : edgeTable 5 3 = true := by decide
theorem edges63 : edgeTable 6 3 = true := by decide
def need (t : List Nat) : Nat :=
  let k := t.count 6
  if k=6 then 22 else if k=5 && t.head? == some 4 then 18
  else if k=5 && t.head? == some 5 then 19 else if k=4 && t.count 5 == 2 then 17
  else
    let f := (t.map (fun i => if i=6 then 3 else if i=5 then 2 else 1)).sum
    f+(((t.map (·-1)).sum-f)%2)
theorem boundary : (profiles 6 3).length = 84 ∧
    (profiles 6 3).all (fun t => ok (unit+(t.map dw).sum)
      (unit+(t.map wt).sum+need t*g)) = true := by decide
#print axioms enclosures
#print axioms transfer
#print axioms interfaceWeights
#print axioms charges
#print axioms constants
#print axioms fold
#print axioms high
#print axioms edges64
#print axioms edges53
#print axioms edges63
#print axioms boundary
end DegreeSix
