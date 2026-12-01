import DegreeEight

namespace DegreeSeven
open DegreeEight
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def g : Nat := 3616
def wt : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 => 65090 | 4 => 78229 | 5 => 89060 | 6 => 96384
  | k+7 => 100000+k*g
def dw (i : Nat) := wt i-wt (i-1)
def six : Nat → Nat
  | 3 => 49969 | 4 => 76163 | 5 => 92401 | 6 => 100000 | _ => 0
def root7 : Nat := 9999982018173511
def root6 : Nat := 9999982670252012
def upper (a : Nat) := power true root7 24 a
def ok (a b : Nat) : Bool :=
  decide (0<a ∧ a<2^24 ∧ 0<b ∧ b<2^24 ∧ upper a + upper b ≤ scale)
theorem enclosures :
    scale*1000 ≤ power false root7 24 unit *1197 ∧
    power true root6 24 unit *118922 ≤ scale*100000 := by decide
theorem sixTransfer : ∀ i : Fin 4, upper (wt (i.val+3)) ≤ power false root6 24 (six (i.val+3)) := by decide
theorem interfaceWeights : ∀ i : Fin 8, wt i.val = seven i.val := by decide
theorem finiteCharges : ∀ i : Fin 5, let d := i.val+3
    (2*d-1)*g ≤ wt d ∧ 26*g ≤ wt d+2*(7-d)*g ∧
    g ≤ dw d ∧ dw (d+1) ≤ dw d ∧ (d≤6 → 2*g ≤ dw d) := by decide
theorem twoSatellites : 26*g ≤ 2*wt 3 := by decide
theorem fold : ∀ i j : Fin 6, wt (i.val+j.val+2) ≤ wt (i.val+2)+wt (j.val+2) := by decide
theorem high : ∀ i : Fin 6, ok (wt 8+8*dw (i.val+3)) (wt 8+8*wt (i.val+3)) = true := by decide
def edge (k i j : Nat) := let m := 6-k
  ok (2*unit+k*(wt i-wt (i-2))+2*m*dw j)
     (2*unit+k*(wt i+(i-(k+1))*g)-2*m*(wt (j+m-1)-wt j))
theorem edges : ∀ k : Fin 2, ∀ i j : Fin 5, edge (k.val+4) (i.val+3) (j.val+3) = true := by decide

def profiles : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, low => ((List.range (8-low)).map (·+low)).flatMap fun i =>
    (profiles n i).map (i :: ·)
def thresh (t : List Nat) : Nat :=
  let k := t.count 7
  if k=7 then 25 else if k=6 then
    match t.head? with | some 3 => 20 | some 6 => 22 | _ => 21
  else 14+k+(((t.map (·-1)).sum-(14+k))%2)
-- Take parity in Z (or use addition modulo 2); the sum of excess degrees
-- is always at least 14+k on these profiles since the smallest degree is 3.
def branch (t : List Nat) (extra : Nat) :=
  ok (unit+(t.map dw).sum) (unit+(t.map wt).sum+extra*g)
theorem allProfiles : (profiles 7 3).length=330 ∧
    (profiles 7 3).all (fun t => branch t (thresh t) && branch t 26) = true := by decide
theorem profileRows {t : List Nat} (ht : t ∈ profiles 7 3) :
    branch t (thresh t) = true ∧ branch t 26 = true := by
  have h := List.all_eq_true.mp allProfiles.2 t ht
  simpa using h

#print axioms enclosures
#print axioms sixTransfer
#print axioms interfaceWeights
#print axioms finiteCharges
#print axioms twoSatellites
#print axioms fold
#print axioms high
#print axioms edges
#print axioms allProfiles
#print axioms profileRows
end DegreeSeven
