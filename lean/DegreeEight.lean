import Std
import Lean.Elab.Tactic.Omega

namespace DegreeEight

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def unit : Nat := 100000
def scale : Nat := 10000000000000000
def upperRoot : Nat := 9999981810369901
def lowerRoot : Nat := 9999982018173506
def w : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 => 66000
  | 4 => 79000
  | 5 => 88400
  | 6 => 95284
  | 7 => 98858
  | d+8 => 100000 + d*1142
def gap := 1142
def dw (d : Nat) := w d - w (d-1)
def rationalWeight (d : Nat) : Rat := (w d : Rat) / 100000
def base : Rat := 119949 / 100000
theorem strictMargin : 11996/10000 - base = (11/100000 : Rat) ∧
    base < 119951/100000 ∧ base < 11996/10000 := by decide +kernel

def seven : Nat → Nat
  | 3 => 65090 | 4 => 78229 | 5 => 89060 | 6 => 96384 | 7 => 100000 | _ => 0

-- Fuel is the number of available binary digits; the terminal value is exact
-- if the remaining exponent is zero. All exponents used below fit in 24 bits.
def power (up : Bool) (q : Nat) : Nat → Nat → Nat
  | 0, _ => scale
  | fuel+1, k =>
    if k = 0 then scale else
      let h := power up q fuel (k/2)
      let bias := if up then scale-1 else 0
      let square := (h*h+bias)/scale
      if k%2 = 0 then square else (square*q+bias)/scale

def mass (k : Nat) : Nat := power true upperRoot 24 k
def row (a b : Nat) (before after_ : Nat := 100000) : Prop :=
  0 < a ∧ 0 < b ∧ a < 2^24 ∧ b < 2^24 ∧
  after_*mass a + unit*mass b ≤ before*scale
instance (a b before after_ : Nat) : Decidable (row a b before after_) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem rootEnclosures :
    scale*100000 ≤ power false upperRoot 24 unit * 119949 ∧
    power true lowerRoot 24 unit * 1197 ≤ scale*1000 := by decide
theorem transfers : ∀ i : Fin 5,
    mass (w (i.val+3)) ≤ power false lowerRoot 24 (seven (i.val+3)) := by decide

theorem slopeTable : ∀ i : Fin 6, gap ≤ dw (i.val+3) ∧
    dw (i.val+4) ≤ dw (i.val+3) ∧ (i.val+3)*gap ≤ w (i.val+3) := by decide
theorem highWeight (k : Nat) : w (k+8) = 100000+k*1142 := rfl
theorem foldTable : ∀ i j : Fin 7, w (i.val+j.val+2) ≤ w (i.val+2)+w (j.val+2) := by decide
theorem unweighted : row unit (10*unit) := by decide
theorem weightedHigh : ∀ i : Fin 7,
    row (w 9 + 9*dw (i.val+3)) (w 9 + 9*w (i.val+3)) := by decide

def edgeRow (k i j : Nat) : Prop :=
  let m := 7-k
  row (2*unit+k*(w i-w (i-2))+2*m*dw j)
      (2*unit+k*(w i+(i-(k+1))*gap)-2*m*(w (j+m-1)-w j))
instance (k i j : Nat) : Decidable (edgeRow k i j) := by unfold edgeRow; infer_instance
theorem shortEdges : ∀ k : Fin 3, ∀ i j : Fin 6,
    edgeRow (k.val+4) (i.val+3) (j.val+3) := by decide

-- Mark one deficient neighbor j. Convexity leaves seven equal copies of i.
def mixedRow (i j : Nat) : Prop :=
  row (unit+7*dw i+dw j)
      (unit+7*w i+w j+(8+(if i = 8 then 21 else 0))*gap)
instance (i j : Nat) : Decidable (mixedRow i j) := by unfold mixedRow; infer_instance
theorem mixed : ∀ i : Fin 6, ∀ j : Fin 5, mixedRow (i.val+3) (j.val+3) := by decide
def allowance : Nat → Nat
  | 1 => 99740 | 2 => 99787 | 3 => 99844 | 4 => 99914 | _ => 100000
def regularRow (r i j : Nat) : Prop :=
  row (unit+7*dw i+dw j) (unit+7*w i+w j+(7*(i-4)+(j-4))*gap)
    (allowance r) (allowance (r+1))
instance (r i j : Nat) : Decidable (regularRow r i j) := by unfold regularRow; infer_instance
theorem regularFirst : regularRow 0 8 8 := by decide
theorem regularBoundary : ∀ s : Fin 4, ∀ i : Fin 5, ∀ j : Fin 4,
    8-(s.val+1) ≤ i.val+4 → 8-(s.val+1) ≤ j.val+4 →
    regularRow (s.val+1) (i.val+4) (j.val+4) := by decide

/-- For a graph on a vertex type, symmetry and looplessness are only needed for
particular applications. Independence excludes edges even when the ends coincide. -/
def Independent {V : Type} (adj : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ x y, s x → s y → ¬ adj x y

theorem includeVertex {V : Type} {adj : V → V → Prop} (v : V) (s : V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (loopless : ¬ adj v v) :
    Independent adj (fun x => x = v ∨ s x) ↔
      Independent adj s ∧ ∀ x, s x → ¬adj v x := by
  constructor
  · intro h
    exact ⟨fun x y hx hy => h x y (.inr hx) (.inr hy),
           fun x hx => h v x (.inl rfl) (.inr hx)⟩
  · rintro ⟨hs, hn⟩ x y (rfl | hx) (rfl | hy)
    · exact loopless
    · exact hn y hy
    · exact fun h => hn x hx (symm x _ h)
    · exact hs x y hx hy

/-- Independent sets of the short-edge join miss one entire private side. -/
theorem joinSides {V : Type} (adj : V → V → Prop) (a b s : V → Prop) :
    Independent (fun x y => adj x y ∨ (a x ∧ b y) ∨ (b x ∧ a y)) s ↔
      Independent adj s ∧ ((∀ x, s x → ¬a x) ∨ (∀ y, s y → ¬b y)) := by
  classical
  constructor
  · intro h
    refine ⟨fun x y hx hy he => h x y hx hy (.inl he), ?_⟩
    by_cases ha : ∀ x, s x → ¬a x
    · exact .inl ha
    · refine .inr (fun y hy hb => ha (fun x hx ax => ?_))
      exact h x y hx hy (.inr (.inl ⟨ax,hb⟩))
  · rintro ⟨hs, sides⟩ x y hx hy (he | ⟨ax,by'⟩ | ⟨bx,ay⟩)
    · exact hs x y hx hy he
    · rcases sides with ha | hb
      · exact ha x hx ax
      · exact hb y hy by'
    · rcases sides with ha | hb
      · exact ha y hy ay
      · exact hb x hx bx

#print axioms strictMargin
#print axioms rootEnclosures
#print axioms transfers
#print axioms highWeight
#print axioms slopeTable
#print axioms foldTable
#print axioms unweighted
#print axioms weightedHigh
#print axioms shortEdges
#print axioms mixed
#print axioms regularFirst
#print axioms regularBoundary
#print axioms includeVertex
#print axioms joinSides
end DegreeEight
