import DegreeEight

namespace DegreeEight
-- A rational value a/b is enclosed between l/scale and u/scale.
def Enclosed (a b l u : Nat) := l*b ≤ a*scale ∧ a*scale ≤ u*b

private theorem ceilingCovers (n s : Nat) (hs : 0<s) :
    n ≤ ((n+(s-1))/s)*s := by
  have h := Nat.div_add_mod (n+(s-1)) s
  have m := Nat.mod_lt (n+(s-1)) hs
  rw [Nat.mul_comm s] at h
  omega

theorem composeEnclosures {a b x y l u m v : Nat}
    (h : Enclosed a b l u) (k : Enclosed x y m v) :
    Enclosed (a*x) (b*y) (l*m/scale) ((u*v+(scale-1))/scale) := by
  have pos : 0<scale := by decide
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      (l*m/scale*(b*y))*scale = (l*m/scale*scale)*(b*y) := by ac_rfl
      _ ≤ (l*m)*(b*y) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (l*b)*(m*y) := by ac_rfl
      _ ≤ (a*scale)*(x*scale) := Nat.mul_le_mul h.1 k.1
      _ = (a*x*scale)*scale := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      (a*x*scale)*scale = (a*scale)*(x*scale) := by ac_rfl
      _ ≤ (u*b)*(v*y) := Nat.mul_le_mul h.2 k.2
      _ = (u*v)*(b*y) := by ac_rfl
      _ ≤ (((u*v+(scale-1))/scale)*scale)*(b*y) :=
        Nat.mul_le_mul_right _ (ceilingCovers _ _ pos)
      _ = (((u*v+(scale-1))/scale)*(b*y))*scale := by ac_rfl

theorem powerEnclosure (q fuel k : Nat) (fits : k < 2^fuel) :
    Enclosed (q^k) (scale^k) (power false q fuel k) (power true q fuel k) := by
  induction fuel generalizing k with
  | zero =>
    have hz : k=0 := by simpa using fits
    subst k
    simp [power, Enclosed]
  | succ fuel ih =>
    by_cases hz : k=0
    · subst k; simp [power, Enclosed]
    have smaller : k/2 < 2^fuel := by rw [Nat.pow_succ] at fits; omega
    have half := ih (k/2) smaller
    have square := composeEnclosures half half
    by_cases even : k%2=0
    · have e : k/2+k/2=k := by omega
      simpa [power,hz,even,← Nat.pow_add,e] using square
    · have one : Enclosed q scale q q := ⟨Nat.le_refl _,Nat.le_refl _⟩
      have odd := composeEnclosures square one
      have e : k/2+k/2+1=k := by omega
      have eqpow (a : Nat) : a^(k/2)*a^(k/2)*a = a^k := by
        rw [← Nat.pow_add, ← Nat.pow_succ]
        exact congrArg (a^·) e
      simpa [power,hz,even,eqpow] using odd

#print axioms composeEnclosures
#print axioms powerEnclosure

def grid (q : Nat) : Nat → Nat
  | 0 => scale
  | k+1 => (grid q k*q + (scale-1))/scale

theorem gridStepLe (q k : Nat) (hq : q ≤ scale) : grid q (k+1) ≤ grid q k := by
  have pos : 0<scale := by decide
  apply Nat.le_of_lt_succ
  rw [grid, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  have h := Nat.mul_le_mul_left (grid q k) hq
  omega

theorem gridEncloses (q k : Nat) :
    Enclosed (q^k) (scale^k) 0 (grid q k) := by
  induction k with
  | zero => simp [grid, Enclosed]
  | succ k ih =>
    have step : Enclosed q scale 0 q := ⟨by simp,Nat.le_refl _⟩
    simpa [grid,Nat.pow_succ] using composeEnclosures ih step

#print axioms gridStepLe
#print axioms gridEncloses
end DegreeEight
