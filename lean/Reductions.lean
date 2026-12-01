import DegreeEight

namespace MISReductions
open DegreeEight (Independent)

/-- Feasibility at cardinality n retains both the witness and its distinctness. -/
def feasible {V : Type} (adj : V → V → Prop) (allowed : V → Prop) (n : Nat) :=
  ∃ f : Fin n → V, (∀ i j, f i=f j → i=j) ∧ (∀ i, allowed (f i)) ∧
    ∀ i j, ¬adj (f i) (f j)

theorem dominated {V : Type} (adj : V → V → Prop) (allowed : V → Prop) (u v : V)
    (au : allowed u) (distinct : u≠v) (edge : adj v u) (loopless : ¬adj u u)
    (symm : ∀ x y, adj x y → adj y x)
    (smaller : ∀ x, adj u x → x=v ∨ adj v x) (n : Nat) :
    feasible adj allowed n ↔ feasible adj (fun x => allowed x ∧ x≠v) n := by
  classical
  constructor
  · rintro ⟨f, inj, ha, hi⟩
    by_cases hv : ∃ k, f k=v
    · obtain ⟨k,hk⟩ := hv
      have hu (j : Fin n) : f j ≠ u := by
        intro h; exact hi k j (by simpa [hk,h] using edge)
      let t (i : Fin n) := if i=k then u else f i
      refine ⟨t, ?_, ?_, ?_⟩
      · intro i j h
        by_cases a : i=k <;> by_cases b : j=k
        · exact a.trans b.symm
        · exact False.elim ((hu j) (by simpa [t,a,b] using h.symm))
        · exact False.elim ((hu i) (by simpa [t,a,b] using h))
        · exact inj i j (by simpa [t,a,b] using h)
      · intro i; by_cases a : i=k
        · simpa [t,a] using And.intro au distinct
        · have h : f i≠v := fun e => a (inj i k (e.trans hk.symm))
          simpa [t,a] using And.intro (ha i) h
      · have safe (j : Fin n) (hj : j≠k) : ¬adj u (f j) := by
          intro he
          rcases smaller _ he with h | h
          · exact hj (inj j k (h.trans hk.symm))
          · exact hi k j (by simpa [hk] using h)
        intro i j
        by_cases a : i=k <;> by_cases b : j=k
        · simpa [t,a,b] using loopless
        · simpa [t,a,b] using safe j b
        · have h : ¬adj (f i) u := fun e => safe i a (symm _ _ e)
          simpa [t,a,b] using h
        · simpa [t,a,b] using hi i j
    · exact ⟨f,inj,fun i => ⟨ha i,fun h => hv ⟨i,h⟩⟩,hi⟩
  · rintro ⟨f,hinj,h,hind⟩
    exact ⟨f,hinj,fun i => (h i).1,hind⟩

/-- The folded token represents taking both nonadjacent old neighbors.
Its outside conflicts are precisely the union of their conflicts. -/
theorem foldToken {V : Type} (adj : V → V → Prop) (a b : V) (s : V → Prop)
    (symm : ∀ x y, adj x y → adj y x)
    (aa : ¬adj a a) (bb : ¬adj b b) (ab : ¬adj a b) :
    Independent adj (fun x => x=a ∨ x=b ∨ s x) ↔
      Independent adj s ∧ ∀ x, s x → ¬(adj a x ∨ adj b x) := by
  rw [DegreeEight.includeVertex a (fun x => x=b ∨ s x) symm aa,
      DegreeEight.includeVertex b s symm bb]
  constructor
  · rintro ⟨⟨hs,hb⟩,ha⟩
    exact ⟨hs,fun x hx h => h.elim (ha x (.inr hx)) (hb x hx)⟩
  · rintro ⟨hs,h⟩
    refine ⟨⟨hs,fun x hx he => h x hx (.inr he)⟩,?_⟩
    rintro x (rfl | hx)
    · exact ab
    · exact fun he => h x hx (.inl he)

#print axioms dominated
#print axioms foldToken
end MISReductions
