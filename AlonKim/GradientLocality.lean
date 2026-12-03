import AlonKim.IncidenceMatrix

/-! Fixed-matrix locality of the actual projected-gradient iterations in Section 3.1. -/

namespace AlonKim.IncidenceMatrix

open GradientEstimates

variable {m n : Nat}

def SharesRow (A : Matrix m n) (a b : Fin n) : Prop :=
  ∃ i : Fin m, A i a = true ∧ A i b = true

/-- The reflexive radius neighbourhood of a column. -/
def Within (A : Matrix m n) : Nat → Fin n → Fin n → Prop
  | 0, a, b => a = b
  | t + 1, a, b => Within A t a b ∨ ∃ c, SharesRow A a c ∧ Within A t c b

theorem within_self (A : Matrix m n) (a : Fin n) (t : Nat) : Within A t a a := by
  induction t with
  | zero => rfl
  | succ t ih => exact Or.inl ih

theorem gradient_congr_of_agreement (A : Matrix m n) (b : Vec m) (w w' u u' : Vec n)
    (Λ : Rat) (a : Fin n) (hw : w a = w' a)
    (hu : ∀ c, SharesRow A a c → u c = u' c) :
    gradient A b w Λ u a = gradient A b w' Λ u' a := by
  unfold gradient transposeApply
  rw [hw]
  have hmap : (nonzeroRows A a).map (excess A b u) =
      (nonzeroRows A a).map (excess A b u') := by
    apply List.map_congr_left
    intro i hi
    unfold excess apply
    have heq : (nonzeroColumns A i).map u = (nonzeroColumns A i).map u' := by
      apply List.map_congr_left
      intro c hc
      exact hu c ⟨i, (List.mem_filter.mp hi).2, (List.mem_filter.mp hc).2⟩
    rw [heq]
  rw [hmap]

/-- Changing profits outside a radius-(t) neighbourhood leaves that
column's (t)-th iterate unchanged (for fixed incidence and row RHS). -/
theorem iterate_congr_on_radius (A : Matrix m n) (b : Vec m) (w w' : Vec n)
    (Λ H : Rat) (t : Nat) (a : Fin n)
    (hw : ∀ c, Within A t a c → w c = w' c) :
    iterate A b w Λ H t a = iterate A b w' Λ H t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    let u := iterate A b w Λ H t
    let u' := iterate A b w' Λ H t
    have hu : u a = u' a := ih a (fun c hc => hw c (Or.inl hc))
    have hnear (c : Fin n) (hc : SharesRow A a c) : u c = u' c :=
      ih c (fun d hd => hw d (Or.inr ⟨c, hc, hd⟩))
    have hgrad : gradient A b w Λ u a = gradient A b w' Λ u' a :=
      gradient_congr_of_agreement A b w w' u u' Λ a (hw a (within_self A a _)) hnear
    change clamp (u a + gradient A b w Λ u a / H) =
      clamp (u' a + gradient A b w' Λ u' a / H)
    rw [hu, hgrad]

end AlonKim.IncidenceMatrix
