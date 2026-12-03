import AlonKim.IncidenceMatrix

/-! The feasible scaling preceding (3.5) in Section 3.1. -/

namespace AlonKim.FeasibleScaling

open GradientEstimates IncidenceMatrix

variable {m n : Nat}

private def maxWithOne : List Rat → Rat
  | [] => 1
  | x :: xs => max x (maxWithOne xs)

private theorem one_le_maxWithOne (xs : List Rat) : 1 ≤ maxWithOne xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    change 1 ≤ max a (maxWithOne xs)
    grind

private theorem le_maxWithOne {xs : List Rat} {x : Rat} (hx : x ∈ xs) :
    x ≤ maxWithOne xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    change x ≤ max a (maxWithOne xs)
    rcases List.mem_cons.mp hx with h | h
    · grind
    · have hk := ih h
      grind

private theorem maxWithOne_attained {xs : List Rat} (h : 1 < maxWithOne xs) :
    maxWithOne xs ∈ xs := by
  induction xs with
  | nil => exact (Rat.lt_irrefl h).elim
  | cons a xs ih =>
    change max a (maxWithOne xs) ∈ a :: xs
    change 1 < max a (maxWithOne xs) at h
    by_cases ha : maxWithOne xs ≤ a
    · have heq : max a (maxWithOne xs) = a := by grind
      rw [heq]
      exact List.mem_cons_self
    · have heq : max a (maxWithOne xs) = maxWithOne xs := by grind
      rw [heq] at h ⊢
      exact List.mem_cons_of_mem a (ih h)

def ratio (A : Matrix m n) (b : Vec m) (u : Vec n) (i : Fin m) : Rat :=
  apply A u i / b i

def factor (A : Matrix m n) (b : Vec m) (u : Vec n) (j : Fin n) : Rat :=
  maxWithOne ((nonzeroRows A j).map (ratio A b u))

def scaled (A : Matrix m n) (b : Vec m) (u : Vec n) : Vec n :=
  fun j => u j / factor A b u j

theorem one_le_factor (A : Matrix m n) (b : Vec m) (u : Vec n) (j : Fin n) :
    1 ≤ factor A b u j := one_le_maxWithOne _

theorem factor_pos (A : Matrix m n) (b : Vec m) (u : Vec n) (j : Fin n) :
    0 < factor A b u j :=
  Rational.lt_of_lt_of_le (by decide) (one_le_factor A b u j)

theorem ratio_le_factor (A : Matrix m n) (b : Vec m) (u : Vec n) {i : Fin m} {j : Fin n}
    (h : A i j = true) : ratio A b u i ≤ factor A b u j := by
  apply le_maxWithOne
  apply List.mem_map.mpr
  exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩

theorem factor_attained (A : Matrix m n) (b : Vec m) (u : Vec n) {j : Fin n}
    (h : 1 < factor A b u j) : ∃ i, A i j = true ∧ ratio A b u i = factor A b u j := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp (maxWithOne_attained h)
  exact ⟨i, (List.mem_filter.mp hi).2, heq⟩

theorem scaled_le (A : Matrix m n) (b : Vec m) (u : Vec n)
    (hu : ∀ j, 0 ≤ u j) (j : Fin n) : scaled A b u j ≤ u j := by
  apply (Rational.div_le_iff (factor_pos A b u j)).mpr
  simpa only [Rat.mul_one] using
    Rat.mul_le_mul_of_nonneg_left (one_le_factor A b u j) (hu j)

theorem scaled_nonneg (A : Matrix m n) (b : Vec m) (u : Vec n)
    (hu : ∀ j, 0 ≤ u j) (j : Fin n) : 0 ≤ scaled A b u j :=
  Rational.div_nonneg (hu j) (factor_pos A b u j)

theorem div_antimono_den {x d e : Rat} (hx : 0 ≤ x) (hd : 0 < d) (hde : d ≤ e) :
    x / e ≤ x / d := by
  have he := Rational.lt_of_lt_of_le hd hde
  apply (Rational.div_le_iff he).mpr
  have h := Rat.mul_le_mul_of_nonneg_left hde (Rational.div_nonneg hx hd)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at h

private theorem row_div_ratio (A : Matrix m n) (b : Vec m) (u : Vec n) (i : Fin m)
    (hb : 0 < b i) (hq : 0 < ratio A b u i) :
    apply A u i / ratio A b u i = b i := by
  have h := Rat.div_mul_cancel (a := apply A u i) (Rat.ne_of_gt hb)
  have hload : ratio A b u i * b i = apply A u i := h
  apply Rat.le_antisymm
  · apply (Rational.div_le_iff hq).mpr
    rw [Rat.mul_comm (b i), hload]
    exact Rat.le_refl
  · apply (Rational.le_div_iff hq).mpr
    rw [Rat.mul_comm (b i), hload]
    exact Rat.le_refl

/-- The scaled vector satisfies every incidence constraint. -/
theorem scaled_feasible (A : Matrix m n) (b : Vec m) (u : Vec n)
    (hb : ∀ i, 0 < b i) (hu : ∀ j, 0 ≤ u j) (i : Fin m) :
    apply A (scaled A b u) i ≤ b i := by
  by_cases h : apply A u i ≤ b i
  · exact Rat.le_trans (Rational.sum_le_sum (fun j _ => scaled_le A b u hu j)) h
  · have hq : 0 < ratio A b u i := by
      apply (Rat.lt_div_iff (hb i)).mpr
      have hh := Rat.not_le.mp h
      simpa using Rational.lt_of_lt_of_le (hb i) (Rat.le_of_lt hh)
    have hcmp := Rational.sum_le_sum (xs := nonzeroColumns A i)
      (f := scaled A b u) (g := fun j => u j / ratio A b u i) (by
        intro j hj
        exact div_antimono_den (hu j) hq (ratio_le_factor A b u (List.mem_filter.mp hj).2))
    rw [Rational.sum_div] at hcmp
    change apply A (scaled A b u) i ≤ apply A u i / ratio A b u i at hcmp
    rwa [row_div_ratio A b u i (hb i) hq] at hcmp

private noncomputable def charge (A : Matrix m n) (b : Vec m) (u : Vec n) (j : Fin n) :
    Option (Fin m) :=
  if h : 1 < factor A b u j then some (factor_attained A b u h).choose else none

private theorem charge_spec (A : Matrix m n) (b : Vec m) (u : Vec n)
    {j : Fin n} {i : Fin m} (h : charge A b u j = some i) :
    A i j = true ∧ ratio A b u i = factor A b u j ∧ 1 < factor A b u j := by
  by_cases hf : 1 < factor A b u j
  · rw [charge, dif_pos hf] at h
    have heq := Option.some.inj h
    have hi := (factor_attained A b u hf).choose_spec
    rw [heq] at hi
    exact ⟨hi.1, hi.2, hf⟩
  · simp [charge, hf] at h

private theorem loss_eq_zero_of_charge_eq_none (A : Matrix m n) (b : Vec m) (u : Vec n)
    {j : Fin n} (h : charge A b u j = none) : u j - scaled A b u j = 0 := by
  have hn : ¬ 1 < factor A b u j := by
    intro hh
    simp [charge, hh] at h
  have heq : factor A b u j = 1 := Rat.le_antisymm (Rat.not_lt.mp hn) (one_le_factor A b u j)
  unfold scaled
  rw [heq]
  have hdiv : u j / 1 = u j := by
    simpa only [Rat.mul_one] using
      (Rat.div_mul_cancel (a := u j) (b := (1 : Rat)) (by decide))
  rw [hdiv, Rat.sub_self]

private noncomputable def lossAt (A : Matrix m n) (b : Vec m) (u : Vec n) (i : Fin m) :
    Vec n := fun j => if charge A b u j = some i then u j - scaled A b u j else 0

private theorem sum_lossAt (A : Matrix m n) (b : Vec m) (u : Vec n) (j : Fin n) :
    ((List.finRange m).map (fun i => lossAt A b u i j)).sum = u j - scaled A b u j := by
  cases h : charge A b u j with
  | none =>
    simp only [lossAt, h, reduceCtorEq, if_false, Rational.sum_const, Rat.mul_zero]
    exact (loss_eq_zero_of_charge_eq_none A b u h).symm
  | some i =>
    simp only [lossAt, h, Option.some.injEq]
    exact Rational.sum_single (List.nodup_finRange m) (List.mem_finRange i) _

private theorem row_loss_le (A : Matrix m n) (b : Vec m) (u : Vec n)
    (hb : ∀ i, 0 < b i) (hu : ∀ j, 0 ≤ u j) (i : Fin m) :
    ((List.finRange n).map (lossAt A b u i)).sum ≤ excess A b u i := by
  by_cases hq : 1 < ratio A b u i
  · have hpos : 0 < ratio A b u i := Rational.lt_of_lt_of_le (by decide) (Rat.le_of_lt hq)
    have hload : b i < apply A u i := by
      simpa using (Rat.lt_div_iff (hb i)).mp hq
    let full (j : Fin n) := u j - u j / ratio A b u i
    have hsum : ((List.finRange n).map (lossAt A b u i)).sum ≤
        ((List.finRange n).map (fun j => if A i j then full j else 0)).sum := by
      apply Rational.sum_le_sum
      intro j _
      by_cases hj : charge A b u j = some i
      · obtain ⟨hA, hratio, _⟩ := charge_spec A b u hj
        simp only [lossAt, if_pos hj, hA, if_true, full, scaled, ← hratio]
        exact Rat.le_refl
      · rw [lossAt, if_neg hj]
        cases hA : A i j
        · simp
        · simp only [if_true]
          apply (Rat.le_iff_sub_nonneg _ _).mp
          apply (Rational.div_le_iff hpos).mpr
          simpa only [Rat.mul_one] using
            Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hq) (hu j)
    rw [← Rational.sum_filter, ← nonzeroColumns] at hsum
    simp only [full, Rational.sum_sub, Rational.sum_div] at hsum
    change _ ≤ apply A u i - apply A u i / ratio A b u i at hsum
    rw [row_div_ratio A b u i (hb i) hpos] at hsum
    have hnonneg := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hload)
    simpa only [excess, pos, if_pos hnonneg] using hsum
  · have heq : (List.finRange n).map (lossAt A b u i) = (List.finRange n).map (fun _ => 0) := by
      apply List.map_congr_left
      intro j _
      have hj : charge A b u j ≠ some i := by
        intro hh
        obtain ⟨_, hr, hf⟩ := charge_spec A b u hh
        exact hq (hr ▸ hf)
      simp only [lossAt, if_neg hj]
    rw [heq, Rational.sum_const, Rat.mul_zero]
    unfold excess pos
    by_cases h : 0 ≤ apply A u i - b i
    · rwa [if_pos h]
    · rw [if_neg h]; exact Rat.le_refl

/-- Charging each reduced coordinate to a row attaining its factor gives
the manuscript's total scaling-loss estimate. -/
theorem sum_scaling_loss_le (A : Matrix m n) (b : Vec m) (u : Vec n)
    (hb : ∀ i, 0 < b i) (hu : ∀ j, 0 ≤ u j) :
    ((List.finRange n).map (fun j => u j - scaled A b u j)).sum ≤
      ((List.finRange m).map (excess A b u)).sum := by
  have heq : (List.finRange n).map (fun j => u j - scaled A b u j) =
      (List.finRange n).map (fun j => ((List.finRange m).map (fun i => lossAt A b u i j)).sum) := by
    apply List.map_congr_left
    intro j _
    exact (sum_lossAt A b u j).symm
  rw [heq, Rational.sum_swap]
  exact Rational.sum_le_sum (fun i _ => row_loss_le A b u hb hu i)

end AlonKim.FeasibleScaling
