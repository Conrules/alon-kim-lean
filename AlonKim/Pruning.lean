import AlonKim.FeasibleScaling

/-! The nonnegative excess bounds in (3.4) and the coordinate motion
estimate used in (3.5). -/

namespace AlonKim.Pruning

open GradientEstimates IncidenceMatrix

theorem excess_nonneg {m n : Nat} (A : Matrix m n) (b : Vec m) (u : Vec n)
    (i : Fin m) : 0 ≤ excess A b u i := by
  unfold excess pos
  split
  · assumption
  · exact Rat.le_refl

/-- First inequality of (3.4). -/
theorem excess_energy_le {m n : Nat} (A : Matrix m n) (b : Vec m) (w u : Vec n)
    {Λ W : Rat} (hΛ : 0 < Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hu : Cube u) (hF : 0 ≤ objective A b w Λ u) :
    sqNorm (excess A b u) ≤ 4 * W * (n : Rat) / Λ := by
  have hcap := dot_le_profit_cap w u hW hw hu
  unfold objective at hF
  have h := (Rat.le_iff_sub_nonneg _ _).mpr hF
  have h' := Rat.le_trans h hcap
  have hmul := Rat.mul_le_mul_of_nonneg_right h' (by decide : (0 : Rat) ≤ 2)
  have hcancel := Rat.div_mul_cancel (a := Λ) (b := (2 : Rat)) (by decide)
  apply (Rational.le_div_iff hΛ).mpr
  have heq : Λ / 2 * sqNorm (excess A b u) * 2 = sqNorm (excess A b u) * Λ := by grind
  rw [heq] at hmul
  grind

/-- Squared form of the second inequality of (3.4), over the rationals. -/
theorem excess_total_square_le {m n : Nat} (A : Matrix m n) (b : Vec m) (w u : Vec n)
    {Λ W : Rat} (hΛ : 0 < Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hu : Cube u) (hF : 0 ≤ objective A b w Λ u)
    {columnBound : Nat} (hrows : m ≤ columnBound * n) :
    let S := ((List.finRange m).map (excess A b u)).sum
    S * S ≤ ((n : Rat) * (n : Rat)) * (4 * W * (columnBound : Rat) / Λ) := by
  let S := ((List.finRange m).map (excess A b u)).sum
  let Q := sqNorm (excess A b u)
  have hQ : 0 ≤ Q := sqNorm_nonneg _
  have hs : S * S ≤ (m : Rat) * Q := by
    simpa only [S, Q, sqNorm, dot, List.length_finRange] using
      Rational.sum_sq_le_length_mul (List.finRange m) (excess A b u)
  have hm : (m : Rat) ≤ (columnBound : Rat) * (n : Rat) := by
    rw [← Rational.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hrows
  have hqr := excess_energy_le A b w u hΛ hW hw hu hF
  have hcap := Rat.le_trans hs (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right hm hQ)
    (Rat.mul_le_mul_of_nonneg_left hqr (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)))
  have hreorder :
      (columnBound : Rat) * (n : Rat) * (4 * W * (n : Rat) / Λ) =
        ((n : Rat) * (n : Rat)) * (4 * W * (columnBound : Rat) / Λ) := by
    simp only [Rat.div_def]
    grind
  rw [hreorder] at hcap
  exact hcap

/-- A large gradient in the interior causes a displacement of at least
the stated minimum even after the coordinate is clamped. -/
theorem square_motion_ge {u g H β τ γ : Rat} (hH : 0 < H)
    (hlo : β ≤ u) (hhi : u ≤ 3 / 2)
    (hγ : 0 ≤ γ) (hβ : γ ≤ β) (hhalf : γ ≤ 1 / 2)
    (htau : γ ≤ τ / H) (hgrad : g < -τ ∨ τ < g) :
    γ * γ ≤ (clamp (u + g / H) - u) * (clamp (u + g / H) - u) := by
  let x := u + g / H
  have habs : γ ≤ clamp x - u ∨ γ ≤ u - clamp x := by
    by_cases hx : x < 0
    · right
      simp only [clamp, if_pos hx, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact Rat.le_trans hβ hlo
    · by_cases hxx : 2 < x
      · left
        rw [clamp, if_neg hx, if_pos hxx]
        have hf : (3 : Rat) / 2 + 1 / 2 = 2 := by
          have h3 := Rat.div_mul_cancel (a := (3 : Rat)) (b := (2 : Rat)) (by decide)
          have h1 := Rat.div_mul_cancel (a := (1 : Rat)) (b := (2 : Rat)) (by decide)
          grind
        grind
      · rw [clamp, if_neg hx, if_neg hxx]
        rcases hgrad with hg | hg
        · right
          have hn : g / H ≤ -(τ / H) := by
            apply (Rational.div_le_iff hH).mpr
            have hc := Rat.div_mul_cancel (a := τ) (Rat.ne_of_gt hH)
            have hf : -(τ / H) * H = -τ := by grind
            rw [hf]
            exact Rat.le_of_lt hg
          dsimp only [x]
          grind
        · left
          have hn := Rational.div_mono (Rat.le_of_lt hg) hH
          dsimp only [x]
          grind
  rcases habs with h | h
  · have ha := Rat.le_trans hγ h
    have hm := Rat.mul_le_mul_of_nonneg_right h hγ
    have hm' := Rat.mul_le_mul_of_nonneg_left h ha
    exact Rat.le_trans hm (by simpa only [Rat.mul_comm γ] using hm')
  · have ha := Rat.le_trans hγ h
    have hm := Rat.mul_le_mul_of_nonneg_right h hγ
    have hm' := Rat.mul_le_mul_of_nonneg_left h ha
    have hb := Rat.le_trans hm (by simpa only [Rat.mul_comm γ] using hm')
    have heq : (u - clamp x) * (u - clamp x) = (clamp x - u) * (clamp x - u) := by grind
    rwa [heq] at hb

/-- Summing coordinate motion bounds gives a count bound for the
interior coordinates discarded for a large gradient. -/
theorem count_large_gradient_le {n : Nat} (u g : Vec n) {H β τ γ : Rat}
    (hH : 0 < H) (hγ : 0 < γ) (hβ : γ ≤ β) (hhalf : γ ≤ 1 / 2)
    (htau : γ ≤ τ / H) :
    let bad := (List.finRange n).filter (fun j =>
      decide (β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j)))
    (bad.length : Rat) ≤ sqNorm (sub (step g u H) u) / (γ * γ) := by
  let bad := (List.finRange n).filter (fun j =>
    decide (β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j)))
  let e (j : Fin n) := sub (step g u H) u j * sub (step g u H) u j
  have hlow : (bad.length : Rat) * (γ * γ) ≤ (bad.map e).sum := by
    rw [← Rational.sum_const]
    apply Rational.sum_le_sum
    intro j hj
    obtain ⟨hl, hh, hg⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    exact square_motion_ge hH hl hh (Rat.le_of_lt hγ) hβ hhalf htau hg
  have hhigh : (bad.map e).sum ≤ sqNorm (sub (step g u H) u) := by
    unfold bad
    rw [Rational.sum_filter]
    apply Rational.sum_le_sum
    intro j _
    split
    · exact Rat.le_refl
    · exact Rational.square_nonneg _
  exact (Rational.le_div_iff (Rat.mul_pos hγ hγ)).mpr (Rat.le_trans hlow hhigh)

end AlonKim.Pruning
