import AlonKim.LayerProfit
import AlonKim.MomentBounds
import AlonKim.Peeling
import AlonKim.PruningLoss

namespace AlonKim.BoundedProfitParameters

/-! Uniform choices of the numerical parameters in Section 3.2. -/

private theorem exists_nat_cast_ge (x : Rat) : ∃ m : Nat, 0 < m ∧ x ≤ (m : Rat) := by
  let m := x.ceil.toNat + 1
  refine ⟨m, by omega, Rat.le_trans Rat.le_ceil ?_⟩
  have h : x.ceil ≤ (m : Int) := by dsimp [m]; omega
  have h' : (x.ceil : Rat) ≤ ((m : Int) : Rat) := Rat.intCast_le_intCast.mpr h
  exact h'

private theorem exists_nat_div_le (a ε : Rat) (hε : 0 < ε) :
    ∃ m : Nat, 0 < m ∧ a / (m : Rat) ≤ ε := by
  obtain ⟨m, hm, h⟩ := exists_nat_cast_ge (a / ε)
  have hm' := Rat.natCast_pos.mpr hm
  refine ⟨m, hm, (Rational.div_le_iff hm').mpr ?_⟩
  have h' := (Rational.div_le_iff hε).mp h
  simpa only [Rat.mul_comm] using h'

private theorem exists_nat_power_le (α ε : Rat) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hε : 0 < ε) :
    ∃ J : Nat, 0 < J ∧ α ^ J ≤ ε := by
  obtain ⟨d, _, hden⟩ := exists_nat_cast_ge (1 / (4 * ε))
  have h4ε : 0 < 4 * ε := Rat.mul_pos (by decide) hε
  have hlarge := (Rational.div_le_iff h4ε).mp hden
  have hd₀ : 0 ≤ (d : Rat) := by exact_mod_cast Nat.zero_le d
  have ht : 0 < 4 * ((d : Rat) + 1) := Rat.mul_pos (by decide)
    (by simpa only [Rat.add_comm] using Rational.one_add_pos hd₀)
  have hsmall : 1 / (4 * ((d : Rat) + 1)) ≤ ε := (Rational.div_le_iff ht).mpr (by grind)
  obtain ⟨J₀, hJ⟩ := MomentBounds.geometric_small_of_polynomial α (d : Rat) 0 hα₀ hα₁ hd₀
  let J := max 1 J₀
  have hbase : (d : Rat) ≤ (d : Rat) * (J : Rat) ^ (0 : Nat) := by
    rw [Rat.pow_zero, Rat.mul_one]
    exact Rat.le_refl
  have hp := hJ (N := J) (d := d) (Nat.le_max_right _ _) hbase
  have hJpos : 0 < J := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
  refine ⟨J, hJpos, Rat.le_trans ?_ hsmall⟩
  simpa only [Nat.zero_add, Nat.one_mul] using hp

private theorem contraction_range {r : Nat} (hr : 0 < r) :
    0 ≤ Peeling.contraction r ∧ Peeling.contraction r < 1 := by
  have hr₁ : (1 : Rat) ≤ (r : Rat) := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ r)
  have hr₀ := Rat.natCast_pos.mpr hr
  have hpow : 1 ≤ (r : Rat) ^ (2 : Nat) := by
    rw [Rat.pow_succ, Rat.pow_one]
    have h := Rat.mul_le_mul_of_nonneg_left hr₁ (Rat.le_of_lt hr₀)
    rw [Rat.mul_one] at h
    exact Rat.le_trans hr₁ h
  have hdiv : 1 / (r : Rat) ^ (2 : Nat) ≤ 1 := (Rational.div_le_iff (Rat.pow_pos hr₀)).mpr (by
    simpa only [Rat.one_mul] using hpow)
  have hpos : 0 < (1 : Rat) / (r : Rat) ^ (2 : Nat) :=
    (Rat.lt_div_iff (Rat.pow_pos hr₀)).mpr (by rw [Rat.zero_mul]; decide)
  unfold Peeling.contraction
  grind

def oneThirdBudget (M : Nat) (σ : Rat) : Rat := (σ / 3) / (M : Rat)

/-- Parameters chosen before the small-ball tolerance. `χ` is a rational
majorant of the square-root penalty term in Equation (3.5). -/
structure Early (r M B : Nat) (W σ : Rat) where
  L : Nat
  J : Nat
  Q : Nat
  Λ : Rat
  χ : Rat
  β : Rat
  ω : Rat
  ξ : Rat
  Lpos : 0 < L
  Jpos : 0 < J
  Qpos : 0 < Q
  Λge : 1 ≤ Λ
  χpos : 0 < χ
  βrange : 0 < β ∧ β < 1 / 2
  ωpos : 0 < ω
  ξrange : 0 < ξ ∧ ξ < 1 / 2
  excess : 4 * W * ((r : Rat) + 1) / Λ ≤ χ * χ
  budget : W * ((1 + 4 * (M : Rat)) * χ + β + (Peeling.contraction r) ^ J +
      ((r : Rat) + 1) * (ω + ξ + 1 / (L : Rat)) + (B : Rat) / (Q : Rat)) ≤
        oneThirdBudget M σ

def Early.E₂ {r M B : Nat} {W σ : Rat} (p : Early r M B W σ) : Rat :=
  (Peeling.contraction r) ^ p.J + ((r : Rat) + 1) * (p.ω + p.ξ + 1 / (p.L : Rat)) +
    (B : Rat) / (p.Q : Rat)

def Early.H {r M B : Nat} {W σ : Rat} (p : Early r M B W σ) : Rat :=
  IncidenceMatrix.smoothness p.Λ (max M p.L) (r + 1)

theorem Early.Hpos {r M B : Nat} {W σ : Rat} (p : Early r M B W σ) : 0 < p.H := by
  have hΛ : 0 < p.Λ := Rational.lt_of_lt_of_le (by decide : (0 : Rat) < 1) p.Λge
  have hLpos := Nat.lt_of_lt_of_le p.Lpos (Nat.le_max_right M p.L)
  exact Rat.mul_pos hΛ (Rat.mul_pos (Rat.natCast_pos.mpr hLpos)
    (Rat.natCast_pos.mpr (Nat.zero_lt_succ r)))

theorem exists_early (r M B : Nat) (hr : 0 < r) (hM : 0 < M) {W σ : Rat}
    (hW : 0 ≤ W) (hσ : 0 < σ) : Nonempty (Early r M B W σ) := by
  let A : Rat := 1 + 4 * (M : Rat)
  let R : Rat := (r : Rat) + 1
  let budget := oneThirdBudget M σ
  let t := budget / (8 * (W + 1))
  have hA : 0 < A := by
    have hM' := Rat.natCast_pos.mpr hM
    grind
  have hR : 0 < R := by
    have hr' := Rat.natCast_pos.mpr hr
    grind
  have hbudget : 0 < budget := by
    have h₁ : 0 < σ / 3 := (Rat.lt_div_iff (by decide : (0 : Rat) < 3)).mpr (by
      simpa only [Rat.zero_mul] using hσ)
    exact (Rat.lt_div_iff (Rat.natCast_pos.mpr hM)).mpr (by simpa only [Rat.zero_mul] using h₁)
  have hden : 0 < 8 * (W + 1) := Rat.mul_pos (by decide) (by grind)
  have ht : 0 < t := (Rat.lt_div_iff hden).mpr (by simpa only [Rat.zero_mul] using hbudget)
  let χ := t / A
  let β := min t ((1 : Rat) / 4)
  let ω := t / R
  let ξ := min ω ((1 : Rat) / 4)
  have hQuart : (0 : Rat) < 1 / 4 := (Rat.lt_div_iff (by decide : (0 : Rat) < 4)).mpr (by
    rw [Rat.zero_mul]
    decide)
  have hQuartHalf : (1 : Rat) / 4 < 1 / 2 := by grind
  have hχ : 0 < χ := (Rat.lt_div_iff hA).mpr (by simpa only [Rat.zero_mul] using ht)
  have hβ : 0 < β ∧ β < 1 / 2 := by grind
  have hω : 0 < ω := (Rat.lt_div_iff hR).mpr (by simpa only [Rat.zero_mul] using ht)
  have hξ : 0 < ξ ∧ ξ < 1 / 2 := by grind
  obtain ⟨L, hL, hLinv⟩ := exists_nat_div_le R t ht
  obtain ⟨Q, hQ, hQinv⟩ := exists_nat_div_le (B : Rat) t ht
  have hα := contraction_range hr
  obtain ⟨J, hJ, hJinv⟩ := exists_nat_power_le (Peeling.contraction r) t hα.1 hα.2 ht
  obtain ⟨Λ, hΛ, hExcess⟩ := PruningLoss.exists_penalty_for_excess_majorant W χ (r + 1) hW hχ
  have hExcess' : 4 * W * R / Λ ≤ χ * χ := by
    simpa only [Rat.natCast_add, Rat.natCast_ofNat, R] using hExcess
  refine ⟨⟨L, J, Q, Λ, χ, β, ω, ξ, hL, hJ, hQ, hΛ, hχ, hβ, hω, hξ, hExcess', ?_⟩⟩
  change W * (A * χ + β + (Peeling.contraction r) ^ J +
    R * (ω + ξ + 1 / (L : Rat)) + (B : Rat) / (Q : Rat)) ≤ budget
  have hχEq : A * χ = t := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hA)
  have hωEq : R * ω = t := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hR)
  have hξLe : ξ ≤ ω := by grind
  have hξBound := Rat.mul_le_mul_of_nonneg_left hξLe (Rat.le_of_lt hR)
  rw [hωEq] at hξBound
  have hβBound : β ≤ t := by grind
  have hLEq : R * (1 / (L : Rat)) = R / (L : Rat) := by simp only [Rat.div_def, Rat.one_mul]
  have hsum : A * χ + β + (Peeling.contraction r) ^ J +
      R * (ω + ξ + 1 / (L : Rat)) + (B : Rat) / (Q : Rat) ≤ 7 * t := by
    rw [Rat.mul_add R (ω + ξ), Rat.mul_add R ω ξ, hχEq, hωEq, hLEq]
    have hgroup := Rational.add_le_add ((Rat.add_le_add_left (c := t)).mpr hξBound) hLinv
    have hfirst := Rational.add_le_add ((Rat.add_le_add_left (c := t)).mpr hβBound) hJinv
    have hall := Rational.add_le_add (Rational.add_le_add hfirst hgroup) hQinv
    have heq : t + t + t + (t + t + t) + t = 7 * t := by grind
    rw [← heq]
    exact hall
  have htEq : t * (8 * (W + 1)) = budget := Rat.div_mul_cancel (Rat.ne_of_gt hden)
  have hcoef : W * 7 ≤ 8 * (W + 1) := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hcoef (Rat.le_of_lt ht)
  calc
    _ ≤ W * (7 * t) := Rat.mul_le_mul_of_nonneg_left hsum hW
    _ = (W * 7) * t := (Rat.mul_assoc _ _ _).symm
    _ ≤ (8 * (W + 1)) * t := hmul
    _ = budget := by rw [Rat.mul_comm, htEq]

/-- The final time scale may be chosen after the small-ball tolerance and
smoothness have been fixed. -/
structure Late {r M B : Nat} {W σ : Rat} (p : Early r M B W σ) (τ : Rat) where
  T : Nat
  Tpos : 0 < T
  γ : Rat
  γeq : γ = min p.β (min (1 / 2) (τ / p.H))
  γpos : 0 < γ
  γβ : γ ≤ p.β
  γhalf : γ ≤ 1 / 2
  γτ : γ ≤ τ / p.H
  loss : p.H / (2 * (T : Rat)) +
    W * ((1 + 4 * (M : Rat)) * p.χ + p.β +
      8 * W / (p.H * (T : Rat) * (γ * γ)) + p.E₂) ≤
      2 * oneThirdBudget M σ

theorem exists_late {r M B : Nat} {W σ : Rat} (p : Early r M B W σ) {τ : Rat}
    (hτ : 0 < τ) (hM : 0 < M) (hσ : 0 < σ) : Nonempty (Late p τ) := by
  let H := p.H
  let γ := min p.β (min (1 / 2) (τ / H))
  have hH := p.Hpos
  have hτDiv : 0 < τ / H := (Rat.lt_div_iff hH).mpr (by simpa only [Rat.zero_mul] using hτ)
  have hhalf : (0 : Rat) < 1 / 2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by rw [Rat.zero_mul]; decide)
  have hβ := p.βrange.1
  have hγ : 0 < γ ∧ γ ≤ p.β ∧ γ ≤ 1 / 2 ∧ γ ≤ τ / H := by grind
  let a := H / 2 + W * (8 * W / (H * (γ * γ)))
  have hbudget : 0 < oneThirdBudget M σ := by
    have h₁ : 0 < σ / 3 := (Rat.lt_div_iff (by decide : (0 : Rat) < 3)).mpr (by
      simpa only [Rat.zero_mul] using hσ)
    exact (Rat.lt_div_iff (Rat.natCast_pos.mpr hM)).mpr (by simpa only [Rat.zero_mul] using h₁)
  obtain ⟨T, hT, ha⟩ := exists_nat_div_le a (oneThirdBudget M σ) hbudget
  refine ⟨⟨T, hT, γ, rfl, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, ?_⟩⟩
  let constant := W * ((1 + 4 * (M : Rat)) * p.χ + p.β + p.E₂)
  have hConstant : constant ≤ oneThirdBudget M σ := by
    have h := p.budget
    unfold constant Early.E₂
    grind
  have hTime : H / (2 * (T : Rat)) + W * (8 * W / (H * (T : Rat) * (γ * γ))) =
      a / (T : Rat) := by
    dsimp only [a]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    grind
  change H / (2 * (T : Rat)) + W * ((1 + 4 * (M : Rat)) * p.χ + p.β +
    8 * W / (H * (T : Rat) * (γ * γ)) + p.E₂) ≤ 2 * oneThirdBudget M σ
  have hSeparate : H / (2 * (T : Rat)) + W * ((1 + 4 * (M : Rat)) * p.χ + p.β +
    8 * W / (H * (T : Rat) * (γ * γ)) + p.E₂) = constant + a / (T : Rat) := by
    rw [← hTime]
    unfold constant
    grind
  rw [hSeparate]
  have htotal := Rational.add_le_add hConstant ha
  grind

def Late.E₁ {r M B : Nat} {W σ τ : Rat} {p : Early r M B W σ}
    (q : Late p τ) : Rat :=
  (1 + 4 * (M : Rat)) * p.χ + p.β + 8 * W / (p.H * (q.T : Rat) * (q.γ * q.γ))

theorem Late.lossBudget {r M B : Nat} {W σ τ : Rat} {p : Early r M B W σ}
    (q : Late p τ) :
    p.H / (2 * (q.T : Rat)) + W * (q.E₁ + p.E₂) ≤ (2 * σ / 3) / (M : Rat) := by
  have heq : 2 * oneThirdBudget M σ = (2 * σ / 3) / (M : Rat) := by
    unfold oneThirdBudget
    simp only [Rat.div_def, Rat.mul_assoc]
  rw [← heq]
  exact q.loss

/-- The order of the choices is independent of the instance size:
first the perturbation width, then the early parameters; after a positive
small-ball tolerance has been provided, choose the time scale. -/
theorem exists_ordered_parameters (r M B : Nat) (hr : 0 < r) (hM : 0 < M)
    {C R σ : Rat} (hC : 1 ≤ C) (hR : 0 ≤ R) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ μ : Rat, 0 < μ ∧ 1 - σ / 3 < C / ((C + μ) * (1 + μ)) ∧
      ∃ p : Early r M B ((1 + μ) * R) σ, ∀ τ : Rat, 0 < τ → Nonempty (Late p τ) := by
  obtain ⟨μ, hμ, hslack⟩ := LayerProfit.exists_small_perturbation hC hσ hσ₁
  have hW : 0 ≤ (1 + μ) * R :=
    Rat.mul_nonneg (Rat.le_of_lt (Rational.one_add_pos (Rat.le_of_lt hμ))) hR
  obtain ⟨p⟩ := exists_early r M B hr hM hW hσ
  exact ⟨μ, hμ, hslack, p, fun _ hτ => exists_late p hτ hM hσ⟩

end AlonKim.BoundedProfitParameters
