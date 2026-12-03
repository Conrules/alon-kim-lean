import AlonKim.Rational
import AlonKim.Scales
import AlonKim.KahnPadding

/-! The rational parameter choice at the beginning of Section 6. -/

namespace AlonKim.Reduction

def selectionCoefficient (k : Nat) (C θ : Rat) : Rat :=
  C * (1 + θ) / ((1 - (k : Rat) * θ) * (1 - θ))

def sampledDegreeCoefficient (k : Nat) (C θ : Rat) : Rat :=
  (selectionCoefficient k C θ + 2 * θ) / Scales.retentionCoefficient k θ + θ

/-- A quantitative form of the slack estimate used to fix `θ` before
the sampler constants and thresholds are chosen. -/
theorem sampledDegreeCoefficient_le {k : Nat} {C θ : Rat} (hC : 0 ≤ C)
    (hθ : 0 < θ) (hsmall : θ < 1 / (10 * ((k : Rat) + 1))) :
    sampledDegreeCoefficient k C θ ≤ C + (6 * C * ((k : Rat) + 2) + 5) * θ := by
  let c := (k : Rat)
  let U := (1 - c * θ) * (1 - θ)
  let B := Scales.retentionCoefficient k θ
  let A := selectionCoefficient k C θ
  let L := (c + 2) * θ
  have hc : 0 ≤ c := Rat.natCast_nonneg
  have hθ0 := Rat.le_of_lt hθ
  have hpos : 0 < 10 * (c + 1) := by
    apply Rat.mul_pos (by decide)
    simpa only [Rat.add_comm] using Rational.one_add_pos hc
  have hscaled := (Rat.lt_div_iff hpos).mp hsmall
  have h10 : (c + 1) * θ * 10 < 1 := by
    have heq : (c + 1) * θ * 10 = θ * (10 * (c + 1)) := by grind
    rwa [heq]
  have hcθ : 0 ≤ c * θ := Rat.mul_nonneg hc hθ0
  have hcsq : 0 ≤ c * θ * θ := Rat.mul_nonneg hcθ hθ0
  have hL : 0 ≤ L := by
    unfold L
    exact Rat.mul_nonneg (Rat.add_nonneg hc (by decide)) hθ0
  have hhalfL : L ≤ 1 / 2 := by
    have hhalf : ((1 : Rat) / 2) * 2 = 1 := Rat.div_mul_cancel (by decide)
    dsimp only [L]
    grind
  have hUB : B = U - θ := rfl
  have hUmin : 1 - (c + 1) * θ ≤ U := by dsimp only [U]; grind
  have hBmin : 1 - L ≤ B := by dsimp only [L]; grind
  have hBhalf : 1 / 2 ≤ B := by
    have hhalf : ((1 : Rat) / 2) * 2 = 1 := Rat.div_mul_cancel (by decide)
    grind
  have hUhalf : 1 / 2 ≤ U := by grind
  have hB : 0 < B := Rational.lt_of_lt_of_le (by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    rw [Rat.zero_mul]
    decide) hBhalf
  have hU : 0 < U := Rational.lt_of_lt_of_le (by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    rw [Rat.zero_mul]
    decide) hUhalf
  have hA : A * U = C * (1 + θ) := Rat.div_mul_cancel (Rat.ne_of_gt hU)
  have hCdiff : C * (1 + θ - U) ≤ C * L := by
    apply Rat.mul_le_mul_of_nonneg_left _ hC
    dsimp only [L]
    grind
  have hTwice : 1 ≤ 2 * U := by
    have hhalf : ((1 : Rat) / 2) * 2 = 1 := Rat.div_mul_cancel (by decide)
    have h := Rat.mul_le_mul_of_nonneg_right hUhalf (by decide : (0 : Rat) ≤ 2)
    grind
  have hAmax : A - C ≤ 2 * C * L := by
    apply Rat.le_of_mul_le_mul_right _ hU
    have hs := Rat.mul_le_mul_of_nonneg_left hTwice (Rat.mul_nonneg hC hL)
    calc
      (A - C) * U = A * U - C * U := by grind
      _ = C * (1 + θ - U) := by
        rw [hA]
        grind
      _ ≤ C * L := hCdiff
      _ ≤ (2 * C * L) * U := by grind
  have hC1B : C * (1 - B) ≤ C * L := by
    apply Rat.mul_le_mul_of_nonneg_left _ hC
    grind
  have hdiff : A + 2 * θ - C * B ≤ 3 * C * L + 2 * θ := by grind
  let X := 3 * C * L + 2 * θ
  have hX : 0 ≤ X :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hC) hL)
      (Rat.mul_nonneg (by decide) hθ0)
  have hBtwice : 1 ≤ 2 * B := by
    have hhalf : ((1 : Rat) / 2) * 2 = 1 := Rat.div_mul_cancel (by decide)
    have h := Rat.mul_le_mul_of_nonneg_right hBhalf (by decide : (0 : Rat) ≤ 2)
    grind
  have hle : (A + 2 * θ) / B ≤ C + 2 * X := by
    apply (Rational.div_le_iff hB).mpr
    have hx := Rat.mul_le_mul_of_nonneg_left hBtwice hX
    change A + 2 * θ - C * B ≤ X at hdiff
    grind
  change (A + 2 * θ) / B + θ ≤ C + (6 * C * (c + 2) + 5) * θ
  have hexpand : C + 2 * X + θ = C + (6 * C * (c + 2) + 5) * θ := by
    dsimp only [X, L]
    grind
  rw [← hexpand]
  exact (Rat.add_le_add_right (c := θ)).mpr hle

/-- A positive rational choice meeting both the imposed smallness and
the degree slack from the start of Section 6. -/
theorem exists_small_theta (k : Nat) {C ρ : Rat} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ θ : Rat, 0 < θ ∧ θ < 1 / (10 * ((k : Rat) + 1)) ∧
      sampledDegreeCoefficient k C θ < C + ρ / 2 := by
  let c := (k : Rat)
  let L := 6 * C * (c + 2) + 5
  have hc : 0 ≤ c := Rat.natCast_nonneg
  have hL : 0 < L := by
    have h := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) hC)
      (Rat.add_nonneg hc (by decide : (0 : Rat) ≤ 2))
    dsimp only [L]
    grind
  have hD : 0 < 10 * (c + 1) := by
    apply Rat.mul_pos (by decide)
    simpa only [Rat.add_comm] using Rational.one_add_pos hc
  have h2D : 0 < 20 * (c + 1) := by
    apply Rat.mul_pos (by decide)
    simpa only [Rat.add_comm] using Rational.one_add_pos hc
  let θ := min (1 / (20 * (c + 1))) (ρ / (4 * L))
  have h4L := Rat.mul_pos (by decide : (0 : Rat) < 4) hL
  have hθ : 0 < θ := by
    have hl : 0 < 1 / (20 * (c + 1)) := (Rat.lt_div_iff h2D).mpr (by
      rw [Rat.zero_mul]
      decide)
    have hr : 0 < ρ / (4 * L) := (Rat.lt_div_iff h4L).mpr (by simpa using hρ)
    dsimp only [θ]
    grind
  have hsmall : θ < 1 / (10 * (c + 1)) := by
    have hl : θ ≤ 1 / (20 * (c + 1)) := by dsimp only [θ]; grind
    apply Rational.lt_of_le_of_lt hl
    apply (Rat.div_lt_iff h2D).mpr
    have hmul : 1 / (10 * (c + 1)) * (10 * (c + 1)) = 1 :=
      Rat.div_mul_cancel (Rat.ne_of_gt hD)
    grind
  have hθL : L * θ ≤ ρ / 4 := by
    have hh : θ ≤ ρ / (4 * L) := by dsimp only [θ]; grind
    have hscaled := (Rational.le_div_iff h4L).mp hh
    apply (Rational.le_div_iff (by decide : (0 : Rat) < 4)).mpr
    grind
  have h := sampledDegreeCoefficient_le (k := k) hC hθ hsmall
  have hslack : ρ / 4 < ρ / 2 := by
    apply (Rat.div_lt_iff (by decide : (0 : Rat) < 4)).mpr
    have hmul : ρ / 2 * 2 = ρ := Rat.div_mul_cancel (by decide)
    grind
  refine ⟨θ, hθ, hsmall, ?_⟩
  change sampledDegreeCoefficient k C θ ≤ C + L * θ at h
  exact Rational.lt_of_le_of_lt h ((Rat.add_lt_add_left (c := C)).mpr
    (Rational.lt_of_le_of_lt hθL hslack))

/-- The full rational statement of Theorem 1.1, conditional on the two
major inputs. The singleton case does not require either input. -/
theorem theoremOneOne_of_inputs
    (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k) (hK : SimpleUniformKahn (k + 1))
    (hAux : 2 ≤ t → AuxiliaryReductionFor k t) : MainFor k t := by
  by_cases hk : k = 1
  · have ht' : t = 1 := by omega
    subst k
    subst t
    exact mainFor_one
  · by_cases ht' : t = 1
    · subst t
      exact mainFor_simple_of_kahn (kahn_of_simpleUniform hK)
    · have htwo : 2 ≤ t := by omega
      exact mainFor_of_kahn_auxiliary htwo htk (kahn_of_simpleUniform hK) (hAux htwo)

end AlonKim.Reduction
