import AlonKimAnalysis.NibbleUniform
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Marginal probabilities in the iterated ordinary-colouring nibble

The expected contribution at each round is bounded below by its activation
rate times its survival probability. The ideal contribution telescopes
and the finitely many survival errors have a uniform budget.
-/

open MeasureTheory Set
open scoped unitInterval BigOperators Nat

namespace AlonKim.Analysis.Nibble

noncomputable section

private theorem ideal_step_value (k : Nat) (hk : 1 ≤ k) (θ : ℝ) (i : Nat) :
    scaledRate k θ i * idealSurvival θ (i + 1) ^ k =
      θ * idealSurvival θ i * decay θ ^ k := by
  have hq : idealSurvival θ (i + 1) = idealSurvival θ i * decay θ := by
    simp [idealSurvival, pow_succ]
  have hp : idealSurvival θ i ^ k = loadFactor k θ i * idealSurvival θ i := by
    unfold loadFactor
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hq, mul_pow, hp]
  calc
    _ = (scaledRate k θ i * loadFactor k θ i) * idealSurvival θ i * decay θ ^ k := by ring
    _ = _ := by rw [scaledRate_mul_factor]

/-- The total ideal marginal exceeds the telescoping fraction of deleted
vertices, up to the explicitly accumulated survival error. -/
theorem cumulative_selection_lower (k : Nat) (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (T : Nat) {ε : ℝ} (hε : 0 ≤ ε) :
    decay θ ^ k * (1 - idealSurvival θ T) - (T : ℝ) * scaledRate k θ T * ε ≤
      ∑ i ∈ Finset.range T, scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε) := by
  have hDecay : 1 - decay θ ≤ θ := by
    simpa only [decay] using (show 1 - Real.exp (-θ) ≤ θ by linarith [Real.add_one_le_exp (-θ)])
  have hPoint (i : Nat) (hi : i < T) :
      decay θ ^ k * (idealSurvival θ i - idealSurvival θ (i + 1)) - scaledRate k θ T * ε ≤
        scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε) := by
    rw [mul_sub (scaledRate k θ i)]
    apply sub_le_sub _ (mul_le_mul_of_nonneg_right (scaledRate_mono k hθ.le hi.le) hε)
    have hq : idealSurvival θ (i + 1) = idealSurvival θ i * decay θ := by
      simp [idealSurvival, pow_succ]
    rw [hq]
    calc
      _ = (decay θ ^ k * idealSurvival θ i) * (1 - decay θ) := by ring
      _ ≤ (decay θ ^ k * idealSurvival θ i) * θ :=
        mul_le_mul_of_nonneg_left hDecay (mul_nonneg
          (pow_nonneg (Real.exp_nonneg _) _) (idealSurvival_pos θ i).le)
      _ = _ := by rw [← hq, ideal_step_value k hk]; ring
  have hSum := Finset.sum_le_sum (s := Finset.range T)
    (fun i hi => hPoint i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub',
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum
  simpa only [idealSurvival, pow_zero, mul_assoc] using hSum

/-- Parameters chosen before the hypergraph is specified give a margin in
the sum of the round contributions. -/
theorem exists_selection_budget (k : Nat) (hk : 1 ≤ k) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ T : Nat, 0 < T ∧ ∃ ε : ℝ, 0 < ε ∧
      1 - η < ∑ i ∈ Finset.range T, scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε) := by
  let θ := η / (8 * (k : ℝ))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hθ : 0 < θ := div_pos hη (by positivity)
  have hDecay : decay θ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (x := η / 8) (by positivity) hDecay
  have hTpos : 0 < T := by
    by_contra h
    have hzero : T = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero, pow_zero] at hT
    linarith
  let b := (T : ℝ) * scaledRate k θ T
  let ε := (η / 8) / (1 + b)
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (scaledRate_pos k hθ T).le
  have hDen : 0 < 1 + b := by linarith
  have hε : 0 < ε := div_pos (by positivity) hDen
  have hExpense : b * ε ≤ η / 8 := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    nlinarith only [hη]
  have hθk : (k : ℝ) * (-θ) = -(η / 8) := by
    dsimp only [θ]
    field_simp
  have hExp : 1 - η / 8 ≤ decay θ ^ k := by
    rw [decay, ← Real.exp_nat_mul, hθk]
    linarith [Real.add_one_le_exp (-(η / 8))]
  have hRemain : 1 - η / 8 ≤ 1 - idealSurvival θ T := by
    change decay θ ^ T < _ at hT
    dsimp only [idealSurvival]
    linarith
  have hIdeal : (1 - η / 8) * (1 - η / 8) ≤ decay θ ^ k * (1 - idealSurvival θ T) :=
    mul_le_mul hExp hRemain (by linarith) (pow_nonneg (Real.exp_nonneg _) _)
  refine ⟨θ, hθ, T, hTpos, ε, hε, ?_⟩
  apply lt_of_lt_of_le _ (cumulative_selection_lower k hk hθ T hε.le)
  change 1 - η < decay θ ^ k * (1 - idealSurvival θ T) - b * ε
  nlinarith only [hIdeal, hExpense, hη, sq_nonneg η]

variable {n : Nat} {V : Type} [DecidableEq V]

/-- Uniform lower survival bounds at the last step turn into a lower
acceptance bound for that step, at the true activation probability. -/
theorem one_round_selection_lower (H : MultiHypergraph n V) {k D i : Nat}
    (hk : 1 ≤ k) (hUni : H.Uniform k) {θ ε : ℝ} (hθ : 0 < θ)
    (hD : 0 < (D : ℝ)) (hi : scaledRate k θ i ≤ (D : ℝ))
    (hNear : NearSurvival (historyLaw n (stageRate k θ D) (i + 1))
      (available H (i + 1)) (2 * k - 1) (idealSurvival θ (i + 1)) ε)
    (e : Fin n) :
    scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε) ≤
      (D : ℝ) * ((historyLaw n (stageRate k θ D) i).prod
        (flagLaw (Fin n) (stageRate k θ D i))).real
          {z | accepted H (available H i z.1) z.2 e} := by
  let p := stageRate k θ D i
  let μ := historyLaw n (stageRate k θ D) i
  have hcard : (vertices H e).card ≤ 2 * k - 1 := by rw [vertices_card H hUni]; omega
  have hs := (abs_le.mp (hNear (vertices H e) hcard)).1
  rw [vertices_card H hUni, survival_history_succ] at hs
  have hS : idealSurvival θ (i + 1) ^ k - ε ≤
      survival (μ.prod (flagLaw (Fin n) p)) (next (available H i) H) (vertices H e) := by linarith
  have hStep := acceptedRound_ge_survival μ (available H i) H p e
  calc
    _ = (D : ℝ) * ((p : ℝ) * (idealSurvival θ (i + 1) ^ k - ε)) := by
      rw [← stageRate_scaled k hθ hD hi]
      change (p : ℝ) * (D : ℝ) * _ = (D : ℝ) * ((p : ℝ) * _)
      ring
    _ ≤ (D : ℝ) * ((p : ℝ) * survival (μ.prod (flagLaw (Fin n) p))
        (next (available H i) H) (vertices H e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS p.property.1) hD.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hStep hD.le

theorem selection_lower_of_survival (H : MultiHypergraph n V) {k D T : Nat}
    (hk : 1 ≤ k) (hUni : H.Uniform k) {θ ε : ℝ} (hθ : 0 < θ)
    (hD : 0 < (D : ℝ)) (hScale : scaledRate k θ T ≤ (D : ℝ))
    (hNear : ∀ i ≤ T, NearSurvival (historyLaw n (stageRate k θ D) i)
      (available H i) (2 * k - 1) (idealSurvival θ i) ε)
    (e : Fin n) :
    (∑ i ∈ Finset.range T, scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε)) ≤
      (D : ℝ) * (historyLaw n (stageRate k θ D) T).real {w | chosen H T w e} := by
  let rate := stageRate k θ D
  let marginal (t : Nat) := (historyLaw n rate t).real {w | chosen H t w e}
  let contrib (i : Nat) := scaledRate k θ i * (idealSurvival θ (i + 1) ^ k - ε)
  have hPrefix (t : Nat) (ht : t ≤ T) :
      (∑ i ∈ Finset.range t, contrib i) ≤ (D : ℝ) * marginal t := by
    induction t with
    | zero => simp [marginal, chosen]
    | succ t ih =>
      have hPrev := ih (Nat.le_of_succ_le ht)
      have hStep := one_round_selection_lower H hk hUni hθ hD
        ((scaledRate_mono k hθ.le (show t ≤ T by omega)).trans hScale) (hNear (t + 1) ht) e
      rw [Finset.sum_range_succ]
      calc
        _ ≤ (D : ℝ) * marginal t + (D : ℝ) *
            ((historyLaw n rate t).prod (flagLaw (Fin n) (rate t))).real
              {z | accepted H (available H t z.1) z.2 e} := add_le_add hPrev hStep
        _ = (D : ℝ) * marginal (t + 1) := by
          dsimp only [marginal]
          rw [chosen_history_succ, mul_add]
  exact hPrefix T (le_refl _)

/-- Every edge in a sufficiently large regular small-codegree hypergraph
has almost its proportional chance of belonging to the final matching. -/
theorem exists_uniform_matching_marginals (k : Nat) (hk : 2 ≤ k) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ T : Nat, 0 < T ∧ ∃ ξ : ℝ, 0 < ξ ∧
      ∃ D₀ : Nat, 0 < D₀ ∧
        ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
          D₀ ≤ D → H.Uniform k → (∀ v, H.degree v = D) →
          CodegreeLE H (ξ * (D : ℝ)) → ∀ e : Fin n,
          1 - η < (D : ℝ) * (historyLaw n (stageRate k θ D) T).real {w | chosen H T w e} := by
  have hk₁ : 1 ≤ k := by omega
  obtain ⟨θ, hθ, T, hT, ε, hε, hBudget⟩ := exists_selection_budget k hk₁ hη hη₁
  obtain ⟨ξ, hξ, d₀, hd₀, hNear⟩ := exists_uniform_survival k hk hθ T hε
  let D₀ := max d₀ ⌈scaledRate k θ T⌉₊
  refine ⟨θ, hθ, T, hT, ξ, hξ, D₀, hd₀.trans_le (le_max_left _ _), ?_⟩
  intro n V inst H D hD hUni hReg hCo e
  have hd₀D : d₀ ≤ D := (le_max_left _ _).trans hD
  have hPos : 0 < (D : ℝ) := by exact_mod_cast hd₀.trans_le hd₀D
  have hRateD : scaledRate k θ T ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right d₀ ⌈scaledRate k θ T⌉₊).trans hD)
  exact hBudget.trans_le (selection_lower_of_survival H hk₁ hUni hθ hPos hRateD
    (hNear H D hd₀D hUni hReg hCo) e)

end

end AlonKim.Analysis.Nibble
