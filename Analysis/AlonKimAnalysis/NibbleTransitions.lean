import AlonKimAnalysis.NibbleSurvivalMoments
import AlonKimAnalysis.ProfitExpectation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite-step estimates for the independent-activation nibble. -/

open MeasureTheory Set
open scoped unitInterval

namespace AlonKim.Analysis.Nibble

noncomputable section

private theorem exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-u) - Real.exp (-v) ≤ v - u := by
  have he : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(v - u))
  have he' : 0 ≤ 1 - Real.exp (-(v - u)) := by
    have h := (Real.exp_le_one_iff).mpr (by linarith : -(v - u) ≤ 0)
    linarith
  calc
    _ = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 * (1 - Real.exp (-(v - u))) :=
      mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff).mpr (by linarith)) he'
    _ ≤ _ := by linarith

theorem abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  by_cases h : u ≤ v
  · rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [exp_neg_sub_le hu h]
  · have h' : v ≤ u := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonpos (sub_nonpos.mpr (by gcongr)),
      abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [exp_neg_sub_le hv h']

/-- A quantitative Bernoulli-to-exponential comparison, with no limit
interchange. -/
theorem abs_one_sub_pow_sub_exp_le (p : unitInterval) (m : Nat) :
    |(1 - (p : ℝ)) ^ m - Real.exp (-(p : ℝ) * (m : ℝ))| ≤ (m : ℝ) * (p : ℝ) ^ 2 := by
  let b := Real.exp (-(p : ℝ))
  let c := 1 - (p : ℝ)
  have hp := p.property.1
  have hb : 0 ≤ b := Real.exp_nonneg _
  have hb₁ : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ c := sub_nonneg.mpr p.property.2
  have hcb : c ≤ b := by
    dsimp [c, b]
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hgap : b - c ≤ (p : ℝ) ^ 2 := by
    have hbdiv : b ≤ 1 / (1 + (p : ℝ)) := by
      dsimp [b]
      rw [Real.exp_neg, ← one_div (Real.exp (p : ℝ))]
      exact one_div_le_one_div_of_le (by linarith) (by
        linarith [Real.add_one_le_exp (p : ℝ)])
    have hpoint : 1 / (1 + (p : ℝ)) ≤ c + (p : ℝ) ^ 2 := by
      apply (div_le_iff₀ (show 0 < 1 + (p : ℝ) by linarith)).mpr
      dsimp [c]
      nlinarith [mul_nonneg hp (sq_nonneg (p : ℝ))]
    linarith
  have hexp : Real.exp (-(p : ℝ) * (m : ℝ)) = b ^ m := by
    dsimp [b]
    rw [mul_comm, Real.exp_nat_mul]
  rw [hexp]
  change |c ^ m - b ^ m| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hc hcb _))]
  clear hexp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have hdiff : 0 ≤ b ^ m - c ^ m := sub_nonneg.mpr (pow_le_pow_left₀ hc hcb m)
    have hcm : c ^ m ≤ 1 := pow_le_one₀ hc (hcb.trans hb₁)
    have hd : 0 ≤ b - c := sub_nonneg.mpr hcb
    calc
      _ = (b ^ m - c ^ m) * b + c ^ m * (b - c) := by ring
      _ ≤ ((m : ℝ) * (p : ℝ) ^ 2) * 1 + 1 * (p : ℝ) ^ 2 :=
        add_le_add (mul_le_mul (by linarith) hb₁ hb (by positivity))
          (mul_le_mul hcm hgap hd zero_le_one)
      _ = _ := by ring

theorem integrable_finite {Ω : Type} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ := by
  classical
  let _ := Fintype.ofFinite Ω
  let B := ∑ ω, ‖f ω‖
  refine (integrable_const B).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ω => Finset.single_le_sum
    (fun x _ => norm_nonneg (f x)) (Finset.mem_univ ω))

section Probability

variable {n k : Nat} {V Ω : Type} [DecidableEq V]
variable [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Finset V)
variable (H : MultiHypergraph n V)

def next (z : Ω × (Fin n → Bool)) : Finset V := survive H (A z.1) z.2

omit [IsProbabilityMeasure μ] in
theorem survival_next_integral (p : unitInterval) (S : Finset V) :
    survival (μ.prod (flagLaw (Fin n) p)) (next A H) S =
      ∫ ω, survivalIndicator A S ω * (1 - (p : ℝ)) ^ (touching H (A ω) S).card ∂μ := by
  classical
  unfold survival
  rw [AlonKimAnalysis.ProfitExpectation.probability_prod_eq_integral _ _
    (MeasurableSet.of_discrete : MeasurableSet {z : Ω × (Fin n → Bool) | S ⊆ next A H z})]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases h : S ⊆ A ω
  · have hs : (Prod.mk ω ⁻¹' {z : Ω × (Fin n → Bool) | S ⊆ next A H z}) =
        noFlags (touching H (A ω) S) := by
      ext w
      exact (subset_survive_iff H (A ω) S w).trans (and_iff_right h)
    simp [AlonKimAnalysis.ProfitExpectation.sectionProbability, hs, survivalIndicator, h,
      flagLaw_noFlags]
  · have hs : (Prod.mk ω ⁻¹' {z : Ω × (Fin n → Bool) | S ⊆ next A H z}) = ∅ := by
      ext w
      change (S ⊆ survive H (A ω) w) ↔ False
      exact ⟨fun hw => h ((subset_survive_iff H (A ω) S w).mp hw).1, False.elim⟩
    simp [AlonKimAnalysis.ProfitExpectation.sectionProbability, hs, survivalIndicator, h]

omit [IsProbabilityMeasure μ] in
theorem acceptedRound_integral (p : unitInterval) (e : Fin n) :
    (μ.prod (flagLaw (Fin n) p)).real
      {z : Ω × (Fin n → Bool) | accepted H (A z.1) z.2 e} =
      ∫ ω, survivalIndicator A (vertices H e) ω *
        ((p : ℝ) * (1 - (p : ℝ)) ^ ((touching H (A ω) (vertices H e)).card - 1)) ∂μ := by
  classical
  rw [AlonKimAnalysis.ProfitExpectation.probability_prod_eq_integral _ _
    (MeasurableSet.of_discrete : MeasurableSet
      {z : Ω × (Fin n → Bool) | accepted H (A z.1) z.2 e})]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases h : vertices H e ⊆ A ω
  · have hs : (Prod.mk ω ⁻¹' {z : Ω × (Fin n → Bool) | accepted H (A z.1) z.2 e}) =
        isolatedFlag (touching H (A ω) (vertices H e)) e := by
      ext w
      exact and_iff_right h
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (H.nonempty e)
    have he : e ∈ touching H (A ω) (vertices H e) :=
      (mem_touching H _ _ _).mpr
        ⟨h, v, List.mem_toFinset.mpr hv, List.mem_toFinset.mpr hv⟩
    simp [AlonKimAnalysis.ProfitExpectation.sectionProbability, hs, survivalIndicator, h,
      flagLaw_isolatedFlag p _ he]
  · have hs : (Prod.mk ω ⁻¹' {z : Ω × (Fin n → Bool) | accepted H (A z.1) z.2 e}) = ∅ := by
      ext w
      change accepted H (A ω) w e ↔ False
      exact ⟨fun hw => h hw.1, False.elim⟩
    simp [AlonKimAnalysis.ProfitExpectation.sectionProbability, hs, survivalIndicator, h]

def deviation (D a : ℝ) (v : V) (ω : Ω) : ℝ :=
  ((incident H (A ω) v).card : ℝ) / D - a * survivalIndicator A {v} ω

/-- Convert the residual degree second moment to a first absolute
moment, with an arbitrary positive cutoff. -/
theorem integral_abs_deviation {D a vBound τ : ℝ} (hτ : 0 < τ) (v : V)
    (h : (∫ ω, (deviation A H D a v ω) ^ 2 ∂μ) ≤ vBound) :
    (∫ ω, |deviation A H D a v ω| ∂μ) ≤ τ + vBound / τ := by
  let x := deviation A H D a v
  have hPoint (ω : Ω) : |x ω| ≤ τ + (x ω) ^ 2 / τ := by
    by_cases hSmall : |x ω| ≤ τ
    · exact hSmall.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hτ.le))
    · have hLarge : τ ≤ |x ω| := le_of_lt (lt_of_not_ge hSmall)
      have hProd := mul_le_mul_of_nonneg_right hLarge (abs_nonneg (x ω))
      rw [← pow_two, sq_abs] at hProd
      exact (le_div_iff₀ hτ).mpr (by simpa [mul_comm] using hProd) |>.trans
        (le_add_of_nonneg_left hτ.le)
  have hmono := integral_mono (integrable_finite μ (fun ω => |x ω|))
    (integrable_finite μ (fun ω => τ + (x ω) ^ 2 / τ)) hPoint
  have hs : (∫ ω, τ + (x ω) ^ 2 / τ ∂μ) =
      (∫ _ : Ω, τ ∂μ) + ∫ ω, (x ω) ^ 2 / τ ∂μ :=
    integral_add (integrable_const _) (integrable_finite μ _)
  rw [hs, integral_const, probReal_univ, one_smul, integral_div] at hmono
  exact hmono.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h hτ.le))

omit [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem touching_dev_le (S : Finset V) (ω : Ω) (hS : S ⊆ A ω)
    {D a : ℝ} (hD : 0 < D) {C : Nat} (hC : H.CodegreeLE C) :
    |((touching H (A ω) S).card : ℝ) / D - (S.card : ℝ) * a| ≤
      ((C : ℝ) * (S.card : ℝ) ^ 2) / D + ∑ v ∈ S, |deviation A H D a v ω| := by
  classical
  let f (v : V) := ((incident H (A ω) v).card : ℝ) / D
  let b := ((touching H (A ω) S).card : ℝ) / D
  let c := (C : ℝ) * (S.card : ℝ) ^ 2 / D
  have hleft : b ≤ ∑ v ∈ S, f v := by
    simp only [f, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast touching_card_le_sum H (A ω) S) hD.le
  have hright : (∑ v ∈ S, f v) ≤ b + c := by
    simp only [f, b, c, ← Finset.sum_div, ← Nat.cast_sum, ← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast sum_incident_le_touching_add H (A ω) S hC) hD.le
  have hA (v : V) (hv : v ∈ S) : deviation A H D a v ω = f v - a := by
    simp [deviation, f, survivalIndicator, hS hv]
  have hnorm : |(∑ v ∈ S, f v) - (S.card : ℝ) * a| ≤ ∑ v ∈ S, |deviation A H D a v ω| := by
    have h : (∑ v ∈ S, (f v - a)) = (∑ v ∈ S, f v) - (S.card : ℝ) * a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← h]
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    exact Finset.sum_congr rfl (fun v hv => by rw [hA v hv])
  change |b - (S.card : ℝ) * a| ≤ c + _
  have hadd : b - (S.card : ℝ) * a = (b - ∑ v ∈ S, f v) + ((∑ v ∈ S, f v) - (S.card : ℝ) * a) := by
    ring
  rw [hadd]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hnorm
  rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
  linarith

omit [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem touching_card_cast_le (S : Finset V) (ω : Ω) {D : ℝ}
    (hD : 0 < D) (hDegree : ∀ v, (H.degree v : ℝ) / D ≤ 2) :
    ((touching H (A ω) S).card : ℝ) ≤ 2 * D * (S.card : ℝ) := by
  have h₁ : ((touching H (A ω) S).card : ℝ) ≤ ∑ v ∈ S, ((incident H (A ω) v).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast touching_card_le_sum H (A ω) S
  refine h₁.trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (2 : ℝ) * D := Finset.sum_le_sum (fun v _ =>
      le_trans (by exact_mod_cast incident_card_le H (A ω) v) ((div_le_iff₀ hD).mp (hDegree v)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A single stage propagates small-set survival. The error budget is
uniform in the number of edges and vertices. -/
theorem nearSurvival_next (p : unitInterval) {s : Nat} {q err D a dev : ℝ}
    (hD : 0 < D) (ha : 0 ≤ a) (hDev : 0 ≤ dev)
    (hDegree : ∀ v, (H.degree v : ℝ) / D ≤ 2)
    {C : Nat} (hC : H.CodegreeLE C)
    (hOld : NearSurvival μ A s q err)
    (hAbs : ∀ v, (∫ ω, |deviation A H D a v ω| ∂μ) ≤ dev) :
    NearSurvival (μ.prod (flagLaw (Fin n) p)) (next A H) s
      (q * Real.exp (-(p : ℝ) * D * a))
      (err + 2 * D * (s : ℝ) * (p : ℝ) ^ 2 +
        (p : ℝ) * D * (((C : ℝ) * (s : ℝ) ^ 2) / D + (s : ℝ) * dev)) := by
  classical
  intro S hS
  let B := survivalIndicator A S
  let qP := Real.exp (-(p : ℝ) * D * a)
  let expS := qP ^ S.card
  let count (ω : Ω) := (touching H (A ω) S).card
  let F (ω : Ω) := B ω * (1 - (p : ℝ)) ^ count ω
  let G (ω : Ω) := B ω * expS
  have hp : 0 ≤ (p : ℝ) := p.property.1
  have hpd : 0 ≤ (p : ℝ) * D := mul_nonneg hp hD.le
  have hExpS : expS = Real.exp (-((p : ℝ) * D * ((S.card : ℝ) * a))) := by
    dsimp [expS, qP]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hExp1 : expS ≤ 1 := by
    rw [hExpS]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (by positivity)
  have hExp0 : 0 ≤ expS := by rw [hExpS]; positivity
  let b := 2 * D * (s : ℝ) * (p : ℝ) ^ 2
  let c := ((C : ℝ) * (s : ℝ) ^ 2) / D
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (ω : Ω) :
      |F ω - G ω| ≤ b + (p : ℝ) * D * (c + ∑ v ∈ S, |deviation A H D a v ω|) := by
    by_cases hSω : S ⊆ A ω
    · have hB : B ω = 1 := by simp [B, survivalIndicator, hSω]
      simp only [F, G, hB, one_mul]
      rw [hExpS]
      let Z := Real.exp (-(p : ℝ) * (count ω : ℝ))
      let T := Real.exp (-((p : ℝ) * D * ((S.card : ℝ) * a)))
      have heq : (1 - (p : ℝ)) ^ count ω - T =
          ((1 - (p : ℝ)) ^ count ω - Z) + (Z - T) := by ring
      change |(1 - (p : ℝ)) ^ count ω - T| ≤ _
      rw [heq]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · have hcount : ((count ω : Nat) : ℝ) ≤ 2 * D * (s : ℝ) := by
          apply (touching_card_cast_le A H S ω hD hDegree).trans
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by positivity)
        exact (abs_one_sub_pow_sub_exp_le p _).trans
          (mul_le_mul_of_nonneg_right hcount (sq_nonneg _))
      · have hnorm := abs_exp_neg_sub_le
          (show 0 ≤ (p : ℝ) * (count ω : ℝ) by positivity)
          (show 0 ≤ (p : ℝ) * D * ((S.card : ℝ) * a) by positivity)
        have hfactor : (p : ℝ) * (count ω : ℝ) - (p : ℝ) * D * ((S.card : ℝ) * a) =
            ((p : ℝ) * D) * ((count ω : ℝ) / D - (S.card : ℝ) * a) := by
          field_simp
        dsimp [Z, T]
        rw [← neg_mul] at hnorm
        apply hnorm.trans
        rw [hfactor, abs_mul, abs_of_nonneg hpd]
        apply mul_le_mul_of_nonneg_left _ hpd
        apply (touching_dev_le A H S ω hSω hD hC).trans
        apply add_le_add _ le_rfl
        apply div_le_div_of_nonneg_right _ hD.le
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS) _) (Nat.cast_nonneg _)
    · have hB : B ω = 0 := by simp [B, survivalIndicator, hSω]
      simp only [F, G, hB, zero_mul, sub_self, abs_zero]
      positivity
  have hApprox : |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤
      b + (p : ℝ) * D * (c + (s : ℝ) * dev) := by
    rw [← integral_sub (integrable_finite μ F) (integrable_finite μ G)]
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono (integrable_finite μ _) (integrable_finite μ _) hpoint).trans
    have hsum : (∫ ω, ∑ v ∈ S, |deviation A H D a v ω| ∂μ) =
        ∑ v ∈ S, ∫ ω, |deviation A H D a v ω| ∂μ :=
      integral_finsetSum _ (fun _ _ => integrable_finite μ _)
    have hs₁ : (∫ ω, b + (p : ℝ) * D * (c + ∑ v ∈ S, |deviation A H D a v ω|) ∂μ) =
        b + (p : ℝ) * D * (c + ∑ v ∈ S, ∫ ω, |deviation A H D a v ω| ∂μ) := by
      let W (ω : Ω) := ∑ v ∈ S, |deviation A H D a v ω|
      have hu : (∫ ω, c + W ω ∂μ) = (∫ _ : Ω, c ∂μ) + ∫ ω, W ω ∂μ :=
        integral_add (integrable_const c) (integrable_finite μ W)
      have heq : (∫ ω, b + (p : ℝ) * D * (c + W ω) ∂μ) =
          (∫ _ : Ω, b ∂μ) + ∫ ω, ((p : ℝ) * D) * (c + W ω) ∂μ :=
        integral_add (integrable_const b) (integrable_finite μ _)
      have hscalar : (∫ ω, ((p : ℝ) * D) * (c + W ω) ∂μ) =
          ((p : ℝ) * D) * ∫ ω, c + W ω ∂μ :=
        integral_const_mul _ _
      change (∫ ω, b + (p : ℝ) * D * (c + W ω) ∂μ) = _
      rw [heq, hscalar, hu]
      simp only [integral_const, probReal_univ, one_smul, W, hsum]
    rw [hs₁]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hpd
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _ ∈ S, dev := Finset.sum_le_sum (fun v _ => hAbs v)
      _ = (S.card : ℝ) * dev := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hDev
  have hG : (∫ ω, G ω ∂μ) = survival μ A S * expS := by
    dsimp [G, B]
    rw [integral_mul_const, integral_survivalIndicator]
  have hF : survival (μ.prod (flagLaw (Fin n) p)) (next A H) S = ∫ ω, F ω ∂μ :=
    survival_next_integral μ A H p S
  change |survival (μ.prod (flagLaw (Fin n) p)) (next A H) S - (q * qP) ^ S.card| ≤ _
  rw [hF, mul_pow]
  change |(∫ ω, F ω ∂μ) - q ^ S.card * expS| ≤ _
  have hsplit :
      (∫ ω, F ω ∂μ) - q ^ S.card * expS =
        ((∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ) +
        ((∫ ω, G ω ∂μ) - q ^ S.card * expS) := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  have hOld' : |(∫ ω, G ω ∂μ) - q ^ S.card * expS| ≤ err := by
    rw [hG, ← sub_mul, abs_mul, abs_of_nonneg hExp0]
    simpa using mul_le_mul (hOld S hS) hExp1 hExp0 ((abs_nonneg _).trans (hOld S hS))
  calc
    _ ≤ (b + (p : ℝ) * D * (c + (s : ℝ) * dev)) + err := add_le_add hApprox hOld'
    _ = _ := by dsimp [b, c]; ring

/-- The chance of choosing an edge in a round dominates its activation
rate times the chance that its entire vertex set survives that round. -/
theorem acceptedRound_ge_survival (p : unitInterval) (e : Fin n) :
    (p : ℝ) * survival (μ.prod (flagLaw (Fin n) p)) (next A H) (vertices H e) ≤
      (μ.prod (flagLaw (Fin n) p)).real
        {z : Ω × (Fin n → Bool) | accepted H (A z.1) z.2 e} := by
  rw [acceptedRound_integral, survival_next_integral, ← integral_const_mul]
  apply integral_mono (integrable_finite μ _) (integrable_finite μ _)
  intro ω
  dsimp only
  rw [mul_left_comm]
  have hNon : 0 ≤ survivalIndicator A (vertices H e) ω := by
    unfold survivalIndicator
    split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ hNon
  apply mul_le_mul_of_nonneg_left _ p.property.1
  exact pow_le_pow_of_le_one (sub_nonneg.mpr p.property.2)
    (by linarith [p.property.1]) (Nat.sub_le _ _)

end Probability

end

end AlonKim.Analysis.Nibble
