import AlonKimAnalysis.ProfitChoice

/-!
# Averaging profit estimates over the marks and outer perturbation

The product measures model the independent choices. First integrate the
inner matching estimate over the retained mark weights. Then use the
multiplicative box bounds to recover the unperturbed objective in (3.12).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace AlonKimAnalysis.ProfitExpectation

open ProfitPerturbation ProfitChoice

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Probability of a section of an inclusion event with some inputs fixed. -/
def sectionProbability (ν : Measure β) (event : Set (α × β)) (x : α) : ℝ :=
  ν.real (Prod.mk x ⁻¹' event)

theorem measurable_sectionProbability (ν : Measure β) [IsProbabilityMeasure ν]
    {event : Set (α × β)} (hevent : MeasurableSet event) :
    Measurable (sectionProbability ν event) :=
  (measurable_measure_prodMk_left hevent).ennreal_toReal

theorem integrable_sectionProbability (μ : Measure α) [IsFiniteMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    {event : Set (α × β)} (hevent : MeasurableSet event) :
    Integrable (sectionProbability ν event) μ := by
  apply Integrable.mono (integrable_const (1 : ℝ))
      (measurable_sectionProbability ν hevent).aestronglyMeasurable
  filter_upwards with x
  simpa only [sectionProbability, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_one] using
    (measureReal_le_one (μ := ν) (s := Prod.mk x ⁻¹' event))

theorem probability_prod_eq_integral (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {event : Set (α × β)} (hevent : MeasurableSet event) :
    (μ.prod ν).real event = ∫ x, sectionProbability ν event x ∂μ := by
  have hM : Measurable (fun x : α => ν (Prod.mk x ⁻¹' event)) :=
    measurable_measure_prodMk_left hevent
  have hfin (x : α) : ν (Prod.mk x ⁻¹' event) < ∞ := measure_lt_top _ _
  rw [Measure.real, Measure.prod_apply hevent]
  exact (integral_toReal hM.aemeasurable (Filter.Eventually.of_forall hfin)).symm

section WeightedAverage

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform average over the deterministic indices. -/
def uniformAverage (f : κ → ℝ) : ℝ := (∑ d, f d) / Fintype.card κ

theorem uniformAverage_nonneg (f : κ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    0 ≤ uniformAverage f :=
  div_nonneg (Finset.sum_nonneg (fun d _ => hf d)) (Nat.cast_nonneg _)

theorem uniformAverage_mono (f g : κ → ℝ) (h : ∀ d, f d ≤ g d) :
    uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _ => h d)) (Nat.cast_nonneg _)

theorem uniformAverage_const [Nonempty κ] (c : ℝ) :
    uniformAverage (fun _ : κ => c) = c := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt Fintype.card_pos
  rw [uniformAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ hn

theorem integrable_uniformAverage (μ : Measure α) (f : κ → α → ℝ)
    (hf : ∀ d, Integrable (f d) μ) :
    Integrable (fun t => uniformAverage (fun d => f d t)) μ :=
  (integrable_finsetSum _ (fun d _ => hf d)).div_const _

theorem integral_uniformAverage (μ : Measure α) (f : κ → α → ℝ)
    (hf : ∀ d, Integrable (f d) μ) :
    (∫ t, uniformAverage (fun d => f d t) ∂μ) =
      uniformAverage (fun d => ∫ t, f d t ∂μ) := by
  simp only [uniformAverage, integral_div, integral_finsetSum _ (fun d _ => hf d)]

theorem integrable_weightedSum (μ : Measure α) (z : ι → ℝ) (f : ι → α → ℝ)
    (hf : ∀ a, Integrable (f a) μ) : Integrable (fun t => ∑ a, z a * f a t) μ :=
  integrable_finsetSum _ (fun a _ => (hf a).const_mul (z a))

theorem integral_weightedSum (μ : Measure α) (z : ι → ℝ) (f : ι → α → ℝ)
    (hf : ∀ a, Integrable (f a) μ) :
    (∫ t, ∑ a, z a * f a t ∂μ) = ∑ a, z a * (∫ t, f a t ∂μ) := by
  rw [integral_finsetSum _ (fun a _ => (hf a).const_mul (z a))]
  exact Finset.sum_congr rfl (fun a _ => integral_const_mul _ _)

theorem integral_weightedAverage (μ : Measure α) (z : ι → ℝ) (f : κ → ι → α → ℝ)
    (hf : ∀ d a, Integrable (f d a) μ) :
    (∫ t, ∑ a, z a * uniformAverage (fun d => f d a t) ∂μ) =
      ∑ a, z a * uniformAverage (fun d => ∫ t, f d a t ∂μ) := by
  rw [integral_weightedSum _ _ _ (fun a => integrable_uniformAverage _ _ (fun d => hf d a))]
  exact Finset.sum_congr rfl (fun a _ => congrArg (z a * ·)
    (integral_uniformAverage _ _ (fun d => hf d a)))

end WeightedAverage

section OuterPerturbation

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]

theorem ae_perturbed_profit_bounds (δ : ℝ) (hδ : 0 < δ) {z : ι → ℝ}
    (hz : z ∈ positiveOrthant ι) :
    ∀ᵐ y ∂(perturbedProfitLaw δ z), z ≤ y ∧ ∀ a, y a ≤ (1 + δ) * z a := by
  rw [independentUniformBox δ hδ hz]
  exact Measure.ae_smul_measure (ae_restrict_mem isClosed_Icc.measurableSet) _

/-- Integrate the conditioned marginal bound and profitable matching
estimate against the outer box. This is the passage to the unperturbed
profit coefficients in (3.12). -/
theorem marginalBounds_of_perturbation
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : ι → ℝ) (hx : ∀ a, 0 ≤ x a)
    (event : κ → ι → Set ((ι → ℝ) × Ω)) (hE : ∀ d a, MeasurableSet (event d a))
    {δ C K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hCap : ∀ y ∈ positiveOrthant ι, ∀ d a, sectionProbability ν (event d a) y ≤ x a / C)
    (hProfit : ∀ y ∈ positiveOrthant ι,
      K * (∑ a, y a * x a) ≤ ∑ a, y a * uniformAverage (fun d =>
        sectionProbability ν (event d a) y)) :
    ∀ z ∈ positiveOrthant ι,
      (∀ d a, indexedMarginal ν δ event z d a ≤ x a / C) ∧
      (K / (1 + δ)) * (∑ a, z a * x a) ≤ ∑ a, z a * averageMarginal ν δ event z a := by
  intro z hz
  let μ := perturbedProfitLaw δ z
  have : IsProbabilityMeasure μ := perturbedProfitLaw_isProbability δ hδ hz
  let p (d : κ) (a : ι) := sectionProbability ν (event d a)
  have hp (d : κ) (a : ι) : Integrable (p d a) μ :=
    integrable_sectionProbability μ ν (hE d a)
  have hIdx (d : κ) (a : ι) : indexedMarginal ν δ event z d a = ∫ y, p d a y ∂μ :=
    probability_prod_eq_integral μ ν (hE d a)
  have hY := ae_perturbed_profit_bounds δ hδ hz
  constructor
  · intro d a
    rw [hIdx, ← show (∫ _y, x a / C ∂μ) = x a / C by
      rw [integral_const, probReal_univ, one_smul]]
    apply integral_mono_ae (hp d a) (integrable_const _)
    filter_upwards [hY] with y hy
    exact hCap y (fun b => (hz b).trans_le (hy.1 b)) d a
  · let q (a : ι) (y : ι → ℝ) := uniformAverage (fun d => p d a y)
    have hQ (a : ι) : Integrable (q a) μ := integrable_uniformAverage μ _ (fun d => hp d a)
    have hPt : ∀ᵐ y ∂μ, K / (1 + δ) * (∑ a, z a * x a) ≤ ∑ a, z a * q a y := by
      filter_upwards [hY] with y hy
      have hxsum : (∑ a, z a * x a) ≤ ∑ a, y a * x a :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hy.1 a) (hx a))
      have hyq : (∑ a, y a * q a y) ≤ ∑ a, ((1 + δ) * z a) * q a y :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hy.2 a)
          (uniformAverage_nonneg _ (fun _ => measureReal_nonneg)))
      simp_rw [mul_assoc, ← Finset.mul_sum] at hyq
      have hh := (mul_le_mul_of_nonneg_left hxsum hK).trans
        ((hProfit y (fun a => (hz a).trans_le (hy.1 a))).trans hyq)
      calc
        _ = (K * ∑ a, z a * x a) / (1 + δ) := by ring
        _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1 + δ)).mpr
          (by simpa only [mul_comm] using hh)
    have hI := integral_mono_ae (integrable_const _) (integrable_weightedSum μ z q hQ) hPt
    rw [integral_const, probReal_univ, one_smul] at hI
    calc
      _ ≤ ∫ y, ∑ a, z a * q a y ∂μ := hI
      _ = ∑ a, z a * averageMarginal ν δ event z a := by
        rw [integral_weightedAverage μ z p hp]
        exact Finset.sum_congr rfl (fun a _ => by simp only [averageMarginal, uniformAverage, hIdx])

end OuterPerturbation

section Marks

variable {ι κ ΩM ΩI : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace ΩM] [MeasurableSpace ΩI]

def afterFixingMark (νI : Measure ΩI) (event : Set ((ι → ℝ) × (ΩM × ΩI)))
    (y : ι → ℝ) (mark : ΩM) : ℝ :=
  sectionProbability νI (Prod.mk y ⁻¹' event) mark

/-- Integrating over the independent marks multiplies the conditional
weighted guarantee by the uniform retained-weight lower factor. -/
theorem marginalBounds_of_mark_expectation
    (νM : Measure ΩM) [IsProbabilityMeasure νM] (νI : Measure ΩI) [IsProbabilityMeasure νI]
    (x : ι → ℝ) (w : ι → ΩM → ℝ) (hw : ∀ a, Integrable (w a) νM)
    (event : κ → ι → Set ((ι → ℝ) × (ΩM × ΩI))) (hE : ∀ d a, MeasurableSet (event d a))
    {C K L : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hMarks : ∀ a, L * x a ≤ (∫ m, w a m ∂νM) ∧ (∫ m, w a m ∂νM) ≤ x a)
    (hCap : ∀ y ∈ positiveOrthant ι, ∀ d a,
      ∀ᵐ m ∂νM, afterFixingMark νI (event d a) y m ≤ w a m / C)
    (hProfit : ∀ y ∈ positiveOrthant ι, ∀ᵐ m ∂νM,
      K * (∑ a, y a * w a m) ≤ ∑ a, y a * uniformAverage
        (fun d => afterFixingMark νI (event d a) y m)) :
    ∀ y ∈ positiveOrthant ι,
      (∀ d a, sectionProbability (νM.prod νI) (event d a) y ≤ x a / C) ∧
      (K * L) * (∑ a, y a * x a) ≤ ∑ a, y a * uniformAverage
        (fun d => sectionProbability (νM.prod νI) (event d a) y) := by
  intro y hy
  let p (d : κ) (a : ι) := afterFixingMark νI (event d a) y
  have hSec (d : κ) (a : ι) : MeasurableSet (Prod.mk y ⁻¹' event d a) :=
    (hE d a).preimage (measurable_const.prodMk measurable_id)
  have hp (d : κ) (a : ι) : Integrable (p d a) νM :=
    integrable_sectionProbability νM νI (hSec d a)
  have hP (d : κ) (a : ι) :
      sectionProbability (νM.prod νI) (event d a) y = ∫ m, p d a m ∂νM :=
    probability_prod_eq_integral νM νI (hSec d a)
  constructor
  · intro d a
    rw [hP]
    calc
      _ ≤ ∫ m, w a m / C ∂νM := integral_mono_ae (hp d a)
        ((hw a).div_const _) (hCap y hy d a)
      _ = (∫ m, w a m ∂νM) / C := integral_div _ _
      _ ≤ _ := div_le_div_of_nonneg_right (hMarks a).2 hC.le
  · have hI := integral_mono_ae ((integrable_weightedSum νM y w hw).const_mul K)
      (integrable_weightedSum νM y _ (fun a => integrable_uniformAverage νM _ (fun d => hp d a)))
      (hProfit y hy)
    rw [integral_const_mul, integral_weightedSum νM y w hw,
      integral_weightedAverage νM y p hp] at hI
    calc
      _ = K * (∑ a, y a * (L * x a)) := by
        simp only [mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      _ ≤ K * (∑ a, y a * (∫ m, w a m ∂νM)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hMarks a).1 (hy a).le)
      _ ≤ _ := by simpa only [hP] using hI

/-- The end of Section 3.3 with strict margins for a later finite
approximation. The cap denominator may be larger than the denominator in
the objective bound, as it is for the bounded-profit rounding step. -/
theorem exists_profit_of_marked_stages [Nonempty κ]
    (νM : Measure ΩM) [IsProbabilityMeasure νM] (νI : Measure ΩI) [IsProbabilityMeasure νI]
    (x : ι → ℝ) (hx : ∀ a, 0 < x a)
    (w : ι → ΩM → ℝ) (hw : ∀ a, Integrable (w a) νM)
    (event : κ → ι → Set ((ι → ℝ) × (ΩM × ΩI))) (hE : ∀ d a, MeasurableSet (event d a))
    {η C Ccap δ : ℝ} (hη : 0 < η) (hC : 0 < C) (hCcap : C < Ccap)
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8) (hδη : 28 * δ ≤ η)
    (hMarks : ∀ a, (1 - 3 * δ) * x a ≤ (∫ m, w a m ∂νM) ∧ (∫ m, w a m ∂νM) ≤ x a)
    (hCap : ∀ y ∈ positiveOrthant ι, ∀ d a,
      ∀ᵐ m ∂νM, afterFixingMark νI (event d a) y m ≤ w a m / Ccap)
    (hProfit : ∀ y ∈ positiveOrthant ι, ∀ᵐ m ∂νM,
      ((1 - δ) ^ (3 : ℕ) / C) * (∑ a, y a * w a m) ≤ ∑ a, y a * uniformAverage
        (fun d => afterFixingMark νI (event d a) y m)) :
    ∃ z ∈ positiveOrthant ι,
      (∀ d a, indexedMarginal (νM.prod νI) δ event z d a < x a / C) ∧
      (∀ a, (1 - η) * x a / C < averageMarginal (νM.prod νI) δ event z a) := by
  have hCcap0 : 0 < Ccap := hC.trans hCcap
  have hK : 0 ≤ (1 - δ) ^ (3 : ℕ) / C := by
    exact div_nonneg (pow_nonneg (by linarith) _) hC.le
  have hL : 0 ≤ 1 - 3 * δ := by linarith
  have hMarked := marginalBounds_of_mark_expectation νM νI x w hw event hE hCcap0 hK
    hMarks hCap hProfit
  have hOuter := marginalBounds_of_perturbation (νM.prod νI) x (fun a => (hx a).le) event hE
    hδ (mul_nonneg hK hL)
    (fun y hy => (hMarked y hy).1) (fun y hy => (hMarked y hy).2)
  have hStrictCap (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) (d : κ) (a : ι) :
      indexedMarginal (νM.prod νI) δ event z d a < x a / C :=
    ((hOuter z hz).1 d a).trans_lt (div_lt_div_of_pos_left (hx a) hC hCcap)
  have hP (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) :
      profitFactor δ / C * (∑ a, z a * x a) ≤
        ∑ a, z a * averageMarginal (νM.prod νI) δ event z a := by
    convert (hOuter z hz).2 using 1
    unfold profitFactor
    ring
  obtain ⟨z, hz, _, hLow⟩ := exists_profit_for_uniform_indices (νM.prod νI) x hx event hE
    (half_pos hη) hC hδ hδsmall (by linarith : 14 * δ ≤ η / 2) hP
    (fun z hz d a => (hStrictCap z hz d a).le)
  refine ⟨z, hz, hStrictCap z hz, fun a => ?_⟩
  exact (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith : 1 - η < 1 - η / 2) (hx a)) hC).trans_le (hLow a)

end Marks

end

end AlonKimAnalysis.ProfitExpectation
