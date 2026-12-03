import AlonKimAnalysis.PoissonProduct
import AlonKimAnalysis.ProfitPerturbation

/-! Independently sampling one triple at each member is the same as
independently sampling the three entire ingredient arrays. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AlonKimAnalysis.SamplerProduct

open ProfitPerturbation AlonKim.Analysis.Poisson

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

abbrev Sample (Ω : Type*) := ℝ × (Nat × Ω)

def coordinate (ν : Measure Ω) (δ z : ℝ) (rate : ℝ≥0) : Measure (Sample Ω) :=
  (profitCoordinateLaw δ z).prod ((poissonMeasure rate).prod ν)

theorem coordinate_isProbability (ν : Measure Ω) [IsProbabilityMeasure ν]
    {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) (rate : ℝ≥0) :
    IsProbabilityMeasure (coordinate ν δ z rate) := by
  have : IsProbabilityMeasure (profitCoordinateLaw δ z) :=
    profitCoordinateLaw_isProbability δ z hδ hz
  unfold coordinate
  infer_instance

def unpack (input : ι → Sample Ω) : (ι → ℝ) × ((ι → Nat) × (ι → Ω)) :=
  (fun a => (input a).1, fun a => (input a).2.1, fun a => (input a).2.2)

omit [Fintype ι] in
theorem measurable_unpack : Measurable (unpack (ι := ι) (Ω := Ω)) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun a => measurable_fst.comp (measurable_pi_apply a))
  · apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun a =>
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply a)))
    · exact measurable_pi_lambda _ (fun a =>
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply a)))

theorem unpack_preserves (ν : Measure Ω) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) (rates : ι → ℝ≥0) :
    MeasurePreserving unpack (Measure.pi (fun a => coordinate ν δ (z a) (rates a)))
      ((perturbedProfitLaw δ z).prod ((productMeasure rates).prod (Measure.pi fun _ : ι => ν))) := by
  have hProb (a : ι) : IsProbabilityMeasure (profitCoordinateLaw δ (z a)) :=
    profitCoordinateLaw_isProbability δ (z a) hδ (hz a)
  have : IsProbabilityMeasure (perturbedProfitLaw δ z) :=
    perturbedProfitLaw_isProbability δ hδ hz
  have hOuter := measurePreserving_arrowProdEquivProdArrow ℝ (Nat × Ω) ι
    (fun a => profitCoordinateLaw δ (z a)) (fun a => (poissonMeasure (rates a)).prod ν)
  have hInner := measurePreserving_arrowProdEquivProdArrow Nat Ω ι
    (fun a => poissonMeasure (rates a)) (fun _ => ν)
  exact ((MeasurePreserving.id (perturbedProfitLaw δ z)).prod hInner).comp hOuter

theorem unpack_probability (ν : Measure Ω) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) (rates : ι → ℝ≥0)
    {event : Set ((ι → ℝ) × ((ι → Nat) × (ι → Ω)))} (hevent : MeasurableSet event) :
    (Measure.pi (fun a => coordinate ν δ (z a) (rates a))).real (unpack ⁻¹' event) =
      ((perturbedProfitLaw δ z).prod ((productMeasure rates).prod (Measure.pi fun _ : ι => ν))).real
        event := by
  have hm := unpack_preserves ν hδ z hz rates
  unfold Measure.real
  rw [← Measure.map_apply hm.measurable hevent, hm.map_eq]

theorem probability_active (ν : Measure Ω) [IsProbabilityMeasure ν]
    {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) (rate : ℝ≥0) :
    (coordinate ν δ z rate).real {input | 0 < input.2.1} =
      (poissonMeasure rate).real {m | 0 < m} := by
  have : IsProbabilityMeasure (profitCoordinateLaw δ z) :=
    profitCoordinateLaw_isProbability δ z hδ hz
  have hm := (measurePreserving_fst (μ := poissonMeasure rate) (ν := ν)).comp
    (measurePreserving_snd (μ := profitCoordinateLaw δ z) (ν := (poissonMeasure rate).prod ν))
  change (coordinate ν δ z rate).real ((Prod.fst ∘ Prod.snd) ⁻¹' {m : Nat | 0 < m}) = _
  unfold Measure.real
  rw [← Measure.map_apply hm.measurable (MeasurableSet.of_discrete : MeasurableSet {m : Nat | 0 < m}),
    show Measure.map (Prod.fst ∘ Prod.snd) (coordinate ν δ z rate) = poissonMeasure rate from hm.map_eq]

end

end AlonKimAnalysis.SamplerProduct
