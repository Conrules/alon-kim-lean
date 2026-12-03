import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity under multiplicative uniform profit perturbations

For any bounded measurable function, integration against the normalized Lebesgue
law of a box is continuous in all its endpoints where its volume is positive.
This applies to the inclusion probabilities in Section 3.3 once the later
random choices have been integrated out to form a bounded measurable kernel.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace AlonKimAnalysis.ProfitPerturbation

variable {ι : Type*} [Fintype ι]

private theorem volumeReal_Icc (a b : ι → ℝ) :
    volume.real (Set.Icc a b) = ∏ i, max (b i - a i) 0 := by
  simp only [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod, ENNReal.toReal_ofReal']

private theorem volume_Icc_ne_top (a b : ι → ℝ) :
    volume (Set.Icc a b) ≠ ∞ := by
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem measurableSet_box (a b : ι → ℝ) : MeasurableSet (Set.Icc a b) :=
  isClosed_Icc.measurableSet

omit [Fintype ι] in
private theorem box_inter (a b c d : ι → ℝ) :
    Set.Icc a b ∩ Set.Icc c d =
      Set.Icc (fun i => max (a i) (c i)) (fun i => min (b i) (d i)) := by
  ext x
  change ((a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d)) ↔
    ((∀ i, max (a i) (c i) ≤ x i) ∧ (∀ i, x i ≤ min (b i) (d i)))
  constructor
  · intro ⟨⟨hax, hxb⟩, ⟨hcx, hxd⟩⟩
    exact ⟨fun i => max_le (hax i) (hcx i), fun i => le_min (hxb i) (hxd i)⟩
  · intro ⟨hlo, hhi⟩
    exact ⟨⟨fun i => (le_max_left ..).trans (hlo i),
      fun i => (hhi i).trans (min_le_left ..)⟩,
      ⟨fun i => (le_max_right ..).trans (hlo i),
        fun i => (hhi i).trans (min_le_right ..)⟩⟩

/-- The oscillation of an integral over two boxes is bounded by the measure
of their symmetric difference. -/
theorem boxIntegral_oscillation {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hbounded : ∀ x, |f x| ≤ 1) (a b c d : ι → ℝ) :
    |(∫ x in Set.Icc a b, f x) - (∫ x in Set.Icc c d, f x)| ≤
      volume.real (Set.Icc a b) + volume.real (Set.Icc c d) -
        2 * volume.real (Set.Icc (fun i => max (a i) (c i))
          (fun i => min (b i) (d i))) := by
  let S := Set.Icc a b
  let T := Set.Icc c d
  let U := S ∩ T
  have hS : MeasurableSet S := measurableSet_box a b
  have hT : MeasurableSet T := measurableSet_box c d
  have hU : MeasurableSet U := hS.inter hT
  have hUS : U ⊆ S := inter_subset_left
  have hUT : U ⊆ T := inter_subset_right
  have integrableOn_f (E : Set (ι → ℝ)) (hE : volume E ≠ ∞) : IntegrableOn f E := by
    refine Integrable.mono (integrableOn_const (C := (1 : ℝ)) hE)
      hf.aestronglyMeasurable ?_
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_one] using hbounded x
  have volume_diff_le (E : Set (ι → ℝ)) (hE : volume E ≠ ∞) (hUE : U ⊆ E) :
      |(∫ x in E, f x) - (∫ x in U, f x)| ≤ volume.real E - volume.real U := by
    rw [← setIntegral_sdiff hU (integrableOn_f E hE) hUE,
      ← measureReal_sdiff hUE hU hE]
    have hfin : volume (E \ U) < ∞ :=
      (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hE)
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin
      (fun x _ => show ‖f x‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hbounded x)
    rw [Real.norm_eq_abs, one_mul] at hnorm
    exact hnorm
  have hsplit :
      (∫ x in S, f x) - (∫ x in T, f x) =
        ((∫ x in S, f x) - (∫ x in U, f x)) -
          ((∫ x in T, f x) - (∫ x in U, f x)) := by ring
  change |(∫ x in S, f x) - (∫ x in T, f x)| ≤ _
  calc
    _ ≤ |(∫ x in S, f x) - (∫ x in U, f x)| +
        |(∫ x in T, f x) - (∫ x in U, f x)| := by
      rw [hsplit]
      exact abs_sub _ _
    _ ≤ (volume.real S - volume.real U) + (volume.real T - volume.real U) :=
      add_le_add (volume_diff_le S (volume_Icc_ne_top a b) hUS)
        (volume_diff_le T (volume_Icc_ne_top c d) hUT)
    _ = _ := by
      dsimp only [U, S, T]
      rw [box_inter]
      ring

private theorem continuous_boxVolume {P : Type*} [TopologicalSpace P]
    (a b : P → ι → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => volume.real (Set.Icc (a z) (b z))) := by
  simp only [volumeReal_Icc]
  exact continuous_finsetProd _ fun i _ =>
    (((continuous_apply i).comp hb).sub ((continuous_apply i).comp ha)).max continuous_const

/-- Continuity of the unnormalized integral holds even at zero-volume boxes. -/
theorem continuous_boxIntegral {P : Type*} [PseudoMetricSpace P]
    (a b : P → ι → ℝ) (ha : Continuous a) (hb : Continuous b)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hbounded : ∀ x, |f x| ≤ 1) :
    Continuous (fun z => ∫ x in Set.Icc (a z) (b z), f x) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let lower (y : P) : ι → ℝ := fun i => max (a y i) (a z i)
  let upper (y : P) : ι → ℝ := fun i => min (b y i) (b z i)
  let gap (y : P) : ℝ := volume.real (Icc (a y) (b y)) +
    volume.real (Icc (a z) (b z)) - 2 * volume.real (Icc (lower y) (upper y))
  have hlower : Continuous lower := continuous_pi fun i =>
    ((continuous_apply i).comp ha).max continuous_const
  have hupper : Continuous upper := continuous_pi fun i =>
    ((continuous_apply i).comp hb).min continuous_const
  have hgap : Continuous gap :=
    ((continuous_boxVolume a b ha hb).add continuous_const).sub
      (continuous_const.mul (continuous_boxVolume lower upper hlower hupper))
  have hzero : gap z = 0 := by simp [gap, lower, upper]; ring
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hgap.continuousAt ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hsmall : |gap y| < ε := by
    simpa only [Real.dist_eq, hzero, sub_zero] using hbound hy
  rw [Real.dist_eq]
  exact (boxIntegral_oscillation hf hbounded (a y) (b y) (a z) (b z)).trans_lt
    ((le_abs_self (gap y)).trans_lt hsmall)

def positiveOrthant (ι : Type*) : Set (ι → ℝ) := {z | ∀ i, 0 < z i}

/-- The uniform law of one multiplicatively perturbed profit. -/
noncomputable def profitCoordinateLaw (δ z : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (δ * z))⁻¹ • volume.restrict (Set.Icc z ((1 + δ) * z))

/-- Product of the uniform laws on the perturbed coordinate intervals. -/
noncomputable def perturbedProfitLaw (δ : ℝ) (z : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i => profitCoordinateLaw δ (z i))

theorem profitCoordinateLaw_isProbability (δ z : ℝ) (hδ : 0 < δ) (hz : 0 < z) :
    IsProbabilityMeasure (profitCoordinateLaw δ z) := by
  refine ⟨?_⟩
  rw [profitCoordinateLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, show (1 + δ) * z - z = δ * z by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos hδ hz)).ne' ENNReal.ofReal_ne_top

/-- Relates normalized box integrals to the law of the independent perturbed
profits; each marginal is uniform on its own length-`δ*z i` interval. -/
theorem independentUniformBox (δ : ℝ) {z : ι → ℝ} (hδ : 0 < δ)
    (hz : z ∈ positiveOrthant ι) :
    perturbedProfitLaw δ z =
      (volume (Set.Icc z (fun i => (1 + δ) * z i)))⁻¹ •
        volume.restrict (Set.Icc z (fun i => (1 + δ) * z i)) := by
  have hwidth (i : ι) : (1 + δ) * z i - z i = δ * z i := by ring
  let intervals (i : ι) := Set.Icc (z i) ((1 + δ) * z i)
  let slice (i : ι) : Measure ℝ := volume.restrict (intervals i)
  let factor (i : ι) := (ENNReal.ofReal (δ * z i))⁻¹
  have hfactor (i : ι) : factor i ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos hδ (hz i))).ne'
  have (i : ι) : IsFiniteMeasure (slice i) := ⟨by
    simp [slice, intervals, Real.volume_Icc]⟩
  have (i : ι) : IsFiniteMeasure (factor i • slice i) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hfactor i)) (measure_lt_top _ _)⟩
  have hproduct : Measure.pi (fun i => factor i • slice i) =
      (∏ i, factor i) • Measure.pi slice := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
    simp_rw [Measure.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
  have hbox : volume.restrict (Set.Icc z (fun i => (1 + δ) * z i)) = Measure.pi slice := by
    rw [← Set.pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hconst : (volume (Set.Icc z (fun i => (1 + δ) * z i)))⁻¹ = ∏ i, factor i := by
    rw [Real.volume_Icc_pi]
    simp only [hwidth]
    apply ENNReal.prod_inv_distrib
    intro i _ j _ _
    exact Or.inr ENNReal.ofReal_ne_top
  change Measure.pi (fun i => factor i • slice i) = _
  rw [hproduct, hbox, hconst]

private theorem positiveBoxVolume (δ : ℝ) (hδ : 0 < δ) {z : ι → ℝ}
    (hz : z ∈ positiveOrthant ι) :
    0 < volume.real (Set.Icc z (fun i => (1 + δ) * z i)) := by
  rw [volumeReal_Icc]
  exact Finset.prod_pos (fun i _ => by
    change 0 < max ((1 + δ) * z i - z i) 0
    rw [show (1 + δ) * z i - z i = δ * z i by ring]
    exact (mul_pos hδ (hz i)).trans_le (le_max_left ..))

theorem perturbedProfitLaw_isProbability (δ : ℝ) (hδ : 0 < δ) {z : ι → ℝ}
    (hz : z ∈ positiveOrthant ι) : IsProbabilityMeasure (perturbedProfitLaw δ z) := by
  let box := Set.Icc z (fun i => (1 + δ) * z i)
  have hvol : volume box ≠ 0 := (ENNReal.toReal_pos_iff.mp (positiveBoxVolume δ hδ hz)).1.ne'
  refine ⟨?_⟩
  rw [independentUniformBox δ hδ hz, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hvol (volume_Icc_ne_top z _)

/-- Integrating any bounded measurable profit kernel against the product
of the independent uniform perturbations gives a continuous function
on the positive profit orthant. -/
theorem continuousOn_expectedPerturbation (δ : ℝ) (hδ : 0 < δ)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hbounded : ∀ x, |f x| ≤ 1) :
    ContinuousOn (fun z => ∫ x, f x ∂(perturbedProfitLaw δ z)) (positiveOrthant ι) := by
  let upper (z : ι → ℝ) : ι → ℝ := fun i => (1 + δ) * z i
  have hu : Continuous upper := continuous_pi fun i =>
    continuous_const.mul (continuous_apply i)
  refine (((continuous_boxIntegral id upper continuous_id hu hf hbounded).continuousOn).div
    (continuous_boxVolume id upper continuous_id hu).continuousOn
      (fun z hz => (positiveBoxVolume δ hδ hz).ne')).congr ?_
  intro z hz
  change (∫ x, f x ∂(perturbedProfitLaw δ z)) = _
  rw [independentUniformBox δ hδ hz, integral_smul_measure, ENNReal.toReal_inv]
  change (volume.real (Icc z (upper z)))⁻¹ * (∫ x in Icc z (upper z), f x) =
    (∫ x in Icc z (upper z), f x) / volume.real (Icc z (upper z))
  rw [div_eq_mul_inv, mul_comm]

/-- Later random choices can be integrated out of any measurable inclusion
event using their fixed probability law, independently of the perturbed profits. -/
theorem continuousOn_perturbedEventProbability {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (δ : ℝ) (hδ : 0 < δ)
    {event : Set ((ι → ℝ) × Ω)} (hevent : MeasurableSet event) :
    ContinuousOn (fun z => ((perturbedProfitLaw δ z).prod ν).real event)
      (positiveOrthant ι) := by
  let sectionProb (x : ι → ℝ) : ℝ≥0∞ := ν (Prod.mk x ⁻¹' event)
  have hmeasure : Measurable sectionProb := measurable_measure_prodMk_left hevent
  have hle (x : ι → ℝ) : sectionProb x ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  refine (continuousOn_expectedPerturbation δ hδ hmeasure.ennreal_toReal
    (fun x => ?_)).congr ?_
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hle x)
  · intro z _
    change ((perturbedProfitLaw δ z).prod ν event).toReal =
      ∫ x, (sectionProb x).toReal ∂(perturbedProfitLaw δ z)
    rw [Measure.prod_apply hevent]
    exact (integral_toReal hmeasure.aemeasurable
      (Filter.Eventually.of_forall (fun x => (hle x).trans_lt ENNReal.one_lt_top))).symm

end AlonKimAnalysis.ProfitPerturbation
