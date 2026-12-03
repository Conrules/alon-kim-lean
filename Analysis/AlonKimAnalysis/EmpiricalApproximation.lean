import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite empirical approximation of a law on finitely many integrable tests. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AlonKim.Analysis

/-- The same list of samples approximates a finite family of integral
tests. Repetitions in the list are permitted. -/
theorem exists_empirical_approximation {Ω J : Type} [MeasurableSpace Ω] [Finite J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : J → Ω → ℝ)
    (hf : ∀ j, Measurable (f j)) (hfI : ∀ j, Integrable (f j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℕ → Ω, ∃ N : ℕ, 0 < N ∧ ∀ j,
      |(∑ i ∈ Finset.range N, f j (x i)) / (N : ℝ) - ∫ z, f j z ∂μ| < ε := by
  classical
  let π := Measure.infinitePi (fun _ : ℕ => μ)
  let X (j : J) (i : ℕ) (ω : ℕ → Ω) := f j (ω i)
  have he (i : ℕ) : MeasurePreserving (Function.eval i) π μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hmeas (j : J) (i : ℕ) : Measurable (X j i) := (hf j).comp (he i).measurable
  have hmap (j : J) (i : ℕ) : π.map (X j i) = μ.map (f j) := by
    change π.map (f j ∘ Function.eval i) = _
    rw [← Measure.map_map (hf j) (he i).measurable, (he i).map_eq]
  have hint (j : J) : Integrable (X j 0) π := by
    have h : Integrable (f j) (π.map (Function.eval 0)) := by
      rw [(he 0).map_eq]
      exact hfI j
    exact h.comp_measurable (he 0).measurable
  have hindep (j : J) : iIndepFun (X j) π :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f j) (fun _ => hf j)
  have hident (j : J) (i : ℕ) : IdentDistrib (X j i) (X j 0) π π :=
    ⟨(hmeas j i).aemeasurable, (hmeas j 0).aemeasurable, (hmap j i).trans (hmap j 0).symm⟩
  have hlim (j : J) : ∀ᵐ x ∂π,
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f j (x i)) / (N : ℝ))
        atTop (𝓝 (∫ z, f j z ∂μ)) := by
    have h := strong_law_ae_real (X j) (hint j) (fun _ _ hne => (hindep j).indepFun hne)
      (hident j)
    have hmean : (∫ x, X j 0 x ∂π) = ∫ z, f j z ∂μ := by
      rw [← (he 0).map_eq]
      exact (integral_map (he 0).measurable.aemeasurable (hf j).aestronglyMeasurable).symm
    rwa [hmean] at h
  have hall := ae_all_iff.mpr hlim
  obtain ⟨x, hx⟩ := hall.exists
  have ht (j : J) : ∀ᶠ N : ℕ in atTop,
      |(∑ i ∈ Finset.range N, f j (x i)) / (N : ℝ) - ∫ z, f j z ∂μ| < ε := by
    rw [eventually_atTop]
    simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp (hx j) ε hε)
  have hallN := Filter.eventually_all.mpr ht
  obtain ⟨N, hN, happ⟩ := (eventually_gt_atTop 0 |>.and hallN).exists
  exact ⟨x, N, hN, happ⟩

end AlonKim.Analysis
