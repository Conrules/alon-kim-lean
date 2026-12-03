import AlonKimAnalysis.PoissonMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! A finite independent family of actual Poisson marks, and the
shift identity for a test of all the marks simultaneously. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AlonKim.Analysis.Poisson

noncomputable section

def productMeasure {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) : Measure (ι → ℕ) :=
  Measure.pi (fun i => poissonMeasure (rates i))

instance productMeasure_isProbability {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) :
    IsProbabilityMeasure (productMeasure rates) := by
  unfold productMeasure
  infer_instance

def increment {ι : Type*} [DecidableEq ι] (a : ι) (marks : ι → ℕ) : ι → ℕ :=
  Function.update marks a (marks a + 1)

@[simp]
theorem increment_same {ι : Type*} [DecidableEq ι] (a : ι) (marks : ι → ℕ) :
    increment a marks a = marks a + 1 := by
  simp [increment]

@[simp]
theorem increment_other {ι : Type*} [DecidableEq ι] {a b : ι} (h : b ≠ a) (marks : ι → ℕ) :
    increment a marks b = marks b := by
  simp [increment, h]

private theorem increment_insertNth {n : ℕ} (a : Fin (n + 1)) (j : ℕ) (rest : Fin n → ℕ) :
    increment a (a.insertNth j rest) = a.insertNth (j + 1) rest := by
  funext i
  refine (Fin.forall_iff_succAbove (P := fun i =>
    increment a (a.insertNth j rest) i = a.insertNth (α := fun _ => ℕ) (j + 1) rest i) a).mpr
      ⟨?_, ?_⟩ i
  · simp
  · intro b
    simp [increment, Fin.succAbove_ne]

/-- The size-bias identity in a finite product, with a bounded test of
the entire mark vector. -/
theorem integral_product_size_bias {n : ℕ} (rates : Fin (n + 1) → ℝ≥0)
    (a : Fin (n + 1)) (test : (Fin (n + 1) → ℕ) → ℝ) (B : ℝ)
    (hBound : ∀ w, ‖test w‖ ≤ B) :
    (∫ w, (w a : ℝ) * test w ∂productMeasure rates) =
      (rates a : ℝ) * ∫ w, test (increment a w) ∂productMeasure rates := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) a
  let μ := poissonMeasure (rates a)
  let ν := productMeasure (fun b : Fin n => rates (a.succAbove b))
  have he : MeasurePreserving e (productMeasure rates) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun i => poissonMeasure (rates i)) a
  have h₁ : Integrable (fun p : ℕ × (Fin n → ℕ) =>
      (p.1 : ℝ) * test (a.insertNth p.1 p.2)) (μ.prod ν) := by
    have hi : Integrable (fun x : ℕ => (x : ℝ) * B) μ := (integrable_mark _).mul_const _
    apply (hi.comp_fst ν).mono' Measurable.of_discrete.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_mul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hBound _) (Nat.cast_nonneg _))
  have h₂ : Integrable (fun p : ℕ × (Fin n → ℕ) =>
      test (a.insertNth (p.1 + 1) p.2)) (μ.prod ν) := by
    apply (integrable_const B).mono' Measurable.of_discrete.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p => hBound _)
  have hleft :
      (∫ w, (w a : ℝ) * test w ∂productMeasure rates) =
        ∫ rest, ∫ j, (j : ℝ) * test (a.insertNth j rest) ∂μ ∂ν := by
    rw [← (he.symm e).integral_comp']
    change (∫ p : ℕ × (Fin n → ℕ), (e.symm p a : ℝ) * test (e.symm p) ∂μ.prod ν) = _
    change (∫ p : ℕ × (Fin n → ℕ),
      ((a.insertNth (α := fun _ => ℕ) p.1 p.2 a : ℕ) : ℝ) *
        test (a.insertNth p.1 p.2) ∂μ.prod ν) = _
    simp only [Fin.insertNth_apply_same]
    exact integral_prod_symm _ h₁
  have hright :
      (∫ w, test (increment a w) ∂productMeasure rates) =
        ∫ rest, ∫ j, test (a.insertNth (j + 1) rest) ∂μ ∂ν := by
    rw [← (he.symm e).integral_comp']
    change (∫ p : ℕ × (Fin n → ℕ), test (increment a (e.symm p)) ∂μ.prod ν) = _
    change (∫ p : ℕ × (Fin n → ℕ),
      test (increment a (a.insertNth p.1 p.2)) ∂μ.prod ν) = _
    simp only [increment_insertNth]
    exact integral_prod_symm _ h₂
  rw [hleft, hright, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with rest
  apply integral_size_bias
  apply (integrable_const B).mono' Measurable.of_discrete.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun j => hBound _)

/-- The total mark load on a finite set of indices. -/
def load {ι : Type*} (indices : Finset ι) (marks : ι → ℕ) : ℝ :=
  ∑ a ∈ indices, (marks a : ℝ)

theorem memLp_load {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) (indices : Finset ι) :
    MemLp (load indices) 2 (productMeasure rates) := by
  classical
  unfold load productMeasure
  exact memLp_finsetSum _ (fun a _ =>
    (memLp_mark (rates a)).comp_measurePreserving
      (measurePreserving_eval (fun b => poissonMeasure (rates b)) a))

theorem integral_load {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) (indices : Finset ι) :
    (∫ w, load indices w ∂productMeasure rates) = ∑ a ∈ indices, (rates a : ℝ) := by
  classical
  have hEval (a : ι) : MeasurePreserving (Function.eval a) (productMeasure rates)
      (poissonMeasure (rates a)) :=
    measurePreserving_eval (fun b => poissonMeasure (rates b)) a
  have hi (a : ι) : Integrable (fun w : ι → ℕ => (w a : ℝ)) (productMeasure rates) := by
    let h := hEval a
    have hmark : Integrable (fun n : ℕ => (n : ℝ)) ((productMeasure rates).map (Function.eval a)) := by
      rw [h.map_eq]
      exact integrable_mark (rates a)
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable h.measurable.aemeasurable).mp hmark
  unfold load
  rw [integral_finsetSum _ (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_mark (rates a), ← (hEval a).map_eq]
  exact (integral_map (hEval a).measurable.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable).symm

theorem variance_load {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) (indices : Finset ι) :
    variance (load indices) (productMeasure rates) = ∑ a ∈ indices, (rates a : ℝ) := by
  classical
  let x (a : ι) (n : ℕ) := if a ∈ indices then (n : ℝ) else 0
  have hx (a : ι) : MemLp (x a) 2 (poissonMeasure (rates a)) := by
    by_cases ha : a ∈ indices
    · simpa only [x, if_pos ha] using memLp_mark (rates a)
    · simp only [x, if_neg ha]
      exact MemLp.zero
  have hsum (a : ι) : variance (x a) (poissonMeasure (rates a)) =
      if a ∈ indices then (rates a : ℝ) else 0 := by
    by_cases ha : a ∈ indices
    · simp [x, ha, variance_mark]
    · simp only [x, if_neg ha]
      exact variance_zero _
  have hvar := variance_sum_pi hx
  change variance (∑ a, fun w : ι → ℕ => x a (w a)) (productMeasure rates) =
    (∑ a, variance (x a) (poissonMeasure (rates a))) at hvar
  simp_rw [hsum] at hvar
  have hfunction : (∑ a, fun w : ι → ℕ => x a (w a)) = load indices := by
    funext w
    simp only [Finset.sum_apply, x, load, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hfunction, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hvar
  exact hvar

end

end AlonKim.Analysis.Poisson
