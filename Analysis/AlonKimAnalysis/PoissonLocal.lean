import AlonKimAnalysis.PoissonCap
import AlonKim.LocalSelection.Locality
import Mathlib.Data.List.FinRange

/-! Connect the Poisson distribution and caps to the exact retained views
used by the finite sampler. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AlonKim.Analysis.Poisson

open AlonKim.LocalSelection

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]

theorem vertexMarks_eq_sum (support : Fin n → List V) (w : Fin n → Nat) (v : V) :
    vertexMarks (List.finRange n) support w v = ∑ a ∈ incident support v, w a := by
  classical
  unfold vertexMarks incident
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : v ∈ support a <;> simp [h]

theorem load_eq_vertexMarks (support : Fin n → List V) (w : Fin n → Nat) (v : V) :
    load (incident support v) w = (vertexMarks (List.finRange n) support w v : ℝ) := by
  rw [vertexMarks_eq_sum, Nat.cast_sum]
  rfl

theorem mem_safe_iff (support : Fin n → List V) (w : Fin n → Nat) (a : Fin n) (M : Nat) :
    w ∈ safe support a M ↔ ∀ v ∈ support a, vertexMarks (List.finRange n) support w v ≤ M := by
  change (∀ v ∈ support a, load (incident support v) w ≤ (M : ℝ)) ↔ _
  simp_rw [load_eq_vertexMarks, Nat.cast_le]

theorem retainedMark_iff (support : Fin n → List V) (w : Fin n → Nat) (a : Fin n) (M : Nat) :
    RetainedMark (List.finRange n) support w M a ↔ 0 < w a ∧ w ∈ safe support a M :=
  and_congr_right fun _ => (mem_safe_iff support w a M).symm

/-- The rational weight supplied to the bounded-weight rounding algorithm. -/
def weightRat (support : Fin n → List V) (M : Nat) (w : Fin n → Nat) (a : Fin n) : Rat :=
  open Classical in
  if RetainedMark (List.finRange n) support w M a then (w a : Rat) / (M : Rat) else 0

theorem cast_weightRat (support : Fin n → List V) (M : Nat) (w : Fin n → Nat) (a : Fin n) :
    (weightRat support M w a : ℝ) = retainedWeight support a M w := by
  classical
  unfold weightRat retainedWeight
  rw [retainedMark_iff]
  by_cases hsafe : w ∈ safe support a M
  · by_cases hw : 0 < w a
    · simp [hsafe, hw]
    · have hz : w a = 0 := Nat.eq_zero_of_not_pos hw
      simp [hsafe, hz]
  · simp [hsafe]

omit [DecidableEq V] in
theorem weightRat_nonneg (support : Fin n → List V) (M : Nat) (w : Fin n → Nat) (a : Fin n) :
    0 ≤ weightRat support M w a := by
  unfold weightRat
  split <;> positivity

omit [DecidableEq V] in
theorem weightRat_ge_inv_of_retained (support : Fin n → List V) (M : Nat)
    (w : Fin n → Nat) (a : Fin n) (ha : RetainedMark (List.finRange n) support w M a) :
    (1 : Rat) / M ≤ weightRat support M w a := by
  classical
  unfold weightRat
  rw [if_pos ha]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha.1) (Nat.cast_nonneg _)

/-- After capping, the retained weight at each vertex is at most one. -/
theorem weightRat_vertex_le_one (support : Fin n → List V) {M : Nat} (hM : 0 < M)
    (w : Fin n → Nat) (v : V) :
    (∑ a ∈ incident support v, weightRat support M w a) ≤ 1 := by
  classical
  by_cases hv : vertexMarks (List.finRange n) support w v ≤ M
  · have hsum : ∑ a ∈ incident support v, weightRat support M w a ≤
        ∑ a ∈ incident support v, (w a : Rat) / (M : Rat) := by
      apply Finset.sum_le_sum
      intro a _
      unfold weightRat
      split
      · exact le_rfl
      · positivity
    apply hsum.trans
    rw [← Finset.sum_div, ← Nat.cast_sum, ← vertexMarks_eq_sum]
    apply (div_le_one (by exact_mod_cast hM)).2
    exact_mod_cast hv
  · have hzero (a : Fin n) (ha : a ∈ incident support v) : weightRat support M w a = 0 := by
      unfold weightRat
      rw [if_neg]
      exact fun hm => hv (hm.2 v ((mem_incident _ _ _).mp ha))
    simp [Finset.sum_eq_zero hzero]

/-- The activity event for a Poisson mark is bounded by its mean.
The finite input bridge can use any strictly larger intensity. -/
theorem probability_positive_mark_le (x : ℝ≥0) :
    (poissonMeasure x).real {j : ℕ | 0 < j} ≤ (x : ℝ) := by
  let event : Set ℕ := {j | 0 < j}
  let g := event.indicator (1 : ℕ → ℝ)
  have hm : MeasurableSet event := MeasurableSet.of_discrete
  have hg : Integrable g (poissonMeasure x) := (integrable_const (1 : ℝ)).indicator hm
  have hf (j : ℕ) : g j ≤ (j : ℝ) := by
    by_cases hj : 0 < j
    · have hmj : j ∈ event := hj
      have h : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      simpa [g, hmj] using h
    · have hmj : j ∉ event := hj
      simp [g, hmj]
  have h := integral_mono hg (integrable_mark x) hf
  have hInt : (∫ j, g j ∂poissonMeasure x) = (poissonMeasure x).real event :=
    integral_indicator_one hm
  rw [hInt, integral_mark] at h
  exact h

end

end AlonKim.Analysis.Poisson
