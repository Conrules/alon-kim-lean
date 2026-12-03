import AlonKimAnalysis.EmpiricalApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Replacing the coordinates of a real product law by finite empirical
distributions while controlling a finite family of tests. -/

open MeasureTheory
open scoped ENNReal

namespace AlonKim.Analysis

noncomputable section

/-- A finite list of equally weighted outcomes, allowing repetitions. -/
def empiricalMeasure {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (x : Fin N → Ω) : Measure Ω :=
  (N : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (x j)

@[simp]
theorem empiricalMeasure_cast {Ω : Type} [MeasurableSpace Ω] {N M : ℕ}
    (h : N = M) (x : Fin M → Ω) : empiricalMeasure (x ∘ Fin.cast h) = empiricalMeasure x := by
  subst M
  rfl

theorem empiricalMeasure_isProbability {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) (x : Fin N → Ω) : IsProbabilityMeasure (empiricalMeasure x) := by
  refine ⟨?_⟩
  have h : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp [empiricalMeasure, Measure.finsetSum_apply, h, ENNReal.inv_mul_cancel]

theorem integral_empiricalMeasure {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (x : Fin N → Ω)
    {f : Ω → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂empiricalMeasure x) = (∑ j, f (x j)) / (N : ℝ) := by
  rw [empiricalMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp_rw [integral_dirac' _ _ hf.stronglyMeasurable]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro i _
    exact integrable_dirac' hf.stronglyMeasurable (by simp)

/-- An empirical measure can approximate all prescribed integrable tests
on a single coordinate. -/
theorem exists_empiricalMeasure_approx {Ω J : Type} [MeasurableSpace Ω] [Finite J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : J → Ω → ℝ)
    (hf : ∀ j, Measurable (f j)) (hfI : ∀ j, Integrable (f j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ x : Fin N → Ω, 0 < N ∧ ∀ j,
      |(∫ z, f j z ∂empiricalMeasure x) - ∫ z, f j z ∂μ| < ε := by
  obtain ⟨x, N, hN, happ⟩ := exists_empirical_approximation μ f hf hfI hε
  refine ⟨N, fun i => x i, hN, fun j => ?_⟩
  rw [integral_empiricalMeasure _ (hf j)]
  rw [Fin.sum_univ_eq_sum_range (fun i => f j (x i)) N]
  exact happ j

private theorem integrable_of_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- A finite product integral split at one designated coordinate. -/
theorem integral_split_coordinate {Ω : Type} [MeasurableSpace Ω]
    {n : ℕ} (μ : Fin (n + 1) → Measure Ω) [∀ a, IsProbabilityMeasure (μ a)]
    (a : Fin (n + 1)) (f : (Fin (n + 1) → Ω) → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ w, ‖f w‖ ≤ B) :
    (∫ w, f w ∂Measure.pi μ) =
      ∫ x, ∫ y, f (a.insertNth x y) ∂Measure.pi (fun i => μ (a.succAbove i)) ∂μ a := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) a
  let rest := Measure.pi (fun i => μ (a.succAbove i))
  have he : MeasurePreserving e (Measure.pi μ) ((μ a).prod rest) :=
    measurePreserving_piFinSuccAbove μ a
  rw [← (he.symm e).integral_comp']
  have hcomp : Integrable (fun z => f (e.symm z)) ((μ a).prod rest) :=
    integrable_of_bound _ (hf.comp e.symm.measurable) (fun z => hB (e.symm z))
  exact integral_prod _ hcomp

/-- Replace the law of one coordinate while all its other laws stay fixed. -/
theorem exists_replace_coordinate {Ω J : Type} [MeasurableSpace Ω] [Finite J]
    {n : ℕ} (μ : Fin (n + 1) → Measure Ω) [∀ a, IsProbabilityMeasure (μ a)]
    (a : Fin (n + 1)) (tests : J → (Fin (n + 1) → Ω) → ℝ)
    (ht : ∀ j, Measurable (tests j)) {B : ℝ} (hB : ∀ j w, ‖tests j w‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ x : Fin N → Ω, 0 < N ∧ ∀ j,
      |(∫ w, tests j w ∂Measure.pi (Function.update μ a (empiricalMeasure x))) -
        ∫ w, tests j w ∂Measure.pi μ| < ε := by
  classical
  let ν := Measure.pi (fun i : Fin n => μ (a.succAbove i))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) a
  let g (j : J) (x : Ω) := ∫ y, tests j (a.insertNth x y) ∂ν
  have hg (j : J) : Measurable (g j) := by
    have h : StronglyMeasurable (fun p => tests j (e.symm p)) :=
      ((ht j).comp e.symm.measurable).stronglyMeasurable
    exact (h.integral_prod_right' (ν := ν)).measurable
  have hgB (j : J) (x : Ω) : ‖g j x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall fun y => hB j (a.insertNth x y))
    simpa [g] using h
  obtain ⟨N, x, hN, hx⟩ :=
    exists_empiricalMeasure_approx (μ a) g hg (fun j => integrable_of_bound _ (hg j) (hgB j)) hε
  let μ' := Function.update μ a (empiricalMeasure x)
  have (b : Fin (n + 1)) : IsProbabilityMeasure (μ' b) := by
    by_cases h : b = a
    · subst b
      simpa [μ'] using empiricalMeasure_isProbability hN x
    · simpa [μ', Function.update_of_ne h] using (inferInstance : IsProbabilityMeasure (μ b))
  refine ⟨N, x, hN, fun j => ?_⟩
  change |(∫ w, tests j w ∂Measure.pi μ') - ∫ w, tests j w ∂Measure.pi μ| < ε
  rw [integral_split_coordinate μ' a _ (ht j) (hB j),
    integral_split_coordinate μ a _ (ht j) (hB j)]
  have ha : μ' a = empiricalMeasure x := by simp [μ']
  have hrest : (fun i : Fin n => μ' (a.succAbove i)) = fun i => μ (a.succAbove i) := by
    funext i
    simp [μ']
  rw [ha, hrest]
  exact hx j

/-- The empirical laws on distinct coordinates are independent. They
approximate all the supplied product integrals simultaneously. -/
theorem exists_empirical_product_approx {Ω J : Type} [MeasurableSpace Ω] [Finite J]
    {n : ℕ} (μ : Fin (n + 1) → Measure Ω) [∀ a, IsProbabilityMeasure (μ a)]
    (tests : J → (Fin (n + 1) → Ω) → ℝ) (ht : ∀ j, Measurable (tests j))
    {B : ℝ} (hB : ∀ j w, ‖tests j w‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Fin (n + 1) → ℕ) (x : ∀ a, Fin (N a) → Ω), (∀ a, 0 < N a) ∧ ∀ j,
      |(∫ w, tests j w ∂Measure.pi (fun a => empiricalMeasure (x a))) -
        ∫ w, tests j w ∂Measure.pi μ| < ε := by
  classical
  let δ := ε / (2 * (n + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨defaultPoint⟩ : Nonempty Ω := by
    by_contra! h
    have : IsEmpty Ω := h
    have hempty : (Set.univ : Set Ω) = ∅ := by ext x; exact isEmptyElim x
    have hprob : μ 0 Set.univ = 1 := measure_univ
    rw [hempty, measure_empty] at hprob
    exact zero_ne_one hprob
  let hybrid (S : Finset (Fin (n + 1))) (N : Fin (n + 1) → ℕ)
      (x : ∀ a, Fin (N a) → Ω) (a : Fin (n + 1)) : Measure Ω :=
    if a ∈ S then empiricalMeasure (x a) else μ a
  have step (S : Finset (Fin (n + 1))) :
      ∃ (N : Fin (n + 1) → ℕ) (x : ∀ a, Fin (N a) → Ω), (∀ a, 0 < N a) ∧ ∀ j,
        |(∫ w, tests j w ∂Measure.pi (hybrid S N x)) -
          ∫ w, tests j w ∂Measure.pi μ| ≤ (S.card : ℝ) * δ := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, fun _ _ => defaultPoint, fun _ => Nat.one_pos, ?_⟩
      intro j
      simp [hybrid]
    | @insert a S ha ih =>
      obtain ⟨N, x, hN, hprev⟩ := ih
      let μ₁ := hybrid S N x
      have (b : Fin (n + 1)) : IsProbabilityMeasure (μ₁ b) := by
        by_cases hb : b ∈ S
        · simpa [μ₁, hybrid, hb] using empiricalMeasure_isProbability (hN b) (x b)
        · simpa [μ₁, hybrid, hb] using (inferInstance : IsProbabilityMeasure (μ b))
      obtain ⟨N', x', hN', hnext⟩ := exists_replace_coordinate μ₁ a tests ht hB hδ
      let N₂ := Function.update N a N'
      let x₂ (b : Fin (n + 1)) : Fin (N₂ b) → Ω := by
        by_cases hb : b = a
        · subst b
          exact x' ∘ Fin.cast (Function.update_self a N' N)
        · exact x b ∘ Fin.cast (Function.update_of_ne hb N' N)
      have hN₂ (b : Fin (n + 1)) : 0 < N₂ b := by
        by_cases hb : b = a
        · simpa [N₂, hb] using hN'
        · simpa [N₂, Function.update_of_ne hb] using hN b
      have heq : hybrid (insert a S) N₂ x₂ = Function.update μ₁ a (empiricalMeasure x') := by
        funext b
        by_cases hb : b = a
        · subst b
          simp only [hybrid, Finset.mem_insert_self, if_true, Function.update_self]
          simp [x₂]
        · by_cases hs : b ∈ S <;>
            simp [hybrid, μ₁, Finset.mem_insert, hb, hs, x₂]
      refine ⟨N₂, x₂, hN₂, fun j => ?_⟩
      rw [heq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      let old := ∫ w, tests j w ∂Measure.pi μ₁
      let new := ∫ w, tests j w ∂Measure.pi (Function.update μ₁ a (empiricalMeasure x'))
      let orig := ∫ w, tests j w ∂Measure.pi μ
      change |new - orig| ≤ (S.card : ℝ) * δ + δ
      have hp : |old - orig| ≤ (S.card : ℝ) * δ := hprev j
      have hn : |new - old| < δ := hnext j
      calc
        |new - orig| = |(old - orig) + (new - old)| := by congr 1; ring
        _ ≤ |old - orig| + |new - old| := abs_add_le _ _
        _ ≤ _ := add_le_add hp hn.le
  obtain ⟨N, x, hN, h⟩ := step Finset.univ
  refine ⟨N, x, hN, fun j => ?_⟩
  have hj := h j
  simp only [hybrid, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin] at hj
  apply hj.trans_lt
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hhalf : ((n + 1 : ℕ) : ℝ) * δ = ε / 2 := by
    dsimp [δ]
    field_simp
  rw [hhalf]
  linarith

end

end AlonKim.Analysis
