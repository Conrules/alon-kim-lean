import AlonKim.ProductLaw
import AlonKimAnalysis.EmpiricalProduct
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.List

/-! The rational finite laws in the combinatorial development, interpreted
as Mathlib probability measures on their original sample spaces. -/

open MeasureTheory
open scoped ENNReal

namespace AlonKim.Analysis

open LocalSelection

noncomputable section

private theorem sum_list_eq_sum_get {Ω E : Type} [AddCommMonoid E]
    (xs : List Ω) (f : Ω → E) : (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [← List.ofFn_getElem_eq_map xs f, List.sum_ofFn]
  rfl

/-- Integrate a real function against a finite rational law. -/
def realExpectation {Ω : Type} (L : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  (L.outcomes.map (fun x => (L.mass x : ℝ) * f x)).sum

/-- Interpret each occurrence in the outcome list as a weighted atom. -/
def toMeasure {Ω : Type} [MeasurableSpace Ω] (L : FiniteLaw Ω) : Measure Ω :=
  ∑ i : Fin L.outcomes.length,
    ENNReal.ofReal (L.mass (L.outcomes.get i) : ℝ) • Measure.dirac (L.outcomes.get i)

private theorem mass_coe_nonneg {Ω : Type} (L : FiniteLaw Ω) (i : Fin L.outcomes.length) :
    (0 : ℝ) ≤ (L.mass (L.outcomes.get i) : ℝ) :=
  Rat.cast_nonneg.mpr (L.mass_nonneg _ (List.get_mem _ _))

instance toMeasure_isProbability {Ω : Type} [MeasurableSpace Ω] (L : FiniteLaw Ω) :
    IsProbabilityMeasure (toMeasure L) := by
  refine ⟨?_⟩
  rw [toMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mass_coe_nonneg L i)]
  have h : (∑ i : Fin L.outcomes.length, L.mass (L.outcomes.get i)) = (1 : Rat) := by
    rw [← sum_list_eq_sum_get]
    exact L.total_mass
  rw [← Rat.cast_sum, h, Rat.cast_one, ENNReal.ofReal_one]

theorem integral_toMeasure {Ω : Type} [MeasurableSpace Ω] (L : FiniteLaw Ω)
    {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂toMeasure L) = realExpectation L f := by
  rw [toMeasure, integral_finsetSum_measure, realExpectation, sum_list_eq_sum_get]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (mass_coe_nonneg L i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem realExpectation_indicator {Ω : Type} (L : FiniteLaw Ω) (p : Ω → Prop)
    [DecidablePred p] :
    realExpectation L (fun x => if p x then 1 else 0) = (L.probability p : ℝ) := by
  classical
  unfold realExpectation FiniteLaw.probability ratSum
  rw [Rat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  by_cases hx : p x <;> simp [hx]

private theorem sum_flatMap_eq {Ω E : Type} [AddCommMonoid E]
    (xs : List Ω) (f : Ω → List E) : (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.sum_append, ih]; rfl

/-- Product of two finite rational laws, viewed as iterated integration. -/
theorem realExpectation_product {Ω Ξ : Type} (L : FiniteLaw Ω) (R : FiniteLaw Ξ)
    (f : Ω × Ξ → ℝ) :
    realExpectation (L.product R) f =
      realExpectation L (fun x => realExpectation R (fun y => f (x, y))) := by
  unfold realExpectation FiniteLaw.product
  rw [List.map_flatMap, sum_flatMap_eq]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [List.map_map, Function.comp_def, Rat.cast_mul, mul_assoc, List.sum_map_mul_left]

/-- A finite product of finite rational laws computes the product
integral of every bounded measurable real test. -/
theorem integral_product_toMeasure {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (L : Fin n → FiniteLaw Ω) (f : (Fin n → Ω) → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ w, ‖f w‖ ≤ B) :
    (∫ w, f w ∂Measure.pi (fun a => toMeasure (L a))) =
      realExpectation (ProductLaw.product L) (fun o => f (ProductLaw.value o)) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun a => toMeasure (L a)) (fun a => Fin.elim0 a),
      integral_dirac' _ _ hf.stronglyMeasurable]
    simp [realExpectation, ProductLaw.product]
    change f (fun a => Fin.elim0 a) =
      ([()].map (fun _ : Unit => f (fun a => Fin.elim0 a))).sum
    simp
  | succ n ih =>
    let tail (a : Fin n) := L a.succ
    rw [integral_split_coordinate (fun a => toMeasure (L a)) 0 _ hf hB]
    simp only [Fin.insertNth_zero, Fin.zero_succAbove]
    change (∫ x, (∫ y, f (Fin.cons x y) ∂Measure.pi (fun a => toMeasure (tail a)))
      ∂toMeasure (L 0)) =
      realExpectation ((L 0).product (ProductLaw.product tail))
        (fun o => f (ProductLaw.value o))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
    let fsplit (p : Ω × (Fin n → Ω)) := f (Fin.cons p.1 p.2)
    have hs : Measurable fsplit := by
      have h := hf.comp e.symm.measurable
      simpa [e, fsplit, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Function.comp_def] using h
    have hg : Measurable (fun x =>
        ∫ y, f (Fin.cons x y) ∂Measure.pi (fun a => toMeasure (tail a))) :=
      hs.stronglyMeasurable.integral_prod_right'.measurable
    rw [integral_toMeasure (L 0) hg, realExpectation_product]
    congr 1
    funext x
    have hpair : Measurable (fun y : Fin n → Ω => (x, y)) :=
      measurable_const.prodMk measurable_id
    have hsec : Measurable (fun y => f (Fin.cons x y)) := hs.comp hpair
    rw [ih tail _ hsec (fun y => hB (Fin.cons x y))]
    congr 1

private theorem sum_finset_toList {Ω E : Type} [DecidableEq Ω] [AddCommMonoid E]
    (s : Finset Ω) (f : Ω → E) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h := (List.sum_toFinset f s.nodup_toList).symm
  simpa only [Finset.toList_toFinset] using h

/-- Combining repeated samples gives an ordinary finite law with rational
masses and distinct support points. -/
def empiricalFiniteLaw {Ω : Type} {N : ℕ} (hN : 0 < N) (x : Fin N → Ω) : FiniteLaw Ω := by
  classical
  let items := List.ofFn x
  refine ⟨items.toFinset.toList, fun o => (items.count o : Rat) / (N : Rat), ?_, ?_⟩
  · intro o _
    positivity
  · unfold ratSum
    rw [sum_finset_toList]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, List.sum_toFinset_count_eq_length,
      List.length_ofFn, mul_inv_cancel₀ (by positivity)]

theorem toMeasure_empiricalFiniteLaw {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (x : Fin N → Ω) : toMeasure (empiricalFiniteLaw hN x) = empiricalMeasure x := by
  classical
  let items := List.ofFn x
  let atom (o : Ω) : Measure Ω :=
    ENNReal.ofReal (((items.count o : Rat) / (N : Rat) : Rat) : ℝ) • Measure.dirac o
  change (∑ i : Fin items.toFinset.toList.length, atom (items.toFinset.toList.get i)) = _
  rw [← sum_list_eq_sum_get items.toFinset.toList atom, sum_finset_toList]
  unfold atom
  have hNR : (0 : ℝ) < (N : ℝ) := by positivity
  simp only [Rat.cast_div, Rat.cast_natCast, ENNReal.ofReal_div_of_pos hNR,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [← Finset.smul_sum, ← Finset.sum_list_map_count, empiricalMeasure]
  congr 1
  dsimp [items]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Approximate a finite collection of measurable events by a product of
finite rational laws on the same coordinate spaces. -/
theorem exists_finite_product_probability_approx {Ω J : Type}
    [MeasurableSpace Ω] [Finite J] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ a, IsProbabilityMeasure (μ a)]
    (event : J → Set (Fin n → Ω)) (hmeas : ∀ j, MeasurableSet (event j)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L : Fin n → FiniteLaw Ω, ∀ j,
      |((ProductLaw.product L).probability (fun o => ProductLaw.value o ∈ event j) : ℝ) -
        (Measure.pi μ).real (event j)| < ε := by
  classical
  cases n with
  | zero =>
    let L : Fin 0 → FiniteLaw Ω := fun a => Fin.elim0 a
    refine ⟨L, fun j => ?_⟩
    have heq : (fun a => toMeasure (L a)) = μ := Subsingleton.elim _ _
    let ind := (event j).indicator (1 : (Fin 0 → Ω) → ℝ)
    have hi : Measurable ind := measurable_const.indicator (hmeas j)
    have hb (w : Fin 0 → Ω) : ‖ind w‖ ≤ 1 := by
      by_cases hw : w ∈ event j <;> simp [ind, hw]
    have hint := integral_product_toMeasure L ind hi hb
    rw [heq] at hint
    have hprob : (∫ w, ind w ∂Measure.pi μ) = (Measure.pi μ).real (event j) := by
      exact integral_indicator_one (hmeas j)
    rw [hprob] at hint
    change _ = realExpectation _ (fun o => if ProductLaw.value o ∈ event j then 1 else 0) at hint
    rw [realExpectation_indicator] at hint
    rwa [← hint, sub_self, abs_zero]
  | succ n =>
    let ind (j : J) := (event j).indicator (1 : (Fin (n + 1) → Ω) → ℝ)
    have hi (j : J) : Measurable (ind j) := measurable_const.indicator (hmeas j)
    have hb (j : J) (w : Fin (n + 1) → Ω) : ‖ind j w‖ ≤ 1 := by
      by_cases hw : w ∈ event j <;> simp [ind, hw]
    obtain ⟨N, x, hN, h⟩ := exists_empirical_product_approx μ ind hi hb hε
    let L (a : Fin (n + 1)) := empiricalFiniteLaw (hN a) (x a)
    refine ⟨L, fun j => ?_⟩
    have hlaws : (fun a => empiricalMeasure (x a)) = fun a => toMeasure (L a) :=
      funext (fun a => (toMeasure_empiricalFiniteLaw (hN a) (x a)).symm)
    have hj := h j
    rw [hlaws, integral_product_toMeasure L (ind j) (hi j) (hb j)] at hj
    have hprob : (∫ w, ind j w ∂Measure.pi μ) = (Measure.pi μ).real (event j) := by
      exact integral_indicator_one (hmeas j)
    change |realExpectation _ (fun o => if ProductLaw.value o ∈ event j then 1 else 0) - _| < ε at hj
    rwa [hprob, realExpectation_indicator] at hj

end

end AlonKim.Analysis
