import AlonKimAnalysis.FiniteLawMeasure
import AlonKimAnalysis.RationalGrid
import AlonKimAnalysis.ProfitExpectation

/-! Equivalent groupings and conditional expectations for independent
uniform finite seeds. -/

open MeasureTheory Set
open scoped ENNReal

namespace AlonKimAnalysis.UniformSeeds

open RationalGrid
open AlonKim.Analysis
open AlonKim.LocalSelection

noncomputable section

theorem uniformMeasure_real_event {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : X → Prop) :
    (uniformMeasure X).real {x | p x} = ((uniformLaw X).probability p : ℝ) := by
  rw [Measure.real, ← ofReal_uniformLaw_probability, ENNReal.toReal_ofReal]
  exact_mod_cast (uniformLaw X).probability_nonneg p

theorem toMeasure_uniformLaw {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    toMeasure (uniformLaw X) = uniformMeasure X := by
  classical
  apply Measure.ext
  intro s hs
  let f := s.indicator (1 : X → ℝ)
  have h := integral_toMeasure (uniformLaw X) (measurable_const.indicator hs : Measurable f)
  change (∫ x, f x ∂toMeasure (uniformLaw X)) = realExpectation (uniformLaw X) f at h
  have hi : (∫ x, f x ∂toMeasure (uniformLaw X)) = (toMeasure (uniformLaw X)).real s :=
    integral_indicator_one hs
  rw [hi] at h
  change _ = realExpectation (uniformLaw X) (fun o => if o ∈ s then 1 else 0) at h
  rw [realExpectation_indicator] at h
  have h' := uniformMeasure_real_event (fun x : X => x ∈ s)
  change (uniformMeasure X).real s = _ at h'
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    (h.trans h'.symm)

theorem uniformMeasurePreserving_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (e : X ≃ Y) : MeasurePreserving e (uniformMeasure X) (uniformMeasure Y) := by
  classical
  refine ⟨measurable_of_countable e, ?_⟩
  apply Measure.ext_of_singleton
  intro y
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton y), hpre]
  simp [uniformMeasure, Measure.smul_apply, smul_eq_mul, Fintype.card_congr e]

theorem uniformMeasure_dependent_pi {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] :
    uniformMeasure ((i : I) → X i) = Measure.pi (fun i => uniformMeasure (X i)) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton, uniformMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
  simp [uniformMeasure, Measure.smul_apply, smul_eq_mul]

/-- Independent column seeds may equivalently be grouped by member,
with independent seeds for each layer inside each member. -/
theorem uniformCurry {I J X : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    MeasurePreserving (fun s : I × J → X => fun i j => s (i, j))
      (uniformMeasure (I × J → X)) (Measure.pi (fun _ : I => uniformMeasure (J → X))) := by
  classical
  rw [← uniformMeasure_dependent_pi]
  exact uniformMeasurePreserving_equiv (Equiv.curry I J X)

theorem uniformMeasure_prod {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] :
    uniformMeasure (X × Y) = (uniformMeasure X).prod (uniformMeasure Y) := by
  classical
  apply Measure.ext_of_singleton
  intro y
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp [uniformMeasure, Measure.smul_apply, smul_eq_mul, Fintype.card_prod, ENNReal.mul_inv]

/-- Reindex a rectangular family of independent random variables either
as one flat family or as nested families. -/
theorem measurePreserving_curry {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : I × J → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (MeasurableEquiv.curry I J X) (Measure.pi μ)
      (Measure.pi (fun i : I => Measure.pi (fun j : J => μ (i, j)))) := by
  let e := MeasurableEquiv.curry I J X
  have h : MeasurePreserving e.symm
      (Measure.pi (fun i : I => Measure.pi (fun j : J => μ (i, j)))) (Measure.pi μ) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    apply Measure.pi_eq
    intro s hs
    have hset : e.symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : I => Set.univ.pi (fun j : J => s (i, j))) := by
      ext w
      change (∀ ij : I × J, ij ∈ Set.univ → w ij.1 ij.2 ∈ s ij) ↔
        ∀ i : I, i ∈ Set.univ → ∀ j : J, j ∈ Set.univ → w i j ∈ s (i, j)
      simp only [Set.mem_univ, true_implies, Prod.forall]
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)), hset]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun ij => μ ij (s ij))).symm
  exact h.symm e.symm

/-- Three independent families can first be grouped by member and then
flattened into their independent column families. -/
theorem flattenThree {I J X Y Z : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (coin : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure coin] :
    MeasurePreserving
      (fun s : I → (J → X) × ((J → Y) × (J → Z)) =>
        (fun ij : I × J => (s ij.1).1 ij.2,
          (fun ij : I × J => (s ij.1).2.1 ij.2, fun ij : I × J => (s ij.1).2.2 ij.2)))
      (Measure.pi (fun _ : I =>
        (Measure.pi (fun _ : J => μ)).prod
          ((Measure.pi (fun _ : J => ν)).prod (Measure.pi (fun _ : J => coin)))))
      ((Measure.pi (fun _ : I × J => μ)).prod
        ((Measure.pi (fun _ : I × J => ν)).prod (Measure.pi (fun _ : I × J => coin)))) := by
  let μ' := Measure.pi (fun _ : J => μ)
  let ν' := Measure.pi (fun _ : J => ν)
  let coinLayer := Measure.pi (fun _ : J => coin)
  have h₁ := measurePreserving_arrowProdEquivProdArrow (J → X) ((J → Y) × (J → Z)) I
    (fun _ => μ') (fun _ => ν'.prod coinLayer)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (J → Y) (J → Z) I (fun _ => ν') (fun _ => coinLayer)
  have h₃ := ((measurePreserving_curry (fun _ : I × J => μ)).symm
    (MeasurableEquiv.curry I J X)).prod
      (((measurePreserving_curry (fun _ : I × J => ν)).symm (MeasurableEquiv.curry I J Y)).prod
        ((measurePreserving_curry (fun _ : I × J => coin)).symm (MeasurableEquiv.curry I J Z)))
  exact h₃.comp (((MeasurePreserving.id (Measure.pi (fun _ : I => μ'))).prod h₂).comp h₁)

/-- A member input of two finite uniform layer arrays and one arbitrary
coin array can thus be sampled by three independent flat arrays. -/
theorem flattenFiniteSeeds {I J X Y Z : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (coin : Measure Z) [IsProbabilityMeasure coin] :
    MeasurePreserving
      (fun s : I → (J → X) × ((J → Y) × (J → Z)) =>
        (fun ij : I × J => (s ij.1).1 ij.2,
          (fun ij : I × J => (s ij.1).2.1 ij.2, fun ij : I × J => (s ij.1).2.2 ij.2)))
      (Measure.pi (fun _ : I => (uniformMeasure (J → X)).prod
        ((uniformMeasure (J → Y)).prod (Measure.pi (fun _ : J => coin)))))
      ((uniformMeasure (I × J → X)).prod
        ((uniformMeasure (I × J → Y)).prod (Measure.pi (fun _ : I × J => coin)))) := by
  simp only [uniformMeasure_pi]
  exact flattenThree (uniformMeasure X) (uniformMeasure Y) coin

private theorem realExpectation_uniform {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    realExpectation (uniformLaw X) f = (∑ x, f x) / (Fintype.card X : ℝ) := by
  classical
  unfold realExpectation uniformLaw
  have h := (List.sum_toFinset
    (fun x : X => ((Fintype.card X : ℝ)⁻¹) * f x) (Finset.univ : Finset X).nodup_toList).symm
  simp only [Finset.toList_toFinset] at h
  simp_rw [Rat.cast_inv, Rat.cast_natCast]
  rw [h, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- Averaging a conditional event probability over finite uniform seeds is
the integral over the corresponding independent product law. -/
theorem product_uniform_real_event {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {s : Set (X × Y)} (hs : MeasurableSet s) :
    ((uniformMeasure X).prod ν).real s =
      (∑ x, ν.real (Prod.mk x ⁻¹' s)) / (Fintype.card X : ℝ) := by
  rw [ProfitExpectation.probability_prod_eq_integral _ _ hs, ← toMeasure_uniformLaw,
    integral_toMeasure _ (ProfitExpectation.measurable_sectionProbability ν hs),
    realExpectation_uniform]
  rfl

theorem realExpectation_cast {X : Type} (L : FiniteLaw X) (f : X → Rat) :
    realExpectation L (fun x => (f x : ℝ)) = (L.expectation f : ℝ) := by
  unfold realExpectation FiniteLaw.expectation ratSum
  rw [Rat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  exact (Rat.cast_mul _ _).symm

/-- For two finite independent uniform seeds, integrate a conditional
probability supplied by a rational computation on those seeds. -/
theorem product_two_uniform_rational_event {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {s : Set ((X × Y) × Z)} (hs : MeasurableSet s) (q : X × Y → Rat)
    (hq : ∀ a, ν.real (Prod.mk a ⁻¹' s) = (q a : ℝ)) :
    (((uniformMeasure X).prod (uniformMeasure Y)).prod ν).real s =
      (((uniformLaw X).product (uniformLaw Y)).expectation q : ℝ) := by
  classical
  let f (a : X × Y) := (q a : ℝ)
  have hf : Measurable f := measurable_of_countable _
  rw [ProfitExpectation.probability_prod_eq_integral _ _ hs]
  have hfun : ProfitExpectation.sectionProbability ν s = f := funext hq
  rw [hfun, ← toMeasure_uniformLaw (X := X), ← toMeasure_uniformLaw (X := Y)]
  have hmax : ∃ B : ℝ, ∀ a : X × Y, ‖f a‖ ≤ B := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (X × Y))
      (fun a => ‖f a‖) Finset.univ_nonempty
    exact ⟨‖f a‖, fun b => ha b (Finset.mem_univ b)⟩
  obtain ⟨B, hB⟩ := hmax
  have hI : Integrable f ((toMeasure (uniformLaw X)).prod (toMeasure (uniformLaw Y))) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  rw [integral_prod _ hI, ← realExpectation_cast, realExpectation_product]
  have hsec (x : X) : Measurable (fun y : Y => f (x, y)) := measurable_of_countable _
  simp_rw [integral_toMeasure (uniformLaw Y) (hsec _)]
  exact integral_toMeasure (uniformLaw X) (measurable_of_countable _)

end

end AlonKimAnalysis.UniformSeeds
