import AlonKimAnalysis.MarkedIntervalBounds
import AlonKimAnalysis.RealOldRounds
import AlonKimAnalysis.SamplerProduct
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The local rounding proposition from bounded-profit rounding

The parameters are chosen uniformly before the labelled instance. For a
fixed instance, the continuous simplex argument fixes the profit vector.
Independent coordinate laws then use the actual Poisson marks, profits,
and bounded-profit seeds, with the same local decoder on every sample.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace AlonKim.Analysis

open AlonKim LocalSelection Reduction Poisson
open AlonKimAnalysis
open BoundedProfitInterface ProfitDiscretization DyadicCombination
open ProfitPerturbation ProfitChoice ProfitExpectation
open MarkedIntervalInput MarkedIntervalDecoder MarkedIntervalBounds SamplerProduct

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]

private def markRates (m : Nat) (v : Fin n → Rat) : Fin n → ℝ≥0 :=
  fun a => (m : ℝ≥0) * Real.toNNReal (v a : ℝ)

private theorem markRates_real (m : Nat) (v : Fin n → Rat) {a : Fin n} (hv : 0 ≤ v a) :
    (markRates m v a : ℝ) = (m : ℝ) * (v a : ℝ) := by
  rw [markRates, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hv)]

/-- Once the bounded-profit kernels and the standard Poisson estimate are
available, construct the actual measurable local-rounding rule. -/
theorem realOldRounds_of_boundedProfit
    (support : Fin n → List V) (v : Fin n → Rat) (hv : ∀ a, 0 < v a)
    (hSupport : ∀ a, support a ≠ []) {r m M g l Q : Nat}
    (hRank : ∀ a, (support a).length ≤ r) (hM : 0 < M) (hl : 0 < l) (hQ : 0 < Q)
    {C σ η : Rat} (hC : 0 < C) (hη : 0 < η) (p : Params C)
    (k : Kernel support M ((2 : Rat) ^ l) σ C p)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8) (hδη : 28 * δ ≤ (η : ℝ))
    (hσ : (σ : ℝ) = δ / 2) (hGrid : 1 / (Q : ℝ) ≤ δ / 2)
    (hGap : (r * M : Nat) * (2 : ℝ) ^ (-(g : Int)) ≤ δ)
    (hShift : (g : ℝ) / ((g : ℝ) + l) ≤ δ)
    (hMarks : ∀ a,
      (1 - 3 * δ) * (v a : ℝ) ≤
        (∫ w, retainedWeight support a M w ∂(productMeasure (markRates m v))) ∧
      (∫ w, retainedWeight support a M w ∂(productMeasure (markRates m v))) ≤ (v a : ℝ)) :
    Nonempty (RealOldRounds support v r ((g + l) * p.times) M (p.radius + 1)
      ((m + 1 : Nat) : Rat) η C) := by
  let : MeasurableSpace p.Seed := p.space
  have : IsProbabilityMeasure p.law := p.probability
  let ν := Measure.pi (fun _ : Fin n => p.law)
  let rates := markRates m v
  let νM := productMeasure rates
  let x (a : Fin n) : ℝ := v a
  let w (a : Fin n) (marks : Fin n → Nat) : ℝ := weightRat support M marks a
  have hx (a : Fin n) : 0 < x a := Rat.cast_pos.mpr (hv a)
  have hw (a : Fin n) : Integrable (w a) νM := by
    apply Integrable.mono (integrable_const (1 : ℝ)) (Measurable.of_discrete.aestronglyMeasurable)
    filter_upwards with marks
    have hnonneg : 0 ≤ (weightRat support M marks a : ℝ) :=
      Rat.cast_nonneg.mpr (weightRat_nonneg support M marks a)
    have hBound : (weightRat support M marks a : ℝ) ≤ 1 := by
      exact_mod_cast weightRat_le_one support hM hSupport marks a
    simpa only [w, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_one] using hBound
  have hμMarks (a : Fin n) : (1 - 3 * δ) * x a ≤ (∫ m, w a m ∂νM) ∧
      (∫ m, w a m ∂νM) ≤ x a := by
    simpa only [w, cast_weightRat] using hMarks a
  let I := Index p g l
  have hS : 0 < g + l := Nat.add_pos_right _ hl
  have : NeZero (g + l) := ⟨hS.ne'⟩
  have : NeZero p.times := ⟨p.times_pos.ne'⟩
  have hP : 0 < (g + l) * p.times := Nat.mul_pos hS p.times_pos
  let e : Fin ((g + l) * p.times) ≃ I := finProdFinEquiv.symm
  let E (d : I) (a : Fin n) := event p g l Q k d a
  have hE (d : I) (a : Fin n) : MeasurableSet (E d a) := event_measurable hM hSupport p g l Q k d a
  have hC0 : 0 < (C : ℝ) := Rat.cast_pos.mpr hC
  have hCond (y : Fin n → ℝ) (hy : y ∈ positiveOrthant (Fin n)) (marks : Fin n → Nat) :=
    conditioned_bounds hM hSupport p g l Q k hRank hl hQ (hδsmall.trans (by norm_num))
      hGrid hσ hC0 hGap hShift y hy marks
  obtain ⟨z, hz, hUpper, hLower⟩ := exists_profit_of_marked_stages νM ν x hx w hw E hE
    (Rat.cast_pos.mpr hη) hC0 (Rat.cast_lt.mpr p.capDenom_gt) hδ hδsmall hδη hμMarks
    (fun y hy d a => Filter.Eventually.of_forall (fun marks => (hCond y hy marks).1 d a))
    (fun y hy => Filter.Eventually.of_forall (fun marks => (hCond y hy marks).2))
  let law (a : Fin n) := coordinate p.law δ (z a) (rates a)
  let mark (s : Sample p.Seed) := s.2.1
  let raw (s : Sample p.Seed) := (s.1, s.2.2)
  let decoder (d : Fin ((g + l) * p.times)) :=
    decodeInReal p g l Q k (e d).1.val (e d).2
  let oldEvent (d : Fin ((g + l) * p.times)) (a : Fin n) : Set (Fin n → Sample p.Seed) :=
    {input | radiusDecision (List.finRange n) support (mark ∘ input) M (raw ∘ input)
      (p.radius + 1) (decoder d) a}
  have hOldEvent (d : Fin ((g + l) * p.times)) (a : Fin n) :
      oldEvent d a = unpack ⁻¹' E (e d) a := rfl
  have hOldProb (d : Fin ((g + l) * p.times)) (a : Fin n) :
      (Measure.pi law).real (oldEvent d a) = indexedMarginal (νM.prod ν) δ E z (e d) a := by
    rw [hOldEvent]
    exact unpack_probability p.law hδ z hz rates (hE (e d) a)
  refine ⟨{
    Input := Sample p.Seed
    Payload := ℝ × p.Seed
    space := inferInstance
    laws := fun _ => law
    probability := fun _ a => coordinate_isProbability p.law hδ (hz a) (rates a)
    mark := mark
    inactive := (0, 0, p.inactive)
    inactive_mark_zero := rfl
    mark_measurable := measurable_fst.comp measurable_snd
    raw := raw
    decode := decoder
    decode_requires_root := fun d a view => decodeInReal_requires_root p g l Q k (e d).1.val (e d).2 a view
    old_matching := ?_
    events_measurable := ?_
    mark_activity := ?_
    small_cap := ?_
    averaged := ?_
  }⟩
  · intro d input
    let u := unpack input
    have hEvent (a : Fin n) : input ∈ oldEvent d a ↔
        a ∈ merged hM hSupport p g l Q k (e d).1.val (e d).2 u.2.1
          (fun b => encodedProfit g l Q (e d).1.val (u.1 b)) u.2.2 := by
      rw [hOldEvent]
      exact event_iff_merged hM hSupport p g l Q k (e d) a u.1 u.2.1 u.2.2
    intro a b ha hb hne
    exact merged_matching hM hSupport p g l Q k (e d).1.val (e d).2 u.2.1 _ u.2.2
      ((hEvent a).mp ha) ((hEvent b).mp hb) hne
  · intro d a
    change MeasurableSet (oldEvent d a)
    rw [hOldEvent]
    exact (hE (e d) a).preimage measurable_unpack
  · intro _ a
    change (coordinate p.law δ (z a) (rates a)).real {input | 0 < input.2.1} < _
    rw [probability_active p.law hδ (hz a)]
    apply (probability_positive_mark_le (rates a)).trans_lt
    dsimp only [rates]
    rw [markRates_real m v (hv a).le, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    nlinarith only [hx a]
  · intro d a _
    change (Measure.pi law).real (oldEvent d a) < _
    rw [hOldProb]
    exact hUpper (e d) a
  · intro a _
    change (1 - (η : ℝ)) * (((g + l) * p.times : Nat) : ℝ) * ((v a : ℝ) / (C : ℝ)) <
      ∑ d, (Measure.pi law).real (oldEvent d a)
    have hSum : (∑ d, (Measure.pi law).real (oldEvent d a)) =
        ∑ d, indexedMarginal (νM.prod ν) δ E z d a :=
      Fintype.sum_equiv e _ _ (fun d => hOldProb d a)
    have hCard : Fintype.card I = (g + l) * p.times := by simp [I, Index]
    have hPL : (0 : ℝ) < ((g + l) * p.times : Nat) := by exact_mod_cast hP
    have hL := hLower a
    rw [averageMarginal, hCard] at hL
    rw [hSum]
    calc
      _ = ((1 - (η : ℝ)) * (v a : ℝ) / (C : ℝ)) * (((g + l) * p.times : Nat) : ℝ) := by ring
      _ < _ := (lt_div_iff₀ hPL).mp hL

private theorem cast_load_sum (support : Fin n → List V) (v : Fin n → Rat) (x : V) :
    (ratSum (List.finRange n) (fun a => if x ∈ support a then v a else 0) : ℝ) =
      ∑ a ∈ incident support x, (v a : ℝ) := by
  unfold ratSum incident
  rw [Rat.cast_list_sum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : x ∈ support a <;> simp [h]

/-- The analytic and measure-theoretic portions of Proposition 3.2
assemble into the exact input required for the main theorem. -/
theorem realSmallRounding_of_uniformBoundedProfit {r : Nat} (hr : 2 ≤ r)
    (hBounded : UniformBoundedProfitFor r) : RealSmallRoundingFor r := by
  intro θ hθ _
  let η := θ * θ
  let δq : Rat := min (1 / 8) (η / 28)
  let δ : ℝ := (δq : ℝ)
  have hη : 0 < η := mul_pos hθ hθ
  have hδq : 0 < δq := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hδqSmall : δq ≤ 1 / 8 := min_le_left ..
  have hδ : 0 < δ := Rat.cast_pos.mpr hδq
  have hδsmall : δ ≤ 1 / 8 := by
    calc
      δ ≤ ((1 / 8 : Rat) : ℝ) := Rat.cast_le.mpr hδqSmall
      _ = 1 / 8 := by norm_num
  have hδη : 28 * δ ≤ (η : ℝ) := by
    have h : δq ≤ η / 28 := min_le_right ..
    have hR : 28 * δq ≤ η := by
      simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0 : Rat) < 28)).mp h
    change (28 : ℝ) * (δq : ℝ) ≤ (η : ℝ)
    exact_mod_cast hR
  obtain ⟨m, M, _, hM, _, hPoisson⟩ :=
    exists_poisson_retention_bounds r hδq (hδqSmall.trans (by norm_num))
  obtain ⟨g, l, hg, hl, hGap, hShift⟩ := exists_interval_parameters (r * M) hδ
  obtain ⟨Q, hQ, hGrid⟩ := exists_floor_grid hδ
  let σ := δq / 2
  have hσ : (σ : ℝ) = δ / 2 := by simp [σ, δ]
  obtain ⟨p, hKernel⟩ := hBounded M hM ((2 : Rat) ^ l) σ (one_le_pow₀ (by norm_num))
    (div_pos hδq (by norm_num)) (by dsimp [σ]; linarith)
  have hC : 0 < Reduction.coefficient r := by
    unfold Reduction.coefficient
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
      (div_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
  refine ⟨(g + l) * p.times, M, p.radius + 1, Nat.mul_pos (Nat.add_pos_left hg l) p.times_pos,
    ((m + 1 : Nat) : Rat), Nat.cast_nonneg _, ?_⟩
  intro n V inst support v hne hn hRank hv hload
  obtain ⟨k⟩ := hKernel support hne hn hRank
  apply realOldRounds_of_boundedProfit support v hv hne hRank hM hl hQ hC hη p k
    hδ hδsmall hδη hσ hGrid hGap hShift
  cases n with
  | zero => exact fun a => Fin.elim0 a
  | succ n =>
    let x (a : Fin (n + 1)) := Real.toNNReal (v a : ℝ)
    have hx (a : Fin (n + 1)) : (x a : ℝ) = (v a : ℝ) :=
      Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hv a).le)
    have hloadReal (u : V) : (∑ a ∈ incident support u, (x a : ℝ)) ≤ 1 := by
      simp only [hx, ← cast_load_sum]
      exact_mod_cast hload u
    intro a
    change (1 - 3 * (δq : ℝ)) * (v a : ℝ) ≤
      (∫ w, retainedWeight support a M w ∂productMeasure (fun b => (m : ℝ≥0) * x b)) ∧
      (∫ w, retainedWeight support a M w ∂productMeasure (fun b => (m : ℝ≥0) * x b)) ≤ (v a : ℝ)
    simpa only [hx] using hPoisson support x hRank hloadReal a

end

end AlonKim.Analysis
