import AlonKimAnalysis.PoissonProduct
import AlonKim.PoissonRetention
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Equation (3.11) for the actual independent Poisson marks. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AlonKim.Analysis.Poisson

noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq V]

def incident (support : ι → List V) (v : V) : Finset ι :=
  Finset.univ.filter (fun a => v ∈ support a)

@[simp] theorem mem_incident (support : ι → List V) (v : V) (a : ι) :
    a ∈ incident support v ↔ v ∈ support a := by simp [incident]

def safe (support : ι → List V) (a : ι) (cap : ℝ) : Set (ι → ℕ) :=
  {w | ∀ v ∈ support a, load (incident support v) w ≤ cap}

def retainedWeight (support : ι → List V) (a : ι) (M : ℕ) (w : ι → ℕ) : ℝ :=
  ((w a : ℝ) * (safe support a M).indicator (fun _ => (1 : ℝ)) w) / M

omit [Fintype ι] in
theorem load_increment_of_mem [DecidableEq ι] {I : Finset ι} {a : ι} (ha : a ∈ I)
    (w : ι → ℕ) : load I (increment a w) = load I w + 1 := by
  unfold load
  rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ ha, increment_same, Nat.cast_add,
    Nat.cast_one, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => by rw [increment_other (Finset.mem_erase.mp hi).1])

theorem safe_increment_iff [DecidableEq ι] (support : ι → List V) (a : ι) (M : ℕ)
    (w : ι → ℕ) : increment a w ∈ safe support a M ↔ w ∈ safe support a ((M : ℝ) - 1) := by
  change (∀ v ∈ support a, load (incident support v) (increment a w) ≤ M) ↔
    (∀ v ∈ support a, load (incident support v) w ≤ (M : ℝ) - 1)
  constructor <;> intro h v hv
  · have hv' := h v hv
    rw [load_increment_of_mem ((mem_incident support v a).mpr hv)] at hv'
    linarith
  · rw [load_increment_of_mem ((mem_incident support v a).mpr hv)]
    have hv' := h v hv
    linarith

/-- The expected retained mark, divided by the capacity, is the rate
times the probability of passing the capacity test with one unit of
slack. The vector of marks retains its original product law. -/
theorem integral_retainedWeight {n : ℕ} (support : Fin (n + 1) → List V)
    (a : Fin (n + 1)) (rates : Fin (n + 1) → ℝ≥0) (M : ℕ) :
    (∫ w, retainedWeight support a M w ∂productMeasure rates) =
      (rates a : ℝ) / M * (productMeasure rates).real (safe support a ((M : ℝ) - 1)) := by
  let test := (safe support a M).indicator (fun _ => (1 : ℝ))
  have htest (w : Fin (n + 1) → ℕ) : ‖test w‖ ≤ 1 := by
    by_cases hw : w ∈ safe support a M <;> simp [test, hw]
  have hbias := integral_product_size_bias rates a test 1 htest
  have hfun : (fun w => test (increment a w)) =
      (safe support a ((M : ℝ) - 1)).indicator (fun _ => (1 : ℝ)) := by
    funext w
    by_cases h : w ∈ safe support a ((M : ℝ) - 1)
    · simp [test, h, (safe_increment_iff support a M w).2 h]
    · have h' : increment a w ∉ safe support a M :=
        fun hp => h ((safe_increment_iff support a M w).1 hp)
      simp [test, h, h']
  rw [hfun, integral_indicator MeasurableSet.of_discrete] at hbias
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hbias
  change (∫ w, ((w a : ℝ) * test w) / M ∂productMeasure rates) = _
  rw [integral_div, hbias]
  ring

theorem probability_safe_ge (support : ι → List V) (rates : ι → ℝ≥0) (a : ι)
    {m u cap δ : ℝ} (hu : 0 < u) (hcut : m + u ≤ cap)
    (hload : ∀ v ∈ support a, ∑ b ∈ incident support v, (rates b : ℝ) ≤ m)
    (hbudget : ((support a).length : ℝ) * m ≤ δ * u ^ 2)
    (hm : 0 ≤ m) :
    1 - δ ≤ (productMeasure rates).real (safe support a cap) := by
  classical
  let μ := productMeasure rates
  let bad (v : V) : Set (ι → ℕ) := {w | cap < load (incident support v) w}
  let Vₐ := (support a).toFinset
  have hper (v : V) (hv : v ∈ Vₐ) : μ.real (bad v) ≤ m / u ^ 2 := by
    let X := load (incident support v)
    have hLp : MemLp X 2 μ := memLp_load rates _
    have hμ : (∫ w, X w ∂μ) ≤ m := by
      rw [integral_load]
      exact hload v (List.mem_toFinset.mp hv)
    have hvar : variance X μ ≤ m := by
      rw [variance_load]
      exact hload v (List.mem_toFinset.mp hv)
    have hsub : bad v ⊆ {w | u ≤ |X w - ∫ z, X z ∂μ|} := by
      intro w hw
      have hb : cap < X w := hw
      change u ≤ |X w - ∫ z, X z ∂μ|
      have hdiff : u ≤ X w - ∫ z, X z ∂μ := by linarith
      exact hdiff.trans (le_abs_self _)
    have htail := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hLp hu)
    have hge : 0 ≤ variance X μ / u ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rw [ENNReal.toReal_ofReal hge] at h'
    exact h'.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _))
  have hbound : μ.real (⋃ v ∈ Vₐ, bad v) ≤ δ := by
    apply (measureReal_biUnion_finset_le Vₐ bad).trans
    apply (Finset.sum_le_sum (fun v hv => hper v hv)).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (Vₐ.card : ℝ) ≤ ((support a).length : ℝ) := by
      exact_mod_cast List.toFinset_card_le (support a)
    have hL : (Vₐ.card : ℝ) * (m / u ^ 2) ≤ ((support a).length : ℝ) * (m / u ^ 2) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hm (sq_nonneg _))
    apply hL.trans
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (sq_pos_of_pos hu)).mpr hbudget
  have hcomp : safe support a cap = (⋃ v ∈ Vₐ, bad v)ᶜ := by
    ext w
    simp only [safe, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Vₐ, List.mem_toFinset,
      bad, not_exists, not_lt]
  rw [hcomp, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  exact sub_le_sub_left hbound 1

/-- Poisson weights for any real feasible fractional matching. The choice
of the integer intensity and cap is uniform in the size of the instance. -/
theorem exists_poisson_retention_bounds (r : ℕ) {δ : Rat} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ∃ m M : ℕ, 0 < m ∧ 0 < M ∧ M = (((1 + δ) * (m : Rat)).ceil).toNat ∧
      ∀ {n : ℕ} {V : Type} [DecidableEq V] (support : Fin (n + 1) → List V)
        (x : Fin (n + 1) → ℝ≥0),
        (∀ a, (support a).length ≤ r) →
        (∀ v, ∑ b ∈ incident support v, (x b : ℝ) ≤ 1) →
        ∀ a, let rates := fun b => (m : ℝ≥0) * x b
          (1 - 3 * (δ : ℝ)) * (x a : ℝ) ≤
            (∫ w, retainedWeight support a M w ∂productMeasure rates) ∧
          (∫ w, retainedWeight support a M w ∂productMeasure rates) ≤ (x a : ℝ) := by
  obtain ⟨m₀, h⟩ := AlonKim.PoissonRetention.exists_cap_parameters r hδ
  let m := max 1 m₀
  have hm₀ : m₀ ≤ m := le_max_right _ _
  obtain ⟨M, u, hceil, hM, hu, hmM, hMhi, hgap, hbudget⟩ := h m hm₀
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨m, M, hm, hM, hceil, ?_⟩
  intro n V inst support x hrank hweights a
  let rates := fun b => (m : ℝ≥0) * x b
  let p := (productMeasure rates).real (safe support a ((M : ℝ) - 1))
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδhalf : (δ : ℝ) ≤ 1 / 2 := by
    have h : (δ : ℝ) ≤ ((1 / 2 : Rat) : ℝ) := Rat.cast_le.mpr hδ₁
    simpa using h
  have hgapR : (m : ℝ) + (u : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hgap
  have hload (v : V) (_ : v ∈ support a) : ∑ b ∈ incident support v, (rates b : ℝ) ≤ m := by
    simp only [rates, NNReal.coe_mul, NNReal.coe_natCast, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hweights v) hmR).trans_eq (mul_one _)
  have hbudgetR : ((support a).length : ℝ) * (m : ℝ) ≤ (δ : ℝ) * (u : ℝ) ^ 2 :=
    calc
      _ ≤ (r : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hrank a) hmR
      _ ≤ _ := by rw [pow_two]; exact_mod_cast hbudget
  have hplow : 1 - (δ : ℝ) ≤ p :=
    probability_safe_ge support rates a huR hgapR hload hbudgetR hmR
  have hpHigh : p ≤ 1 := measureReal_le_one
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hscale : 1 - 2 * (δ : ℝ) ≤ (m : ℝ) / (M : ℝ) := by
    apply (le_div_iff₀ hMR).mpr
    calc
      _ ≤ (1 - 2 * (δ : ℝ)) * ((1 + 2 * (δ : ℝ)) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hMhi) (by linarith)
      _ ≤ m := by
        rw [← mul_assoc]
        have h := mul_le_mul_of_nonneg_right
          (show (1 - 2 * (δ : ℝ)) * (1 + 2 * (δ : ℝ)) ≤ 1 by nlinarith [sq_nonneg (δ : ℝ)]) hmR
        simpa using h
  have hscale' : (m : ℝ) / (M : ℝ) ≤ 1 :=
    (div_le_one hMR).mpr (by exact_mod_cast hmM)
  have hmarginal :
      (∫ w, retainedWeight support a M w ∂productMeasure rates) =
        ((m : ℝ) / (M : ℝ) * p) * (x a : ℝ) := by
    rw [integral_retainedWeight]
    simp only [p, rates, NNReal.coe_mul, NNReal.coe_natCast]
    ring
  have hx₀ : (0 : ℝ) ≤ x a := (x a).coe_nonneg
  have hboth : 1 - 3 * (δ : ℝ) ≤ (m : ℝ) / (M : ℝ) * p := by
    have h := mul_le_mul hscale hplow (by linarith) (div_nonneg hmR hMR.le)
    apply le_trans _ h
    nlinarith [sq_nonneg (δ : ℝ)]
  have hboth' : (m : ℝ) / (M : ℝ) * p ≤ 1 := by
    simpa using mul_le_mul hscale' hpHigh hp₀ zero_le_one
  change (1 - 3 * (δ : ℝ)) * (x a : ℝ) ≤ _ ∧ _ ≤ (x a : ℝ)
  rw [hmarginal]
  exact ⟨mul_le_mul_of_nonneg_right hboth hx₀, by simpa using mul_le_mul_of_nonneg_right hboth' hx₀⟩

end

end AlonKim.Analysis.Poisson
