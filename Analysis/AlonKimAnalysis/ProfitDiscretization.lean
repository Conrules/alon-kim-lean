import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-!
# Dyadic intervals and rational profits

The outer profit perturbation is real. Dyadic levels and the subsequent
rational floor grid give a countable encoding for deterministic subroutines.
Quantizing with loss at most half the rounding tolerance preserves the
combined tolerance of the manuscript.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.ProfitDiscretization

noncomputable section

/-- The dyadic level of a positive real profit. The value at nonpositive
inputs is immaterial for the perturbed law. -/
def dyadicLevel (z : ℝ) : ℤ := ⌊Real.logb 2 z⌋

theorem measurable_dyadicLevel : Measurable dyadicLevel := by
  exact (Real.measurable_log.div_const _).floor

theorem dyadicLevel_bounds {z : ℝ} (hz : 0 < z) :
    (2 : ℝ) ^ dyadicLevel z ≤ z ∧ z < (2 : ℝ) ^ (dyadicLevel z + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlow := (Real.le_logb_iff_rpow_le h2 hz).mp (Int.floor_le (Real.logb 2 z))
  have hnext : Real.logb 2 z < ((dyadicLevel z + 1 : ℤ) : ℝ) := by
    simpa only [dyadicLevel, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (Real.logb 2 z)
  have hhigh := (Real.logb_lt_iff_lt_rpow h2 hz).mp hnext
  constructor
  · simpa only [dyadicLevel, Real.rpow_intCast] using hlow
  · simpa only [Real.rpow_intCast] using hhigh

def period (g l : ℕ) : ℤ := (g : ℤ) + (l : ℤ)

/-- The translate groups levels into blocks of size `g+l`. -/
def interval (g l : ℕ) (shift k : ℤ) : ℤ := (k + shift) / period g l

def residue (g l : ℕ) (shift k : ℤ) : ℤ := (k + shift) % period g l

/-- The first `g` levels of each translated block are deleted. -/
def retained (g l : ℕ) (shift k : ℤ) : Prop := (g : ℤ) ≤ residue g l shift k

instance retainedDecidable (g l : ℕ) (shift k : ℤ) : Decidable (retained g l shift k) :=
  inferInstanceAs (Decidable ((g : ℤ) ≤ residue g l shift k))

def firstRetainedLevel (g l : ℕ) (shift k : ℤ) : ℤ :=
  interval g l shift k * period g l + (g : ℤ) - shift

theorem period_pos (g : ℕ) {l : ℕ} (hl : 0 < l) : 0 < period g l := by
  unfold period
  omega

theorem residue_bounds (g l : ℕ) (h : 0 < period g l) (shift k : ℤ) :
    0 ≤ residue g l shift k ∧ residue g l shift k < period g l :=
  ⟨Int.emod_nonneg _ (ne_of_gt h), Int.emod_lt_of_pos _ h⟩

theorem level_of_residue (g l : ℕ) (shift k : ℤ) :
    residue g l shift k + interval g l shift k * period g l = k + shift := by
  exact Int.emod_add_ediv_mul (k + shift) (period g l)

/-- Each retained interval consists of exactly `l` consecutive levels. -/
theorem retained_iff_between (g l : ℕ) (h : 0 < period g l) (shift k : ℤ) :
    retained g l shift k ↔
      firstRetainedLevel g l shift k ≤ k ∧ k < firstRetainedLevel g l shift k + l := by
  have hr := residue_bounds g l h shift k
  have hk := level_of_residue g l shift k
  unfold retained firstRetainedLevel
  have hp : period g l = (g : ℤ) + (l : ℤ) := rfl
  omega

/-- The largest retained level in a lower group is separated from each
retained level in a higher group by at least `g+1`. -/
theorem gap_between_intervals (g l : ℕ) (h : 0 < period g l) (shift a b : ℤ)
    (hb : retained g l shift b)
    (hab : interval g l shift a < interval g l shift b) : a + (g : ℤ) + 1 ≤ b := by
  have hra := (residue_bounds g l h shift a).2
  have ha' := level_of_residue g l shift a
  have hb' := level_of_residue g l shift b
  have hmul := mul_le_mul_of_nonneg_right (show interval g l shift a + 1 ≤
    interval g l shift b by omega) h.le
  rw [add_mul, one_mul] at hmul
  unfold retained at hb
  omega

/-- Potentials in a lower retained interval are at most `2^(-g)` times
any potential in a higher retained interval. -/
theorem profit_ratio_between_intervals (g l : ℕ) (h : 0 < period g l)
    (shift : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hret : retained g l shift (dyadicLevel b))
    (hab : interval g l shift (dyadicLevel a) <
      interval g l shift (dyadicLevel b)) :
    a ≤ b * (2 : ℝ) ^ (-(g : ℤ)) := by
  have hk := gap_between_intervals g l h shift _ _ hret hab
  calc
    a ≤ (2 : ℝ) ^ (dyadicLevel a + 1) := (dyadicLevel_bounds ha).2.le
    _ ≤ (2 : ℝ) ^ (dyadicLevel b + - (g : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2 : ℝ) ^ dyadicLevel b * (2 : ℝ) ^ (-(g : ℤ)) := zpow_add₀ (by norm_num) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (dyadicLevel_bounds hb).1 (by positivity)

def scaledProfit (g l : ℕ) (shift : ℤ) (z : ℝ) : ℝ :=
  z / (2 : ℝ) ^ firstRetainedLevel g l shift (dyadicLevel z)

theorem measurable_scaledProfit (g l : ℕ) (shift : ℤ) :
    Measurable (scaledProfit g l shift) := by
  have hp : Measurable (fun k : ℤ => (2 : ℝ) ^ firstRetainedLevel g l shift k) :=
    Measurable.of_discrete
  exact measurable_id.div (hp.comp measurable_dyadicLevel)

theorem scaledProfit_bounds (g l : ℕ) (h : 0 < period g l) (shift : ℤ)
    {z : ℝ} (hz : 0 < z) (hret : retained g l shift (dyadicLevel z)) :
    1 ≤ scaledProfit g l shift z ∧ scaledProfit g l shift z < (2 : ℝ) ^ l := by
  let k := firstRetainedLevel g l shift (dyadicLevel z)
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  obtain ⟨hlo, hhi⟩ := (retained_iff_between g l h shift (dyadicLevel z)).mp hret
  have hlast : dyadicLevel z + 1 ≤ k + (l : ℤ) := by unfold k; omega
  change 1 ≤ z / (2 : ℝ) ^ k ∧ z / (2 : ℝ) ^ k < (2 : ℝ) ^ l
  constructor
  · rw [le_div_iff₀ hk, one_mul]
    exact (zpow_le_zpow_right₀ (by norm_num) hlo).trans (dyadicLevel_bounds hz).1
  · rw [div_lt_iff₀ hk]
    calc
      z < (2 : ℝ) ^ (dyadicLevel z + 1) := (dyadicLevel_bounds hz).2
      _ ≤ (2 : ℝ) ^ (k + (l : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hlast
      _ = _ := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]

def profitCode (Q : ℕ) (y : ℝ) : ℤ := ⌊(Q : ℝ) * y⌋

theorem measurable_profitCode (Q : ℕ) : Measurable (profitCode Q) :=
  (measurable_const.mul measurable_id).floor

def decodeProfit (Q : ℕ) (c : ℤ) : ℚ := (c : ℚ) / Q

def quantizedProfit (Q : ℕ) (y : ℝ) : ℚ := decodeProfit Q (profitCode Q y)

theorem quantizedProfit_bounds {Q : ℕ} (hQ : 0 < Q) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ (quantizedProfit Q y : ℝ) ∧ (quantizedProfit Q y : ℝ) ≤ y ∧
    (1 - 1 / (Q : ℝ)) * y ≤ (quantizedProfit Q y : ℝ) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hcast : (quantizedProfit Q y : ℝ) = (profitCode Q y : ℝ) / (Q : ℝ) := by
    simp only [quantizedProfit, decodeProfit, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [hcast]
  have hfloor : (profitCode Q y : ℝ) ≤ (Q : ℝ) * y := Int.floor_le _
  have hceil : (Q : ℝ) * y < (profitCode Q y : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (Q : ℤ) ≤ profitCode Q y := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith only [mul_nonneg hQR.le (sub_nonneg.mpr hy)]
  have hloR : (Q : ℝ) ≤ (profitCode Q y : ℝ) := by exact_mod_cast hlo
  refine ⟨(le_div_iff₀ hQR).mpr (by simpa using hloR),
    (div_le_iff₀ hQR).mpr (by simpa only [mul_comm] using hfloor), ?_⟩
  apply (le_div_iff₀ hQR).mpr
  rw [show ((1 - 1 / (Q : ℝ)) * y) * (Q : ℝ) = (Q : ℝ) * y - y by field_simp]
  linarith only [hy, hceil]

/-- Both the dyadic decisions and the rational solver input are encoded by a
pair of integers at each member. -/
def encodedProfit (g l Q : ℕ) (shift : ℤ) (z : ℝ) : ℤ × ℤ :=
  (dyadicLevel z, profitCode Q (scaledProfit g l shift z))

theorem measurable_encodedProfit (g l Q : ℕ) (shift : ℤ) :
    Measurable (encodedProfit g l Q shift) :=
  measurable_dyadicLevel.prodMk ((measurable_profitCode Q).comp (measurable_scaledProfit g l shift))

theorem measurableSet_of_countableSections {I Ω : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
    (event : Set (I × Ω)) (hEvent : ∀ i : I, MeasurableSet (Prod.mk i ⁻¹' event)) :
    MeasurableSet event := by
  rw [show event = ⋃ i : I, ({i} : Set I) ×ˢ (Prod.mk i ⁻¹' event) by
    ext x
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun hx => ⟨x.1, rfl, hx⟩, fun ⟨i, h, hp⟩ => by simpa [← h] using hp⟩]
  exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hEvent i))

/-- A sampler with measurable sections for every fixed array of integer
encodings has Borel-measurable membership events in the real profits. -/
theorem measurableSet_decodedEvent {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω]
    (g l Q : ℕ) (shift : ℤ) (event : Set ((ι → ℤ × ℤ) × Ω))
    (hEvent : ∀ c : ι → ℤ × ℤ, MeasurableSet (Prod.mk c ⁻¹' event)) :
    MeasurableSet
      ((fun data : (ι → ℝ) × Ω => (fun a => encodedProfit g l Q shift (data.1 a), data.2))
        ⁻¹' event) := by
  have hcode : Measurable (fun z : ι → ℝ => fun a => encodedProfit g l Q shift (z a)) :=
    measurable_pi_lambda _ (fun a => (measurable_encodedProfit g l Q shift).comp
      (measurable_pi_apply a))
  exact (measurableSet_of_countableSections event hEvent).preimage
    ((hcode.comp measurable_fst).prodMk measurable_snd)

theorem exists_floor_grid {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ 1 / (Q : ℝ) ≤ δ / 2 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / δ)
  have hp : 0 < (Q : ℝ) := (div_pos (by norm_num) hδ).trans hQ
  refine ⟨Q, by exact_mod_cast hp, (div_le_iff₀ hp).mpr ?_⟩
  have h := (div_lt_iff₀ hδ).mp hQ
  linarith only [h]

/-- Passing to the floor grid costs at most half the allotted tolerance.
Together with a bounded-profit rounding step using the other half, the
original unquantized profit objectives lose a factor at most `1-δ`. -/
theorem weighted_profit_of_quantized {ι : Type*} (S : Finset ι)
    {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ' : δ ≤ 1)
    (hgrid : 1 / (Q : ℝ) ≤ δ / 2)
    (z w p : ι → ℝ) (hz : ∀ a ∈ S, 1 ≤ z a) (hw : ∀ a ∈ S, 0 ≤ w a) (hp : ∀ a ∈ S, 0 ≤ p a)
    (hprofit : (1 - δ / 2) * (∑ a ∈ S, (quantizedProfit Q (z a) : ℝ) * w a) ≤
      ∑ a ∈ S, (quantizedProfit Q (z a) : ℝ) * p a) :
    (1 - δ) * (∑ a ∈ S, z a * w a) ≤ ∑ a ∈ S, z a * p a := by
  let c := 1 - δ / 2
  have hcn : 0 ≤ c := by dsimp only [c]; linarith
  have hscale (a : ι) (ha : a ∈ S) : c * z a ≤ (quantizedProfit Q (z a) : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hgrid 1)
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (hz a ha))).trans (quantizedProfit_bounds hQ (hz a ha)).2.2
  have htot : c * (∑ a ∈ S, z a * w a) ≤ ∑ a ∈ S, (quantizedProfit Q (z a) : ℝ) * w a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => (mul_assoc c (z a) (w a)) ▸
      mul_le_mul_of_nonneg_right (hscale a ha) (hw a ha)
  calc
    _ ≤ (c * c) * (∑ a ∈ S, z a * w a) :=
      mul_le_mul_of_nonneg_right (by dsimp [c]; nlinarith only [sq_nonneg δ])
        (Finset.sum_nonneg (fun a ha => mul_nonneg (zero_le_one.trans (hz a ha)) (hw a ha)))
    _ = c * (c * (∑ a ∈ S, z a * w a)) := mul_assoc _ _ _
    _ ≤ c * (∑ a ∈ S, (quantizedProfit Q (z a) : ℝ) * w a) :=
      mul_le_mul_of_nonneg_left htot hcn
    _ ≤ _ := hprofit
    _ ≤ ∑ a ∈ S, z a * p a :=
      Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right
        (quantizedProfit_bounds hQ (hz a ha)).2.1 (hp a ha))

end

end AlonKimAnalysis.ProfitDiscretization
