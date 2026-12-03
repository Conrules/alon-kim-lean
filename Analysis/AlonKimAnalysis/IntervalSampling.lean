import AlonKimAnalysis.DyadicCombination
import AlonKimAnalysis.ProfitExpectation

/-!
# Marginal and profit bounds after merging the dyadic matchings

Fix a realization of the profits and marks. The measurable candidates from
the retained intervals inherit per-index upper bounds. The weighted estimate
loses one factor for interval merging and one for averaging the deleted gaps.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.IntervalSampling

open ProfitDiscretization DyadicCombination ProfitExpectation

noncomputable section

section Events

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

def memberEvent (S : Ω → Finset ι) (a : ι) : Set Ω := {ω | a ∈ S ω}

theorem measurableSet_memberEvent_combined (conflicts : ι → ι → Prop) (j : ι → ℤ)
    (S : Ω → Finset ι) (hS : ∀ a, MeasurableSet (memberEvent S a)) (a : ι) :
    MeasurableSet (memberEvent (fun ω => combined conflicts j (S ω)) a) := by
  have hE : memberEvent (fun ω => combined conflicts j (S ω)) a =
      memberEvent S a ∩ ⋂ b : ι, ⋂ (_ : j a < j b ∧ conflicts a b), (memberEvent S b)ᶜ := by
    ext ω
    simp only [memberEvent, Set.mem_ofPred_eq, mem_combined_iff, blocked, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun ⟨ha, h⟩ => ⟨ha, fun b hc hb => h ⟨b, hb, hc⟩⟩,
      fun ⟨ha, h⟩ => ⟨ha, fun ⟨b, hb, hc⟩ => h b hc hb⟩⟩
  rw [hE]
  exact (hS a).inter (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => (hS b).compl)

def totalProfit (z : ι → ℝ) (S : Finset ι) : ℝ := ∑ a ∈ S, z a

omit [MeasurableSpace Ω] in
private theorem totalProfit_indicator (z : ι → ℝ) (S : Ω → Finset ι) (ω : Ω) :
    totalProfit z (S ω) = ∑ a, (memberEvent S a).indicator (fun _ => z a) ω := by
  classical
  have hfilter : S ω = Finset.univ.filter (fun a => a ∈ S ω) := by ext a; simp
  rw [totalProfit, hfilter, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun a _ => by
    simp only [memberEvent, Set.indicator, Set.mem_ofPred_eq]
    by_cases ha : a ∈ S ω <;> simp [ha])

theorem integrable_totalProfit (ν : Measure Ω) [IsFiniteMeasure ν] (z : ι → ℝ)
    (S : Ω → Finset ι) (hS : ∀ a, MeasurableSet (memberEvent S a)) :
    Integrable (fun ω => totalProfit z (S ω)) ν := by
  simp_rw [totalProfit_indicator z S]
  exact integrable_finsetSum _ (fun a _ => (integrable_const (z a)).indicator (hS a))

theorem expected_totalProfit (ν : Measure Ω) [IsFiniteMeasure ν] (z : ι → ℝ)
    (S : Ω → Finset ι) (hS : ∀ a, MeasurableSet (memberEvent S a)) :
    (∫ ω, totalProfit z (S ω) ∂ν) = ∑ a, z a * ν.real (memberEvent S a) := by
  simp_rw [totalProfit_indicator z S]
  rw [integral_finsetSum _ (fun a _ => (integrable_const (z a)).indicator (hS a))]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [integral_indicator_const (z a) (hS a), smul_eq_mul, mul_comm])

end Events

section Averages

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

theorem uniformAverage_const_mul (c : ℝ) (f : κ → ℝ) :
    uniformAverage (fun d => c * f d) = c * uniformAverage f := by
  rw [uniformAverage, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem weightedSum_uniformAverage (z : ι → ℝ) (p : κ → ι → ℝ) :
    (∑ a, z a * uniformAverage (fun d => p d a)) = uniformAverage (fun d => ∑ a, z a * p d a) := by
  unfold uniformAverage
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem uniformAverage_prod (f : κ × τ → ℝ) :
    uniformAverage f = uniformAverage (fun d => uniformAverage (fun t => f (d, t))) := by
  unfold uniformAverage
  rw [Fintype.card_prod, Nat.cast_mul]
  have hs : (Finset.univ : Finset (κ × τ)) =
      (Finset.univ : Finset κ) ×ˢ (Finset.univ : Finset τ) := by ext a; simp
  rw [hs, Finset.sum_product]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  ring

end Averages

section Shifts

variable {ι Ω τ : Type*} [Fintype ι] [MeasurableSpace Ω] [Fintype τ]
variable (g l : ℕ)

def retainedValue (d : Fin (g + l)) (z w : ι → ℝ) : ℝ :=
  ∑ a, if retained g l d.val (dyadicLevel (z a)) then z a * w a else 0

def mergedSamples (conflicts : ι → ι → Prop) (z : ι → ℝ)
    (candidate : (Fin (g + l) × τ) → Ω → Finset ι)
    (k : Fin (g + l) × τ) (ω : Ω) : Finset ι :=
  combined conflicts (fun a => interval g l k.1.val (dyadicLevel (z a))) (candidate k ω)

/-- Merge stage with fixed positive perturbed profits and deterministic
feasible mark weights. The candidate assumptions hold if each retained
interval is rounded independently with the prescribed marginal bounds. -/
theorem bounds_after_merging
    (ν : Measure Ω) [IsProbabilityMeasure ν] (conflicts : ι → ι → Prop) (z w : ι → ℝ)
    (hz : ∀ a, 0 < z a) (hw : ∀ a, 0 ≤ w a) (hl : 0 < l)
    (candidate : (Fin (g + l) × τ) → Ω → Finset ι)
    (hMeas : ∀ k a, MeasurableSet (memberEvent (candidate k) a))
    (hRet : ∀ k ω a, a ∈ candidate k ω → retained g l k.1.val (dyadicLevel (z a)))
    {B : ℕ} {C Ccap δ : ℝ} (hC : 0 < C) (hδ : δ ≤ 1)
    (hGap : (B : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) ≤ δ)
    (hShift : (g : ℝ) / ((g : ℝ) + l) ≤ δ)
    (hB : ∀ k ω b, b ∈ candidate k ω → (open Classical in
      (candidate k ω).filter (fun a =>
        interval g l k.1.val (dyadicLevel (z a)) < interval g l k.1.val (dyadicLevel (z b)) ∧
          conflicts a b)).card ≤ B)
    (hCap : ∀ k a, ν.real (memberEvent (candidate k) a) ≤ w a / Ccap)
    (hProfit : ∀ d, ((1 - δ) / C) * retainedValue g l d z w ≤
      ∑ a, z a * uniformAverage (fun t => ν.real (memberEvent (candidate (d, t)) a))) :
    let merged := mergedSamples g l conflicts z candidate
    (∀ k a, MeasurableSet (memberEvent (merged k) a)) ∧
    (∀ k a, ν.real (memberEvent (merged k) a) ≤ w a / Ccap) ∧
    ((1 - δ) ^ (3 : ℕ) / C) * (∑ a, z a * w a) ≤
      ∑ a, z a * uniformAverage (fun k => ν.real (memberEvent (merged k) a)) := by
  let merged := mergedSamples g l conflicts z candidate
  have hMeasMerged (k : Fin (g + l) × τ) (a : ι) :
      MeasurableSet (memberEvent (merged k) a) :=
    measurableSet_memberEvent_combined _ _ _ (hMeas k) a
  have hCapMerged (k : Fin (g + l) × τ) (a : ι) :
      ν.real (memberEvent (merged k) a) ≤ w a / Ccap := by
    refine (measureReal_mono (s₂ := memberEvent (candidate k) a) ?_).trans (hCap k a)
    intro ω hω
    exact (mem_combined_iff.mp hω).1
  refine ⟨hMeasMerged, hCapMerged, ?_⟩
  have hδ1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  have hMergeOne (k : Fin (g + l) × τ) :
      (1 - δ) * (∑ a, z a * ν.real (memberEvent (candidate k) a)) ≤
        ∑ a, z a * ν.real (memberEvent (merged k) a) := by
    rw [← expected_totalProfit ν z _ (hMeas k), ← expected_totalProfit ν z _ (hMeasMerged k),
      ← integral_const_mul]
    refine integral_mono_ae ((integrable_totalProfit ν z _ (hMeas k)).const_mul _)
      (integrable_totalProfit ν z _ (hMeasMerged k)) (Filter.Eventually.of_forall fun ω => ?_)
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hGap 1)
      (Finset.sum_nonneg (fun a _ => (hz a).le))).trans ?_
    refine combined_profit_lower conflicts _ _ z (fun a _ => (hz a).le)
      (by positivity) (hB k ω) (fun a _ b hb hlt _ => ?_)
    exact (profit_ratio_between_intervals g l (period_pos g hl) k.1.val (hz a) (hz b)
      (hRet k ω b hb) hlt).trans_eq (mul_comm ..)
  let p (k : Fin (g + l) × τ) (a : ι) := ν.real (memberEvent (merged k) a)
  have hForShift (d : Fin (g + l)) : ((1 - δ) ^ (2 : ℕ) / C) * retainedValue g l d z w ≤
      uniformAverage (fun t => ∑ a, z a * p (d, t) a) := by
    have hprofit := hProfit d
    rw [weightedSum_uniformAverage] at hprofit
    calc
      _ = (1 - δ) * (((1 - δ) / C) * retainedValue g l d z w) := by ring
      _ ≤ (1 - δ) * uniformAverage (fun t => ∑ a, z a * ν.real (memberEvent (candidate (d, t)) a)) :=
        mul_le_mul_of_nonneg_left hprofit hδ1
      _ ≤ _ := by
        rw [← uniformAverage_const_mul]
        exact uniformAverage_mono _ _ (fun t => hMergeOne (d, t))
  have hP : (0 : ℝ) < (g : ℝ) + l :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hl)
  have hFactor : 1 - δ ≤ (l : ℝ) / ((g : ℝ) + l) := by
    have hg := (div_le_iff₀ hP).mp hShift
    apply (le_div_iff₀ hP).mpr
    linarith only [hg]
  have hwSum : 0 ≤ ∑ a, z a * w a := Finset.sum_nonneg (fun a _ => mul_nonneg (hz a).le (hw a))
  let k := (1 - δ) ^ (2 : ℕ) / C
  have hk : 0 ≤ k := div_nonneg (sq_nonneg _) hC.le
  change ((1 - δ) ^ (3 : ℕ) / C) * (∑ a, z a * w a) ≤
    ∑ a, z a * uniformAverage (fun t => p t a)
  rw [weightedSum_uniformAverage, uniformAverage_prod]
  calc
    _ = k * (1 - δ) * (∑ a, z a * w a) := by dsimp [k]; ring
    _ ≤ k * ((l : ℝ) / ((g : ℝ) + l)) * (∑ a, z a * w a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor hk) hwSum
    _ = uniformAverage (fun d => k * retainedValue g l d z w) := by
      rw [uniformAverage_const_mul, uniformAverage, Fintype.card_fin, Nat.cast_add,
        show (∑ d, retainedValue g l d z w) = (l : ℝ) * ∑ a, z a * w a from
          sum_keep_all_levels g l (period_pos g hl) (fun a => dyadicLevel (z a)) (fun a => z a * w a)]
      ring
    _ ≤ _ := uniformAverage_mono _ _ hForShift

end Shifts

end

end AlonKimAnalysis.IntervalSampling
