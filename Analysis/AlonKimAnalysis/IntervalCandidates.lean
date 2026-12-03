import AlonKimAnalysis.IntervalSampling

/-!
# Lifting the bounded-profit kernels to dyadic candidates

Each interval kernel runs only on its positive marked members. The union
of their outputs preserves the cap of every member and allows the
conditional profit bounds to be summed over the intervals.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.IntervalCandidates

open ProfitDiscretization ProfitExpectation IntervalSampling

noncomputable section

variable {ι : Type*} [Fintype ι]
variable (g l : ℕ) (d : Fin (g + l)) (z w : ι → ℝ)

def intervalOf (a : ι) : ℤ := interval g l d.val (dyadicLevel (z a))

def active : Finset ι :=
  open Classical in
  Finset.univ.filter (fun a => retained g l d.val (dyadicLevel (z a)) ∧ 0 < w a)

def members (j : ℤ) : Finset ι :=
  (active g l d z w).filter (fun a => intervalOf g l d z a = j)

theorem mem_members_iff (j : ℤ) (a : ι) :
    a ∈ members g l d z w j ↔
      retained g l d.val (dyadicLevel (z a)) ∧ 0 < w a ∧ intervalOf g l d z a = j := by
  simp only [members, active, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

def candidateUnion (pick : ℤ → Finset ι) : Finset ι :=
  open Classical in
  (Finset.univ.image (intervalOf g l d z)).biUnion pick

theorem mem_candidateUnion_iff (pick : ℤ → Finset ι)
    (hPick : ∀ j, pick j ⊆ members g l d z w j) (a : ι) :
    a ∈ candidateUnion g l d z pick ↔ a ∈ pick (intervalOf g l d z a) := by
  classical
  constructor
  · intro ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    have he := (mem_members_iff g l d z w j a).mp (hPick j hj)
    rwa [he.2.2]
  · intro ha
    exact Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a), ha⟩

theorem candidateUnion_mem_active (pick : ℤ → Finset ι)
    (hPick : ∀ j, pick j ⊆ members g l d z w j) :
    candidateUnion g l d z pick ⊆ active g l d z w := by
  intro a ha
  have hh := hPick _ ((mem_candidateUnion_iff g l d z w pick hPick a).mp ha)
  exact (Finset.mem_filter.mp hh).1

theorem sum_members_eq_sum_active (f : ι → ℝ) :
    ∑ j ∈ Finset.univ.image (intervalOf g l d z), ∑ a ∈ members g l d z w j, f a =
      ∑ a ∈ active g l d z w, f a := by
  apply Finset.sum_fiberwise_of_maps_to
  intro a _
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

private theorem active_profit_eq_retainedValue (hw : ∀ a, 0 ≤ w a) :
    (∑ a ∈ active g l d z w, z a * w a) = retainedValue g l d z w := by
  unfold active retainedValue
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hr : retained g l d.val (dyadicLevel (z a))
  · by_cases hwa : 0 < w a
    · simp [hr, hwa]
    · simp [hr, (hw a).antisymm' (le_of_not_gt hwa)]
  · simp [hr]

/-- Rescale the solver input only by its interval's common dyadic factor. -/
theorem scaledProfit_formula (j : ℤ) {a : ι} (ha : a ∈ members g l d z w j) :
    z a = (2 : ℝ) ^ (j * period g l + (g : ℤ) - (d.val : ℤ)) * scaledProfit g l d.val (z a) := by
  have hJ := ((mem_members_iff g l d z w j a).mp ha).2.2
  dsimp only [intervalOf] at hJ
  rw [scaledProfit, firstRetainedLevel, hJ]
  have hbase : (2 : ℝ) ^ (j * period g l + (g : ℤ) - (d.val : ℤ)) ≠ 0 := by positivity
  field_simp

omit [Fintype ι] in
private theorem loss_mul_sum_div (S : Finset ι) (z w : ι → ℝ) (ε C : ℝ) :
    ((1 - ε) / C) * (∑ a ∈ S, z a * w a) =
      (1 - ε) * (∑ a ∈ S, z a * (w a / C)) := by
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  ring

section Probabilities

variable {τ Ω : Type*} [Fintype τ] [MeasurableSpace Ω]

def indexedCandidates (pick : ℤ → τ → Ω → Finset ι) (t : τ) (ω : Ω) : Finset ι :=
  candidateUnion g l d z (fun j => pick j t ω)

/-- The bounded-profit estimate adds across disjoint intervals after
undoing their positive dyadic scalings and the rational floor grid. -/
theorem averaged_candidate_profit
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hz : ∀ a, 0 < z a) (hw : ∀ a, 0 ≤ w a) (hl : 0 < l)
    {C δ : ℝ} (hC : 0 < C) (hδ : δ ≤ 1)
    {Q : ℕ} (hQ : 0 < Q) (hGrid : 1 / (Q : ℝ) ≤ δ / 2)
    (pick : ℤ → τ → Ω → Finset ι) (hPick : ∀ j t ω, pick j t ω ⊆ members g l d z w j)
    (hProfit : ∀ j, ((1 - δ / 2) / C) * (∑ a ∈ members g l d z w j,
        (quantizedProfit Q (scaledProfit g l d.val (z a)) : ℝ) * w a) ≤
      ∑ a ∈ members g l d z w j, (quantizedProfit Q (scaledProfit g l d.val (z a)) : ℝ) *
        uniformAverage (fun t => ν.real (memberEvent (pick j t) a))) :
    ((1 - δ) / C) * retainedValue g l d z w ≤
      ∑ a, z a * uniformAverage (fun t => ν.real (memberEvent (indexedCandidates g l d z pick t) a)) := by
  let p (j : ℤ) (a : ι) := uniformAverage (fun t => ν.real (memberEvent (pick j t) a))
  let q (a : ι) := uniformAverage (fun t =>
    ν.real (memberEvent (indexedCandidates g l d z pick t) a))
  have hEvent (j : ℤ) (a : ι) (ha : a ∈ members g l d z w j) (t : τ) :
      memberEvent (indexedCandidates g l d z pick t) a = memberEvent (pick j t) a := by
    ext ω
    rw [memberEvent, memberEvent]
    change a ∈ candidateUnion g l d z (fun j => pick j t ω) ↔ a ∈ pick j t ω
    rw [mem_candidateUnion_iff g l d z w _ (fun k => hPick k t ω),
      ((mem_members_iff g l d z w j a).mp ha).2.2]
  have hpq (j : ℤ) (a : ι) (ha : a ∈ members g l d z w j) : p j a = q a := by
    unfold p q
    simp_rw [hEvent j a ha]
  have hLocal (j : ℤ) : ((1 - δ) / C) * (∑ a ∈ members g l d z w j, z a * w a) ≤
      ∑ a ∈ members g l d z w j, z a * q a := by
    let S := members g l d z w j
    let s (a : ι) := scaledProfit g l d.val (z a)
    let base : ℝ := (2 : ℝ) ^ (j * period g l + (g : ℤ) - (d.val : ℤ))
    have hbase : 0 ≤ base := by positivity
    have hs (a : ι) (ha : a ∈ S) : 1 ≤ s a :=
      (scaledProfit_bounds g l (period_pos g hl) d.val (hz a)
        ((mem_members_iff g l d z w j a).mp ha).1).1
    have hscaled := weighted_profit_of_quantized S hQ hδ hGrid s (fun a => w a / C) (p j)
      hs (fun a _ => div_nonneg (hw a) hC.le)
      (fun _ _ => uniformAverage_nonneg _ (fun _ => measureReal_nonneg))
      (by rw [← loss_mul_sum_div]; exact hProfit j)
    have hScaleSum (f : ι → ℝ) : (∑ a ∈ S, z a * f a) = base * ∑ a ∈ S, s a * f a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a ha => by
        rw [← mul_assoc, ← scaledProfit_formula g l d z w j ha])
    have hPQ : (∑ a ∈ S, z a * p j a) = ∑ a ∈ S, z a * q a :=
      Finset.sum_congr rfl (fun a ha => by rw [hpq j a ha])
    calc
      _ = (1 - δ) * (∑ a ∈ S, z a * (w a / C)) := loss_mul_sum_div S z w δ C
      _ = base * ((1 - δ) * ∑ a ∈ S, s a * (w a / C)) := by rw [hScaleSum]; ring
      _ ≤ base * ∑ a ∈ S, s a * p j a := mul_le_mul_of_nonneg_left hscaled hbase
      _ = _ := (hScaleSum (p j)).symm.trans hPQ
  change ((1 - δ) / C) * retainedValue g l d z w ≤ ∑ a, z a * q a
  rw [← active_profit_eq_retainedValue g l d z w hw,
    ← sum_members_eq_sum_active g l d z w (fun a => z a * w a), Finset.mul_sum]
  apply (Finset.sum_le_sum (fun j _ => hLocal j)).trans
  rw [sum_members_eq_sum_active]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ =>
    mul_nonneg (hz a).le (uniformAverage_nonneg _ (fun _ => measureReal_nonneg)))

end Probabilities

end

end AlonKimAnalysis.IntervalCandidates
