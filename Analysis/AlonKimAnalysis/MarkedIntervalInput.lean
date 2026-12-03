import AlonKimAnalysis.BoundedProfitInterface
import AlonKimAnalysis.ProfitDiscretization
import AlonKimAnalysis.PoissonLocal
import AlonKim.GroupedViews

/-!
# Bounded-profit inputs after marks and dyadic restriction

The mark cap gives the weight interval and vertex loads. The view decoder
uses the same per-member integer encodings as those entering that input.
-/

open MeasureTheory
open scoped BigOperators

namespace AlonKimAnalysis.MarkedIntervalInput

open AlonKim LocalSelection
open BoundedProfitInterface ProfitDiscretization
open AlonKim.Analysis.Poisson

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]
variable {C : Rat} (p : Params C)

abbrev ProfitCode := Int × Int
abbrev CodedPayload (p : Params C) := Nat × (ProfitCode × p.Seed)
abbrev OuterPayload (p : Params C) := Nat × (Real × p.Seed)

/-- Read the interval from the integer level, or discard a level in the gap. -/
def groupCode (g l : Nat) (shift : Int) (code : ProfitCode) : Option Int :=
  if retained g l shift code.1 then some (interval g l shift code.1) else none

theorem groupCode_eq_some (g l : Nat) (shift : Int) (code : ProfitCode) (j : Int) :
    groupCode g l shift code = some j ↔
      retained g l shift code.1 ∧ interval g l shift code.1 = j := by
  unfold groupCode
  split <;> simp_all

/-- The clamp allows an arbitrary input value outside the support of
the outer perturbation. It has no effect in a retained dyadic interval. -/
def codeProfit (l Q : Nat) (code : ProfitCode) : Rat :=
  max 1 (min ((2 : Rat) ^ l) (decodeProfit Q code.2))

theorem codeProfit_bounds (l Q : Nat) (code : ProfitCode) :
    1 ≤ codeProfit l Q code ∧ codeProfit l Q code ≤ (2 : Rat) ^ l :=
  ⟨le_max_left _ _, max_le (one_le_pow₀ (by norm_num)) (min_le_left _ _)⟩

theorem codeProfit_eq_quantized (g l Q : Nat) (hl : 0 < l) (hQ : 0 < Q) (shift : Int)
    {z : Real} (hz : 0 < z) (hRet : retained g l shift (dyadicLevel z)) :
    codeProfit l Q (encodedProfit g l Q shift z) =
      quantizedProfit Q (scaledProfit g l shift z) := by
  have hs := scaledProfit_bounds g l (period_pos g hl) shift hz hRet
  have hq := quantizedProfit_bounds hQ hs.1
  have hlo : (1 : Rat) ≤ quantizedProfit Q (scaledProfit g l shift z) := by
    exact_mod_cast hq.1
  have hhiR : (quantizedProfit Q (scaledProfit g l shift z) : Real) ≤ (2 : Real) ^ l :=
    hq.2.1.trans hs.2.le
  have hhi : quantizedProfit Q (scaledProfit g l shift z) ≤ (2 : Rat) ^ l := by
    exact_mod_cast hhiR
  unfold codeProfit encodedProfit
  change max 1 (min ((2 : Rat) ^ l) (quantizedProfit Q (scaledProfit g l shift z))) = _
  rw [min_eq_right hhi, max_eq_right hlo]

def fromMarkAndCode (M l Q : Nat) (raw : CodedPayload p) : Payload C p :=
  ((raw.1 : Rat) / M, codeProfit l Q raw.2.1, raw.2.2)

omit [DecidableEq V] in
theorem weightRat_pos_iff (support : Fin n → List V) {M : Nat} (hM : 0 < M)
    (marks : Fin n → Nat) (a : Fin n) :
    0 < weightRat support M marks a ↔ RetainedMark (List.finRange n) support marks M a := by
  classical
  unfold weightRat
  by_cases ha : RetainedMark (List.finRange n) support marks M a
  · rw [if_pos ha]
    exact iff_of_true (div_pos (by exact_mod_cast ha.1) (by exact_mod_cast hM)) ha
  · rw [if_neg ha]
    simp [ha]

theorem weightRat_le_one (support : Fin n → List V) {M : Nat} (hM : 0 < M)
    (hSupport : ∀ a, support a ≠ []) (marks : Fin n → Nat) (a : Fin n) :
    weightRat support M marks a ≤ 1 := by
  obtain ⟨v, hv⟩ := (support a).exists_mem_of_ne_nil (hSupport a)
  exact (Finset.single_le_sum (fun b _ => weightRat_nonneg support M marks b)
    ((mem_incident support v a).mpr hv)).trans (weightRat_vertex_le_one support hM marks v)

def shiftLive (support : Fin n → List V) (M g l : Nat) (shift : Int)
    (marks : Fin n → Nat) (codes : Fin n → ProfitCode) (j : Int) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun a => RetainedMark (List.finRange n) support marks M a ∧
    groupCode g l shift (codes a) = some j)

omit [DecidableEq V] in
theorem mem_shiftLive_iff (support : Fin n → List V) (M g l : Nat) (shift : Int)
    (marks : Fin n → Nat) (codes : Fin n → ProfitCode) (j : Int) (a : Fin n) :
    a ∈ shiftLive support M g l shift marks codes j ↔
      RetainedMark (List.finRange n) support marks M a ∧ groupCode g l shift (codes a) = some j := by
  simp [shiftLive]

def intervalInput (support : Fin n → List V) {M : Nat} (hM : 0 < M)
    (hSupport : ∀ a, support a ≠ []) (g l Q : Nat) (shift : Int)
    (marks : Fin n → Nat) (codes : Fin n → ProfitCode) (j : Int) :
    Input support M ((2 : Rat) ^ l) where
  live := shiftLive support M g l shift marks codes j
  weight := weightRat support M marks
  profit := fun a => codeProfit l Q (codes a)
  weight_lower := fun a ha => weightRat_ge_inv_of_retained support M marks a
    ((mem_shiftLive_iff support M g l shift marks codes j a).mp ha).1
  weight_upper := fun a _ => weightRat_le_one support hM hSupport marks a
  profit_lower := fun a _ => (codeProfit_bounds l Q (codes a)).1
  profit_upper := fun a _ => (codeProfit_bounds l Q (codes a)).2
  vertex_load := fun v =>
    (Finset.sum_le_sum_of_subset_of_nonneg
      (show ((shiftLive support M g l shift marks codes j).filter (fun a => v ∈ support a)) ⊆ incident support v
        from fun a ha => (mem_incident support v a).mpr (Finset.mem_filter.mp ha).2)
      (fun a _ _ => weightRat_nonneg support M marks a)).trans
      (weightRat_vertex_le_one support hM marks v)

omit [DecidableEq V] in
private theorem recode_retainedPayload (support : Fin n → List V) (M : Nat)
    (marks : Fin n → Nat) (raw : Fin n → Real × p.Seed) (g l Q : Nat) (shift : Int) :
    (fun a => (retainedPayload (List.finRange n) support marks M raw a).map
      (fun x => (x.1, encodedProfit g l Q shift x.2.1, x.2.2))) =
      retainedPayload (List.finRange n) support marks M
        (fun a => (encodedProfit g l Q shift (raw a).1, (raw a).2)) := by
  classical
  funext a
  by_cases ha : RetainedMark (List.finRange n) support marks M a <;> simp [retainedPayload, ha]

variable {support : Fin n → List V} {M : Nat} {σ : Rat}
variable (g l Q : Nat)

def decodeInCode (k : Kernel support M ((2 : Rat) ^ l) σ C p)
    (shift : Int) (t : Fin p.times) (a : Fin n) (view : RadiusView (Fin n) (CodedPayload p)) : Prop :=
  combinedGroupCandidate (fun x => groupCode g l shift x.2.1)
    (fun _ b v => k.decode t b (v.mapData (fromMarkAndCode p M l Q) p.radius)) p.radius a view

def decodeInReal (k : Kernel support M ((2 : Rat) ^ l) σ C p)
    (shift : Int) (t : Fin p.times) (a : Fin n) (view : RadiusView (Fin n) (OuterPayload p)) : Prop :=
  decodeInCode p g l Q k shift t a
    (view.mapData (fun x => (x.1, encodedProfit g l Q shift x.2.1, x.2.2)) (p.radius + 1))

theorem decodeInReal_requires_root (k : Kernel support M ((2 : Rat) ^ l) σ C p)
    (shift : Int) (t : Fin p.times) (a : Fin n) (view : RadiusView (Fin n) (OuterPayload p))
    (h : decodeInReal p g l Q k shift t a view) :
    view.rootData ≠ none := by
  have hr := combinedGroupCandidate_requires_root _ _ _ _ _ h
  intro hn
  apply hr
  cases p.radius <;> cases view <;> simpa [RadiusView.mapData, RadiusView.rootData] using hn

theorem radiusDecision_decodeInReal_iff (k : Kernel support M ((2 : Rat) ^ l) σ C p)
    (shift : Int) (t : Fin p.times) (a : Fin n) (marks : Fin n → Nat)
    (raw : Fin n → Real × p.Seed) :
    radiusDecision (List.finRange n) support marks M raw (p.radius + 1)
      (decodeInReal p g l Q k shift t) a ↔
    radiusDecision (List.finRange n) support marks M
      (fun a => (encodedProfit g l Q shift (raw a).1, (raw a).2)) (p.radius + 1)
      (decodeInCode p g l Q k shift t) a := by
  unfold radiusDecision decodeInReal
  rw [mapData_radiusView, recode_retainedPayload]

theorem viewData_eq_filter_recode (hM : 0 < M) (hSupport : ∀ a, support a ≠ [])
    (shift j : Int) (marks : Fin n → Nat) (codes : Fin n → ProfitCode) (seed : Fin n → p.Seed) :
    (fun a =>
      ((retainedPayload (List.finRange n) support marks M (fun a => (codes a, seed a)) a).filter
        (fun x => decide (groupCode g l shift x.2.1 = some j))).map (fromMarkAndCode p M l Q)) =
    viewData p (intervalInput support hM hSupport g l Q shift marks codes j) seed := by
  classical
  funext a
  unfold viewData
  rw [show (intervalInput support hM hSupport g l Q shift marks codes j).live =
    shiftLive support M g l shift marks codes j from rfl]
  by_cases ha : RetainedMark (List.finRange n) support marks M a <;>
    by_cases hj : groupCode g l shift (codes a) = some j <;>
      simp [retainedPayload, ha, hj, Option.filter, fromMarkAndCode, mem_shiftLive_iff,
        intervalInput, weightRat]

/-- The charged candidates have at most `r*M` possible conflicting lower
members, since retained marks are positive and all vertex loads are capped. -/
theorem retained_conflict_count (support : Fin n → List V) (marks : Fin n → Nat) (M r : Nat)
    (S : Finset (Fin n)) (hS : ∀ a ∈ S, RetainedMark (List.finRange n) support marks M a)
    {b : Fin n} (hb : b ∈ S) (hRank : (support b).length ≤ r) :
    (open Classical in S.filter (fun a => Meets support a b)).card ≤ r * M := by
  classical
  let T (v : V) := S.filter (fun a => v ∈ support a)
  have hSub : S.filter (fun a => Meets support a b) ⊆ (support b).toFinset.biUnion T := by
    intro a ha
    obtain ⟨ha, v, hav, hbv⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hbv, Finset.mem_filter.mpr ⟨ha, hav⟩⟩
  have hCap (v : V) (hv : v ∈ (support b).toFinset) : (T v).card ≤ M := by
    have hPos : ∀ a ∈ T v, 1 ≤ marks a := fun a ha => (hS a (Finset.mem_filter.mp ha).1).1
    calc
      (T v).card = ∑ _a ∈ T v, 1 := by simp
      _ ≤ ∑ a ∈ T v, marks a := Finset.sum_le_sum hPos
      _ ≤ ∑ a ∈ incident support v, marks a :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => (mem_incident support v a).mpr (Finset.mem_filter.mp ha).2) (fun _ _ _ => Nat.zero_le _)
      _ ≤ M := by rw [← vertexMarks_eq_sum]; exact (hS b hb).2 v (List.mem_toFinset.mp hv)
  calc
    _ ≤ ((support b).toFinset.biUnion T).card := Finset.card_le_card hSub
    _ ≤ (support b).toFinset.card * M := Finset.card_biUnion_le_card_mul _ _ _ hCap
    _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans hRank)

end

end AlonKimAnalysis.MarkedIntervalInput
