import AlonKimAnalysis.MarkedIntervalDecoder

/-!
# Section 3.3 with both the profits and marks fixed

Measurability follows by conditioning on the countable profit encodings
and marks. The bounded-profit kernels give the cap and the first loss
factor, and the dyadic restriction and merge supply the two others.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.MarkedIntervalBounds

open AlonKim LocalSelection
open BoundedProfitInterface ProfitDiscretization ProfitExpectation ProfitPerturbation
open MarkedIntervalInput MarkedIntervalDecoder IntervalSampling
open AlonKim.Analysis.Poisson

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]
variable {support : Fin n → List V} {M : Nat} (hM : 0 < M)
variable (hSupport : ∀ a, support a ≠ []) {σ C : Rat}
variable (p : Params C) (g l Q : Nat)
variable (k : Kernel support M ((2 : Rat) ^ l) σ C p)

abbrev Index (p : Params C) (g l : Nat) := Fin (g + l) × Fin p.times

abbrev Later (p : Params C) (n : Nat) := (Fin n → Nat) × (Fin n → p.Seed)

def event (d : Index p g l) (a : Fin n) : Set ((Fin n → ℝ) × Later p n) :=
  {data | radiusDecision (List.finRange n) support data.2.1 M
    (fun b => (data.1 b, data.2.2 b)) (p.radius + 1) (decodeInReal p g l Q k d.1.val d.2) a}

private def codedEvent (d : Index p g l) (a : Fin n) : Set ((Fin n → ProfitCode) × Later p n) :=
  {data | radiusDecision (List.finRange n) support data.2.1 M
    (fun b => (data.1 b, data.2.2 b)) (p.radius + 1) (decodeInCode p g l Q k d.1.val d.2) a}

theorem event_iff_merged (d : Index p g l) (a : Fin n) (y : Fin n → ℝ)
    (marks : Fin n → Nat) (seed : Fin n → p.Seed) :
    (y, marks, seed) ∈ event p g l Q k d a ↔
      a ∈ merged hM hSupport p g l Q k d.1.val d.2 marks
        (fun b => encodedProfit g l Q d.1.val (y b)) seed :=
  (radiusDecision_decodeInReal_iff p g l Q k d.1.val d.2 a marks (fun b => (y b, seed b))).trans
    (radiusDecision_decodeInCode_iff hM hSupport p g l Q k d.1.val d.2 marks _ seed a)

include hM hSupport in
theorem event_measurable :
    letI : MeasurableSpace p.Seed := p.space
    ∀ d a, MeasurableSet (event p g l Q k d a) := by
  let : MeasurableSpace p.Seed := p.space
  intro d a
  have hCoded (code : Fin n → ProfitCode) :
      MeasurableSet (Prod.mk code ⁻¹' codedEvent p g l Q k d a) := by
    apply measurableSet_of_countableSections
    intro marks
    have he : Prod.mk marks ⁻¹' (Prod.mk code ⁻¹' codedEvent p g l Q k d a) =
        memberEvent (merged hM hSupport p g l Q k d.1.val d.2 marks code) a := by
      ext seed
      exact radiusDecision_decodeInCode_iff hM hSupport p g l Q k d.1.val d.2 marks code seed a
    rw [he]
    exact merged_measurable hM hSupport p g l Q k d.1.val d.2 marks code a
  have hEventEq : event p g l Q k d a =
      (fun data : (Fin n → ℝ) × Later p n =>
        (fun b => encodedProfit g l Q d.1.val (data.1 b), data.2)) ⁻¹' codedEvent p g l Q k d a := by
    ext data
    exact radiusDecision_decodeInReal_iff p g l Q k d.1.val d.2 a data.2.1
      (fun b => (data.1 b, data.2.2 b))
  rw [hEventEq]
  exact measurableSet_decodedEvent g l Q d.1.val _ hCoded

include hM in
omit [DecidableEq V] in
private theorem live_eq_members (y : Fin n → ℝ) (d : Fin (g + l))
    (marks : Fin n → Nat) (j : Int) :
    shiftLive support M g l d.val marks (fun a => encodedProfit g l Q d.val (y a)) j =
      IntervalCandidates.members g l d y (fun a => (weightRat support M marks a : ℝ)) j := by
  ext a
  rw [mem_shiftLive_iff, IntervalCandidates.mem_members_iff, groupCode_eq_some]
  simp only [encodedProfit, IntervalCandidates.intervalOf, Rat.cast_pos, weightRat_pos_iff support hM]
  tauto

include hM hSupport in
theorem conditioned_bounds {r : Nat} (hRank : ∀ a, (support a).length ≤ r) (hl : 0 < l)
    (hQ : 0 < Q) {δ : ℝ} (hδ : δ ≤ 1) (hGrid : 1 / (Q : ℝ) ≤ δ / 2)
    (hσ : (σ : ℝ) = δ / 2) (hC : 0 < (C : ℝ))
    (hGap : (r * M : Nat) * (2 : ℝ) ^ (-(g : Int)) ≤ δ)
    (hShift : (g : ℝ) / ((g : ℝ) + l) ≤ δ)
    (y : Fin n → ℝ) (hy : y ∈ positiveOrthant (Fin n)) (marks : Fin n → Nat) :
    letI : MeasurableSpace p.Seed := p.space
    let ν := Measure.pi (fun _ : Fin n => p.law)
    let w (a : Fin n) := (weightRat support M marks a : ℝ)
    (∀ d a, afterFixingMark ν (event p g l Q k d a) y marks ≤ w a / (p.capDenom : ℝ)) ∧
    ((1 - δ) ^ (3 : Nat) / (C : ℝ)) * (∑ a, y a * w a) ≤
      ∑ a, y a * uniformAverage (fun d => afterFixingMark ν (event p g l Q k d a) y marks) := by
  let : MeasurableSpace p.Seed := p.space
  have : IsProbabilityMeasure p.law := p.probability
  let ν := Measure.pi (fun _ : Fin n => p.law)
  let w (a : Fin n) := (weightRat support M marks a : ℝ)
  have hw (a : Fin n) : 0 ≤ w a := Rat.cast_nonneg.mpr (weightRat_nonneg support M marks a)
  have hDenom : 0 < (p.capDenom : ℝ) := hC.trans (Rat.cast_lt.mpr p.capDenom_gt)
  let code (d : Fin (g + l)) (a : Fin n) := encodedProfit g l Q d.val (y a)
  let picks (d : Fin (g + l)) (j : Int) (t : Fin p.times) :=
    pickInterval hM hSupport p g l Q k d.val t marks (code d) j
  let cand (d : Index p g l) := candidates hM hSupport p g l Q k d.1.val d.2 marks (code d.1)
  have hEq (d : Fin (g + l)) (j : Int) :
      shiftLive support M g l d.val marks (code d) j = IntervalCandidates.members g l d y w j :=
    live_eq_members hM g l Q y d marks j
  have hPick (d : Fin (g + l)) (j : Int) (t : Fin p.times) (seed : Fin n → p.Seed) :
      picks d j t seed ⊆ IntervalCandidates.members g l d y w j := by
    rw [← hEq]
    exact pickInterval_subset hM hSupport p g l Q k d.val t marks (code d) j seed
  have hPickEvent (d : Fin (g + l)) (j : Int) (t : Fin p.times) (a : Fin n) :
      memberEvent (picks d j t) a =
        {seed | chosen p (intervalInput support hM hSupport g l Q d.val marks (code d) j)
          k.decode t seed a} := by
    ext seed
    exact mem_pickInterval_iff hM hSupport p g l Q k d.val t marks (code d) j seed a
  have hCandEvent (d : Index p g l) (a : Fin n) :
      memberEvent (cand d) a = memberEvent (picks d.1 (codeIndex g l d.1.val (code d.1) a) d.2) a := by
    ext seed
    simp [cand, picks, memberEvent, mem_candidates_iff, mem_pickInterval_iff]
  have hMeas (d : Index p g l) (a : Fin n) : MeasurableSet (memberEvent (cand d) a) := by
    rw [hCandEvent, hPickEvent]
    exact k.events_measurable _ d.2 a
  have hRet (d : Index p g l) (seed : Fin n → p.Seed) (a : Fin n) (ha : a ∈ cand d seed) :
      retained g l d.1.val (dyadicLevel (y a)) :=
    ((groupCode_eq_some ..).mp (candidates_retained hM hSupport p g l Q k d.1.val d.2 marks (code d.1) ha).2).1
  have hB (d : Index p g l) (seed : Fin n → p.Seed) (b : Fin n) (hb : b ∈ cand d seed) :
      (open Classical in (cand d seed).filter (fun a =>
        interval g l d.1.val (dyadicLevel (y a)) < interval g l d.1.val (dyadicLevel (y b)) ∧
          Meets support a b)).card ≤ r * M := by
    classical
    calc
      _ ≤ ((cand d seed).filter (fun a => Meets support a b)).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨haC, _, hm⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haC, hm⟩
      _ ≤ _ := retained_conflict_count support marks M r (cand d seed)
        (fun a ha => (candidates_retained hM hSupport p g l Q k d.1.val d.2 marks (code d.1) ha).1)
        hb (hRank b)
  have hCap (d : Index p g l) (a : Fin n) :
      ν.real (memberEvent (cand d) a) ≤ w a / (p.capDenom : ℝ) := by
    let j := codeIndex g l d.1.val (code d.1) a
    let D := intervalInput support hM hSupport g l Q d.1.val marks (code d.1) j
    rw [hCandEvent, hPickEvent]
    change ν.real {seed | chosen p D k.decode d.2 seed a} ≤ _
    by_cases hLive : a ∈ D.live
    · exact k.cap D d.2 a hLive
    · have he : {seed | chosen p D k.decode d.2 seed a} = ∅ := by
        ext seed
        exact iff_false_intro (fun hs => hLive (chosen_mem_live k D hs))
      rw [he, measureReal_empty]
      exact div_nonneg (hw a) hDenom.le
  have hProfit (d : Fin (g + l)) : ((1 - δ) / (C : ℝ)) * retainedValue g l d y w ≤
      ∑ a, y a * uniformAverage (fun t => ν.real (memberEvent (cand (d, t)) a)) := by
    have hCand (t : Fin p.times) (seed : Fin n → p.Seed) :
        IntervalCandidates.indexedCandidates g l d y (picks d) t seed = cand (d, t) seed := by
      ext a
      exact (IntervalCandidates.mem_candidateUnion_iff g l d y w _ (fun j => hPick d j t seed) a).trans
        ((mem_pickInterval_iff hM hSupport p g l Q k d.val t marks (code d) _ seed a).trans
          (mem_candidates_iff hM hSupport p g l Q k d.val t marks (code d) seed a).symm)
    have hCandFun (t : Fin p.times) :
        IntervalCandidates.indexedCandidates g l d y (picks d) t = cand (d, t) :=
      funext (hCand t)
    have hp := IntervalCandidates.averaged_candidate_profit g l d y w ν hy hw hl hC hδ hQ hGrid
      (picks d) (hPick d)
    simp only [hCandFun] at hp
    apply hp
    intro j
    let D := intervalInput support hM hSupport g l Q d.val marks (code d) j
    have hm : D.live = IntervalCandidates.members g l d y w j := hEq d j
    have hProfitAt (a : Fin n) (ha : a ∈ D.live) :
        D.profit a = quantizedProfit Q (scaledProfit g l d.val (y a)) :=
      codeProfit_eq_quantized g l Q hl hQ d.val (hy a)
        ((groupCode_eq_some ..).mp ((mem_shiftLive_iff support M g l d.val marks (code d) j a).mp ha).2).1
    have hprof := k.averaged_profit D
    simp only [hσ] at hprof
    rw [← hm]
    simp only [uniformAverage, Fintype.card_fin, hPickEvent]
    have hSum (f : Fin n → ℝ) :
        (∑ a ∈ D.live, (D.profit a : ℝ) * f a) =
          ∑ a ∈ D.live, (quantizedProfit Q (scaledProfit g l d.val (y a)) : ℝ) * f a :=
      Finset.sum_congr rfl (fun a ha => by rw [hProfitAt a ha])
    rw [hSum, hSum] at hprof
    exact hprof
  have hDone := bounds_after_merging g l ν (Meets support) y w hy hw hl cand hMeas hRet hC hδ
    hGap hShift hB hCap hProfit
  have hMerged (d : Index p g l) (a : Fin n) :
      afterFixingMark ν (event p g l Q k d a) y marks =
        ν.real (memberEvent (mergedSamples g l (Meets support) y cand d) a) := by
    unfold afterFixingMark sectionProbability
    congr 1
    ext seed
    exact event_iff_merged hM hSupport p g l Q k d a y marks seed
  change (∀ d a, afterFixingMark ν (event p g l Q k d a) y marks ≤ w a / (p.capDenom : ℝ)) ∧
    ((1 - δ) ^ (3 : Nat) / (C : ℝ)) * (∑ a, y a * w a) ≤
      ∑ a, y a * uniformAverage (fun d => afterFixingMark ν (event p g l Q k d a) y marks)
  simpa only [hMerged] using
    (show (∀ d a, ν.real (memberEvent (mergedSamples g l (Meets support) y cand d) a) ≤
          w a / (p.capDenom : ℝ)) ∧
        ((1 - δ) ^ (3 : Nat) / (C : ℝ)) * (∑ a, y a * w a) ≤
          ∑ a, y a * uniformAverage (fun d =>
            ν.real (memberEvent (mergedSamples g l (Meets support) y cand d) a)) from
      ⟨hDone.2.1, hDone.2.2⟩)

end

end AlonKimAnalysis.MarkedIntervalBounds
