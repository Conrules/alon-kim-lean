import AlonKimAnalysis.MarkedIntervalInput
import AlonKimAnalysis.IntervalCandidates

/-!
# The marked sampler is a fixed local decoder

The implementation reads a view for each potential candidate in its own
interval. The same decoder works for every array of marks and profit codes.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.MarkedIntervalDecoder

open AlonKim LocalSelection
open BoundedProfitInterface ProfitDiscretization MarkedIntervalInput IntervalSampling
open AlonKim.Analysis.Poisson

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]
variable {support : Fin n → List V} {M : Nat} (hM : 0 < M)
variable (hSupport : ∀ a, support a ≠ []) {σ C : Rat}
variable (p : Params C) (g l Q : Nat)
variable (k : Kernel support M ((2 : Rat) ^ l) σ C p)
variable (shift : Int) (t : Fin p.times) (marks : Fin n → Nat) (codes : Fin n → ProfitCode)

def codeIndex (a : Fin n) : Int := interval g l shift (codes a).1

def pickInterval (j : Int) (seed : Fin n → p.Seed) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun a =>
    chosen p (intervalInput support hM hSupport g l Q shift marks codes j) k.decode t seed a)

theorem mem_pickInterval_iff (j : Int) (seed : Fin n → p.Seed) (a : Fin n) :
    a ∈ pickInterval hM hSupport p g l Q k shift t marks codes j seed ↔
    chosen p (intervalInput support hM hSupport g l Q shift marks codes j) k.decode t seed a := by
  simp [pickInterval]

def candidates (seed : Fin n → p.Seed) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun a =>
    a ∈ pickInterval hM hSupport p g l Q k shift t marks codes (codeIndex g l shift codes a) seed)

theorem mem_candidates_iff (seed : Fin n → p.Seed) (a : Fin n) :
    a ∈ candidates hM hSupport p g l Q k shift t marks codes seed ↔
    chosen p (intervalInput support hM hSupport g l Q shift marks codes
      (codeIndex g l shift codes a)) k.decode t seed a := by
  simp [candidates, mem_pickInterval_iff]

theorem pickInterval_subset (j : Int) (seed : Fin n → p.Seed) :
    pickInterval hM hSupport p g l Q k shift t marks codes j seed ⊆
      shiftLive support M g l shift marks codes j := by
  intro a ha
  exact chosen_mem_live k _ ((mem_pickInterval_iff hM hSupport p g l Q k shift t marks codes j seed a).mp ha)

theorem candidates_retained {seed : Fin n → p.Seed} {a : Fin n}
    (ha : a ∈ candidates hM hSupport p g l Q k shift t marks codes seed) :
    RetainedMark (List.finRange n) support marks M a ∧
    groupCode g l shift (codes a) = some (codeIndex g l shift codes a) := by
  have hc := (mem_candidates_iff hM hSupport p g l Q k shift t marks codes seed a).mp ha
  exact (mem_shiftLive_iff support M g l shift marks codes _ _).mp (chosen_mem_live k _ hc)

def merged (seed : Fin n → p.Seed) : Finset (Fin n) :=
  DyadicCombination.combined (Meets support) (codeIndex g l shift codes)
    (candidates hM hSupport p g l Q k shift t marks codes seed)

theorem merged_matching (seed : Fin n → p.Seed) :
    IsMatching support (· ∈ merged hM hSupport p g l Q k shift t marks codes seed) := by
  have hm := DyadicCombination.combined_matching (Meets support) (fun _ _ => meets_symm)
    (codeIndex g l shift codes)
    (candidates hM hSupport p g l Q k shift t marks codes seed) (fun a ha b hb hne hi => ?_)
  · exact fun a b ha hb hne => hm a ha b hb hne
  · rw [mem_candidates_iff] at ha hb
    rw [hi] at ha
    exact k.matching _ t seed ha hb hne

theorem groupCandidate_radiusView_iff (seed : Fin n → p.Seed) (a : Fin n) :
    let data := retainedPayload (List.finRange n) support marks M (fun a => (codes a, seed a))
    groupCandidate (fun x => groupCode g l shift x.2.1)
      (fun _ b v => k.decode t b (v.mapData (fromMarkAndCode p M l Q) p.radius)) p.radius a
      (radiusView (List.finRange n) (Meets support) data p.radius a) ↔
    a ∈ candidates hM hSupport p g l Q k shift t marks codes seed := by
  let data := retainedPayload (List.finRange n) support marks M (fun a => (codes a, seed a))
  let view := radiusView (List.finRange n) (Meets support) data p.radius a
  have hChoice (j : Int) :
      k.decode t a ((view.filterData (fun x => decide (groupCode g l shift x.2.1 = some j))
        p.radius).mapData (fromMarkAndCode p M l Q) p.radius) ↔
      chosen p (intervalInput support hM hSupport g l Q shift marks codes j) k.decode t seed a := by
    dsimp only [view, data]
    rw [filterData_radiusView, mapData_radiusView,
      viewData_eq_filter_recode p g l Q hM hSupport shift j marks codes seed]
    rfl
  change groupCandidate _ _ _ _ view ↔ _
  rw [groupCandidate, mem_candidates_iff]
  constructor
  · intro ⟨j, _, hpick⟩
    have hc := (hChoice j).mp hpick
    have hlo := (mem_shiftLive_iff support M g l shift marks codes j a).mp (chosen_mem_live k _ hc)
    have hj := ((groupCode_eq_some g l shift (codes a) j).mp hlo.2).2
    change codeIndex g l shift codes a = j at hj
    rwa [hj]
  · intro hc
    let j := codeIndex g l shift codes a
    have hlo := (mem_shiftLive_iff support M g l shift marks codes j a).mp (chosen_mem_live k _ hc)
    refine ⟨j, ?_, (hChoice j).mpr hc⟩
    dsimp only [view, data]
    rw [radiusView_rootData]
    simp [retainedPayload, hlo.1, hlo.2]

theorem radiusDecision_decodeInCode_iff (seed : Fin n → p.Seed) (a : Fin n) :
    radiusDecision (List.finRange n) support marks M (fun a => (codes a, seed a)) (p.radius + 1)
      (decodeInCode p g l Q k shift t) a ↔
    a ∈ merged hM hSupport p g l Q k shift t marks codes seed := by
  let data := retainedPayload (List.finRange n) support marks M (fun a => (codes a, seed a))
  let chosenUnion := candidates hM hSupport p g l Q k shift t marks codes seed
  let group := fun x : CodedPayload p => groupCode g l shift x.2.1
  let idx := codeIndex g l shift codes
  have hgroup (a : Fin n) (ha : a ∈ chosenUnion) :
      (data a).bind group = some (idx a) := by
    have hr := candidates_retained hM hSupport p g l Q k shift t marks codes ha
    simp [data, group, idx, retainedPayload, hr.1, hr.2]
  have hHigher (a b : Fin n) (ha : a ∈ chosenUnion) (hb : b ∈ chosenUnion) :
      higherGroup group (radiusView (List.finRange n) (Meets support) data p.radius a)
        (radiusView (List.finRange n) (Meets support) data p.radius b) ↔ idx a < idx b := by
    simp [higherGroup, hgroup a ha, hgroup b hb]
  have hMerge := combinedGroupCandidate_radiusView (List.finRange n) (Meets support) data group
    (fun _ b v => k.decode t b (v.mapData (fromMarkAndCode p M l Q) p.radius)) p.radius a
  dsimp only at hMerge
  have hCand (b : Fin n) : groupCandidate group
      (fun _ b v => k.decode t b (v.mapData (fromMarkAndCode p M l Q) p.radius)) p.radius b
      (radiusView (List.finRange n) (Meets support) data p.radius b) ↔ b ∈ chosenUnion :=
    groupCandidate_radiusView_iff hM hSupport p g l Q k shift t marks codes seed b
  unfold radiusDecision decodeInCode merged
  rw [hMerge, DyadicCombination.mem_combined_iff]
  rw [hCand a]
  constructor
  · intro ⟨ha, hNo⟩
    exact ⟨ha, fun ⟨b, hb, hlt, hc⟩ =>
      hNo ⟨b, List.mem_finRange _, hc, (hHigher a b ha hb).mpr hlt, (hCand b).mpr hb⟩⟩
  · intro ⟨ha, hNo⟩
    exact ⟨ha, fun ⟨b, _, hc, hlt, hb⟩ =>
      hNo ⟨b, (hCand b).mp hb, (hHigher a b ha ((hCand b).mp hb)).mp hlt, hc⟩⟩

theorem merged_measurable :
    letI : MeasurableSpace p.Seed := p.space
    ∀ a, MeasurableSet (memberEvent (merged hM hSupport p g l Q k shift t marks codes) a) := by
  let : MeasurableSpace p.Seed := p.space
  intro a
  apply measurableSet_memberEvent_combined
  intro b
  simp only [memberEvent, mem_candidates_iff]
  exact k.events_measurable _ t b

end

end AlonKimAnalysis.MarkedIntervalDecoder
