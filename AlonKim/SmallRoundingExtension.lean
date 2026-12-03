import AlonKim.FiniteSamplingBridge
import AlonKim.MaskedRadiusView

/-! Apply the old rounding only to members of size at most `r`.
Large members receive a deterministic inactive input in the old round. -/

namespace AlonKim.Reduction

open LocalSelection
open ProductLaw (Configuration product value)
open MaskedProduct

variable {m r P M R : Nat} {V : Type} {intensity eta C : Rat}

namespace FiniteOldRounds

/-- A retained-graph sampler never selects a member without root data.
The inactive input lets the same decoder be used for an independently
inserted family of large members. -/
structure RetainedInput {support : Fin m → List V} {v : Fin m → Rat}
    (S : FiniteOldRounds support v r P M R intensity eta C) where
  inactive : S.Input
  noMark : S.mark inactive = 0
  needsRoot : ∀ d a view, S.decode d a view → view.rootData ≠ none

section Extend

variable (mask : Mask m) (support : Fin m → List V) (v : Fin m → Rat)
variable (S : FiniteOldRounds (support ∘ mask.embed) (v ∘ mask.embed) r P M R intensity eta C)
variable (hS : RetainedInput S)

private def extendedMark (x : Option S.Input) : Nat := x.elim 0 S.mark

private def extendedRaw (x : Option S.Input) : S.Payload := S.raw (x.getD hS.inactive)

private theorem mark_getD (x : Option S.Input) :
    S.mark (x.getD hS.inactive) = extendedMark mask support v S x := by
  cases x with
  | none => exact hS.noMark
  | some x => rfl

private def extendedDecode (d : Fin P) (a : Fin m) (view : RadiusView (Fin m) (Nat × S.Payload)) : Prop :=
  ∃ b, mask.project a = some b ∧ view.rootData ≠ none ∧ S.decode d b (mask.trimView R view)

private noncomputable def reconstruct (input : Fin m → Option S.Input) (i : Fin mask.count) : S.Input :=
  open Classical in if RetainedMark (List.finRange m) support
    (extendedMark mask support v S ∘ input) M (mask.embed i) then
      (input (mask.embed i)).getD hS.inactive
    else hS.inactive

private theorem reconstruct_marks_le (input : Fin m → Option S.Input) (i : Fin mask.count) :
    S.mark (reconstruct mask support v S hS input i) ≤ extendedMark mask support v S (input (mask.embed i)) := by
  unfold reconstruct
  split
  · exact Nat.le_of_eq (mark_getD mask support v S hS _)
  · rw [hS.noMark]; exact Nat.zero_le _

private theorem reconstructed_payload (input : Fin m → Option S.Input) :
    retainedPayload (List.finRange mask.count) (support ∘ mask.embed)
      (S.mark ∘ reconstruct mask support v S hS input) M (S.raw ∘ reconstruct mask support v S hS input) =
    retainedPayload (List.finRange m) support (extendedMark mask support v S ∘ input) M
      (extendedRaw mask support v S hS ∘ input) ∘ mask.embed := by
  classical
  funext i
  let G := extendedMark mask support v S ∘ input
  let update := reconstruct mask support v S hS input
  change retainedPayload (List.finRange mask.count) (support ∘ mask.embed)
    (S.mark ∘ update) M (S.raw ∘ update) i =
    retainedPayload (List.finRange m) support G M (extendedRaw mask support v S hS ∘ input) (mask.embed i)
  by_cases h : RetainedMark (List.finRange m) support G M (mask.embed i)
  · have he : update i = (input (mask.embed i)).getD hS.inactive := if_pos h
    have hm : S.mark (update i) = G (mask.embed i) := he ▸ mark_getD mask support v S hS _
    have hg : RetainedMark (List.finRange mask.count) (support ∘ mask.embed) (S.mark ∘ update) M i := by
      refine ⟨(show 0 < S.mark (update i) from hm.symm ▸ h.1), ?_⟩
      intro x hx
      exact Nat.le_trans (mask.vertexMarks_le support G (S.mark ∘ update)
        (reconstruct_marks_le mask support v S hS input) x) (h.2 x hx)
    simp only [retainedPayload, if_pos h, if_pos hg, Function.comp_apply, he, extendedRaw]
    exact congrArg (fun p => some (p, S.raw ((input (mask.embed i)).getD hS.inactive)))
      (mark_getD mask support v S hS _)
  · have he : update i = hS.inactive := if_neg h
    have hg : ¬ RetainedMark (List.finRange mask.count) (support ∘ mask.embed) (S.mark ∘ update) M i := by
      intro k
      have hp := k.1
      change 0 < S.mark (update i) at hp
      rw [he, hS.noMark] at hp
      exact (Nat.lt_irrefl _ hp)
    simp only [retainedPayload, if_neg h, if_neg hg]

private theorem inserted_payload (input : Configuration S.Input mask.count) :
    retainedPayload (List.finRange mask.count) (support ∘ mask.embed)
      (S.mark ∘ value input) M (S.raw ∘ value input) =
    retainedPayload (List.finRange m) support (extendedMark mask support v S ∘ value (mask.extend input)) M
      (extendedRaw mask support v S hS ∘ value (mask.extend input)) ∘ mask.embed := by
  classical
  funext i
  let G := extendedMark mask support v S ∘ value (mask.extend input)
  let L := S.mark ∘ value input
  have hm (a : Fin mask.count) : L a = G (mask.embed a) := by
    dsimp only [L, G, Function.comp_apply]
    rw [mask.value_extend, mask.project_embed]
    rfl
  have hz (a : Fin m) (ha : mask.test a = false) : G a = 0 := by
    have hp : mask.project a = none := by
      cases he : mask.project a with
      | none => rfl
      | some b => simp [Mask.test, he] at ha
    dsimp only [G, Function.comp_apply]
    rw [mask.value_extend, hp]
    rfl
  have hr : RetainedMark (List.finRange mask.count) (support ∘ mask.embed) L M i ↔
      RetainedMark (List.finRange m) support G M (mask.embed i) := by
    unfold RetainedMark
    rw [hm]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · intro h x hx
      exact mask.vertexMarks_eq support G L hm hz x ▸ h x hx
    · intro h x hx
      exact (mask.vertexMarks_eq support G L hm hz x).symm ▸ h x hx
  change retainedPayload (List.finRange mask.count) (support ∘ mask.embed) L M (S.raw ∘ value input) i =
    retainedPayload (List.finRange m) support G M
      (extendedRaw mask support v S hS ∘ value (mask.extend input)) (mask.embed i)
  by_cases h : RetainedMark (List.finRange mask.count) (support ∘ mask.embed) L M i
  · simp only [retainedPayload, if_pos h, if_pos (hr.mp h), hm, Function.comp_apply,
      mask.value_extend, mask.project_embed, Option.map_some]
    rfl
  · simp only [retainedPayload, if_neg h, if_neg (fun hh => h (hr.mpr hh))]

private theorem radiusDecision_restrict (d : Fin P) (input : Fin m → Option S.Input)
    (x : Fin mask.count → S.Input)
    (h : retainedPayload (List.finRange mask.count) (support ∘ mask.embed)
      (S.mark ∘ x) M (S.raw ∘ x) =
      retainedPayload (List.finRange m) support (extendedMark mask support v S ∘ input) M
        (extendedRaw mask support v S hS ∘ input) ∘ mask.embed)
    (i : Fin mask.count) :
    radiusDecision (List.finRange m) support (extendedMark mask support v S ∘ input) M
      (extendedRaw mask support v S hS ∘ input) R (extendedDecode mask support v S d) (mask.embed i) ↔
    radiusDecision (List.finRange mask.count) (support ∘ mask.embed) (S.mark ∘ x) M (S.raw ∘ x) R (S.decode d) i := by
  simp only [radiusDecision, extendedDecode, mask.project_embed, Option.some.injEq, exists_eq_left']
  rw [h]
  let data := retainedPayload (List.finRange m) support (extendedMark mask support v S ∘ input) M
    (extendedRaw mask support v S hS ∘ input)
  have ht : mask.trimView R (radiusView (List.finRange m) (Meets support) data R (mask.embed i)) =
      radiusView (List.finRange mask.count) (Meets (support ∘ mask.embed)) (data ∘ mask.embed) R i :=
    mask.trimView_radiusView (Meets support) data R i
  change (_ ∧ _) ↔ S.decode d i
    (radiusView (List.finRange mask.count) (Meets (support ∘ mask.embed)) (data ∘ mask.embed) R i)
  rw [← ht]
  exact ⟨fun hz => hz.2, fun hz => ⟨by simpa only [Mask.trimView_root] using hS.needsRoot d i _ hz, hz⟩⟩

private theorem old_matching_extended (d : Fin P) (input : Fin m → Option S.Input) :
    IsMatching support (radiusDecision (List.finRange m) support (extendedMark mask support v S ∘ input)
      M (extendedRaw mask support v S hS ∘ input) R (extendedDecode mask support v S d)) := by
  intro a b ha hb hab hmeet
  have h₁ := ha
  have h₂ := hb
  obtain ⟨i, hi, _⟩ := h₁
  obtain ⟨j, hj, _⟩ := h₂
  have hea := mask.embed_of_project hi
  have heb := mask.embed_of_project hj
  subst a
  subst b
  let x := reconstruct mask support v S hS input
  have hv := reconstructed_payload mask support v S hS input
  have hᵢ := (radiusDecision_restrict mask support v S hS d input x hv i).mp ha
  have hⱼ := (radiusDecision_restrict mask support v S hS d input x hv j).mp hb
  exact S.old_matching d x hᵢ hⱼ (fun h => hab (congrArg mask.embed h)) hmeet

private theorem old_probability_extended (d : Fin P) (a : Fin mask.count) :
    (product (mask.laws (S.laws d))).probability (fun o =>
      radiusDecision (List.finRange m) support (extendedMark mask support v S ∘ value o) M
        (extendedRaw mask support v S hS ∘ value o) R (extendedDecode mask support v S d) (mask.embed a)) =
      S.oldMarginal a d := by
  rw [mask.probability_extend]
  have he : (fun o => radiusDecision (List.finRange m) support
      (extendedMark mask support v S ∘ value (mask.extend o)) M
      (extendedRaw mask support v S hS ∘ value (mask.extend o)) R
      (extendedDecode mask support v S d) (mask.embed a)) = (fun o => S.oldEvent d o a) := by
    funext x
    exact propext (radiusDecision_restrict mask support v S hS d (value (mask.extend x))
      (value x) (inserted_payload mask support v S hS x) a)
  rw [he]
  rfl

set_option maxHeartbeats 900000 in
/-- Old rounding on the small labels extends to the full partition.
The resulting law is inactive on every label omitted by the mask. -/
noncomputable def extendToLarger (hIntensity : 0 ≤ intensity) (hv : ∀ a, 0 ≤ v a)
    (hMask : ∀ a, mask.test a = true ↔ (support a).length ≤ r) :
    FiniteOldRounds support v r P M R intensity eta C where
  Input := Option S.Input
  Payload := S.Payload
  laws := fun d => mask.laws (S.laws d)
  mark := extendedMark mask support v S
  raw := extendedRaw mask support v S hS
  decode := extendedDecode mask support v S
  old_matching := old_matching_extended mask support v S hS
  mark_activity := by
    intro d a
    rw [mask.laws_apply]
    cases h : mask.project a with
    | none =>
      change (inactiveLaw S.Input).probability (fun x => 0 < extendedMark mask support v S x) ≤ _
      classical
      have hzz : (inactiveLaw S.Input).probability (fun x => 0 < extendedMark mask support v S x) = 0 := by
        have hf := (inactiveLaw S.Input).expectation_indicator
          (fun x => 0 < extendedMark mask support v S x) 1
        rw [Rat.one_mul] at hf
        rw [← hf, expect_inactiveLaw]
        simp [extendedMark]
      rw [hzz]
      exact Rat.mul_nonneg hIntensity (hv a)
    | some b =>
      have he := mask.embed_of_project h
      subst a
      change (optionLaw (S.laws d b)).probability (fun x => 0 < extendedMark mask support v S x) ≤ _
      classical
      have hp : (optionLaw (S.laws d b)).probability (fun x => 0 < extendedMark mask support v S x) =
          (S.laws d b).probability (fun x => 0 < S.mark x) := by
        have hf := (optionLaw (S.laws d b)).expectation_indicator
          (fun x => 0 < extendedMark mask support v S x) 1
        rw [Rat.one_mul] at hf
        rw [← hf, expect_optionLaw]
        exact ((S.laws d b).expectation_indicator (fun x => 0 < S.mark x) 1).trans (Rat.one_mul _)
      rw [hp]
      exact S.mark_activity d b
  small_cap := by
    intro a ha d
    have htest := (hMask a).mpr ha
    cases h : mask.project a with
    | none => simp [Mask.test, h] at htest
    | some b =>
      have he := mask.embed_of_project h
      subst a
      rw [old_probability_extended mask support v S hS]
      exact S.small_cap b ha d
  averaged := by
    intro a ha
    have htest := (hMask a).mpr ha
    cases h : mask.project a with
    | none => simp [Mask.test, h] at htest
    | some b =>
      have he := mask.embed_of_project h
      subst a
      refine Rat.le_trans (S.averaged b ha) ?_
      have heq := ratSum_congr (items := List.finRange P)
        (fun d _ => (old_probability_extended mask support v S hS d b).symm)
      exact heq ▸ Rat.le_refl

end Extend

end FiniteOldRounds

/-- Uniform finite Prop. 3.2 input restricted to its original rank bound. -/
def FiniteSmallRoundingFor (r : Nat) : Prop :=
  ∀ theta : Rat, 0 < theta → theta < 1 / 4 →
    ∃ P M R : Nat, 0 < P ∧ ∃ intensity : Rat, 0 ≤ intensity ∧
      ∀ {m : Nat} {V : Type} [DecidableEq V] (support : Fin m → List V) (v : Fin m → Rat),
        (∀ a, support a ≠ []) → (∀ a, (support a).Nodup) → (∀ a, (support a).length ≤ r) →
        (∀ a, 0 < v a) →
        (∀ x, ratSum (List.finRange m) (fun a => if x ∈ support a then v a else 0) ≤ 1) →
        ∃ S : FiniteOldRounds support v r P M R intensity (theta * theta) (coefficient r),
          Nonempty (FiniteOldRounds.RetainedInput S)

theorem finiteLocalRounding_of_smallRounding {r : Nat} (rounding : FiniteSmallRoundingFor r) :
    FiniteLocalRoundingFor r := by
  intro theta hθ hθ₁
  obtain ⟨P, M, R, hP, intensity, hI, small⟩ := rounding theta hθ hθ₁
  refine ⟨P, M, R, hP, intensity, hI, ?_⟩
  intro m V inst support v hne hnod hv hload
  let mask : Mask m := Mask.fromTest (fun a => decide ((support a).length ≤ r))
  have hMask (a : Fin m) : mask.test a = true ↔ (support a).length ≤ r := by
    simp [mask]
  have hrank (a : Fin mask.count) : ((support ∘ mask.embed) a).length ≤ r :=
    (hMask (mask.embed a)).mp (mask.test_embed a)
  have hv₀ (a : Fin m) : 0 ≤ v a := Rat.le_of_lt (hv a)
  obtain ⟨S, ⟨hS⟩⟩ := small (support ∘ mask.embed) (v ∘ mask.embed) (fun a => hne (mask.embed a))
    (fun a => hnod (mask.embed a)) hrank (fun a => hv (mask.embed a))
    (fun x => Rat.le_trans (mask.ratSum_load_le support v hv₀ x) (hload x))
  exact ⟨FiniteOldRounds.extendToLarger mask support v S hS hI hv₀ hMask⟩

/-- The full finite §4–5 sampler follows from finite Prop. 3.2 on its
small labelled family. -/
theorem finiteSampling_of_smallRounding {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k)
    (rounding : FiniteSmallRoundingFor r) : FiniteSamplingFor k r :=
  finiteSampling_of_localRounding hr hrk (finiteLocalRounding_of_smallRounding rounding)

/-- Lemma 1.2 from finite Proposition 3.2 on the small parts. -/
theorem auxiliaryReduction_of_smallRounding {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k)
    (rounding : FiniteSmallRoundingFor r) : AuxiliaryReductionFor k r :=
  auxiliaryReduction_of_finiteSampling hr hrk (finiteSampling_of_smallRounding hr hrk rounding)

/-- The main bound with Kahn's theorem and finite Proposition 3.2
as its explicit mathematical inputs. -/
theorem theoremOneOne_of_smallRounding
    (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k) (hK : SimpleUniformKahn (k + 1))
    (hSampler : 2 ≤ t → FiniteSmallRoundingFor t) : MainFor k t :=
  theoremOneOne_of_finiteSampling k t ht htk hK
    (fun hr => finiteSampling_of_smallRounding hr htk (hSampler hr))

end AlonKim.Reduction
