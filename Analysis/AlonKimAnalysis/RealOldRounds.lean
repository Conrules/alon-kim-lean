import AlonKim.SmallRoundingExtension
import AlonKimAnalysis.FiniteLawMeasure
import AlonKimAnalysis.RealMain

/-! A measurable local rounding rule with strict slack yields the finite
old-round input used in Section 5. -/

open MeasureTheory

namespace AlonKim.Analysis

open AlonKim LocalSelection Reduction

noncomputable section

variable {n P M R : Nat} {V : Type}

/-- The measurable version of the old-round input. The local rule is
tested on the same truncated views as in the finite model. -/
structure RealOldRounds (support : Fin n → List V) (v : Fin n → Rat)
    (r P M R : Nat) (intensity eta C : Rat) where
  Input : Type
  Payload : Type
  space : MeasurableSpace Input
  laws : Fin P → Fin n → @Measure Input space
  probability : ∀ d a, IsProbabilityMeasure (laws d a)
  mark : Input → Nat
  inactive : Input
  inactive_mark_zero : mark inactive = 0
  mark_measurable : @Measurable Input Nat space _ mark
  raw : Input → Payload
  decode : Fin P → Fin n → RadiusView (Fin n) (Nat × Payload) → Prop
  decode_requires_root : ∀ d a view, decode d a view → view.rootData ≠ none
  old_matching : ∀ d inputs,
    IsMatching support (radiusDecision (List.finRange n) support (mark ∘ inputs)
      M (raw ∘ inputs) R (decode d))
  events_measurable : letI : MeasurableSpace Input := space
    ∀ d a, MeasurableSet
      {inputs | radiusDecision (List.finRange n) support (mark ∘ inputs) M (raw ∘ inputs) R (decode d) a}
  mark_activity : ∀ d a, (laws d a).real {x | 0 < mark x} < (intensity : ℝ) * (v a : ℝ)
  small_cap : ∀ d a, (support a).length ≤ r →
    (Measure.pi (laws d)).real
      {inputs | radiusDecision (List.finRange n) support (mark ∘ inputs) M (raw ∘ inputs) R (decode d) a}
      < (v a : ℝ) / (C : ℝ)
  averaged : ∀ a, (support a).length ≤ r →
    (1 - (eta : ℝ)) * (P : ℝ) * ((v a : ℝ) / (C : ℝ)) <
      ∑ d, (Measure.pi (laws d)).real
        {inputs | radiusDecision (List.finRange n) support (mark ∘ inputs) M (raw ∘ inputs) R (decode d) a}

private theorem exists_common_margin {I : Type} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  classical
  by_cases hI : Nonempty I
  · let _ := hI
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ j)⟩
  · exact ⟨1, zero_lt_one, fun i => (hI ⟨i⟩).elim⟩

private theorem cast_ratSum_finRange {n : Nat} (f : Fin n → Rat) :
    (ratSum (List.finRange n) f : ℝ) = ∑ i, (f i : ℝ) := by
  unfold ratSum
  rw [Rat.cast_list_sum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

private theorem finiteLaw_probability_value {Ω : Type} {m : Nat} (L : Fin m → FiniteLaw Ω)
    (a : Fin m) (event : Ω → Prop) :
    (ProductLaw.product L).probability (fun o => event (ProductLaw.value o a)) =
      (L a).probability event := by
  classical
  have h := ProductLaw.expectation_value L a (fun x => if event x then (1 : Rat) else 0)
  simpa only [FiniteLaw.expectation_indicator, Rat.one_mul] using h

/-- No independent-input or radius bound is lost in moving from real
sampling to the rational model. The approximation uses only finitely many
events, and can depend on the deterministic instance. -/
theorem finiteOldRounds_of_realOldRounds {support : Fin n → List V} {v : Fin n → Rat}
    {r : Nat} {intensity eta C : Rat} (hP : 0 < P)
    (S : RealOldRounds support v r P M R intensity eta C) :
    ∃ T : FiniteOldRounds support v r P M R intensity eta C,
      Nonempty (FiniteOldRounds.RetainedInput T) := by
  classical
  let _ : MeasurableSpace S.Input := S.space
  have iProb (d : Fin P) (a : Fin n) : IsProbabilityMeasure (S.laws d a) := S.probability d a
  let active : Set S.Input := {x | 0 < S.mark x}
  have hactive : MeasurableSet active :=
    S.mark_measurable (MeasurableSet.of_discrete : MeasurableSet {j : Nat | 0 < j})
  let event (d : Fin P) (a : Fin n) : Set (Fin n → S.Input) :=
    {w | radiusDecision (List.finRange n) support (S.mark ∘ w) M (S.raw ∘ w) R (S.decode d) a}
  let p (d : Fin P) (a : Fin n) := (Measure.pi (S.laws d)).real (event d a)
  let markGap (d : Fin P) (a : Fin n) :=
    (intensity : ℝ) * (v a : ℝ) - (S.laws d a).real active
  let capGap (d : Fin P) (a : Fin n) :=
    if (support a).length ≤ r then (v a : ℝ) / (C : ℝ) - p d a else 1
  let avgGap (a : Fin n) :=
    if (support a).length ≤ r then
      ((∑ d, p d a) - (1 - (eta : ℝ)) * (P : ℝ) * ((v a : ℝ) / (C : ℝ))) / (P : ℝ)
    else 1
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hmpos (q : Fin P × Fin n) : 0 < markGap q.1 q.2 :=
    sub_pos.mpr (S.mark_activity q.1 q.2)
  have hcpos (q : Fin P × Fin n) : 0 < capGap q.1 q.2 := by
    unfold capGap
    split
    · exact sub_pos.mpr (S.small_cap q.1 q.2 ‹_›)
    · exact zero_lt_one
  have hap (a : Fin n) : 0 < avgGap a := by
    unfold avgGap
    split
    · exact div_pos (sub_pos.mpr (S.averaged a ‹_›)) hPR
    · exact zero_lt_one
  obtain ⟨εm, hm, hem⟩ := exists_common_margin (fun q : Fin P × Fin n => markGap q.1 q.2) hmpos
  obtain ⟨εc, hc, hec⟩ := exists_common_margin (fun q : Fin P × Fin n => capGap q.1 q.2) hcpos
  obtain ⟨εa, ha, hea⟩ := exists_common_margin avgGap hap
  let ε := min εm (min εc εa)
  have hε : 0 < ε := lt_min hm (lt_min hc ha)
  have hεm (d : Fin P) (a : Fin n) : ε ≤ markGap d a := (min_le_left _ _).trans (hem (d, a))
  have hεc (d : Fin P) (a : Fin n) : ε ≤ capGap d a :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (hec (d, a)))
  have hεa (a : Fin n) : ε ≤ avgGap a :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (hea a))
  let tests (d : Fin P) : Fin n ⊕ Fin n → Set (Fin n → S.Input) :=
    Sum.elim (fun a => (Function.eval a) ⁻¹' active) (event d)
  have hTests (d : Fin P) (i : Fin n ⊕ Fin n) : MeasurableSet (tests d i) := by
    cases i with
    | inl a => exact (measurable_pi_apply a) hactive
    | inr a => exact S.events_measurable d a
  have existsLaws (d : Fin P) := exists_finite_product_probability_approx
    (S.laws d) (tests d) (hTests d) hε
  choose L hL using existsLaws
  let q (d : Fin P) (a : Fin n) :=
    ((ProductLaw.product (L d)).probability (fun o => ProductLaw.value o ∈ event d a) : ℝ)
  have happ (d : Fin P) (a : Fin n) : |q d a - p d a| < ε := hL d (Sum.inr a)
  refine ⟨{
    Input := S.Input
    Payload := S.Payload
    laws := L
    mark := S.mark
    raw := S.raw
    decode := S.decode
    old_matching := S.old_matching
    mark_activity := ?_
    small_cap := ?_
    averaged := ?_ }, ⟨⟨S.inactive, S.inactive_mark_zero, S.decode_requires_root⟩⟩⟩
  · intro d a
    have h := hL d (Sum.inl a)
    let eval : (Fin n → S.Input) → S.Input := Function.eval a
    have hPP := measurePreserving_eval (S.laws d) a
    have hMeas : (Measure.pi (S.laws d)).real (tests d (Sum.inl a)) = (S.laws d a).real active := by
      change (Measure.pi (S.laws d)).real (eval ⁻¹' active) = _
      rw [measureReal_def, ← Measure.map_apply hPP.measurable hactive, hPP.map_eq]
      rfl
    rw [hMeas] at h
    change |((ProductLaw.product (L d)).probability
      (fun o => 0 < S.mark (ProductLaw.value o a)) : ℝ) - (S.laws d a).real active| < ε at h
    rw [finiteLaw_probability_value (L d) a (fun x => 0 < S.mark x)] at h
    have hh := (abs_lt.mp h).2
    have hh' := hεm d a
    dsimp [markGap] at hh'
    have hR : (((L d a).probability (fun x => 0 < S.mark x) : Rat) : ℝ)
        ≤ (intensity : ℝ) * (v a : ℝ) := by linarith
    exact_mod_cast hR
  · intro a hsize d
    have hu := (abs_lt.mp (happ d a)).2
    have hcap := hεc d a
    simp only [capGap, if_pos hsize] at hcap
    have hR : q d a ≤ (v a : ℝ) / (C : ℝ) := by linarith
    dsimp [q, event] at hR
    exact_mod_cast hR
  · intro a hsize
    have havg := hεa a
    simp only [avgGap, if_pos hsize] at havg
    have hs := (le_div_iff₀ hPR).mp havg
    have htotal : (∑ d, (p d a - ε)) ≤ ∑ d, q d a := by
      apply Finset.sum_le_sum
      intro d _
      have hl := (abs_lt.mp (happ d a)).1
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at htotal
    have hR : (1 - (eta : ℝ)) * (P : ℝ) * ((v a : ℝ) / (C : ℝ)) ≤ ∑ d, q d a := by
      linarith
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_div,
      cast_ratSum_finRange]
    exact hR

/-- The version of Proposition 3.2 used by the finite developments in
Sections 5 and 6. All parameters are fixed before the input instance. -/
def RealSmallRoundingFor (r : Nat) : Prop :=
  ∀ theta : Rat, 0 < theta → theta < 1 / 4 →
    ∃ P M R : Nat, 0 < P ∧ ∃ intensity : Rat, 0 ≤ intensity ∧
      ∀ {m : Nat} {V : Type} [DecidableEq V] (support : Fin m → List V) (v : Fin m → Rat),
        (∀ a, support a ≠ []) → (∀ a, (support a).Nodup) → (∀ a, (support a).length ≤ r) →
        (∀ a, 0 < v a) →
        (∀ x, ratSum (List.finRange m) (fun a => if x ∈ support a then v a else 0) ≤ 1) →
        Nonempty (RealOldRounds support v r P M R intensity (theta * theta) (Reduction.coefficient r))

theorem finiteSmallRounding_of_realSmallRounding {r : Nat} (h : RealSmallRoundingFor r) :
    Reduction.FiniteSmallRoundingFor r := by
  intro theta hθ hsmall
  obtain ⟨P, M, R, hP, intensity, hI, hRound⟩ := h theta hθ hsmall
  refine ⟨P, M, R, hP, intensity, hI, ?_⟩
  intro n V inst support v hne hn hu hv hload
  obtain ⟨S⟩ := hRound support v hne hn hu hv hload
  exact finiteOldRounds_of_realOldRounds hP S

/-- The real statement of the main theorem follows from real local
sampling on small labelled parts and the literature colouring theorem. -/
theorem theoremOneOne_of_realSmallRounding (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k)
    (hK : SimpleUniformKahnReal (k + 1)) (h : 2 ≤ t → RealSmallRoundingFor t) : MainFor k t :=
  theoremOneOne_of_finiteSampling k t ht htk hK
    (fun hr => finiteSampling_of_smallRounding hr htk (finiteSmallRounding_of_realSmallRounding (h hr)))

end

end AlonKim.Analysis
