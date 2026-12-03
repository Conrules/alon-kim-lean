import AlonKimAnalysis.PeelingKernel
import AlonKimAnalysis.GroupThinningTransport

/-! Relabelling the active family does not change parallel removal,
the collision filter, or the reverse-insertion distribution. -/

noncomputable section

open Set MeasureTheory

namespace AlonKimAnalysis.PeelingKernel

open AlonKim.Peeling AlonKim.PeelingLabels
open AlonKimAnalysis.GroupThinning

variable {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]

omit [DecidableEq A] [DecidableEq B] in
private theorem conflictWeight_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (a : B) :
    conflictWeight support w (F.map e) (e a) = conflictWeight (support ∘ e) (w ∘ e) F a := by
  simp only [conflictWeight, List.map_map]
  rfl

omit [DecidableEq A] [DecidableEq B] in
private theorem removeRound_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r : ℕ) :
    removeRound support w r (F.map e) = (removeRound (support ∘ e) (w ∘ e) r F).map e := by
  simp only [removeRound, List.filter_map, Function.comp_def, conflictWeight_map]

omit [DecidableEq A] [DecidableEq B] in
theorem removeRounds_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r j : ℕ) :
    removeRounds support w r (F.map e) j =
      (removeRounds (support ∘ e) (w ∘ e) r F j).map e := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [removeRounds, ih, removeRound_map]

omit [DecidableEq A] [DecidableEq B] in
theorem removedInRound_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r j : ℕ) :
    removedInRound support w r (F.map e) j =
      (removedInRound (support ∘ e) (w ∘ e) r F j).map e := by
  simp only [removedInRound, removeRounds_map, inexpensiveMembers, List.filter_map,
    Function.comp_def, conflictWeight_map]

omit [DecidableEq A] [DecidableEq B] in
private theorem mem_map_embedding (e : B ↪ A) (F : List B) (a : B) :
    e a ∈ F.map e ↔ a ∈ F := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    exact e.injective he ▸ hb
  · exact fun h => List.mem_map.mpr ⟨a,h,rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem removedAt_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r j : ℕ) (a : B) :
    RemovedAt support w r (F.map e) j (e a) ↔
      RemovedAt (support ∘ e) (w ∘ e) r F j a := by
  change e a ∈ removedInRound support w r (F.map e) j ↔
    a ∈ removedInRound (support ∘ e) (w ∘ e) r F j
  rw [removedInRound_map, mem_map_embedding]

theorem roundIndex_map (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r J : ℕ) (a : B) :
    roundIndex support w r (F.map e) J (e a) =
      roundIndex (support ∘ e) (w ∘ e) r F J a := by
  unfold roundIndex
  have h : (fun j : Fin J => decide (e a ∈ removedInRound support w r (F.map e) j.val)) =
      (fun j : Fin J => decide (a ∈ removedInRound (support ∘ e) (w ∘ e) r F j.val)) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact removedAt_map e support w F r j a
  rw [h]

theorem labelCollision_map {Q : ℕ} (e : B ↪ A) (support : A → List V)
    (F : List B) (label : A → Fin Q) (a : B) :
    labelCollision support (F.map e) label (e a) =
      labelCollision (support ∘ e) F (label ∘ e) a := by
  apply Bool.eq_iff_iff.mpr
  rw [labelCollision_iff, labelCollision_iff]
  constructor
  · rintro ⟨b,hmem,hne,hlabel,hconf⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hmem
    exact ⟨c,hc,fun h => hne (congrArg e h),hlabel,hconf⟩
  · rintro ⟨b,hmem,hne,hlabel,hconf⟩
    exact ⟨e b,List.mem_map.mpr ⟨b,hmem,rfl⟩,fun h => hne (e.injective h),hlabel,hconf⟩

theorem mem_scheduled_map {Q : ℕ} (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r J : ℕ) (label : A → Fin Q) (a : B) :
    e a ∈ scheduled support w r (F.map e) J label ↔
      a ∈ scheduled (support ∘ e) (w ∘ e) r F J (label ∘ e) := by
  rw [mem_scheduled, mem_scheduled]
  simp only [removedAt_map, removedInRound_map, labelCollision_map]

theorem groupIndex_map {Q : ℕ} (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r J : ℕ) (label : A → Fin Q) (a : B) :
    groupIndex support w r (F.map e) J label (e a) =
      groupIndex (support ∘ e) (w ∘ e) r F J (label ∘ e) a := by
  have h := mem_scheduled_map e support w F r J label a
  by_cases hmem : a ∈ scheduled (support ∘ e) (w ∘ e) r F J (label ∘ e)
  · simp only [groupIndex, if_pos hmem, if_pos (h.mpr hmem), roundIndex_map, Function.comp_apply]
  · simp only [groupIndex, if_neg hmem, if_neg (fun h₁ => hmem (h.mp h₁))]

omit [DecidableEq B] in
theorem groupIndex_eq_none_off_image {Q : ℕ} (e : B ↪ A) (support : A → List V)
    (w : A → ℚ) (F : List B) (r J : ℕ) (label : A → Fin Q) {a : A}
    (ha : a ∉ Set.range e) :
    groupIndex support w r (F.map e) J label a = none := by
  have hc : a ∉ scheduled support w r (F.map e) J label := by
    intro h
    obtain ⟨j,h,jLabel⟩ := mem_scheduled.mp h
    have hF : a ∈ F.map e := (removeRounds_sublist j.val).subset (List.mem_filter.mp h).1
    obtain ⟨b,_,h⟩ := List.mem_map.mp hF
    exact ha ⟨b,h⟩
  simp [groupIndex, hc]

variable [Fintype A] [Fintype B]

theorem pick_map {Q : ℕ} (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r J : ℕ) (label : A → Fin Q) (C' : ℚ) (u : A → ℝ) (a : B) :
    pick support w r (F.map e) J label C' u (e a) ↔
      pick (support ∘ e) (w ∘ e) r F J (label ∘ e) C' (restrictCoins e u) a := by
  exact chosen_embedding e _ _ _ _ _ _ (fun _ _ => Iff.rfl)
    (groupIndex_map e support w F r J label) (fun _ => rfl)
    (fun _ h => groupIndex_eq_none_off_image e support w F r J label h) (J * Q) u a

theorem pick_measure_map {Q : ℕ} (e : B ↪ A) (support : A → List V) (w : A → ℚ)
    (F : List B) (r J : ℕ) (label : A → Fin Q) (C' : ℚ) (a : B) :
    coins A {u | pick support w r (F.map e) J label C' u (e a)} =
      coins B {u | pick (support ∘ e) (w ∘ e) r F J (label ∘ e) C' u a} := by
  exact chosen_measure_embedding e _ _ _ _ _ _ (fun _ _ => Iff.rfl)
    (groupIndex_map e support w F r J label) (fun _ => rfl)
    (fun _ h => groupIndex_eq_none_off_image e support w F r J label h) (J * Q) a

end AlonKimAnalysis.PeelingKernel
