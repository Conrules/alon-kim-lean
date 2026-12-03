import AlonKim.PeelingLabels
import AlonKimAnalysis.GroupThinning

/-! The paper's labelled removal schedule, connected to the actual
independent-coin reverse insertion decoder. -/

noncomputable section

open Set MeasureTheory BigOperators
open scoped ENNReal

namespace AlonKimAnalysis.PeelingKernel

open AlonKim.Peeling AlonKim.PeelingLabels AlonKim.LocalSelection
open AlonKim.SamplingLocalReads (Near)
open AlonKimAnalysis.GroupThinning

variable {A V : Type} [DecidableEq A] [DecidableEq V]

private theorem sum_toFinset_ratSum (F : List A) (hf : F.Nodup) (w : A → ℚ) :
    (∑ b ∈ F.toFinset, w b) = ratSum F w := by
  induction F with
  | nil => simp
  | cons b G ih =>
    obtain ⟨hb, hG⟩ := List.nodup_cons.mp hf
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hb), ratSum_cons, ih hG]

/-- The group identifier combines the reverse removal round and the
increasing label order within a removal round. -/
def groupIndex {Q : ℕ} (support : A → List V) (weight : A → ℚ)
    (r : ℕ) (F : List A) (J : ℕ) (label : A → Fin Q) (a : A) : Option ℕ :=
  let j := roundIndex support weight r F J a
  if a ∈ scheduled support weight r F J label then
    some (Q * (J - (j + 1)) + (label a).val)
  else none

theorem groupIndex_eq_some_iff {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a : A} {g : ℕ} :
    groupIndex support weight r F J label a = some g ↔
      a ∈ scheduled support weight r F J label ∧
      g = Q * (J - (roundIndex support weight r F J a + 1)) + (label a).val := by
  by_cases h : a ∈ scheduled support weight r F J label
  · simp [groupIndex, h, eq_comm]
  · simp [groupIndex, h]

private theorem roundIndex_lt_of_scheduled {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a : A}
    (h : a ∈ scheduled support weight r F J label) :
    roundIndex support weight r F J a < J := by
  obtain ⟨j, hj, _⟩ := mem_scheduled.mp h
  rw [roundIndex_eq j hj]
  exact j.isLt

theorem groupIndex_lt {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a : A} {g : ℕ}
    (h : groupIndex support weight r F J label a = some g) : g < J * Q := by
  obtain ⟨ha, rfl⟩ := groupIndex_eq_some_iff.mp h
  have hround := roundIndex_lt_of_scheduled ha
  have hlabel := (label a).isLt
  calc
    _ < Q * (J - (roundIndex support weight r F J a + 1)) + Q :=
      Nat.add_lt_add_left hlabel _
    _ = Q * (J - (roundIndex support weight r F J a + 1) + 1) := by rw [Nat.mul_succ]
    _ ≤ J * Q := by
      rw [Nat.mul_comm J Q]
      apply Nat.mul_le_mul_left
      omega

private theorem groupIndex_div {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a : A} {g : ℕ}
    (h : groupIndex support weight r F J label a = some g) :
    g / Q = J - (roundIndex support weight r F J a + 1) := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt (label a).isLt
  obtain ⟨_, rfl⟩ := groupIndex_eq_some_iff.mp h
  rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt (label a).isLt, Nat.add_zero]

private theorem groupIndex_mod {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a : A} {g : ℕ}
    (h : groupIndex support weight r F J label a = some g) : g % Q = (label a).val := by
  obtain ⟨_, rfl⟩ := groupIndex_eq_some_iff.mp h
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (label a).isLt]

theorem same_group_disjoint {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a b : A} {g : ℕ}
    (hne : a ≠ b) (ha : groupIndex support weight r F J label a = some g)
    (hb : groupIndex support weight r F J label b = some g) : ¬ conflict support a b := by
  have ha' := (groupIndex_eq_some_iff.mp ha).1
  have hb' := (groupIndex_eq_some_iff.mp hb).1
  have hir := (groupIndex_div ha).symm.trans (groupIndex_div hb)
  have har := roundIndex_lt_of_scheduled ha'
  have hbr := roundIndex_lt_of_scheduled hb'
  have hlabels : label a = label b := Fin.ext ((groupIndex_mod ha).symm.trans (groupIndex_mod hb))
  exact scheduled_group_disjoint ha' hb' hne (by omega) hlabels

theorem earlier_group_round_le {Q : ℕ} {support : A → List V} {weight : A → ℚ}
    {r : ℕ} {F : List A} {J : ℕ} {label : A → Fin Q} {a b : A} {g h : ℕ}
    (ha : groupIndex support weight r F J label a = some g)
    (hb : groupIndex support weight r F J label b = some h) (hh : h < g) :
    roundIndex support weight r F J a ≤ roundIndex support weight r F J b := by
  have har := roundIndex_lt_of_scheduled (groupIndex_eq_some_iff.mp ha).1
  have hbr := roundIndex_lt_of_scheduled (groupIndex_eq_some_iff.mp hb).1
  have hdiv := Nat.div_le_div_right (c := Q) hh.le
  rw [groupIndex_div ha, groupIndex_div hb] at hdiv
  omega

variable [Fintype A]

theorem priorNeighbors_weight_le {Q : ℕ} (support : A → List V) (weight : A → ℚ)
    (r : ℕ) (F : List A) (J : ℕ) (label : A → Fin Q) (hF : F.Nodup)
    (h0 : ∀ a ∈ F, 0 ≤ weight a) (hv : ∀ a ∈ F, support a ≠ [])
    {a : A} {g : ℕ} (ha : groupIndex support weight r F J label a = some g) :
    (∑ b ∈ priorNeighbors (conflict support) (groupIndex support weight r F J label) g a, weight b)
      ≤ coefficient r - weight a := by
  classical
  let group := groupIndex support weight r F J label
  let j := roundIndex support weight r F J a
  let D := priorNeighbors (conflict support) group g a
  let G := removeRounds support weight r F j
  have hremoved : RemovedAt support weight r F j a :=
    (scheduled_is_removal_schedule (label := label)).1 a (groupIndex_eq_some_iff.mp ha).1
  have haF : a ∈ F := (removeRounds_sublist j).subset
    (mem_current_of_removed_later le_rfl hremoved)
  have hin (b : A) (hb : b ∈ D) : b ∈ G ∧ b ≠ a ∧ intersects support a b = true := by
    obtain ⟨hconflict, h, hh, hb'⟩ := (Finset.mem_filter.mp hb).2
    have hj := earlier_group_round_le ha hb' hh
    have hbremoved := (scheduled_is_removal_schedule (label := label)).1 b
      (groupIndex_eq_some_iff.mp hb').1
    refine ⟨mem_current_of_removed_later hj hbremoved, ?_, hconflict⟩
    intro heq
    subst b
    change groupIndex support weight r F J label a = some h at hb'
    rw [ha] at hb'
    exact hh.ne (Option.some.inj hb').symm
  let P (b : A) := b ∈ D ∧ b ≠ a ∧ intersects support a b = true
  have hD : G.toFinset.filter P = D := by
    ext b
    simp only [Finset.mem_filter, List.mem_toFinset, P]
    exact ⟨fun hb => hb.2.1, fun hb => ⟨(hin b hb).1, hb, (hin b hb).2⟩⟩
  have hsum : (∑ b ∈ D, weight b) = ratSum G (fun b => if P b then weight b else 0) := by
    rw [← sum_toFinset_ratSum G ((removeRounds_sublist j).nodup hF), ← Finset.sum_filter, hD]
  have hle := earlier_conflictWeight_le hF h0 hremoved (hv a haF) (fun b => decide (b ∈ D))
  change (∑ b ∈ D, weight b) ≤ _
  rw [hsum]
  simpa only [P, ratSum, decide_eq_true_eq] using hle

/-- Execute the scheduled reverse inclusion with independent coins. -/
def pick {Q : ℕ} (support : A → List V) (weight : A → ℚ) (r : ℕ) (F : List A)
    (J : ℕ) (label : A → Fin Q) (C' : ℚ) (u : A → ℝ) (a : A) : Prop :=
  chosen (conflict support) (groupIndex support weight r F J label)
    (fun b => (weight b / C' : ℚ)) (J * Q) u a

theorem pick_matching {Q : ℕ} (support : A → List V) (weight : A → ℚ) (r : ℕ)
    (F : List A) (J : ℕ) (label : A → Fin Q) (C' : ℚ) (u : A → ℝ) :
    IsMatching support (pick support weight r F J label C' u) := by
  intro a b ha hb hab hmeet
  exact chosen_matching (conflict support) (fun h => conflict_symm support h)
    _ _ (fun _ _ _ hne ha' hb' => same_group_disjoint hne ha' hb')
    (J * Q) u a b hab ha hb (intersects_iff.mpr hmeet)

theorem pick_exact {Q : ℕ} (support : A → List V) (weight : A → ℚ) (r : ℕ)
    (F : List A) (J : ℕ) (label : A → Fin Q) (C' : ℚ)
    (hC' : 0 < C') (hC : coefficient r ≤ C')
    (hF : F.Nodup) (h0 : ∀ a ∈ F, 0 < weight a)
    (hv : ∀ a ∈ F, support a ≠ []) (a : A) :
    (coins A).real {u | pick support weight r F J label C' u a} =
      if a ∈ scheduled support weight r F J label then (weight a / C' : ℚ) else 0 := by
  classical
  let group := groupIndex support weight r F J label
  let target (b : A) : ℝ := (weight b / C' : ℚ)
  have htarget : ∀ b k, group b = some k → 0 < target b := by
    intro b k hb
    have hb' := (scheduled_is_removal_schedule (label := label)).1 b (groupIndex_eq_some_iff.mp hb).1
    have hmem := (removeRounds_sublist _).subset (mem_current_of_removed_later le_rfl hb')
    change 0 < ((weight b / C' : ℚ) : ℝ)
    exact_mod_cast (div_pos (h0 b hmem) hC')
  have hbudget : ∀ b k, group b = some k →
      (∑ c ∈ priorNeighbors (conflict support) group k b, target c) ≤ 1 - target b := by
    intro b k hb
    have h := priorNeighbors_weight_le support weight r F J label hF
      (fun a ha => (h0 a ha).le) hv hb
    let D := priorNeighbors (conflict support) group k b
    have h' : (∑ c ∈ D, weight c / C') ≤ 1 - weight b / C' := by
      rw [← Finset.sum_div, le_sub_iff_add_le, ← add_div]
      apply (div_le_iff₀ hC').mpr
      linarith
    change (∑ c ∈ D, ((weight c / C' : ℚ) : ℝ)) ≤ 1 - ((weight b / C' : ℚ) : ℝ)
    exact_mod_cast h'
  by_cases ha : a ∈ scheduled support weight r F J label
  · rw [if_pos ha]
    let k := Q * (J - (roundIndex support weight r F J a + 1)) + (label a).val
    have hg : group a = some k := groupIndex_eq_some_iff.mpr ⟨ha, rfl⟩
    exact chosen_exact (conflict support) group target htarget hbudget (J * Q) a k (groupIndex_lt hg) hg
  · rw [if_neg ha]
    have he : {u | pick support weight r F J label C' u a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨k, _, hk⟩ := chosen_group_before hu
      exact ha (groupIndex_eq_some_iff.mp hk).1
    rw [he, measureReal_empty, Rat.cast_zero]

private theorem conflictWeight_congr (support : A → List V) {w w' : A → ℚ} {F F' : List A}
    (hF : F.Nodup) (hF' : F'.Nodup) (a : A)
    (hmem : ∀ b, conflict support a b → (b ∈ F ↔ b ∈ F'))
    (hw : ∀ b, conflict support a b → b ∈ F → w b = w' b) :
    conflictWeight support w F a = conflictWeight support w' F' a := by
  classical
  have hsum (G : List A) (hG : G.Nodup) (weight : A → ℚ) :
      conflictWeight support weight G a =
        ∑ b : A, if b ∈ G then (if intersects support a b then weight b else 0) else 0 := by
    change ratSum G (fun b => if intersects support a b then weight b else 0) = _
    rw [← sum_toFinset_ratSum G hG]
    have heq : G.toFinset = Finset.univ.filter (fun b => b ∈ G) := by ext b; simp
    rw [heq, Finset.sum_filter]
  rw [hsum F hF w, hsum F' hF' w']
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : conflict support a b
  · have h' : intersects support a b = true := h
    by_cases hb : b ∈ F
    · simp only [if_pos hb, if_pos ((hmem b h).mp hb), h', if_true, hw b h hb]
    · simp only [if_neg hb, if_neg (fun hb' => hb ((hmem b h).mpr hb'))]
  · have h' : intersects support a b = false := Bool.eq_false_iff.mpr h
    simp [h']

theorem removeRounds_mem_congr_of_near (support : A → List V) (present : A → Prop)
    {w w' : A → ℚ} {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    (r t : ℕ) (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) t a b →
      (b ∈ F ↔ b ∈ F') ∧ w b = w' b) :
    a ∈ removeRounds support w r F t ↔ a ∈ removeRounds support w' r F' t := by
  let adj (x y : A) := conflict support x y ∧ present y
  induction t generalizing a with
  | zero => exact (agree a (Near.self adj 0 a)).1
  | succ t ih =>
    let G := removeRounds support w r F t
    let G' := removeRounds support w' r F' t
    have hmemA := ih a (fun b hb => agree b (hb.mono (Nat.le_succ t)))
    have hmemB (b : A) (hab : conflict support a b) : b ∈ G ↔ b ∈ G' := by
      by_cases hb : present b
      · exact ih b (fun c hc => agree c (hc.prepend ⟨hab, hb⟩))
      · exact iff_of_false (fun h => hb (hp b ((removeRounds_sublist t).subset h)))
          (fun h => hb (hp' b ((removeRounds_sublist t).subset h)))
    have heq := conflictWeight_congr support ((removeRounds_sublist t).nodup hF)
      ((removeRounds_sublist t).nodup hF') a hmemB (fun b hab hb =>
        (agree b ((Near.self adj t b).prepend ⟨hab, hp b ((removeRounds_sublist t).subset hb)⟩)).2)
    change a ∈ G ↔ a ∈ G' at hmemA
    change conflictWeight support w G a = conflictWeight support w' G' a at heq
    change a ∈ removeRound support w r G ↔ a ∈ removeRound support w' r G'
    simp only [removeRound, List.mem_filter, decide_eq_true_eq, heq, hmemA]

theorem removedAt_congr_of_near (support : A → List V) (present : A → Prop)
    {w w' : A → ℚ} {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    (r t : ℕ) (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) (t + 1) a b →
      (b ∈ F ↔ b ∈ F') ∧ w b = w' b) :
    RemovedAt support w r F t a ↔ RemovedAt support w' r F' t a := by
  let adj (x y : A) := conflict support x y ∧ present y
  let G := removeRounds support w r F t
  let G' := removeRounds support w' r F' t
  have hl := removeRounds_mem_congr_of_near support present (w := w) (w' := w') hF hF' hp hp' r t
  have hmemA := hl a (fun c hc => agree c (hc.mono (Nat.le_succ t)))
  have hmemB (b : A) (hab : conflict support a b) : b ∈ G ↔ b ∈ G' := by
    by_cases hb : present b
    · exact hl b (fun c hc => agree c (hc.prepend ⟨hab, hb⟩))
    · exact iff_of_false (fun h => hb (hp b ((removeRounds_sublist t).subset h)))
        (fun h => hb (hp' b ((removeRounds_sublist t).subset h)))
  have hconf := conflictWeight_congr support ((removeRounds_sublist t).nodup hF)
    ((removeRounds_sublist t).nodup hF') a hmemB (fun b hab hb =>
      (agree b ((Near.self adj t b).prepend ⟨hab, hp b ((removeRounds_sublist t).subset hb)⟩)).2)
  change a ∈ G ↔ a ∈ G' at hmemA
  change conflictWeight support w G a = conflictWeight support w' G' a at hconf
  change a ∈ inexpensiveMembers support w G r ↔ a ∈ inexpensiveMembers support w' G' r
  simp only [inexpensiveMembers, List.mem_filter, decide_eq_true_eq, hconf, hmemA]

/-- With (J) removal rounds and one simultaneous label comparison,
the group identifier is determined by the data within (J+1) steps
through present members. -/
theorem groupIndex_congr_of_near {Q : ℕ} (support : A → List V) (present : A → Prop)
    {w w' : A → ℚ} {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    (r J : ℕ) {label label' : A → Fin Q} (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) (J + 1) a b →
      (b ∈ F ↔ b ∈ F') ∧ w b = w' b ∧ label b = label' b) :
    groupIndex support w r F J label a = groupIndex support w' r F' J label' a := by
  let adj (x y : A) := conflict support x y ∧ present y
  have haLabel := (agree a (Near.self adj _ a)).2.2
  have hrel (j : Fin J) :
      RemovedAt support w r F j.val a ↔ RemovedAt support w' r F' j.val a :=
    removedAt_congr_of_near support present hF hF' hp hp' r j.val a fun b hb =>
      let h := agree b (hb.mono (by omega : j.val + 1 ≤ J + 1))
      ⟨h.1, h.2.1⟩
  have hc (j : Fin J) :
      labelCollision support (removedInRound support w r F j.val) label a =
        labelCollision support (removedInRound support w' r F' j.val) label' a := by
    apply Bool.eq_iff_iff.mpr
    rw [labelCollision_iff, labelCollision_iff]
    have hbData (b : A) (hab : conflict support a b) (hb : present b) :
        (RemovedAt support w r F j.val b ↔ RemovedAt support w' r F' j.val b) ∧
          label b = label' b := by
      constructor
      · apply removedAt_congr_of_near support present hF hF' hp hp' r j.val b
        intro c hc
        have h := agree c ((hc.prepend ⟨hab, hb⟩).mono (by omega : j.val + 1 + 1 ≤ J + 1))
        exact ⟨h.1, h.2.1⟩
      · exact (agree b (((Near.self adj 0 b).prepend ⟨hab, hb⟩).mono (by omega))).2.2
    constructor
    · rintro ⟨b, hb, hne, hlabel, hab⟩
      have hbP := hp b ((removeRounds_sublist j.val).subset (mem_current_of_removed_later le_rfl hb))
      obtain ⟨hr, hl⟩ := hbData b hab hbP
      exact ⟨b, hr.mp hb, hne, haLabel.symm.trans (hlabel.trans hl), hab⟩
    · rintro ⟨b, hb, hne, hlabel, hab⟩
      have hbP := hp' b ((removeRounds_sublist j.val).subset (mem_current_of_removed_later le_rfl hb))
      obtain ⟨hr, hl⟩ := hbData b hab hbP
      exact ⟨b, hr.mpr hb, hne, haLabel.trans (hlabel.trans hl.symm), hab⟩
  have hmem : a ∈ scheduled support w r F J label ↔ a ∈ scheduled support w' r F' J label' := by
    simp only [mem_scheduled, hrel, hc]
  by_cases ha : a ∈ scheduled support w r F J label
  · have ha' := hmem.mp ha
    obtain ⟨j, hj, _⟩ := mem_scheduled.mp ha
    simp only [groupIndex, if_pos ha, if_pos ha', roundIndex_eq j hj,
      roundIndex_eq j ((hrel j).mp hj), haLabel]
  · have ha' : a ∉ scheduled support w' r F' J label' := fun h => ha (hmem.mpr h)
    simp only [groupIndex, if_neg ha, if_neg ha']

end AlonKimAnalysis.PeelingKernel
