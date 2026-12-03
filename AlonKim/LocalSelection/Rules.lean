import AlonKim.LocalSelection.Sums

/-!
The deterministic rule for adding independent proposals in Section 5.
-/

namespace AlonKim.LocalSelection

variable {A V : Type}

/-- Two parts meet when their vertex supports intersect, including the
case of a nonempty part meeting itself. -/
def Meets (support : A → List V) (a b : A) : Prop :=
  ∃ v, v ∈ support a ∧ v ∈ support b

theorem meets_symm {support : A → List V} {a b : A}
    (h : Meets support a b) : Meets support b a := by
  obtain ⟨v, hva, hvb⟩ := h
  exact ⟨v, hvb, hva⟩

/-- Matching of labelled parts. -/
def IsMatching (support : A → List V) (chosen : A → Prop) : Prop :=
  ∀ ⦃a b⦄, chosen a → chosen b → a ≠ b → ¬ Meets support a b

/-- A proposal is retained if it meets no other proposal. -/
def RetainedProposal (support : A → List V) (proposal : A → Prop) (a : A) : Prop :=
  proposal a ∧ ∀ ⦃b⦄, b ≠ a → proposal b → ¬ Meets support a b

/-- An original member is deleted if it meets any proposal, including a
proposal of itself. -/
def RetainedOriginal (support : A → List V)
    (old proposal : A → Prop) (a : A) : Prop :=
  old a ∧ ∀ ⦃b⦄, proposal b → ¬ Meets support a b

/-- The final outcome of the proposal stage is the union of the two
retained families. -/
def Selected (support : A → List V) (old proposal : A → Prop) (a : A) : Prop :=
  RetainedOriginal support old proposal a ∨ RetainedProposal support proposal a

theorem selected_isMatching {support : A → List V} {old proposal : A → Prop}
    (hold : IsMatching support old) : IsMatching support (Selected support old proposal) := by
  intro a b ha hb hne hmeet
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hold ha.1 hb.1 hne hmeet
  · exact ha.2 hb.1 hmeet
  · exact hb.2 ha.1 (meets_symm hmeet)
  · exact ha.2 (Ne.symm hne) hb.1 hmeet

theorem selected_of_original_no_proposals {support : A → List V}
    {old proposal : A → Prop} {a : A}
    (ha : old a) (hquiet : ∀ ⦃b⦄, proposal b → ¬ Meets support a b) :
    Selected support old proposal a :=
  Or.inl ⟨ha, hquiet⟩

theorem selected_of_proposal_no_others {support : A → List V}
    {old proposal : A → Prop} {a : A}
    (ha : proposal a) (hquiet : ∀ ⦃b⦄, b ≠ a → proposal b → ¬ Meets support a b) :
    Selected support old proposal a :=
  Or.inr ⟨ha, hquiet⟩

theorem selected_iff_of_original_change {support : A → List V}
    {first second proposal : A → Prop} {a : A} (ha : first a ↔ second a) :
    Selected support first proposal a ↔ Selected support second proposal a :=
  or_congr (and_congr ha Iff.rfl) Iff.rfl

/-- The event used to bound `q_{f,d}` below: all parts propose, and no
proposal outside the edge meets any of its parts. -/
theorem all_selected_of_proposals {support : A → List V} {old proposal : A → Prop}
    {parts : List A}
    (hdisjoint : IsMatching support (· ∈ parts))
    (hall : ∀ a ∈ parts, proposal a)
    (hout : ∀ ⦃a b⦄, a ∈ parts → b ∉ parts → proposal b → ¬ Meets support a b) :
    ∀ a ∈ parts, Selected support old proposal a := by
  intro a ha
  refine selected_of_proposal_no_others (hall a ha) ?_
  intro b hne hb
  by_cases hmem : b ∈ parts
  · exact hdisjoint ha hmem (Ne.symm hne)
  · exact hout ha hmem hb

/-- Resampling a proposal at `z` alone cannot affect a part whose
support is disjoint from `z`. -/
theorem selected_iff_of_proposal_change {support : A → List V}
    {old first second : A → Prop} {a z : A}
    (hz : support z ≠ [])
    (agree : ∀ ⦃b : A⦄, b ≠ z → (first b ↔ second b))
    (hdisjoint : ¬ Meets support a z) :
    Selected support old first a ↔ Selected support old second a := by
  have haz : a ≠ z := by
    intro heq
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (support z) hz
    exact hdisjoint ⟨v, heq ▸ hv, hv⟩
  have stableOriginal : ∀ (p q : A → Prop),
      (∀ ⦃b : A⦄, b ≠ z → q b → p b) →
      RetainedOriginal support old p a → RetainedOriginal support old q a := by
    intro p q transfer hp
    refine ⟨hp.1, ?_⟩
    intro b hq
    by_cases hb : b = z
    · exact hb ▸ hdisjoint
    · exact hp.2 (transfer hb hq)
  have stableProposal : ∀ (p q : A → Prop),
      (p a → q a) → (∀ ⦃b : A⦄, b ≠ z → q b → p b) →
      RetainedProposal support p a → RetainedProposal support q a := by
    intro p q transferA transfer hp
    refine ⟨transferA hp.1, ?_⟩
    intro b hne hq
    by_cases hb : b = z
    · exact hb ▸ hdisjoint
    · exact hp.2 hne (transfer hb hq)
  exact ⟨
    Or.imp (stableOriginal first second fun _ h => (agree h).mpr)
      (stableProposal first second (agree haz).mp fun _ h => (agree h).mpr),
    Or.imp (stableOriginal second first fun _ h => (agree h).mp)
      (stableProposal second first (agree haz).mpr fun _ h => (agree h).mp)⟩

/-- An injective choice of intersection vertices bounds how many
members of a matching can meet one part. -/
theorem length_le_of_matching_meets {support : A → List V} {members : List A} {z : A}
    (hnd : members.Nodup) (hm : IsMatching support (· ∈ members))
    (hmeet : ∀ a ∈ members, Meets support a z) :
    members.length ≤ (support z).length := by
  let witness : {a // a ∈ members} → V := fun a => Classical.choose (hmeet a.1 a.2)
  have spec (a : {a // a ∈ members}) : witness a ∈ support a.1 ∧ witness a ∈ support z :=
    Classical.choose_spec (hmeet a.1 a.2)
  have hinj : (members.attach.map witness).Nodup := by
    have hdistinct : (members.attach.map Subtype.val).Nodup := by
      rwa [List.attach_map_subtype_val]
    show (members.attach.map witness).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    change (members.attach.map Subtype.val).Pairwise (· ≠ ·) at hdistinct
    rw [List.pairwise_map] at hdistinct
    refine hdistinct.imp ?_
    intro a b hne heq
    exact hm a.2 b.2 hne ⟨witness a, (spec a).1, heq ▸ (spec b).1⟩
  have hsubset : members.attach.map witness ⊆ support z := by
    intro u hu
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact (spec a).2
  simpa only [List.length_map, List.length_attach] using hinj.length_le_of_subset hsubset

private theorem countWhere_chosen_meet_le {support : A → List V} {items : List A}
    {chosen : A → Prop} {z : A} (hnd : items.Nodup) (hm : IsMatching support chosen) :
    countWhere items (fun a => chosen a ∧ Meets support a z) ≤ (support z).length := by
  classical
  unfold countWhere
  apply length_le_of_matching_meets
  · exact List.Pairwise.sublist List.filter_sublist hnd
  · intro a b ha hb hne
    have ha' : chosen a ∧ Meets support a z := by simpa using (List.mem_filter.mp ha).2
    have hb' : chosen b ∧ Meets support b z := by simpa using (List.mem_filter.mp hb).2
    exact hm ha'.1 hb'.1 hne
  · intro a ha
    have hmem : chosen a ∧ Meets support a z := by simpa using (List.mem_filter.mp ha).2
    exact hmem.2

/-- Resampling only the proposal at `z` changes at most `2 |z|`
final statuses. Each changed part belongs to one of the two final
matchings and meets `z`. -/
theorem count_proposal_changes_le {support : A → List V}
    {old first second : A → Prop} {items : List A} {z : A} (hnd : items.Nodup)
    (hold : IsMatching support old) (hz : support z ≠ [])
    (agree : ∀ ⦃b : A⦄, b ≠ z → (first b ↔ second b)) :
    countWhere items (fun a => ¬ (Selected support old first a ↔ Selected support old second a))
      ≤ 2 * (support z).length := by
  classical
  let p : A → Prop := fun a => Selected support old first a ∧ Meets support a z
  let q : A → Prop := fun a => Selected support old second a ∧ Meets support a z
  have hcovered : ∀ a ∈ items,
      ¬ (Selected support old first a ↔ Selected support old second a) → p a ∨ q a := by
    intro a _ hchanges
    have hmeet : Meets support a z :=
      Classical.byContradiction fun hdist => hchanges (selected_iff_of_proposal_change hz agree hdist)
    by_cases hp : Selected support old first a
    · exact Or.inl ⟨hp, hmeet⟩
    · have hq : Selected support old second a :=
        Classical.byContradiction fun hnq => hchanges ⟨fun h => (hp h).elim, fun h => (hnq h).elim⟩
      exact Or.inr ⟨hq, hmeet⟩
  have hp : countWhere items p ≤ (support z).length :=
    countWhere_chosen_meet_le hnd (selected_isMatching hold)
  have hq : countWhere items q ≤ (support z).length :=
    countWhere_chosen_meet_le hnd (selected_isMatching hold)
  calc
    _ ≤ countWhere items (fun a => p a ∨ q a) := countWhere_mono hcovered
    _ ≤ countWhere items p + countWhere items q := countWhere_or_le items p q
    _ ≤ _ := by omega

/-- Once `a` is selected, omitting its indicator from a summand of
`W_{a,d}` gives the same event as testing all parts. -/
theorem remaining_selected_iff {parts : List A} {selected : A → Prop} {a : A}
    (ha : selected a) :
    (∀ b ∈ parts, b ≠ a → selected b) ↔ (∀ b ∈ parts, selected b) := by
  constructor
  · intro h b hb
    by_cases heq : b = a
    · rwa [heq]
    · exact h b hb heq
  · exact fun h b hb _ => h b hb

open Classical in
/-- If the incident part weight is at most one at each vertex,
the sum of weights of all parts meeting a target is at most the
number of target vertices. -/
theorem ratSum_meeting_support_weight_le (items : List A) (support : A → List V)
    (weight : A → Rat) (target : List V) (hn : ∀ a ∈ items, 0 ≤ weight a)
    (hv : ∀ v, ratSum items (fun a => if v ∈ support a then weight a else 0) ≤ 1) :
    ratSum items (fun a => if ∃ v ∈ target, v ∈ support a then weight a else 0) ≤
      (target.length : Rat) := by
  let contribution : A → V → Rat := fun a v => if v ∈ support a then weight a else 0
  have hpoint : ∀ a ∈ items, (if ∃ v ∈ target, v ∈ support a then weight a else 0) ≤
      ratSum target (contribution a) := by
    intro a ha
    have hpos : ∀ v ∈ target, 0 ≤ contribution a v := by
      intro v _
      unfold contribution
      split
      · exact hn a ha
      · exact Rat.le_refl
    by_cases hm : ∃ v ∈ target, v ∈ support a
    · obtain ⟨v, hvt, hva⟩ := hm
      have hmeet : ∃ v ∈ target, v ∈ support a := ⟨v, hvt, hva⟩
      simpa only [if_pos hmeet, contribution, if_pos hva] using ratSum_ge_term hvt hpos
    · simpa only [if_neg hm] using ratSum_nonneg hpos
  calc
    _ ≤ ratSum items (fun a => ratSum target (contribution a)) := ratSum_mono hpoint
    _ = ratSum target (fun v => ratSum items (fun a => contribution a v)) :=
      ratSum_swap _ _ _
    _ ≤ ratSum target (fun _ => 1) := ratSum_mono fun v _ => hv v
    _ = _ := by simp only [ratSum_const, Rat.mul_one]

open Classical in
theorem ratSum_meeting_weight_le (items : List A) (support : A → List V)
    (weight : A → Rat) (z : A) (hn : ∀ a ∈ items, 0 ≤ weight a)
    (hv : ∀ v, ratSum items (fun a => if v ∈ support a then weight a else 0) ≤ 1) :
    ratSum items (fun a => if Meets support a z then weight a else 0) ≤
      ((support z).length : Rat) := by
  refine Rat.le_trans ?_ (ratSum_meeting_support_weight_le items support weight (support z) hn hv)
  apply ratSum_mono
  intro a _
  by_cases hm : Meets support a z
  · obtain ⟨v, hva, hvz⟩ := hm
    have h₀ : Meets support a z := ⟨v, hva, hvz⟩
    have h₁ : ∃ v ∈ support z, v ∈ support a := ⟨v, hvz, hva⟩
    simp only [if_pos h₀, if_pos h₁]
    exact Rat.le_refl
  · have hnot : ¬ ∃ v ∈ support z, v ∈ support a := by
      rintro ⟨v, hvz, hva⟩
      exact hm ⟨v, hva, hvz⟩
    simp only [if_neg hm, if_neg hnot]
    exact Rat.le_refl

/-- Enumerate the closed conflict neighbourhood of a labelled part. -/
noncomputable def closedNeighbours (items : List A) (support : A → List V) (a : A) : List A :=
  open Classical in items.filter (fun b => decide (Meets support a b))

theorem mem_closedNeighbours {items : List A} {support : A → List V} {a b : A} :
    b ∈ closedNeighbours items support a ↔ b ∈ items ∧ Meets support a b := by
  classical
  simp [closedNeighbours]

open Classical in
theorem ratSum_closedNeighbours_mul_weight_le_of_load {items : List A}
    {support : A → List V} {weight : A → Rat} (a : A) {K : Rat}
    (hK : 0 ≤ K) (hn : ∀ b ∈ items, 0 ≤ weight b)
    (hv : ∀ v, ratSum items (fun b => if v ∈ support b then weight b else 0) ≤ 1) :
    ratSum (closedNeighbours items support a) (fun b => K * weight b) ≤
      K * ((support a).length : Rat) := by
  unfold closedNeighbours
  rw [ratSum_mul_left, ratSum_filter_where]
  refine Rat.mul_le_mul_of_nonneg_left ?_ hK
  refine Rat.le_trans ?_ (ratSum_meeting_weight_le items support weight a hn hv)
  apply ratSum_mono
  intro b _
  by_cases hm : Meets support a b
  · simp only [if_pos hm, if_pos (meets_symm hm)]
    exact Rat.le_refl
  · have hn : ¬ Meets support b a := fun h => hm (meets_symm h)
    simp only [if_neg hm, if_neg hn]
    exact Rat.le_refl

end AlonKim.LocalSelection
