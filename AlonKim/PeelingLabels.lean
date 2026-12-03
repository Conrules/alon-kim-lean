import AlonKim.PeelingThinning
import AlonKim.ProductLaw

namespace AlonKim.PeelingLabels

/-! Independent labels and the schedule for reverse insertion in Section 3.2. -/

open Peeling LocalSelection

section Schedule

variable {A V : Type} [DecidableEq A] [DecidableEq V]

def removedInRound (support : A → List V) (weight : A → Rat) (r : Nat)
    (F : List A) (round : Nat) : List A :=
  inexpensiveMembers support weight (removeRounds support weight r F round) r

omit [DecidableEq A] in
theorem removedAt_unique {support : A → List V} {weight : A → Rat} {r j l : Nat}
    {F : List A} {a : A} (hj : RemovedAt support weight r F j a)
    (hl : RemovedAt support weight r F l a) : j = l := by
  have exclude {s t : Nat} (hst : s < t) (hs : RemovedAt support weight r F s a)
      (ht : RemovedAt support weight r F t a) : False := by
    have ha := mem_current_of_removed_later (show s + 1 ≤ t by omega) ht
    have hlt : coefficient r < conflictWeight support weight (removeRounds support weight r F s) a :=
      of_decide_eq_true ((List.mem_filter.mp ha).2)
    have hle : conflictWeight support weight (removeRounds support weight r F s) a ≤ coefficient r :=
      of_decide_eq_true ((List.mem_filter.mp hs).2)
    exact (Rat.not_lt.mpr hle) hlt
  rcases Nat.lt_trichotomy j l with h | h | h
  · exact (exclude h hj hl).elim
  · exact h
  · exact (exclude h hl hj).elim

/-- The removal round, with a default of `J` for members not removed. -/
def roundIndex (support : A → List V) (weight : A → Rat) (r : Nat)
    (F : List A) (J : Nat) (a : A) : Nat :=
  let found := (List.finRange J).find? (fun j : Fin J =>
    decide (a ∈ removedInRound support weight r F j.val))
  (found.map Fin.val).getD J

theorem roundIndex_eq {support : A → List V} {weight : A → Rat} {r J : Nat}
    {F : List A} {a : A} (j : Fin J) (hj : RemovedAt support weight r F j.val a) :
    roundIndex support weight r F J a = j.val := by
  let p := fun j : Fin J => decide (a ∈ removedInRound support weight r F j.val)
  change (((List.finRange J).find? p).map Fin.val).getD J = _
  cases hf : (List.finRange J).find? p with
  | none => exact ((List.find?_eq_none.mp hf) j (List.mem_finRange j) (decide_eq_true hj)).elim
  | some l =>
    have hl : a ∈ removedInRound support weight r F l.val :=
      of_decide_eq_true (List.find?_some (p := p) hf)
    exact removedAt_unique hl hj

omit [DecidableEq A] in
theorem removedInRound_nodup {support : A → List V} {weight : A → Rat}
    {r j : Nat} {F : List A} (hF : F.Nodup) :
    (removedInRound support weight r F j).Nodup :=
  List.filter_sublist.nodup ((removeRounds_sublist j).nodup hF)

def labelCollision {Q : Nat} (support : A → List V) (group : List A)
    (label : A → Fin Q) (a : A) : Bool :=
  group.any (fun b => decide (a ≠ b ∧ label a = label b) && intersects support a b)

theorem labelCollision_iff {Q : Nat} {support : A → List V} {group : List A}
    {label : A → Fin Q} {a : A} :
    labelCollision support group label a = true ↔
      ∃ b ∈ group, a ≠ b ∧ label a = label b ∧ conflict support a b := by
  simp [labelCollision, conflict, List.any_eq_true, and_assoc]

def survivorsWithLabel {Q : Nat} (support : A → List V) (group : List A)
    (label : A → Fin Q) (q : Fin Q) : List A :=
  group.filter (fun a => decide (label a = q) && !labelCollision support group label a)

theorem mem_survivorsWithLabel {Q : Nat} {support : A → List V} {group : List A}
    {label : A → Fin Q} {q : Fin Q} {a : A} :
    a ∈ survivorsWithLabel support group label q ↔
      a ∈ group ∧ label a = q ∧ labelCollision support group label a = false := by
  simp [survivorsWithLabel]

def survivorsInRound {Q : Nat} (support : A → List V) (group : List A)
    (label : A → Fin Q) : List A :=
  (List.finRange Q).flatMap (survivorsWithLabel support group label)

theorem mem_survivorsInRound {Q : Nat} {support : A → List V} {group : List A}
    {label : A → Fin Q} {a : A} :
    a ∈ survivorsInRound support group label ↔
      a ∈ group ∧ labelCollision support group label a = false := by
  constructor
  · intro h
    obtain ⟨q, _, hmem⟩ := List.mem_flatMap.mp h
    exact ⟨(mem_survivorsWithLabel.mp hmem).1, (mem_survivorsWithLabel.mp hmem).2.2⟩
  · rintro ⟨hm, hc⟩
    exact List.mem_flatMap.mpr ⟨label a, List.mem_finRange _, mem_survivorsWithLabel.mpr ⟨hm, rfl, hc⟩⟩

private theorem flatMap_pairwise {X Y : Type} {keys : List X} {rel : X → X → Prop}
    (hkeys : keys.Pairwise rel) (f : X → List Y) (ordered : Y → Y → Prop)
    (hin : ∀ x ∈ keys, (f x).Pairwise ordered)
    (hcross : ∀ x ∈ keys, ∀ x' ∈ keys, rel x x' →
      ∀ y ∈ f x, ∀ y' ∈ f x', ordered y y') :
    (keys.flatMap f).Pairwise ordered := by
  induction keys with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hkeys
    apply List.pairwise_append.mpr
    refine ⟨hin x (List.mem_cons_self ..), ih htail ?_ ?_, ?_⟩
    · intro z hz
      exact hin z (List.mem_cons_of_mem x hz)
    · intro a ha b hb hab
      exact hcross a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab
    · intro y hy y' hy'
      obtain ⟨x', hx', hfy'⟩ := List.mem_flatMap.mp hy'
      exact hcross x (List.mem_cons_self ..) x' (List.mem_cons_of_mem x hx')
        (hhead x' hx') y hy y' hfy'

theorem survivorsInRound_nodup {Q : Nat} {support : A → List V} {group : List A}
    {label : A → Fin Q} (hn : group.Nodup) : (survivorsInRound support group label).Nodup := by
  apply flatMap_pairwise (List.nodup_finRange Q) _ (fun a b => a ≠ b)
  · intro q _
    exact List.filter_sublist.nodup hn
  · intro x _ y _ hxy a ha b hb h
    subst b
    exact hxy ((mem_survivorsWithLabel.mp ha).2.1.symm.trans (mem_survivorsWithLabel.mp hb).2.1)

theorem survivorsInRound_sorted {Q : Nat} {support : A → List V} {group : List A}
    {label : A → Fin Q} :
    (survivorsInRound support group label).Pairwise (fun a b => label a ≤ label b) := by
  apply flatMap_pairwise (List.pairwise_le_finRange Q) _ (fun a b => label a ≤ label b)
  · intro q _
    apply List.Pairwise.imp_of_mem _ (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    intro a b ha hb _
    rw [(mem_survivorsWithLabel.mp ha).2.1, (mem_survivorsWithLabel.mp hb).2.1]
    exact Nat.le_refl _
  · intro x _ y _ hxy a ha b hb
    rw [(mem_survivorsWithLabel.mp ha).2.1, (mem_survivorsWithLabel.mp hb).2.1]
    exact hxy

def allRemoved (support : A → List V) (weight : A → Rat) (r : Nat) (F : List A)
    (J : Nat) : List A :=
  (List.finRange J).flatMap (fun j => removedInRound support weight r F j.val)

def scheduled {Q : Nat} (support : A → List V) (weight : A → Rat) (r : Nat)
    (F : List A) (J : Nat) (label : A → Fin Q) : List A :=
  (List.finRange J).flatMap (fun j =>
    survivorsInRound support (removedInRound support weight r F j.val) label)

omit [DecidableEq A] in
theorem mem_allRemoved {support : A → List V} {weight : A → Rat} {r J : Nat}
    {F : List A} {a : A} :
    a ∈ allRemoved support weight r F J ↔
      ∃ j : Fin J, RemovedAt support weight r F j.val a := by
  unfold allRemoved
  simp [List.mem_flatMap]
  rfl

theorem mem_scheduled {Q : Nat} {support : A → List V} {weight : A → Rat} {r J : Nat}
    {F : List A} {label : A → Fin Q} {a : A} :
    a ∈ scheduled support weight r F J label ↔
      ∃ j : Fin J, RemovedAt support weight r F j.val a ∧
        labelCollision support (removedInRound support weight r F j.val) label a = false := by
  simp only [scheduled, List.mem_flatMap, List.mem_finRange, true_and, mem_survivorsInRound]
  rfl

omit [DecidableEq A] in
theorem allRemoved_nodup {support : A → List V} {weight : A → Rat} {r J : Nat}
    {F : List A} (hn : F.Nodup) : (allRemoved support weight r F J).Nodup := by
  apply flatMap_pairwise (List.nodup_finRange J) _ (fun a b => a ≠ b)
  · intro j _
    exact removedInRound_nodup hn
  · intro i _ j _ hij a ha b hb h
    subst b
    exact hij (Fin.ext (removedAt_unique ha hb))

theorem scheduled_nodup {Q : Nat} {support : A → List V} {weight : A → Rat}
    {r J : Nat} {F : List A} {label : A → Fin Q} (hn : F.Nodup) :
    (scheduled support weight r F J label).Nodup := by
  apply flatMap_pairwise (List.nodup_finRange J) _ (fun a b => a ≠ b)
  · intro j _
    exact survivorsInRound_nodup (removedInRound_nodup hn)
  · intro i _ j _ hij a ha b hb h
    subst b
    exact hij (Fin.ext (removedAt_unique (mem_survivorsInRound.mp ha).1 (mem_survivorsInRound.mp hb).1))

/-- The actual survivor list is in removal-round order, then in increasing label order. -/
theorem scheduled_sorted {Q : Nat} {support : A → List V} {weight : A → Rat}
    {r J : Nat} {F : List A} {label : A → Fin Q} :
    let round := roundIndex support weight r F J
    (scheduled support weight r F J label).Pairwise (fun a b =>
      round a < round b ∨ round a = round b ∧ label a ≤ label b) := by
  intro round
  apply flatMap_pairwise (List.pairwise_lt_finRange J) _ (fun a b =>
    round a < round b ∨ round a = round b ∧ label a ≤ label b)
  · intro j _
    apply List.Pairwise.imp_of_mem _ survivorsInRound_sorted
    intro a b ha hb hab
    have ha' := roundIndex_eq j (mem_survivorsInRound.mp ha).1
    have hb' := roundIndex_eq j (mem_survivorsInRound.mp hb).1
    exact Or.inr ⟨ha'.trans hb'.symm, hab⟩
  · intro i _ j _ hij a ha b hb
    have ha' := roundIndex_eq i (mem_survivorsInRound.mp ha).1
    have hb' := roundIndex_eq j (mem_survivorsInRound.mp hb).1
    left
    change roundIndex support weight r F J a < roundIndex support weight r F J b
    rw [ha', hb']
    exact hij

theorem scheduled_is_removal_schedule {Q : Nat} {support : A → List V} {weight : A → Rat}
    {r J : Nat} {F : List A} {label : A → Fin Q} :
    RemovalSchedule support weight r F (scheduled support weight r F J label)
      (roundIndex support weight r F J) := by
  refine ⟨?_, (scheduled_sorted (label := label)).imp ?_⟩
  · intro a ha
    obtain ⟨j, hj, _⟩ := mem_scheduled.mp ha
    rw [roundIndex_eq j hj]
    exact hj
  · intro a b h
    exact h.elim Nat.le_of_lt (fun he => Nat.le_of_eq he.1)

/-- Two survivors in the same round and label are disjoint. -/
theorem scheduled_group_disjoint {Q : Nat} {support : A → List V} {weight : A → Rat}
    {r J : Nat} {F : List A} {label : A → Fin Q} {a b : A}
    (ha : a ∈ scheduled support weight r F J label)
    (hb : b ∈ scheduled support weight r F J label)
    (hne : a ≠ b) (hround : roundIndex support weight r F J a = roundIndex support weight r F J b)
    (hlabel : label a = label b) : ¬ conflict support a b := by
  obtain ⟨i, hi, hsafe⟩ := mem_scheduled.mp ha
  obtain ⟨j, hj, _⟩ := mem_scheduled.mp hb
  have hit : i = j := Fin.ext ((roundIndex_eq i hi).symm.trans (hround.trans (roundIndex_eq j hj)))
  subst j
  intro h
  have hclash : labelCollision support (removedInRound support weight r F i.val) label a = true :=
    labelCollision_iff.mpr ⟨b, hj, hne, hlabel, h⟩
  rw [hsafe] at hclash
  contradiction

omit [DecidableEq A] in
theorem removed_length_add_remaining (support : A → List V) (weight : A → Rat)
    (r : Nat) (F : List A) (J : Nat) :
    (allRemoved support weight r F J).length + (removeRounds support weight r F J).length =
      F.length := by
  induction J with
  | zero => simp [allRemoved, removeRounds]
  | succ J ih =>
    let G := removeRounds support weight r F J
    have hsplit : (removedInRound support weight r F J).length +
        (removeRound support weight r G).length = G.length := by
      have h := List.length_eq_countP_add_countP
        (fun a => decide (conflictWeight support weight G a ≤ coefficient r)) (l := G)
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h
      simpa only [removedInRound, inexpensiveMembers, removeRound, G, decide_eq_true_eq, Rat.not_le] using
        h.symm
    have happ : allRemoved support weight r F (J + 1) =
        allRemoved support weight r F J ++ removedInRound support weight r F J := by
      simp [allRemoved, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    rw [happ, List.length_append]
    change (allRemoved support weight r F J).length + (removedInRound support weight r F J).length +
      (removeRound support weight r G).length = F.length
    rw [Nat.add_assoc, hsplit]
    exact ih

def labelLoss {Q : Nat} (support : A → List V) (weight : A → Rat) (r : Nat)
    (F : List A) (J : Nat) (label : A → Fin Q) : Nat :=
  (allRemoved support weight r F J).countP (fun a =>
    labelCollision support (removedInRound support weight r F (roundIndex support weight r F J a)) label a)

theorem scheduled_length_add_losses {Q : Nat} (support : A → List V) (weight : A → Rat)
    (r : Nat) (F : List A) (hF : F.Nodup) (J : Nat) (label : A → Fin Q) :
    (scheduled support weight r F J label).length + labelLoss support weight r F J label +
      (removeRounds support weight r F J).length = F.length := by
  let cut := allRemoved support weight r F J
  let p (a : A) := labelCollision support
    (removedInRound support weight r F (roundIndex support weight r F J a)) label a
  let kept := cut.filter (fun a => decide (¬p a = true))
  have hkept : kept.Nodup := List.filter_sublist.nodup (allRemoved_nodup hF)
  have hperm : (scheduled support weight r F J label).Perm kept := by
    apply (List.perm_ext_iff_of_nodup (scheduled_nodup hF) hkept).mpr
    intro a
    simp only [kept, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro ha
      obtain ⟨j, hj, hl⟩ := mem_scheduled.mp ha
      have hj' := roundIndex_eq j hj
      refine ⟨mem_allRemoved.mpr ⟨j, hj⟩, ?_⟩
      simp [p, hj', hl]
    · rintro ⟨ha, hl⟩
      obtain ⟨j, hj⟩ := mem_allRemoved.mp ha
      have hj' := roundIndex_eq j hj
      have hnot : ¬labelCollision support (removedInRound support weight r F j.val) label a = true := by
        simpa only [p, hj'] using hl
      have hfalse : labelCollision support (removedInRound support weight r F j.val) label a = false := by
        cases hb : labelCollision support (removedInRound support weight r F j.val) label a
        · rfl
        · exact (hnot hb).elim
      exact mem_scheduled.mpr ⟨j, hj, hfalse⟩
  have hcount := List.length_eq_countP_add_countP p (l := cut)
  rw [List.countP_eq_length_filter (p := fun a => decide (¬p a = true))] at hcount
  have hcount' : cut.length = labelLoss support weight r F J label + kept.length := hcount
  have hsplit := removed_length_add_remaining support weight r F J
  have hh := hperm.length_eq
  change cut.length + (removeRounds support weight r F J).length = F.length at hsplit
  omega

def distinctConflicts (support : A → List V) (group : List A) (a : A) : List A :=
  group.filter (fun b => decide (a ≠ b) && intersects support a b)

theorem mem_distinctConflicts {support : A → List V} {group : List A} {a b : A} :
    b ∈ distinctConflicts support group a ↔ b ∈ group ∧ a ≠ b ∧ conflict support a b := by
  simp [distinctConflicts, conflict]

theorem conflict_degree_le (support : A → List V) (F : List A) (hF : F.Nodup) (r M : Nat)
    (hrank : ∀ a ∈ F, (support a).length ≤ r) (hdegree : ∀ v, degree support F v ≤ M)
    {a : A} (ha : a ∈ F) : (distinctConflicts support F a).length ≤ r * M := by
  let atVertex (v : V) := F.filter (fun b => decide (v ∈ support b))
  have hsub : distinctConflicts support F a ⊆ (support a).flatMap atVertex := by
    intro b hb
    obtain ⟨hb', _, hit⟩ := mem_distinctConflicts.mp hb
    obtain ⟨v, hva, hvb⟩ := intersects_iff.mp hit
    exact List.mem_flatMap.mpr ⟨v, hva, List.mem_filter.mpr ⟨hb', decide_eq_true hvb⟩⟩
  have hn : (distinctConflicts support F a).Nodup := List.filter_sublist.nodup hF
  have hcard := hn.length_le_of_subset hsub
  have hs := Scales.length_flatMap_le (support a) atVertex M (by
    intro v _
    have h := hdegree v
    rwa [degree, List.countP_eq_length_filter] at h)
  exact Nat.le_trans hcard (Nat.le_trans hs (Nat.mul_le_mul_right M (hrank a ha)))

/-- The label-sorted survivors satisfy the hypotheses of reverse thinning. -/
theorem exists_matching_of_labels {Q : Nat} (support : A → List V) (weight : A → Rat)
    {r J : Nat} {F : List A} (label : A → Fin Q) {C' : Rat}
    (hC' : 0 < C') (hC : coefficient r ≤ C') (hF : F.Nodup)
    (hPositive : ∀ a ∈ F, 0 < weight a) (hNonempty : ∀ a ∈ F, support a ≠ []) :
    ∃ Ω : Type, ∃ law : FiniteLaw Ω, ∃ selected : A → Ω → Prop,
      (∀ a ∈ scheduled support weight r F J label, law.probability (selected a) = weight a / C') ∧
      (∀ a ∉ scheduled support weight r F J label, ∀ o, ¬ selected a o) ∧
      ∀ o, IsMatching support (fun a => selected a o) :=
  exists_matching_of_schedule support weight (roundIndex support weight r F J) hC' hC
    hF (scheduled_nodup hF) hPositive hNonempty scheduled_is_removal_schedule

end Schedule

section UniformLabels

open ProductLaw

private theorem probability_true {Ω : Type} (law : FiniteLaw Ω) :
    law.probability (fun _ => True) = 1 := by
  simpa only [FiniteLaw.probability, if_true] using law.total_mass

private theorem probability_value {A : Type} {n : Nat}
    (laws : Fin n → FiniteLaw A) (j : Fin n) (event : A → Prop) :
    (product laws).probability (fun o => event (value o j)) = (laws j).probability event := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let tail := product (fun i : Fin n => laws i.succ)
    cases j using Fin.cases with
    | zero =>
      change (prod (laws 0) tail).probability (fun o => event o.1) = _
      have heq : (fun o : A × Configuration A n => event o.1) = (fun o => event o.1 ∧ True) := by
        funext o
        simp
      rw [heq, probability_prod_independent (laws 0) tail event (fun _ => True),
        probability_true, Rat.mul_one]
    | succ i =>
      change (prod (laws 0) tail).probability (fun o => event (value o.2 i)) = _
      have heq : (fun o : A × Configuration A n => event (value o.2 i)) =
          (fun o => True ∧ event (value o.2 i)) := by
        funext o
        simp
      rw [heq, probability_prod_independent (laws 0) tail (fun _ => True) (fun t => event (value t i)),
        probability_true, Rat.one_mul]
      exact ih (fun i : Fin n => laws i.succ) i

def uniformFin {Q : Nat} (hQ : 0 < Q) : FiniteLaw (Fin Q) where
  outcomes := List.finRange Q
  mass := fun _ => 1 / (Q : Rat)
  mass_nonneg := by
    intro _ _
    apply Rational.div_nonneg (by decide)
    exact_mod_cast hQ
  total_mass := by
    have h : 0 < (Q : Rat) := by exact_mod_cast hQ
    rw [ratSum_const, List.length_finRange, Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt h)

theorem uniformFin_probability {Q : Nat} (hQ : 0 < Q) (q : Fin Q) :
    (uniformFin hQ).probability (fun z => q = z) = 1 / (Q : Rat) := by
  classical
  calc
    _ = ((List.finRange Q).map (fun z => if q = z then 1 / (Q : Rat) else 0)).sum := by
      unfold FiniteLaw.probability ratSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro z _
      by_cases heq : q = z <;> simp [heq, uniformFin]
    _ = _ := Rational.sum_single (List.nodup_finRange Q) (List.mem_finRange q) _

/-- Independent uniform labels, one for each original member. -/
def uniformLabels (n : Nat) {Q : Nat} (hQ : 0 < Q) :
    FiniteLaw (Configuration (Fin Q) n) :=
  product (fun _ : Fin n => uniformFin hQ)

theorem probability_labels_equal_le {n Q : Nat} (hQ : 0 < Q) {a b : Fin n} (hne : a ≠ b) :
    (uniformLabels n hQ).probability (fun o => value o a = value o b) ≤ 1 / (Q : Rat) := by
  let law := uniformLabels n hQ
  let event (q : Fin Q) (o : Configuration (Fin Q) n) := q = value o a ∧ q = value o b
  have hsub : law.probability (fun o => value o a = value o b) ≤
      law.probability (fun o => ∃ q ∈ List.finRange Q, event q o) := by
    apply law.probability_mono
    intro o _ he
    exact ⟨value o a, List.mem_finRange _, rfl, he⟩
  have hprob (q : Fin Q) : law.probability (event q) = (1 / (Q : Rat)) * (1 / (Q : Rat)) := by
    let S := fun j : Fin n => decide (j = a)
    let T := fun j : Fin n => decide (j = b)
    let p (o : Configuration (Fin Q) n) := q = value o a
    let q' (o : Configuration (Fin Q) n) := q = value o b
    have hp : DependsOn S p := fun x y h => congrArg (fun t => q = t) (h a (decide_eq_true rfl))
    have hq : DependsOn T q' := fun x y h => congrArg (fun t => q = t) (h b (decide_eq_true rfl))
    have hdis : ∀ j, S j = true → T j = false := by
      intro j hj
      have he : j = a := of_decide_eq_true hj
      subst j
      exact decide_eq_false hne
    have hi := probability_independent_of_disjoint (fun _ : Fin n => uniformFin hQ) S T p q' hp hq hdis
    change (product (fun _ : Fin n => uniformFin hQ)).probability (fun o => p o ∧ q' o) = _
    rw [hi]
    change (product (fun _ : Fin n => uniformFin hQ)).probability (fun o => q = value o a) *
      (product (fun _ : Fin n => uniformFin hQ)).probability (fun o => q = value o b) = _
    rw [probability_value, probability_value, uniformFin_probability]
  have hbound := law.probability_exists_mem_le (List.finRange Q) event
  have hrewrite : ratSum (List.finRange Q) (law.probability ∘ event) = 1 / (Q : Rat) := by
    have h : 0 < (Q : Rat) := by exact_mod_cast hQ
    calc
      _ = ratSum (List.finRange Q) (fun _ => (1 / (Q : Rat)) * (1 / (Q : Rat))) :=
        ratSum_congr (fun q _ => hprob q)
      _ = 1 / (Q : Rat) := by
        rw [ratSum_const, List.length_finRange, ← Rat.mul_assoc, Rat.mul_comm (Q : Rat),
          Rat.div_mul_cancel (Rat.ne_of_gt h), Rat.one_mul]
  rw [hrewrite] at hbound
  exact Rat.le_trans hsub hbound

/-- For each fixed removal round, its label collision probability is at most `B/Q`. -/
theorem probability_labelCollision_le {V : Type} [DecidableEq V] {n Q : Nat}
    (hQ : 0 < Q) (support : Fin n → List V) (group : List (Fin n)) (a : Fin n)
    (B : Nat) (hB : (distinctConflicts support group a).length ≤ B) :
    (uniformLabels n hQ).probability (fun o =>
      labelCollision support group (value o) a = true) ≤ (B : Rat) / (Q : Rat) := by
  let law := uniformLabels n hQ
  let conflicts := distinctConflicts support group a
  have hsub : law.probability (fun o => labelCollision support group (value o) a = true) ≤
      law.probability (fun o => ∃ b ∈ conflicts, value o a = value o b) := by
    apply law.probability_mono
    intro o _ h
    obtain ⟨b, hb, hne, he, hconf⟩ := labelCollision_iff.mp h
    exact ⟨b, mem_distinctConflicts.mpr ⟨hb, hne, hconf⟩, he⟩
  have hsum := law.probability_exists_mem_le conflicts (fun b o => value o a = value o b)
  have hweight : ratSum conflicts (fun b => law.probability (fun o => value o a = value o b)) ≤
      ratSum conflicts (fun _ => 1 / (Q : Rat)) := by
    apply ratSum_mono
    intro b hb
    exact probability_labels_equal_le hQ (mem_distinctConflicts.mp hb).2.1
  rw [ratSum_const] at hweight
  have hQR : 0 < (Q : Rat) := by exact_mod_cast hQ
  have hmul : (conflicts.length : Rat) * (1 / (Q : Rat)) ≤ (B : Rat) / (Q : Rat) := by
    have hd := Rational.div_mono (show (conflicts.length : Rat) ≤ (B : Rat) by
      exact_mod_cast hB) hQR
    simpa only [Rat.div_def, Rat.one_mul] using hd
  exact Rat.le_trans hsub (Rat.le_trans hsum (Rat.le_trans hweight hmul))

theorem expected_labelLoss_le {V : Type} [DecidableEq V] {n Q : Nat}
    (hQ : 0 < Q) (support : Fin n → List V) (weight : Fin n → Rat)
    (F : List (Fin n)) (hF : F.Nodup) (r J B : Nat)
    (hB : ∀ a ∈ F, (distinctConflicts support F a).length ≤ B) :
    (uniformLabels n hQ).expectation (fun o => (labelLoss support weight r F J (value o) : Rat)) ≤
      (F.length : Rat) * ((B : Rat) / (Q : Rat)) := by
  classical
  let law := uniformLabels n hQ
  let cut := allRemoved support weight r F J
  let collision (a : Fin n) (o : Configuration (Fin Q) n) : Prop :=
    labelCollision support (removedInRound support weight r F (roundIndex support weight r F J a))
      (value o) a = true
  let indicator (a : Fin n) (o : Configuration (Fin Q) n) : Rat :=
    @ite Rat (collision a o) (Classical.propDecidable _) 1 0
  have hprob : ∀ a ∈ cut, law.probability (collision a) ≤ (B : Rat) / (Q : Rat) := by
    intro a ha
    obtain ⟨j, hrem⟩ := mem_allRemoved.mp ha
    have hindex := roundIndex_eq j hrem
    let group := removedInRound support weight r F j.val
    have hsub : group ⊆ F := by
      intro b hb
      exact (removeRounds_sublist j.val).subset (mem_current_of_removed_later (Nat.le_refl _) hb)
    have hbound : (distinctConflicts support group a).length ≤ B := by
      have hconf : distinctConflicts support group a ⊆ distinctConflicts support F a := by
        intro b hb
        obtain ⟨hbg, hne, hhit⟩ := mem_distinctConflicts.mp hb
        exact mem_distinctConflicts.mpr ⟨hsub hbg, hne, hhit⟩
      have hn : (distinctConflicts support group a).Nodup :=
        List.filter_sublist.nodup (removedInRound_nodup hF)
      exact Nat.le_trans (hn.length_le_of_subset hconf) (hB a (hsub hrem))
    have h := probability_labelCollision_le hQ support group a B hbound
    simpa only [collision, hindex, group, law] using h
  have hcount (o : Configuration (Fin Q) n) :
      (labelLoss support weight r F J (value o) : Rat) =
        ratSum cut (fun a => indicator a o) := by
    unfold indicator
    rw [ratSum_indicator, Rat.mul_one]
    have hq : countWhere cut (fun a => collision a o) = labelLoss support weight r F J (value o) := by
      unfold countWhere labelLoss
      rw [List.countP_eq_length_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro a _
      have hb (x : Bool) : @decide (x = true) (Classical.propDecidable _) = x := by
        cases x <;> simp
      exact hb _
    rw [hq]
  have hmean : law.expectation (fun o => (labelLoss support weight r F J (value o) : Rat)) =
      ratSum cut (fun a => law.probability (collision a)) := by
    rw [show (fun o => (labelLoss support weight r F J (value o) : Rat)) =
      (fun o => ratSum cut (fun a => indicator a o)) from funext hcount,
      law.expectation_sum]
    apply ratSum_congr
    intro a _
    exact (law.expectation_indicator (collision a) 1).trans (Rat.one_mul _)
  change law.expectation _ ≤ _
  rw [hmean]
  have hsum : ratSum cut (fun a => law.probability (collision a)) ≤
      ratSum cut (fun _ => (B : Rat) / (Q : Rat)) := ratSum_mono hprob
  rw [ratSum_const] at hsum
  have hlen : cut.length ≤ F.length := by
    have heq := removed_length_add_remaining support weight r F J
    change cut.length + (removeRounds support weight r F J).length = F.length at heq
    omega
  have hnonneg : 0 ≤ (B : Rat) / (Q : Rat) :=
    Rational.div_nonneg (by exact_mod_cast Nat.zero_le B) (by exact_mod_cast hQ)
  exact Rat.le_trans hsum (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hnonneg)

/-- At a fixed layer, count both the unpeeled members and the label collisions. -/
theorem expected_totalLoss_le {V : Type} [DecidableEq V] {n Q : Nat}
    (hQ : 0 < Q) (support : Fin n → List V) (weight : Fin n → Rat)
    (F : List (Fin n)) (hF : F.Nodup) (r J B : Nat) (hr : 0 < r)
    {b : Nat} (hrep : AlmostRepresented support F b)
    (h0 : ∀ a ∈ F, 0 ≤ weight a) (hfeas : ∀ v, load support weight F v ≤ 1)
    (hn : ∀ a ∈ F, (support a).Nodup) (hrank : ∀ a ∈ F, (support a).length ≤ r)
    (hB : ∀ a ∈ F, (distinctConflicts support F a).length ≤ B) :
    (uniformLabels n hQ).expectation (fun o =>
      ((F.length - (scheduled support weight r F J (value o)).length : Nat) : Rat)) ≤
      (contraction r) ^ J * (F.length : Rat) + (((r + 1) * b : Nat) : Rat) +
        (F.length : Rat) * ((B : Rat) / (Q : Rat)) := by
  let law := uniformLabels n hQ
  let remaining : Rat := (removeRounds support weight r F J).length
  have heq (o : Configuration (Fin Q) n) :
      ((F.length - (scheduled support weight r F J (value o)).length : Nat) : Rat) =
        remaining + (labelLoss support weight r F J (value o) : Rat) := by
    have h := scheduled_length_add_losses support weight r F hF J (value o)
    dsimp [remaining]
    exact_mod_cast (show F.length - (scheduled support weight r F J (value o)).length =
      (removeRounds support weight r F J).length + labelLoss support weight r F J (value o) by omega)
  change law.expectation _ ≤ _
  rw [show (fun o => ((F.length - (scheduled support weight r F J (value o)).length : Nat) : Rat)) =
    (fun o => remaining + (labelLoss support weight r F J (value o) : Rat)) from funext heq,
    law.expectation_add, law.expectation_const]
  exact Rational.add_le_add (removeRounds_length_le hF h0 hfeas hn hr hrank hrep J)
    (expected_labelLoss_le hQ support weight F hF r J B hB)

/-- Average the layer losses and use the bound on the total Hall deficiency.
Here `loss o j` is the expected loss over the fresh labels in layer `j`
conditional on the earlier outcome `o`. -/
theorem expected_average_loss_le {Ω : Type} (law : FiniteLaw Ω)
    {L n Q : Nat} (hL : 0 < L) (hn : 0 < n)
    (r J B : Nat) (ξ ω : Rat) (loss : Ω → Fin L → Rat)
    (deleted : Ω → Fin L → Nat) (marked : Ω → Rat)
    (hmark : law.expectation marked ≤ ω * ((L : Rat) * (n : Rat)))
    (hHall : ∀ o ∈ law.outcomes,
      ratSum (List.finRange L) (fun j => (deleted o j : Rat)) ≤
        marked o + ξ * ((L : Rat) * (n : Rat)) + (n : Rat))
    (hloss : ∀ o ∈ law.outcomes, ∀ j : Fin L,
      loss o j ≤ (contraction r) ^ J * (n : Rat) +
        ((r : Rat) + 1) * (deleted o j : Rat) + (n : Rat) * ((B : Rat) / (Q : Rat))) :
    law.expectation (fun o => ratSum (List.finRange L) (loss o)) / ((L : Rat) * (n : Rat)) ≤
      (contraction r) ^ J + ((r : Rat) + 1) * (ω + ξ + 1 / (L : Rat)) +
        (B : Rat) / (Q : Rat) := by
  let N : Rat := (L : Rat) * (n : Rat)
  let E := (contraction r) ^ J
  let G := (B : Rat) / (Q : Rat)
  let A := (r : Rat) + 1
  have h_L : (0 : Rat) < (L : Rat) := by exact_mod_cast hL
  have h_n : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hN : 0 < N := Rat.mul_pos h_L h_n
  have hA : 0 ≤ A := by
    have h0 : (0 : Rat) ≤ (r : Rat) := by exact_mod_cast Nat.zero_le r
    grind
  have hs (o : Ω) (ho : o ∈ law.outcomes) :
      ratSum (List.finRange L) (loss o) ≤
        (E + G) * N + A * (marked o + ξ * N + (n : Rat)) := by
    have h :
        ratSum (List.finRange L) (loss o) ≤ ratSum (List.finRange L)
          (fun j => (E * (n : Rat) + (n : Rat) * G) + A * (deleted o j : Rat)) := by
      apply ratSum_mono
      intro j _
      have h' := hloss o ho j
      grind
    rw [ratSum_add, ratSum_const, List.length_finRange, ratSum_mul_left] at h
    have hmul := Rat.mul_le_mul_of_nonneg_left (hHall o ho) hA
    have heq : (L : Rat) * (E * (n : Rat) + (n : Rat) * G) = (E + G) * N := by grind
    rw [heq] at h
    exact Rat.le_trans h (Rat.add_le_add_left.mpr hmul)
  have hexp := law.expectation_mono hs
  rw [law.expectation_add, law.expectation_const, law.expectation_const_mul,
    law.expectation_add, law.expectation_add, law.expectation_const, law.expectation_const] at hexp
  have hmark' : law.expectation marked + ξ * N + (n : Rat) ≤ ω * N + ξ * N + (n : Rat) :=
    Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr hmark)
  have hmul := Rat.mul_le_mul_of_nonneg_left hmark' hA
  have htotal := Rat.le_trans hexp (Rat.add_le_add_left.mpr hmul)
  apply (Rational.div_le_iff hN).mpr
  have hunit : (1 / (L : Rat)) * (L : Rat) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt h_L)
  have hratio : (1 / (L : Rat)) * N = (n : Rat) := by
    change (1 / (L : Rat)) * ((L : Rat) * (n : Rat)) = (n : Rat)
    rw [← Rat.mul_assoc, hunit, Rat.one_mul]
  change _ ≤ (E + A * (ω + ξ + 1 / (L : Rat)) + G) * N
  have heq : (E + G) * N + A * (ω * N + ξ * N + (n : Rat)) =
      (E + A * (ω + ξ + 1 / (L : Rat)) + G) * N := by grind
  rwa [heq] at htotal

private theorem contraction_pow_nonneg {r : Nat} (hr : 0 < r) (J : Nat) :
    0 ≤ (contraction r) ^ J := by
  apply Rat.pow_nonneg
  have hr1 : (1 : Rat) ≤ (r : Rat) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : (0 : Rat) < (r : Rat) := by exact_mod_cast hr
  have hm := Rat.mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hr0)
  rw [Rat.one_mul] at hm
  have hm' : (1 : Rat) ≤ (r : Rat) ^ (2 : Nat) := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact Rat.le_trans hr1 hm
  have hfrac : (1 : Rat) / (r : Rat) ^ (2 : Nat) ≤ 1 :=
    (Rational.div_le_iff (Rat.pow_pos hr0)).mpr (by simpa only [Rat.one_mul] using hm')
  unfold contraction
  grind

/-- Equation (3.9) for the finite rational model, conditional on the
previously established estimate for the marked count. -/
theorem layered_removalLoss_average_le {Ω V : Type} [DecidableEq V] (law : FiniteLaw Ω)
    {L n Q : Nat} (hL : 0 < L) (hn : 0 < n) (hQ : 0 < Q)
    (r J B : Nat) (hr : 0 < r) (ξ ω : Rat)
    (support : Fin n → List V) (active : Ω → Fin L → List (Fin n))
    (weight : Ω → Fin L → Fin n → Rat) (deleted : Ω → Fin L → Nat) (marked : Ω → Rat)
    (hmark : law.expectation marked ≤ ω * ((L : Rat) * (n : Rat)))
    (hHall : ∀ o ∈ law.outcomes,
      ratSum (List.finRange L) (fun j => (deleted o j : Rat)) ≤
        marked o + ξ * ((L : Rat) * (n : Rat)) + (n : Rat))
    (hF : ∀ o ∈ law.outcomes, ∀ j, (active o j).Nodup)
    (hrep : ∀ o ∈ law.outcomes, ∀ j, Nonempty (AlmostRepresented support (active o j) (deleted o j)))
    (h0 : ∀ o ∈ law.outcomes, ∀ j, ∀ a ∈ active o j, 0 ≤ weight o j a)
    (hfeas : ∀ o ∈ law.outcomes, ∀ j v, load support (weight o j) (active o j) v ≤ 1)
    (hnodup : ∀ a, (support a).Nodup) (hrank : ∀ a, (support a).length ≤ r)
    (hB : ∀ o ∈ law.outcomes, ∀ j, ∀ a ∈ active o j, (distinctConflicts support (active o j) a).length ≤ B) :
    law.expectation (fun o => ratSum (List.finRange L) (fun j =>
      (uniformLabels n hQ).expectation (fun labels =>
        (((active o j).length -
          (scheduled support (weight o j) r (active o j) J (value labels)).length : Nat) : Rat)))) /
      ((L : Rat) * (n : Rat)) ≤
    (contraction r) ^ J + ((r : Rat) + 1) * (ω + ξ + 1 / (L : Rat)) + (B : Rat) / (Q : Rat) := by
  apply expected_average_loss_le law hL hn r J B ξ ω _ deleted marked hmark hHall
  intro o ho j
  obtain ⟨rep⟩ := hrep o ho j
  have h₀ := expected_totalLoss_le hQ support (weight o j) (active o j) (hF o ho j)
    r J B hr rep (h0 o ho j) (hfeas o ho j) (fun a _ => hnodup a)
    (fun a _ => hrank a) (hB o ho j)
  apply Rat.le_trans h₀
  have hsize : ((active o j).length : Rat) ≤ (n : Rat) := by
    have hsub : active o j ⊆ List.finRange n := fun {a} _ => List.mem_finRange a
    have hl := (hF o ho j).length_le_of_subset hsub
    rw [List.length_finRange] at hl
    exact_mod_cast hl
  have hmain := Rat.mul_le_mul_of_nonneg_left hsize (contraction_pow_nonneg hr J)
  have hfrac : 0 ≤ (B : Rat) / (Q : Rat) :=
    Rational.div_nonneg (by exact_mod_cast Nat.zero_le B) (by exact_mod_cast hQ)
  have hlabels := Rat.mul_le_mul_of_nonneg_right hsize hfrac
  have hA : (((r + 1) * deleted o j : Nat) : Rat) =
      ((r : Rat) + 1) * (deleted o j : Rat) := by
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
  rw [hA]
  exact Rational.add_le_add (Rat.add_le_add_right.mpr hmain) hlabels

end UniformLabels

end AlonKim.PeelingLabels
