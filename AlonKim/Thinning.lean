import AlonKim.LocalSelection
import AlonKim.Rational

/-! Finite conditional thinning in Section 3.2. -/

namespace AlonKim.Thinning

open AlonKim.LocalSelection

variable {Ω A : Type}

private theorem sum_congr {xs : List A} {f g : A → Rat}
    (h : ∀ a ∈ xs, f a = g a) : ratSum xs f = ratSum xs g := by
  unfold ratSum
  rw [List.map_congr_left h]

private theorem sum_mul_right (xs : List A) (f : A → Rat) (c : Rat) :
    ratSum xs (fun a => f a * c) = ratSum xs f * c := by
  unfold ratSum
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]

private theorem sum_split_bool (xs : List Ω) (f : Ω × Bool → Rat) :
    ratSum (xs.flatMap (fun o => [(o, true), (o, false)])) f =
      ratSum xs (fun o => f (o, true) + f (o, false)) := by
  unfold ratSum
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, ih, Rat.add_assoc]

private theorem complement_nonneg {p : Rat} (hp : p ≤ 1) : 0 ≤ 1 - p :=
  (Rat.le_iff_sub_nonneg p 1).mp hp

/-- Extend a finite law by one Bernoulli decision whose success probability
may depend on the previous outcome. -/
def extend (law : FiniteLaw Ω) (p : Ω → Rat)
    (hp : ∀ o ∈ law.outcomes, 0 ≤ p o ∧ p o ≤ 1) : FiniteLaw (Ω × Bool) where
  outcomes := law.outcomes.flatMap (fun o => [(o, true), (o, false)])
  mass ob := law.mass ob.1 * (if ob.2 then p ob.1 else 1 - p ob.1)
  mass_nonneg := by
    rintro ⟨o, b⟩ ho
    obtain ⟨x, hx, hox⟩ := List.mem_flatMap.mp ho
    have heq : o = x := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hox
      exact hox.elim And.left And.left
    subst x
    apply Rat.mul_nonneg (law.mass_nonneg o hx)
    cases b
    · exact complement_nonneg (hp o hx).2
    · exact (hp o hx).1
  total_mass := by
    calc
      _ = ratSum law.outcomes law.mass := by
        rw [sum_split_bool]
        apply sum_congr
        intro o _
        simp only [if_true, Bool.false_eq_true, if_false, ← Rat.mul_add, Rat.sub_eq_add_neg]
        rw [Rat.add_left_comm, Rat.add_neg_cancel, Rat.add_zero, Rat.mul_one]
      _ = 1 := law.total_mass

theorem probability_extend_fst (law : FiniteLaw Ω) (p : Ω → Rat)
    (hp : ∀ o ∈ law.outcomes, 0 ≤ p o ∧ p o ≤ 1) (event : Ω → Prop) :
    (extend law p hp).probability (fun ob => event ob.1) = law.probability event := by
  classical
  unfold FiniteLaw.probability
  change ratSum (law.outcomes.flatMap fun o => [(o, true), (o, false)]) _ = _
  rw [sum_split_bool]
  apply sum_congr
  intro o _
  by_cases h : event o
  · simp only [h, if_true, extend, Bool.false_eq_true, if_false, ← Rat.mul_add,
      Rat.sub_eq_add_neg, Rat.add_left_comm (p o), Rat.add_neg_cancel, Rat.add_zero,
      Rat.mul_one]
  · simp [h, Rat.zero_add]

theorem probability_extend_accept (law : FiniteLaw Ω)
    (event : Ω → Prop) {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (extend law (fun _ => p) (fun _ _ => ⟨hp0, hp1⟩)).probability
      (fun ob => event ob.1 ∧ ob.2 = true) = law.probability event * p := by
  classical
  unfold FiniteLaw.probability
  change ratSum (law.outcomes.flatMap fun o => [(o, true), (o, false)]) _ = _
  rw [sum_split_bool, ← sum_mul_right]
  apply sum_congr
  intro o _
  by_cases he : event o <;>
    simp [he, extend, Rat.add_zero]

/-- The free-event probability is one minus the collision probability. -/
theorem probability_complement (law : FiniteLaw Ω) (bad : Ω → Prop) :
    law.probability (fun o => ¬ bad o) = 1 - law.probability bad := by
  classical
  have h := law.probability_split (fun _ => True) bad
  simp only [true_and] at h
  rw [law.probability_true] at h
  rw [h, Rat.add_comm, Rat.add_sub_cancel]

/-- A free position whose probability is at least (x > 0) can be accepted
with probability exactly (x) by an independent coin. -/
theorem exists_exact_thinning (law : FiniteLaw Ω) (free : Ω → Prop) {x : Rat}
    (hx : 0 < x) (hfree : x ≤ law.probability free) :
    ∃ extended : FiniteLaw (Ω × Bool),
      (∀ event : Ω → Prop,
        extended.probability (fun ob => event ob.1) = law.probability event) ∧
      extended.probability (fun ob => free ob.1 ∧ ob.2 = true) = x := by
  have hu := Rational.lt_of_lt_of_le hx hfree
  let p := x / law.probability free
  have hp0 : 0 ≤ p := Rational.div_nonneg (Rat.le_of_lt hx) hu
  have hp1 : p ≤ 1 := (Rational.div_le_iff hu).mpr (by simpa using hfree)
  refine ⟨extend law (fun _ => p) (fun _ _ => ⟨hp0, hp1⟩),
    probability_extend_fst law _ _, ?_⟩
  rw [probability_extend_accept law free hp0 hp1, Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt hu)

/-- At reverse insertion, the sum of the marginals of earlier conflicting
members bounds the probability of any collision. -/
theorem target_le_free_probability (law : FiniteLaw Ω)
    (prior : List A) (selected : A → Ω → Prop) {C C' y : Rat}
    (hC' : 0 < C') (hCC' : C ≤ C')
    (hlocal : ratSum prior (law.probability ∘ selected) ≤ (C - y) / C') :
    y / C' ≤ law.probability (fun o => ¬ ∃ b ∈ prior, selected b o) := by
  let bad : Ω → Prop := fun o => ∃ b ∈ prior, selected b o
  change y / C' ≤ law.probability (fun o => ¬ bad o)
  rw [probability_complement]
  have hbad := Rat.le_trans (law.probability_exists_mem_le prior selected) hlocal
  have hcross := (Rational.le_div_iff hC').mp hbad
  have hsum : law.probability bad + y / C' ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hC'
    rw [Rat.add_mul, Rat.one_mul, Rat.div_mul_cancel (Rat.ne_of_gt hC')]
    apply Rat.le_trans _ hCC'
    exact (Rat.le_sub_iff).mp hcross
  exact (Rat.le_sub_iff).mpr (by simpa only [Rat.add_comm] using hsum)

/-- The list is in removal order. The tail of `a :: rest` is processed first
when inserting again. Its conflicting weight excludes `a` itself. -/
noncomputable def ReverseFeasible (conflict : A → A → Prop)
    (weight : A → Rat) (C : Rat) : List A → Prop
  | [] => True
  | a :: rest =>
    ReverseFeasible conflict weight C rest ∧
      ratSum (rest.filter (fun b => open Classical in decide (conflict a b))) weight ≤
        C - weight a

/-- Reverse insertion constructs an actual finite probability law on
matchings with exact prescribed marginals. The list and weights are
fixed preprocessing data. -/
theorem exists_matching_with_marginals (conflict : A → A → Prop)
    (hsym : ∀ a b, conflict a b → conflict b a)
    (weight : A → Rat) {C C' : Rat} (hC' : 0 < C') (hCC' : C ≤ C')
    (items : List A) (hn : items.Nodup) (hw : ∀ a ∈ items, 0 < weight a)
    (hbudget : ReverseFeasible conflict weight C items) :
    ∃ Ω : Type, ∃ law : FiniteLaw Ω, ∃ selected : A → Ω → Prop,
      (∀ a ∈ items, law.probability (selected a) = weight a / C') ∧
      (∀ a ∉ items, ∀ o, ¬ selected a o) ∧
      ∀ a b o, a ≠ b → selected a o → selected b o → ¬ conflict a b := by
  classical
  induction items with
  | nil =>
    let law : FiniteLaw Unit :=
      { outcomes := [()]
        mass := fun _ => 1
        mass_nonneg := fun _ _ => by decide
        total_mass := by simp [ratSum, Rat.add_zero] }
    exact ⟨Unit, law, fun _ _ => False, by simp, by simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hrest, hlocal⟩ := hbudget
    obtain ⟨Ω, law, old, hold, hnone, hmatching⟩ :=
      ih hn (fun b hb => hw b (List.mem_cons_of_mem a hb)) hrest
    let neighbors := rest.filter (fun b => decide (conflict a b))
    let free : Ω → Prop := fun o => ¬ ∃ b ∈ neighbors, old b o
    have htarget : weight a / C' ≤ law.probability free := by
      apply target_le_free_probability law neighbors old hC' hCC'
      have heq :
          ratSum neighbors (law.probability ∘ old) =
            ratSum neighbors (fun b => weight b / C') := by
        apply sum_congr
        intro b hb
        exact hold b (List.mem_filter.mp hb).1
      rw [heq]
      unfold ratSum
      rw [Rational.sum_div]
      apply Rational.div_mono _ hC'
      exact hlocal
    have hpos : 0 < weight a / C' := by
      apply (Rat.lt_div_iff hC').mpr
      simpa using hw a (by simp)
    obtain ⟨extended, hfst, hexact⟩ := exists_exact_thinning law free hpos htarget
    let new : A → Ω × Bool → Prop := fun b ob =>
      if b = a then free ob.1 ∧ ob.2 = true else old b ob.1
    refine ⟨Ω × Bool, extended, new, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa [new] using hexact
      · have hne : b ≠ a := fun heq => ha (heq ▸ hb)
        simpa only [new, if_neg hne] using (hfst (old b)).trans (hold b hb)
    · intro b hb o
      have hne : b ≠ a := fun heq => hb (List.mem_cons.mpr (Or.inl heq))
      have hbr : b ∉ rest := fun h => hb (List.mem_cons_of_mem a h)
      simpa only [new, if_neg hne] using hnone b hbr o.1
    · intro b c o hne hb hc
      have hafree (e : A) (he : old e o.1) (hf : free o.1) : ¬ conflict a e := by
        intro hconflict
        have he' : e ∈ rest := Classical.byContradiction (fun hn => hnone e hn o.1 he)
        exact hf ⟨e, List.mem_filter.mpr ⟨he', decide_eq_true hconflict⟩, he⟩
      by_cases hba : b = a
      · subst b
        simp only [new, if_pos rfl] at hb
        simp only [new, if_neg (Ne.symm hne)] at hc
        exact hafree c hc hb.1
      · simp only [new, if_neg hba] at hb
        by_cases hca : c = a
        · subst c
          simp only [new, if_pos rfl] at hc
          exact fun h => hafree b hb hc.1 (hsym b a h)
        · simp only [new, if_neg hca] at hc
          exact hmatching b c o.1 hne hb hc

end AlonKim.Thinning
