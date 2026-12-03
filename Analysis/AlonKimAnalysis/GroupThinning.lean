import AlonKim.SamplingLocalReads
import AlonKimAnalysis.SmallBall
import Mathlib.Probability.Independence.Basic

/-! Conditional thinning in conflict-free groups. The free-event
probability is evaluated using fresh independent uniforms in the
earlier groups. The same recursion controls the radius needed to
evaluate both the probability and the actual selection decision. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory BigOperators
open scoped ENNReal

namespace AlonKimAnalysis.GroupThinning

open AlonKim.SamplingLocalReads (Near)
open AlonKimAnalysis.SmallBall (intervalLaw intervalLaw_univ)

variable {A : Type} [Fintype A]

/-- The uniform law for one independent inclusion variable. -/
def coinLaw : Measure ℝ := intervalLaw 0 1

instance : IsProbabilityMeasure coinLaw := ⟨intervalLaw_univ (by norm_num)⟩

theorem coinLaw_Iio {q : ℝ} (hq1 : q ≤ 1) :
    coinLaw (Iio q) = ENNReal.ofReal q := by
  have h : Iio q ∩ Icc (0 : ℝ) 1 = Ico 0 q := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.le.trans hq1⟩⟩
  rw [coinLaw, intervalLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iio, h, Real.volume_Ico]
  norm_num

/-- Fresh independent inclusion variables, indexed by the members. -/
def coins (A : Type) [Fintype A] : Measure (A → ℝ) := Measure.pi fun _ => coinLaw

instance : IsProbabilityMeasure (coins A) := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi fun _ : A => coinLaw))

private theorem coins_eval_Iio (a : A) {q : ℝ} (hq1 : q ≤ 1) :
    coins A {u | u a < q} = ENNReal.ofReal q := by
  classical
  change coins A (Function.eval a ⁻¹' Iio q) = _
  rw [← Measure.map_apply (measurable_pi_apply a) measurableSet_Iio, coins, Measure.pi_map_eval]
  simp [coinLaw_Iio hq1]

/-- The set of inclusion inputs under which the current member finds
no previously selected conflicting member. -/
def freeSet (adj : A → A → Prop) (prior : (A → ℝ) → A → Prop) (a : A) : Set (A → ℝ) :=
  {u | ∀ b, adj a b → ¬ prior u b}

theorem measurableSet_freeSet (adj : A → A → Prop) (prior : (A → ℝ) → A → Prop)
    (hm : ∀ b, MeasurableSet {u | prior u b}) (a : A) :
    MeasurableSet (freeSet adj prior a) := by
  have heq : freeSet adj prior a = ⋂ b : A, ⋂ (_ : adj a b), {u | prior u b}ᶜ := by
    ext u
    simp [freeSet]
  rw [heq]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => (hm b).compl

/-- Simultaneous reverse insertion. The natural-number group identifier
counts processing groups from the first to the last. An absent group
means that the member is not a survivor of preprocessing. -/
def chosen (adj : A → A → Prop) (group : A → Option ℕ) (target : A → ℝ) :
    ℕ → (A → ℝ) → A → Prop
  | 0 => fun _ _ => False
  | t + 1 => fun u a =>
    if group a = some t then
      u ∈ freeSet adj (chosen adj group target t) a ∧
        u a < target a / (coins A).real (freeSet adj (chosen adj group target t) a)
    else chosen adj group target t u a

theorem measurableSet_chosen (adj : A → A → Prop) (group : A → Option ℕ) (target : A → ℝ) :
    ∀ t a, MeasurableSet {u | chosen adj group target t u a} := by
  intro t
  induction t with
  | zero =>
    intro a
    simp [chosen]
  | succ t ih =>
    intro a
    by_cases ha : group a = some t
    · simp only [chosen, if_pos ha]
      exact (measurableSet_freeSet adj _ ih a).inter
        (measurableSet_lt (measurable_pi_apply a) measurable_const)
    · simpa only [chosen, if_neg ha] using ih a

theorem chosen_group_before {adj : A → A → Prop} {group : A → Option ℕ} {target : A → ℝ}
    {t : ℕ} {u : A → ℝ} {a : A} (h : chosen adj group target t u a) :
    ∃ k < t, group a = some k := by
  induction t with
  | zero => exact h.elim
  | succ t ih =>
    by_cases ha : group a = some t
    · exact ⟨t, Nat.lt_succ_self t, ha⟩
    · have ht : chosen adj group target t u a := by simpa only [chosen, if_neg ha] using h
      obtain ⟨k, hk, heq⟩ := ih ht
      exact ⟨k, hk.trans (Nat.lt_succ_self t), heq⟩

/-- Previous decisions read only uniforms for groups already processed. -/
theorem chosen_congr_uniforms (adj : A → A → Prop) (group : A → Option ℕ) (target : A → ℝ)
    (t : ℕ) {u v : A → ℝ}
    (h : ∀ c k, k < t → group c = some k → u c = v c) :
    ∀ a, chosen adj group target t u a ↔ chosen adj group target t v a := by
  induction t with
  | zero =>
    intro a
    exact Iff.rfl
  | succ t ih =>
    intro a
    have hprev := ih (fun c k hk hc => h c k (hk.trans (Nat.lt_succ_self t)) hc)
    by_cases ha : group a = some t
    · simp only [chosen, if_pos ha, h a t (Nat.lt_succ_self _) ha]
      refine and_congr_left' ?_
      change (∀ b, adj a b → ¬ chosen adj group target t u b) ↔
        ∀ b, adj a b → ¬ chosen adj group target t v b
      simp only [hprev]
    · simpa only [chosen, if_neg ha] using hprev a

/-- The inclusion event on any fixed input is a matching as soon as
groups contain no conflicting pair. This holds on the entire input space. -/
theorem chosen_matching (adj : A → A → Prop) (symm : ∀ ⦃a b⦄, adj a b → adj b a)
    (group : A → Option ℕ) (target : A → ℝ)
    (hgroup : ∀ a b k, a ≠ b → group a = some k → group b = some k → ¬ adj a b)
    (t : ℕ) (u : A → ℝ) :
    ∀ a b, a ≠ b → chosen adj group target t u a → chosen adj group target t u b → ¬ adj a b := by
  induction t with
  | zero =>
    intro a b hab ha
    exact ha.elim
  | succ t ih =>
    intro a b hab ha hb hab'
    by_cases hea : group a = some t
    · by_cases heb : group b = some t
      · exact hgroup a b t hab hea heb hab'
      · simp only [chosen, if_pos hea, if_neg heb] at ha hb
        exact ha.1 b hab' hb
    · by_cases heb : group b = some t
      · simp only [chosen, if_neg hea, if_pos heb] at ha hb
        exact hb.1 a (symm hab') ha
      · simp only [chosen, if_neg hea, if_neg heb] at ha hb
        exact ih a b hab ha hb hab'

private theorem coins_inter_eval_eq_mul (a : A) {E : Set (A → ℝ)}
    (hE : MeasurableSet E) (hEignore : ∀ u v : A → ℝ, (∀ b, b ≠ a → u b = v b) →
      (u ∈ E ↔ v ∈ E)) (q : ℝ) :
    coins A (E ∩ {u | u a < q}) = coins A E * coins A {u | u a < q} := by
  classical
  let S := (Finset.univ : Finset A).erase a
  let T := ({a} : Finset A)
  let f (u : A → ℝ) (i : S) := u i
  let g (u : A → ℝ) (i : T) := u i
  let ext (u : S → ℝ) (b : A) := if hb : b ∈ S then u ⟨b, hb⟩ else 0
  let E' := ext ⁻¹' E
  let F' := {v : T → ℝ | v ⟨a, by simp [T]⟩ < q}
  have hS : Disjoint S T := by simp [S, T]
  have hmeas : Measurable ext := measurable_pi_iff.mpr fun b => by
    by_cases hb : b ∈ S
    · simpa only [ext, dif_pos hb] using measurable_pi_apply (⟨b, hb⟩ : S)
    · simpa only [ext, dif_neg hb] using (measurable_const : Measurable (fun _ : S → ℝ => (0 : ℝ)))
  have hE' : MeasurableSet E' := hE.preimage hmeas
  have hF' : MeasurableSet F' :=
    measurableSet_lt (measurable_pi_apply (⟨a, by simp [T]⟩ : T)) measurable_const
  have heq : f ⁻¹' E' = E := by
    ext u
    apply hEignore (ext (f u)) u
    intro b hba
    have hb : b ∈ S := by simp [S, hba]
    simp only [ext, dif_pos hb, f]
  have hfeq : g ⁻¹' F' = {u | u a < q} := rfl
  have hind : iIndepFun (fun (i : A) (u : A → ℝ) => u i) (coins A) :=
    iIndepFun_pi (X := fun _ : A => id) (fun _ => aemeasurable_id)
  have hind' := hind.indepFun_finset S T hS (fun i => measurable_pi_apply i)
  have hmul := hind'.measure_inter_preimage_eq_mul E' F' hE' hF'
  change coins A (f ⁻¹' E' ∩ g ⁻¹' F') = coins A (f ⁻¹' E') * coins A (g ⁻¹' F') at hmul
  simpa only [heq, hfeq] using hmul

/-- The total target of conflicting members in earlier groups. -/
def priorNeighbors (adj : A → A → Prop) (group : A → Option ℕ) (t : ℕ) (a : A) :
    Finset A :=
  open Classical in Finset.univ.filter fun b => adj a b ∧ ∃ k < t, group b = some k

/-- Reverse thinning attains the prescribed positive marginal on every
processed member if its target and those of the earlier conflicting
members have sum at most one. -/
theorem chosen_exact (adj : A → A → Prop) (group : A → Option ℕ) (target : A → ℝ)
    (htarget : ∀ a k, group a = some k → 0 < target a)
    (hbudget : ∀ a k, group a = some k →
      (∑ b ∈ priorNeighbors adj group k a, target b) ≤ 1 - target a) :
    ∀ t a k, k < t → group a = some k →
      (coins A).real {u | chosen adj group target t u a} = target a := by
  classical
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro a k hkt hak
    by_cases hk : k = t
    · subst k
      let E := freeSet adj (chosen adj group target t) a
      let D := priorNeighbors adj group t a
      have hE := measurableSet_freeSet adj _ (measurableSet_chosen adj group target t) a
      have hcompl : Eᶜ = ⋃ b ∈ D, {u | chosen adj group target t u b} := by
        ext u
        simp only [E, freeSet, Set.mem_compl_iff, mem_ofPred_eq, Classical.not_forall,
          not_not, Set.mem_iUnion]
        constructor
        · rintro ⟨b, hab, hb⟩
          refine ⟨b, ?_, hb⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, chosen_group_before hb⟩
        · rintro ⟨b, hbD, hb⟩
          exact ⟨b, (Finset.mem_filter.mp hbD).2.1, hb⟩
      have hbad : (coins A).real Eᶜ ≤ ∑ b ∈ D, target b := by
        rw [hcompl]
        refine (measureReal_biUnion_finset_le D _).trans ?_
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨i, hi, hgroup⟩ := (Finset.mem_filter.mp hb).2.2
        exact (ih b i hi hgroup).le
      have hfree : target a ≤ (coins A).real E := by
        have h := measureReal_add_measureReal_compl (μ := coins A) hE
        rw [probReal_univ] at h
        linarith [hbad.trans (hbudget a t hak)]
      have hpos : 0 < (coins A).real E := (htarget a t hak).trans_le hfree
      let q := target a / (coins A).real E
      have hq : 0 ≤ q := div_nonneg (htarget a t hak).le hpos.le
      have hq1 : q ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hfree)
      have hignore : ∀ u v : A → ℝ, (∀ b, b ≠ a → u b = v b) →
          (u ∈ E ↔ v ∈ E) := by
        intro u v h
        have hprev := chosen_congr_uniforms adj group target t (u := u) (v := v) (by
          intro b i hi hb
          apply h b
          intro hba
          subst b
          rw [hak] at hb
          exact (Nat.ne_of_lt hi) (Option.some.inj hb).symm)
        simp only [E, freeSet, mem_ofPred_eq, hprev]
      change (coins A).real {u | chosen adj group target (t + 1) u a} = target a
      simp only [chosen, if_pos hak]
      change (coins A).real (E ∩ {u | u a < q}) = target a
      rw [measureReal_def, coins_inter_eval_eq_mul a hE hignore, coins_eval_Iio a hq1,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]
      change (coins A).real E * (target a / (coins A).real E) = target a
      rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
    · have hk' : k < t := by omega
      have hnot : group a ≠ some t := by
        rw [hak]
        exact fun heq => hk (Option.some.inj heq)
      simpa only [chosen, if_neg hnot] using ih a k hk' hak

/-- If the two inputs have the same group and weight data and uniforms
within (t) steps, the first (t) groups give the same decision at the
root. The walks need only use present members. -/
theorem chosen_congr_of_near (adj : A → A → Prop) (present : A → Prop)
    {group group' : A → Option ℕ} {target target' : A → ℝ} {u u' : A → ℝ}
    (hg : ∀ b k, group b = some k → present b)
    (hg' : ∀ b k, group' b = some k → present b)
    (t : ℕ) (a : A)
    (agree : ∀ b, Near (fun x y => adj x y ∧ present y) t a b →
      group b = group' b ∧ target b = target' b ∧ u b = u' b) :
    chosen adj group target t u a ↔ chosen adj group' target' t u' a := by
  induction t generalizing a u u' with
  | zero => exact Iff.rfl
  | succ t ih =>
    let adj' (x y : A) := adj x y ∧ present y
    have ha : group a = group' a ∧ target a = target' a ∧ u a = u' a :=
      agree a (Near.self adj' _ _)
    by_cases hstage : group a = some t
    · have hstage' : group' a = some t := ha.1.symm.trans hstage
      have hfree (v v' : A → ℝ)
          (h : ∀ c, Near adj' (t + 1) a c → v c = v' c) :
          v ∈ freeSet adj (chosen adj group target t) a ↔
          v' ∈ freeSet adj (chosen adj group' target' t) a := by
        change (∀ b, adj a b → ¬ chosen adj group target t v b) ↔
          ∀ b, adj a b → ¬ chosen adj group' target' t v' b
        apply forall_congr'
        intro b
        apply imp_congr_right
        intro hab
        by_cases hb : present b
        · apply not_congr
          exact ih b (fun c hc => ⟨(agree c (hc.prepend ⟨hab, hb⟩)).1,
            (agree c (hc.prepend ⟨hab, hb⟩)).2.1, h c (hc.prepend ⟨hab, hb⟩)⟩)
        · have hn : ¬ chosen adj group target t v b := by
            intro hc
            obtain ⟨k, _, hk⟩ := chosen_group_before hc
            exact hb (hg b k hk)
          have hn' : ¬ chosen adj group' target' t v' b := by
            intro hc
            obtain ⟨k, _, hk⟩ := chosen_group_before hc
            exact hb (hg' b k hk)
          exact iff_of_true hn hn'
      have hEq : freeSet adj (chosen adj group target t) a =
          freeSet adj (chosen adj group' target' t) a :=
        Set.ext fun v => hfree v v (fun _ _ => rfl)
      have hcut : target a / (coins A).real (freeSet adj (chosen adj group target t) a) =
          target' a / (coins A).real (freeSet adj (chosen adj group' target' t) a) := by
        rw [ha.2.1, hEq]
      simp only [chosen, if_pos hstage, if_pos hstage', hcut, ha.2.2]
      exact and_congr_left' (hfree u u' (fun c hc => (agree c hc).2.2))
    · have hstage' : group' a ≠ some t := ha.1 ▸ hstage
      simpa only [chosen, if_neg hstage, if_neg hstage'] using
        ih a (fun b hb => agree b (hb.mono (Nat.le_succ t)))

/-- A measurable random preprocessing state with rational weights and
integer groups can be fed into the thinning decoder. -/
theorem measurableSet_chosen_of_rational_params {Ω : Type*} [MeasurableSpace Ω]
    (adj : A → A → Prop) (group : Ω → A → Option ℕ) (target : Ω → A → ℚ)
    (draw : Ω → A → ℝ) (hg : ∀ g, MeasurableSet {x | group x = g})
    (ht : ∀ y, MeasurableSet {x | target x = y}) (hd : Measurable draw)
    (t : ℕ) (a : A) :
    MeasurableSet {x | chosen adj (group x) (fun b => (target x b : ℝ)) t (draw x) a} := by
  let P := (A → Option ℕ) × (A → ℚ)
  have heq : {x | chosen adj (group x) (fun b => (target x b : ℝ)) t (draw x) a} =
      ⋃ p : P, ({x | group x = p.1} ∩ {x | target x = p.2}) ∩
        draw ⁻¹' {u | chosen adj p.1 (fun b => (p.2 b : ℝ)) t u a} := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h => ⟨(group x, target x), ⟨rfl, rfl⟩, h⟩, ?_⟩
    rintro ⟨p, ⟨hgrp, htar⟩, hc⟩
    rwa [hgrp, htar]
  rw [heq]
  exact MeasurableSet.iUnion fun p => ((hg p.1).inter (ht p.2)).inter
    ((measurableSet_chosen adj p.1 (fun b => (p.2 b : ℝ)) t a).preimage hd)

end AlonKimAnalysis.GroupThinning
