import AlonKim.LocalSelection.Rules
import AlonKim.LocalSelection.FiniteProbability

/-!
The joint selection probability and the count of good deterministic indices in Section 5.
-/

namespace AlonKim.LocalSelection

variable {A V Ω : Type}

/-- A target intersection survives the exclusion of other events
with failure probability at most the sum of their marginals,
conditional on the target intersection. -/
theorem FiniteLaw.probability_joint_without_bad_ge (law : FiniteLaw Ω)
    (events : A → Ω → Prop) (targets blocked : List A) {budget : Rat}
    (hIndependent : law.IndependentFamily events) (hnd : targets.Nodup)
    (houtside : ∀ b ∈ blocked, b ∉ targets)
    (hbudget : ratSum blocked (law.probability ∘ events) ≤ budget) :
    (1 - budget) * law.probability (fun o => ∀ a ∈ targets, events a o) ≤
      law.probability (fun o => (∀ a ∈ targets, events a o) ∧ (∀ b ∈ blocked, ¬events b o)) := by
  classical
  let all : Ω → Prop := fun o => ∀ a ∈ targets, events a o
  let quiet : Ω → Prop := fun o => ∀ b ∈ blocked, ¬events b o
  let bad : A → Ω → Prop := fun b o => all o ∧ events b o
  let q := law.probability all
  have hp (b : A) (hb : b ∈ blocked) : law.probability (bad b) =
      law.probability (events b) * q := by
    have heq : bad b = (fun o => ∀ a ∈ b :: targets, events a o) := by
      funext o
      apply propext
      simp only [bad, all, List.mem_cons]
      constructor
      · rintro ⟨hall, hb'⟩ a (rfl | ha)
        · exact hb'
        · exact hall a ha
      · intro h
        exact ⟨fun a ha => h a (Or.inr ha), h b (Or.inl rfl)⟩
    have hnew := hIndependent (b :: targets) (List.nodup_cons.mpr ⟨houtside b hb, hnd⟩)
    rw [heq, hnew, walkActivityWeight]
    exact congrArg (law.probability (events b) * ·) (hIndependent targets hnd).symm
  have hbad : law.probability (fun o => all o ∧ ¬quiet o) ≤ q * budget := by
    have hexists : ∀ o ∈ law.outcomes, all o ∧ ¬ quiet o → ∃ b ∈ blocked, bad b o := by
      intro o _ ho
      have hs : ∃ b ∈ blocked, events b o := by
        unfold quiet at ho
        simpa only [Classical.not_forall, Classical.not_not, exists_prop] using ho.2
      obtain ⟨b, hb, he⟩ := hs
      exact ⟨b, hb, ho.1, he⟩
    calc
      _ ≤ law.probability (fun o => ∃ b ∈ blocked, bad b o) := law.probability_mono hexists
      _ ≤ ratSum blocked (law.probability ∘ bad) := law.probability_exists_mem_le blocked bad
      _ = q * ratSum blocked (law.probability ∘ events) := by
        rw [← ratSum_mul_left]
        apply ratSum_congr
        intro b hb
        change law.probability (bad b) = q * law.probability (events b)
        rw [hp b hb, Rat.mul_comm]
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left hbudget (law.probability_nonneg all)
  have hsplit := law.probability_split all quiet
  change q = _ at hsplit
  change (1 - budget) * q ≤ law.probability (fun o => all o ∧ quiet o)
  have heq : (1 - budget) * q = q - q * budget := by grind
  rw [heq]
  grind

private theorem walkActivityWeight_const {T : Type} (items : List T) (c : Rat) :
    walkActivityWeight (fun _ => c) items = c ^ items.length := by
  induction items with
  | nil => simp [walkActivityWeight]
  | cons x xs ih => simp [walkActivityWeight, ih, Rat.pow_succ, Rat.mul_comm]

private theorem power_antitone_exponent {c : Rat} (hn : 0 ≤ c) (hc : c ≤ 1) {n m : Nat}
    (h : n ≤ m) : c ^ m ≤ c ^ n := by
  induction m with
  | zero =>
    have h0 : n = 0 := by omega
    subst n
    exact Rat.le_refl
  | succ m ih =>
    by_cases hle : n ≤ m
    · rw [Rat.pow_succ]
      have hm := Rat.mul_le_mul_of_nonneg_left hc (Rat.pow_nonneg (n := m) hn)
      exact Rat.le_trans (by rwa [Rat.mul_one] at hm) (ih hle)
    · have heq : n = m + 1 := by omega
      subst n
      exact Rat.le_refl

/-- The joint-proposal lower bound (Equation 5.1), once the sum of the
blocking marginals and the minimum within-edge marginal are given.
Distinct parts of the same edge are disjoint. -/
theorem jointSelectionProbability_ge_of_proposals (law : FiniteLaw Ω)
    (support : A → List V) (old : Ω → A → Prop) (proposal : A → Ω → Prop)
    (parts blocked : List A) (k : Nat) {budget base : Rat}
    (hind : law.IndependentFamily proposal) (hnd : parts.Nodup)
    (hdisjoint : IsMatching support (· ∈ parts)) (hrank : parts.length ≤ k)
    (houtside : ∀ b ∈ blocked, b ∉ parts)
    (hblock : ∀ a ∈ parts, ∀ b, b ∉ parts → Meets support a b → b ∈ blocked)
    (hbudget : ratSum blocked (law.probability ∘ proposal) ≤ budget)
    (hbudgetOne : budget ≤ 1) (hbase : 0 ≤ base) (hbaseOne : base ≤ 1)
    (hmarg : ∀ b ∈ parts, base ≤ law.probability (proposal b)) :
    (1 - budget) * base ^ k ≤ law.probability (fun o =>
      ∀ a ∈ parts, Selected support (old o) (fun b => proposal b o) a) := by
  let all : Ω → Prop := fun o => ∀ a ∈ parts, proposal a o
  let quiet : Ω → Prop := fun o => ∀ b ∈ blocked, ¬ proposal b o
  have hpow : base ^ k ≤ law.probability all := by
    rw [show law.probability all = _ from hind parts hnd]
    calc
      _ ≤ base ^ parts.length := power_antitone_exponent hbase hbaseOne hrank
      _ = walkActivityWeight (fun _ => base) parts := (walkActivityWeight_const parts base).symm
      _ ≤ _ := walkActivityWeight_mono parts (fun _ _ => hbase) hmarg
  have hc : 0 ≤ 1 - budget := by grind
  calc
    _ ≤ (1 - budget) * law.probability all := Rat.mul_le_mul_of_nonneg_left hpow hc
    _ ≤ law.probability (fun o => all o ∧ quiet o) :=
      law.probability_joint_without_bad_ge proposal parts blocked hind hnd houtside hbudget
    _ ≤ _ := by
      apply law.probability_mono
      intro o _ ho
      refine all_selected_of_proposals hdisjoint ho.1 ?_
      intro a b ha hb hprop hmeet
      exact ho.2 b (hblock a ha b hb hmeet) hprop

/-- A threshold-count bound for the nonnegative deficit of a single
part over the deterministic indices. -/
theorem badIndexCount_le_of_deficit {D : Type} (indices : List D) (deficit : D → Rat)
    {theta : Rat} (hθ : 0 < theta) (hdef : ∀ d ∈ indices, 0 ≤ deficit d)
    (havg : ratSum indices deficit ≤ theta * theta * (indices.length : Rat)) :
    (countWhere indices (fun d => theta < deficit d) : Rat) ≤ theta * (indices.length : Rat) := by
  classical
  have hindicator : ratSum indices (fun d => if theta < deficit d then theta else 0) =
      (countWhere indices (fun d => theta < deficit d) : Rat) * theta := by
    rw [← ratSum_indicator indices (fun d => theta < deficit d) theta]
    exact ratSum_congr fun _ _ => (ite_eq_ite _ _ _).2 trivial
  have hsum : ratSum indices (fun d => if theta < deficit d then theta else 0) ≤
      ratSum indices deficit := by
    apply ratSum_mono
    intro d hd
    split
    · exact Rat.le_of_lt (by assumption)
    · exact hdef d hd
  apply Rat.le_of_mul_le_mul_right _ hθ
  rw [← hindicator]
  exact Rat.le_trans hsum (Rat.le_trans havg (by grind))

/-- Section 5's bound on the number of indices good for all parts of
an original edge. The supplied deficit bounds are the output of the
local rounding proposition. Large parts may use zero deficit. -/
theorem goodIndexCount_ge_of_deficits {D : Type} (indices : List D) (parts : List A)
    (deficit : A → D → Rat) {k : Nat} {theta : Rat} (hθ : 0 < theta)
    (hrank : parts.length ≤ k) (hdef : ∀ a ∈ parts, ∀ d ∈ indices, 0 ≤ deficit a d)
    (havg : ∀ a ∈ parts, ratSum indices (deficit a) ≤ theta * theta * (indices.length : Rat)) :
    (1 - (k : Rat) * theta) * (indices.length : Rat) ≤
    (countWhere indices (fun d => ∀ a ∈ parts, deficit a d ≤ theta) : Rat) := by
  classical
  let high : A → D → Prop := fun a d => theta < deficit a d
  let p : D → Prop := fun d => ∃ a ∈ parts, high a d
  let good : D → Prop := fun d => ∀ a ∈ parts, deficit a d ≤ theta
  have hNonneg : 0 ≤ theta * (indices.length : Rat) :=
    Rat.mul_nonneg (Rat.le_of_lt hθ) (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
  have hbad : (countWhere indices p : Rat) ≤ (k : Rat) * (theta * (indices.length : Rat)) := by
    calc
      _ ≤ ((parts.map (fun a => countWhere indices (high a))).sum : Rat) :=
        Rat.natCast_le_natCast.mpr (countWhere_exists_mem_le indices parts high)
      _ = ratSum parts (fun a => (countWhere indices (high a) : Rat)) := ratSum_cast_nat_sum _ _
      _ ≤ ratSum parts (fun _ => theta * (indices.length : Rat)) :=
        ratSum_mono fun a ha => badIndexCount_le_of_deficit indices (deficit a) hθ (hdef a ha) (havg a ha)
      _ = (parts.length : Rat) * (theta * (indices.length : Rat)) := ratSum_const _ _
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hrank) hNonneg
  have hcomp : (fun d => ¬ p d) = good := by
    funext d
    apply propext
    constructor
    · intro hn a ha
      exact Rat.not_lt.mp fun hh => hn ⟨a, ha, hh⟩
    · rintro hall ⟨a, ha, hh⟩
      exact (Rat.not_lt.mpr (hall a ha)) hh
  have heq := countWhere_add_compl indices p
  rw [hcomp] at heq
  have hcast := congrArg (fun n : Nat => (n : Rat)) heq
  rw [Rat.natCast_add] at hcast
  change (1 - (k : Rat) * theta) * (indices.length : Rat) ≤ (countWhere indices good : Rat)
  grind

/-- Parts outside this edge that meet one of its vertices. -/
noncomputable def proposalBlockers (items parts : List A) (support : A → List V)
    (edge : List V) : List A :=
  open Classical in items.filter
    (fun b => @decide (b ∉ parts ∧ ∃ x ∈ edge, x ∈ support b) (Classical.propDecidable _))

theorem mem_proposalBlockers {items parts : List A} {support : A → List V}
    {edge : List V} {b : A} :
    b ∈ proposalBlockers items parts support edge ↔
      b ∈ items ∧ b ∉ parts ∧ ∃ x ∈ edge, x ∈ support b := by
  classical
  simp [proposalBlockers]

open Classical in
/-- Each vertex contributes at most theta to the blocking-proposal
probability sum, by the fractional load bound. -/
theorem proposalBlockerProbability_le_of_load (law : FiniteLaw Ω)
    (items parts : List A) (support : A → List V) (edge : List V)
    (events : A → Ω → Prop) (v : A → Rat) (theta : Rat)
    (hθ : 0 ≤ theta) (hv : ∀ b ∈ items, 0 ≤ v b)
    (hLoad : ∀ x, ratSum items (fun b => if x ∈ support b then v b else 0) ≤ 1)
    (hProposal : ∀ b ∈ items, law.probability (events b) = theta * v b) :
    ratSum (proposalBlockers items parts support edge) (law.probability ∘ events) ≤
      theta * (edge.length : Rat) := by
  have heq : ratSum (proposalBlockers items parts support edge) (law.probability ∘ events) =
      theta * ratSum (proposalBlockers items parts support edge) v := by
    rw [← ratSum_mul_left]
    exact ratSum_congr fun b hb => hProposal b (mem_proposalBlockers.mp hb).1
  rw [heq]
  refine Rat.mul_le_mul_of_nonneg_left ?_ hθ
  unfold proposalBlockers
  rw [ratSum_filter_where]
  refine Rat.le_trans ?_ (ratSum_meeting_support_weight_le items support v edge hv hLoad)
  apply ratSum_mono
  intro b hb
  by_cases hmeets : ∃ x ∈ edge, x ∈ support b
  · by_cases hpart : b ∈ parts
    · have hnot : ¬ (b ∉ parts ∧ ∃ x ∈ edge, x ∈ support b) := fun h => h.1 hpart
      simpa only [if_neg hnot, if_pos hmeets] using hv b hb
    · have hblock : b ∉ parts ∧ ∃ x ∈ edge, x ∈ support b := ⟨hpart, hmeets⟩
      simp only [if_pos hblock, if_pos hmeets]
      exact Rat.le_refl
  · have hnot : ¬ (b ∉ parts ∧ ∃ x ∈ edge, x ∈ support b) := fun h => hmeets h.2
    simp only [if_neg hnot, if_neg hmeets]
    exact Rat.le_refl

open Classical in
/-- The lower bound in Equation (5.1) with the explicit blocking
budget k·theta. For the edge's level i the proof uses
base = theta·nu_i/(1+theta). -/
theorem jointSelectionProbability_ge_of_fractional_load (law : FiniteLaw Ω)
    (items parts : List A) (support : A → List V) (edge : List V)
    (old : Ω → A → Prop) (proposal : A → Ω → Prop) (v : A → Rat)
    (k : Nat) (theta base : Rat) (hθ : 0 ≤ theta) (hBudget : theta * (k : Rat) ≤ 1)
    (hnonneg : ∀ b ∈ items, 0 ≤ v b) (complete : ∀ b, b ∈ items)
    (hLoad : ∀ x, ratSum items (fun b => if x ∈ support b then v b else 0) ≤ 1)
    (hProposal : ∀ b ∈ items, law.probability (proposal b) = theta * v b)
    (hInd : law.IndependentFamily proposal)
    (hnd : parts.Nodup) (hdisjoint : IsMatching support (· ∈ parts))
    (hEdgeRank : edge.length ≤ k) (hPartRank : parts.length ≤ k)
    (hPartInside : ∀ a ∈ parts, support a ⊆ edge)
    (hbase : 0 ≤ base) (hbaseOne : base ≤ 1) (hMin : ∀ b ∈ parts, base ≤ theta * v b) :
    (1 - theta * (k : Rat)) * base ^ k ≤ law.probability (fun o =>
      ∀ a ∈ parts, Selected support (old o) (fun b => proposal b o) a) := by
  let blocked := proposalBlockers items parts support edge
  have houtside : ∀ b ∈ blocked, b ∉ parts := fun _ hb => (mem_proposalBlockers.mp hb).2.1
  have hblock : ∀ a ∈ parts, ∀ b, b ∉ parts → Meets support a b → b ∈ blocked := by
    rintro a ha b hb ⟨x, hxa, hxb⟩
    exact mem_proposalBlockers.mpr ⟨complete b, hb, x, hPartInside a ha hxa, hxb⟩
  have hblocked : ratSum blocked (law.probability ∘ proposal) ≤ theta * (k : Rat) :=
    Rat.le_trans (proposalBlockerProbability_le_of_load law items parts support edge proposal v
      theta hθ hnonneg hLoad hProposal)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hEdgeRank) hθ)
  refine jointSelectionProbability_ge_of_proposals law support old proposal parts blocked k
    hInd hnd hdisjoint hPartRank houtside hblock hblocked hBudget hbase hbaseOne ?_
  intro b hb
  rw [hProposal b (complete b)]
  exact hMin b hb

/-- Union bound for a list of forbidden proposal events. -/
theorem FiniteLaw.probability_all_quiet_ge (law : FiniteLaw Ω)
    (blocked : List A) (events : A → Ω → Prop) :
    1 - ratSum blocked (law.probability ∘ events) ≤
      law.probability (fun o => ∀ b ∈ blocked, ¬events b o) := by
  classical
  let quiet : Ω → Prop := fun o => ∀ b ∈ blocked, ¬ events b o
  have heq : (fun o => ¬ quiet o) = (fun o => ∃ b ∈ blocked, events b o) := by
    funext o
    apply propext
    simp [quiet, Classical.not_forall]
  have hbad : law.probability (fun o => ¬ quiet o) ≤ ratSum blocked (law.probability ∘ events) := by
    rw [heq]
    exact law.probability_exists_mem_le blocked events
  have hsplit := law.probability_split (fun _ => True) quiet
  simp only [law.probability_true, true_and] at hsplit
  change _ ≤ law.probability quiet
  grind

/-- Marginal lower bound for a part from the surviving original
matching. The original inclusion event and the new quiet proposal
event are independent. -/
theorem marginal_probability_selected_ge_original (law : FiniteLaw Ω)
    (support : A → List V) (old : Ω → A → Prop) (proposal : A → Ω → Prop)
    (a : A) (blocked : List A) {budget : Rat}
    (hblocks : ∀ b, Meets support a b → b ∈ blocked)
    (hbudget : ratSum blocked (law.probability ∘ proposal) ≤ budget)
    (hindep : law.probability (fun o => old o a ∧ ∀ b ∈ blocked, ¬ proposal b o) =
      law.probability (fun o => old o a) * law.probability (fun o => ∀ b ∈ blocked, ¬ proposal b o)) :
    (1 - budget) * law.probability (fun o => old o a) ≤
      law.probability (fun o => Selected support (old o) (fun b => proposal b o) a) := by
  let quiet : Ω → Prop := fun o => ∀ b ∈ blocked, ¬ proposal b o
  let p := law.probability (fun o => old o a)
  have hrest := law.probability_all_quiet_ge blocked proposal
  have hquiet : 1 - budget ≤ law.probability quiet := by
    change _ ≤ law.probability quiet at hrest
    grind
  calc
    _ ≤ law.probability quiet * p :=
      Rat.mul_le_mul_of_nonneg_right hquiet (law.probability_nonneg _)
    _ = law.probability (fun o => old o a ∧ quiet o) := by
      rw [hindep, Rat.mul_comm]
    _ ≤ _ := by
      apply law.probability_mono
      intro o _ ho
      refine selected_of_original_no_proposals ho.1 ?_
      intro b hb hm
      exact ho.2 b (hblocks b hm) hb

/-- Marginal lower bound for a part from the proposal round, used
when the part has size greater than r. -/
theorem marginal_probability_selected_ge_proposal (law : FiniteLaw Ω)
    (support : A → List V) (old : Ω → A → Prop) (proposal : A → Ω → Prop)
    (a : A) (blocked : List A) {budget : Rat}
    (hindep : law.IndependentFamily proposal)
    (houtside : a ∉ blocked)
    (hblocks : ∀ b, b ≠ a → Meets support a b → b ∈ blocked)
    (hbudget : ratSum blocked (law.probability ∘ proposal) ≤ budget) :
    (1 - budget) * law.probability (proposal a) ≤
      law.probability (fun o => Selected support (old o) (fun b => proposal b o) a) := by
  let quiet : Ω → Prop := fun o => ∀ b ∈ blocked, ¬ proposal b o
  have hnot (b : A) (hb : b ∈ blocked) : b ∉ [a] := by
    intro he
    exact houtside (List.mem_singleton.mp he ▸ hb)
  have h := law.probability_joint_without_bad_ge proposal [a] blocked hindep
    (by simp) hnot hbudget
  simp only [List.mem_singleton, forall_eq] at h
  refine Rat.le_trans h ?_
  apply law.probability_mono
  intro o _ ho
  refine selected_of_proposal_no_others ho.1 ?_
  intro b hb hp hm
  exact ho.2 b (hblocks b hb hm) hp

end AlonKim.LocalSelection
