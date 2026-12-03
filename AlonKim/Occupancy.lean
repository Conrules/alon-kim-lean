import AlonKim.SectionSix
import AlonKim.FiniteList
import AlonKim.Partition
import AlonKim.LocalSelection.Influence

/-! The actual finite experiment in the second local-lemma application.
Original edge labels are the independently assigned input coordinates. -/

namespace AlonKim.Occupancy

open LocalSelection (FiniteLaw ratSum ratSum_congr ratSum_mono ratSum_filter_where)
open ProductLaw (Configuration product value)
open MomentBounds (IndependentSummands)

abbrev Tag (s m : Nat) := Fin s × Sum (Fin m) (Fin m × Fin m)

/-- Source of the assignment law after the first concentration stage. -/
structure FixedSamples {n m : Nat} {V : Type} {H : MultiHypergraph n V}
    (P : EdgeParts H m) (s : Nat) where
  selected : Fin s → Fin m → Prop
  retained : Fin n → Fin s → Bool
  joint : Fin n → Fin s → Rat
  disjoint : ∀ j ⦃a b⦄, a ≠ b → selected j a → selected j b →
    ¬ intersects (fun c v => v ∈ P.vertices c) a b
  retains_parts : ∀ e j, retained e j = true → ∀ a, P.uses e a = true → selected j a
  joint_pos : ∀ e j, retained e j = true → 0 < joint e j
  normalizer_pos : ∀ e, 0 < AssignmentWeights.normalizer (List.finRange s) (retained e) (joint e)

namespace FixedSamples

variable {n m s : Nat} {V : Type} {H : MultiHypergraph n V} {P : EdgeParts H m}
variable (S : FixedSamples P s)

def laws (f : Fin n) : FiniteLaw (Fin s) :=
  AssignmentWeights.assignmentLaw (List.finRange s) (S.retained f) (S.joint f)
    (S.normalizer_pos f) (S.joint_pos f)

theorem retained_of_outcome (o : Configuration (Fin s) n) (ho : o ∈ (product S.laws).outcomes)
    (f : Fin n) : S.retained f (value o f) = true :=
  (List.mem_filter.mp (ProductLaw.value_mem_outcomes S.laws o ho f)).2

/-- Recover the deterministic assignment after choosing an outcome. -/
def assignment (o : Configuration (Fin s) n) (ho : o ∈ (product S.laws).outcomes) :
    Reduction.SampleAssignment (B := Fin m) H s :=
  P.toSampleAssignment (value o) S.selected
    (fun f a h => S.retains_parts f (value o f) (S.retained_of_outcome o ho f) a h) S.disjoint

end FixedSamples

variable {n m s : Nat} {V : Type} {H : MultiHypergraph n V}
variable (P : EdgeParts H m)

/-- A single input affects a tag when the original occurrence uses its part,
    or both of its parts in the codegree case. -/
def uses (tag : Tag s m) (e : Fin n) : Bool :=
  match tag.2 with
  | Sum.inl a => P.uses e a
  | Sum.inr (a,b) => P.uses e a && P.uses e b

/-- The occupancy of a part or pair in a sample is the sum of these indicators. -/
def indicators (tag : Tag s m) : IndependentSummands (Fin s) (Fin n) n :=
  IndependentSummands.coordinate (fun e j =>
    if uses P tag e && (j == tag.1) then 1 else 0)

def count (tag : Tag s m) (o : Configuration (Fin s) n) : Rat :=
  ratSum (List.finRange n) (fun e => (indicators P tag).get e o)

theorem indicator_mem_bounds {tag : Tag s m} (e : Fin n) (o : Configuration (Fin s) n) :
    0 ≤ (indicators P tag).get e o ∧ (indicators P tag).get e o ≤ 1 := by
  let present := uses P tag e && (value o e == tag.1)
  change 0 ≤ (if present then (1 : Rat) else 0) ∧ (if present then (1 : Rat) else 0) ≤ 1
  split <;> decide

theorem count_dependsOn (tag : Tag s m) :
    ProductLaw.DependsOnValue (uses P tag) (count P tag) := by
  intro x y hv
  apply ratSum_congr
  intro e _
  change (if uses P tag e && (value x e == tag.1) then (1 : Rat) else 0) =
    (if uses P tag e && (value y e == tag.1) then (1 : Rat) else 0)
  cases he : uses P tag e
  · simp
  · rw [hv e he]

theorem bad_dependsOn (tag : Tag s m) (cutoff : Rat) :
    ProductLaw.DependsOn (uses P tag) (fun o => cutoff < count P tag o) :=
  fun x y h => congrArg (fun t => cutoff < t) (count_dependsOn P tag x y h)

private theorem ratSum_if_eq_countP {E : Type} (xs : List E) (p : E → Bool) :
    ratSum xs (fun x => if p x then 1 else 0) = (xs.countP p : Rat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [LocalSelection.ratSum_cons, ih, List.countP_cons]
    cases p a <;> simp [Rat.add_zero, Rat.add_comm]

theorem count_eq_countP (tag : Tag s m) (o : Configuration (Fin s) n) :
    count P tag o = ((List.finRange n).countP
      (fun e => uses P tag e && (value o e == tag.1)) : Rat) := by
  exact ratSum_if_eq_countP _ _

theorem mean_eq_expectedUses (S : FixedSamples P s) (tag : Tag s m) :
    ratSum (List.finRange n) (fun e => (product S.laws).expectation ((indicators P tag).get e)) =
      AssignmentWeights.expectedUses (List.finRange n) (uses P tag) (List.finRange s)
        S.retained S.joint tag.1 := by
  let w (f : Fin n) := AssignmentWeights.weight (List.finRange s) (S.retained f) (S.joint f) tag.1
  calc
    _ = ratSum (List.finRange n) (fun e => if uses P tag e then w e else 0) := by
      apply ratSum_congr
      intro e _
      change (product S.laws).expectation (fun o =>
        if uses P tag e && (value o e == tag.1) then (1 : Rat) else 0) = _
      rw [ProductLaw.expectation_value S.laws e
        (fun j => if uses P tag e && (j == tag.1) then (1 : Rat) else 0)]
      cases hb : uses P tag e with
      | false => simp [FiniteLaw.expectation_const]
      | true =>
        simp only [Bool.true_and, if_true]
        have he : (fun j : Fin s => if j == tag.1 then (1 : Rat) else 0) =
            fun j : Fin s => @ite Rat (j = tag.1) (Classical.propDecidable _) 1 0 := by
          funext j
          by_cases hj : j = tag.1 <;> simp [hj, beq_iff_eq]
        rw [he]
        have hp := FiniteLaw.expectation_indicator (S.laws e) (fun i => i = tag.1) 1
        simp only [Rat.one_mul] at hp
        have hm := AssignmentWeights.assignmentLaw_probability (S.retained e) (S.joint e)
          (S.normalizer_pos e) (S.joint_pos e) tag.1
        exact hp.trans hm
    _ = _ := by
      exact AssignmentWeights.sum_ite_eq_sum_filter _ _ _

/-- Tags of all samples using one listed part or an ordered pair of listed
    parts. Using ordered tags simplifies the enumeration and still yields
    a polynomial dependency bound. -/
def potentialTags (s : Nat) (parts : List (Fin m)) : List (Tag s m) :=
  (List.finRange s).flatMap (fun j => parts.map (fun a => (j, Sum.inl a)) ++
    parts.flatMap (fun a => parts.map (fun b => (j, Sum.inr (a,b)))))

theorem mem_potentialTags (parts : List (Fin m)) (tag : Tag s m) :
    tag ∈ potentialTags s parts ↔
      match tag.2 with
      | Sum.inl a => a ∈ parts
      | Sum.inr (a,b) => a ∈ parts ∧ b ∈ parts := by
  rcases tag with ⟨j, t⟩
  cases t with
  | inl a => simp [potentialTags, List.mem_finRange]
  | inr p =>
    rcases p with ⟨a,b⟩
    simp [potentialTags, List.mem_finRange]
    constructor
    · rintro ⟨j', a', ha, b', hb, _, rfl, rfl⟩
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨j, a, ha, b, hb, rfl, rfl, rfl⟩

def distinctTag (tag : Tag s m) : Bool :=
  match tag.2 with
  | Sum.inl _ => true
  | Sum.inr (a,b) => decide (a ≠ b)

def eventList (s m : Nat) : List (Tag s m) :=
  (FiniteList.distinct (potentialTags s (List.finRange m))).filter distinctTag

theorem eventList_nodup (s m : Nat) : (eventList s m).Nodup :=
  (FiniteList.nodup_distinct _).filter _

theorem mem_eventList (tag : Tag s m) : tag ∈ eventList s m ↔ distinctTag tag = true := by
  have hAll : tag ∈ potentialTags s (List.finRange m) := by
    apply (mem_potentialTags _ tag).mpr
    rcases tag with ⟨j,t⟩
    cases t with
    | inl a => exact List.mem_finRange a
    | inr p => exact ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩
  simp [eventList, hAll]

private theorem potentialTags_length_le (s : Nat) (parts : List (Fin m)) (k : Nat)
    (hParts : parts.length ≤ k) :
    (potentialTags s parts).length ≤ s * (k + k * k) := by
  unfold potentialTags
  have h : ∀ j : Fin s, (parts.flatMap (fun a =>
      parts.map (fun b => ((j, Sum.inr (a,b)) : Tag s m)))).length ≤ k * k := by
    intro j
    apply Nat.le_trans (Dependencies.length_flatMap_le_mul (L := k) ?_)
      (Nat.mul_le_mul_right k hParts)
    exact fun _ _ => by simpa using hParts
  have hlen := Dependencies.length_flatMap_le_mul (xs := List.finRange s)
    (f := fun j => parts.map (fun a => (j, Sum.inl a)) ++
      parts.flatMap (fun a => parts.map (fun b => (j, Sum.inr (a,b)))))
    (L := k + k * k)
    (fun j _ => by
      simp only [List.length_append, List.length_map]
      exact Nat.add_le_add hParts (h j))
  simpa using hlen

private theorem partList_size_le (e : Fin n) {k : Nat} (hk : H.RankLE k) :
    ((List.finRange m).filter (P.uses e)).length ≤ k := by
  let A := P.toSampleAssignment (fun f : Fin n => f) (fun f a => P.uses f a = true)
    (fun _ _ h => h) (fun f _ => by
      intro b hne ha hb h
      obtain ⟨v, hav, hbv⟩ := h
      exact hne (P.unique_part ha hb hav hbv))
  exact Nat.le_trans (A.system.sample_edge_size_le e (A.parts e) (H.vertices e)
    (A.parts_nodup e) (fun a => (A.part_iff e a).mpr) (fun _ => id)) (hk e)

theorem events_per_input_le (e : Fin n) {k : Nat} (hk : H.RankLE k) :
    ((eventList s m).filter (fun t => uses P t e)).length ≤ s * (k + k * k) := by
  let es := (eventList s m).filter (fun t => uses P t e)
  let parts := (List.finRange m).filter (P.uses e)
  have hnd : es.Nodup := (eventList_nodup s m).filter _
  have hsub : es ⊆ potentialTags s parts := by
    intro t ht
    apply (mem_potentialTags _ t).mpr
    have ha := (List.mem_filter.mp ht).2
    rcases t with ⟨j,t⟩
    cases t with
    | inl a => exact List.mem_filter.mpr ⟨List.mem_finRange a, ha⟩
    | inr ab =>
      rcases ab with ⟨a,b⟩
      have hab : P.uses e a = true ∧ P.uses e b = true := by simpa [uses] using ha
      exact ⟨List.mem_filter.mpr ⟨List.mem_finRange a, hab.1⟩,
        List.mem_filter.mpr ⟨List.mem_finRange b, hab.2⟩⟩
  exact Nat.le_trans (hnd.length_le_of_subset hsub)
    (potentialTags_length_le s parts k (partList_size_le P e hk))

theorem inputs_per_event_le [DecidableEq V] (tag : Tag s m) {D : Nat} (hD : H.DegreeLE D) :
    ((List.finRange n).filter (uses P tag)).length ≤ D := by
  rw [← List.countP_eq_length_filter]
  rcases tag with ⟨j,t⟩
  cases t with
  | inl a => exact P.multiplicity_le_maxDegree a D hD
  | inr ab => exact P.jointMultiplicity_le_maxDegree ab.1 ab.2 D hD

/-- Counting shared inputs gives the second dependency bound. -/
theorem degree_bound [DecidableEq V] (tag : Tag s m) {D k : Nat}
    (hD : H.DegreeLE D) (hk : H.RankLE k) :
    ((eventList s m).filter (ProductLaw.sharesInput (uses P) tag)).length ≤
      D * (s * (k + k * k)) :=
  Dependencies.related_length_le (eventList s m) (List.finRange n) (uses P) tag
    (eventList_nodup s m) (inputs_per_event_le P tag hD)
    (fun e _ => events_per_input_le (s := s) P e hk)

theorem count_degree (S : FixedSamples P s) (o : Configuration (Fin s) n)
    (ho : o ∈ (product S.laws).outcomes) (j : Fin s)
    (a : (S.assignment o ho).system.samplePart j) :
    count P (j, Sum.inl a.val) o = ((S.assignment o ho).graph j |>.degree a : Rat) := by
  rw [count_eq_countP, (S.assignment o ho).graph_degree]
  unfold Reduction.SampleAssignment.fibre
  rw [List.countP_filter]
  apply congrArg (fun x : Nat => (x : Rat))
  apply List.countP_congr
  intro e _
  simp [FixedSamples.assignment, EdgeParts.toSampleAssignment, uses, List.mem_finRange, and_comm,
    beq_iff_eq]
  intro _
  exact ⟨decide_eq_true, of_decide_eq_true⟩

theorem count_codegree (S : FixedSamples P s) (o : Configuration (Fin s) n)
    (ho : o ∈ (product S.laws).outcomes) (j : Fin s)
    (a b : (S.assignment o ho).system.samplePart j) :
    count P (j, Sum.inr (a.val,b.val)) o = ((S.assignment o ho).graph j |>.codegree a b : Rat) := by
  rw [count_eq_countP, (S.assignment o ho).graph_codegree]
  unfold Reduction.SampleAssignment.fibre
  rw [List.countP_filter]
  apply congrArg (fun x : Nat => (x : Rat))
  apply List.countP_congr
  intro e _
  simp [FixedSamples.assignment, EdgeParts.toSampleAssignment, uses, List.mem_finRange,
    and_comm, beq_iff_eq]
  intro _ _
  exact ⟨decide_eq_true, of_decide_eq_true⟩

/-- The two expected-use coefficients in the assignment experiment. -/
def tagCoeff (deg co : Rat) (tag : Tag s m) : Rat :=
  match tag.2 with
  | Sum.inl _ => deg
  | Sum.inr _ => co

private theorem cast_s_le_D {s D : Nat} (hs : 0 < s) (hsD : s * s ≤ D) : s ≤ D := by
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left s (Nat.succ_le_of_lt hs)) hsD

private theorem ratio_scale_ge_sqrt {D s : Nat} (hs : 0 < s) (hsD : s * s ≤ D) :
    (D.sqrt : Rat) ≤ (D : Rat) / (s : Rat) := by
  apply (Rational.le_div_iff (Rat.natCast_pos.mpr hs)).mpr
  rw [← Rational.natCast_mul]
  apply Rat.natCast_le_natCast.mpr
  cases Nat.le_total s D.sqrt with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_left D.sqrt h) (Nat.sqrt_le D)
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_right s h) hsD

/-- Second stage of Section 6 for the actual incidence counts. Starting from
    fixed retained samples and their expected incidence bounds, construct
    the auxiliary graphs with (B1), (B2), and the prescribed linear margins. -/
theorem exists_auxiliary_of_expectedUses (k : Nat) (βdeg βco δ : Rat)
    (hβdeg : 0 ≤ βdeg) (hβco : 0 ≤ βco) (hδ : 0 < δ) :
    ∃ D₀ : Nat, ∀ {n m s : Nat} {V : Type} [DecidableEq V] {H : MultiHypergraph n V}
      (P : EdgeParts H m) (S : FixedSamples P s) (D : Nat),
      D₀ ≤ D → 0 < s → s * s ≤ D → H.RankLE k → H.DegreeLE D →
      (∀ tag ∈ eventList s m,
        AssignmentWeights.expectedUses (List.finRange n) (uses P tag) (List.finRange s)
          S.retained S.joint tag.1 ≤ tagCoeff βdeg βco tag * ((D : Rat) / (s : Rat))) →
      ∃ A : Reduction.AuxiliaryFamily H k s,
        ∀ j, (@Reduction.DegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
            ((βdeg + δ) * ((D : Rat) / (s : Rat)))) ∧
          @Reduction.CodegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
            ((βco + δ) * ((D : Rat) / (s : Rat))) := by
  let C : Rat := ((k + k * k : Nat) : Rat)
  obtain ⟨D₀, hD₀⟩ := SectionSix.simultaneous_upper_of_means
    (βdeg + βco) δ C 2 (Rat.add_nonneg hβdeg hβco) hδ Rat.natCast_nonneg
  refine ⟨D₀, ?_⟩
  intro n m s V inst H P S D hD₀' hs hsD hk hD hMean
  let Q : Rat := (D : Rat) / (s : Rat)
  let d : Nat := D * (s * (k + k*k))
  let cut (tag : Tag s m) : Rat := (tagCoeff βdeg βco tag + δ) * Q
  have hsle := cast_s_le_D hs hsD
  have hQ : 0 < Q := (Rat.lt_div_iff (Rat.natCast_pos.mpr hs)).mpr
    (by simpa using Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hs hsle))
  have hScale : (D.sqrt : Rat) ≤ 2 * Q := by
    apply Rat.le_trans (ratio_scale_ge_sqrt hs hsD)
    simpa only [Rat.one_mul] using
      Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt hQ)
  have hd : (d : Rat) ≤ C * (D : Rat) ^ (2 : Nat) := by
    have h : d ≤ (k + k*k) * (D * D) := by
      calc
        d ≤ D * (D * (k + k*k)) :=
          Nat.mul_le_mul_left D (Nat.mul_le_mul_right (k + k*k) hsle)
        _ = _ := by ac_rfl
    have h' := Rat.natCast_le_natCast.mpr h
    rw [Rational.natCast_mul (k + k*k) (D * D), Rational.natCast_mul D D] at h'
    simpa only [C, Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using h'
  have hCoeff (tag : Tag s m) : 0 ≤ tagCoeff βdeg βco tag ∧ tagCoeff βdeg βco tag ≤ βdeg + βco := by
    rcases tag with ⟨j,t⟩
    cases t with
    | inl a =>
      change 0 ≤ βdeg ∧ βdeg ≤ βdeg + βco
      exact ⟨hβdeg, by simpa only [Rat.add_zero] using (Rat.add_le_add_left).mpr hβco⟩
    | inr ab =>
      change 0 ≤ βco ∧ βco ≤ βdeg + βco
      exact ⟨hβco, by simpa only [Rat.zero_add] using (Rat.add_le_add_right).mpr hβdeg⟩
  obtain ⟨o, ho, hOccupancy⟩ := hD₀ (D := D) (d := d) (S := Q) S.laws
    (eventList s m) (eventList_nodup s m) (fun _ => List.finRange n)
    (fun _ _ => List.nodup_finRange n) (indicators P) (uses P) (tagCoeff βdeg βco) cut
    hD₀' hQ hScale hd (fun t _ => degree_bound P t hD hk)
    (fun t => bad_dependsOn P t (cut t)) (fun t _ e _ o _ => indicator_mem_bounds P e o)
    (fun t ht => by
      refine ⟨(hCoeff t).1, (hCoeff t).2, Rat.le_refl, ?_⟩
      rw [mean_eq_expectedUses P S]
      exact hMean t ht)
  let A := S.assignment o ho
  refine ⟨A.toAuxiliaryFamily hk, ?_⟩
  intro j
  change Reduction.DegreeRatLE (A.graph j) ((βdeg + δ) * Q) ∧
    Reduction.CodegreeRatLE (A.graph j) ((βco + δ) * Q)
  constructor
  · intro a
    have h := hOccupancy (j, Sum.inl a.val) ((mem_eventList _).mpr rfl)
    change count P (j, Sum.inl a.val) o ≤ (βdeg + δ) * Q at h
    rwa [count_degree P S o ho j a] at h
  · intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have h := hOccupancy (j, Sum.inr (a.val,b.val)) ((mem_eventList _).mpr (decide_eq_true hab'))
    change count P (j, Sum.inr (a.val,b.val)) o ≤ (βco + δ) * Q at h
    rwa [count_codegree P S o ho j a b] at h

private theorem mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem div_mul_div (a b c d : Rat) : (a * b) / (c * d) = (a / c) * (b / d) := by
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc, Rat.mul_comm, mul_left_comm]

/-- Convert the weighted-retention bound and the cross-part codegree bound
    into the means required by the second local-lemma application. -/
theorem expectedUses_le_of_retention_bounds {D : Nat} (S : FixedSamples P s)
    {B W βco : Rat} (hB : 0 < B) (hs : 0 < s)
    (qFloor cross : Fin m → Rat) (hFloor : ∀ a, 0 < qFloor a)
    (hZ : ∀ f, B * (s : Rat) ≤ AssignmentWeights.normalizer (List.finRange s)
      (S.retained f) (S.joint f))
    (hJoint : ∀ f a j, P.uses f a = true → S.retained f j = true → qFloor a ≤ S.joint f j)
    (hW : ∀ j (a : Fin m),
      ((AssignmentWeights.eligible (List.finRange n) (fun f => P.uses f a) S.retained j).map
        (fun f => 1 / S.joint f j)).sum ≤ W * (D : Rat))
    (hCross : ∀ a b : Fin m, a ≠ b → (P.jointMultiplicity a b : Rat) ≤ cross a * (D : Rat))
    (hRatio : ∀ a, cross a / (B * qFloor a) ≤ βco) :
    ∀ tag ∈ eventList s m,
      AssignmentWeights.expectedUses (List.finRange n) (uses P tag) (List.finRange s)
        S.retained S.joint tag.1 ≤ tagCoeff (W / B) βco tag * ((D : Rat) / (s : Rat)) := by
  have hS := Rat.natCast_pos.mpr hs
  have hBS := Rat.mul_pos hB hS
  intro tag htag
  rcases tag with ⟨j,t⟩
  cases t with
  | inl a =>
    have hx := AssignmentWeights.expectedUses_le_inverseSum
      (List.finRange n) (fun f => P.uses f a) (List.finRange s) S.retained S.joint j hBS
      (fun f h => ⟨S.joint_pos f j (List.mem_filter.mp h).2, hZ f⟩)
    have h := Rat.le_trans hx (Rational.div_mono (hW j a) hBS)
    rw [div_mul_div W (D : Rat) B (s : Rat)] at h
    exact h
  | inr ab =>
    rcases ab with ⟨a,b⟩
    have hab : a ≠ b := of_decide_eq_true ((mem_eventList _).mp htag)
    let filterBoth (f : Fin n) := P.uses f a && P.uses f b
    have hsize : ((AssignmentWeights.eligible (List.finRange n) filterBoth S.retained j).length : Rat) ≤
        cross a * (D : Rat) := by
      apply Rat.le_trans _ (hCross a b hab)
      apply Rat.natCast_le_natCast.mpr
      unfold AssignmentWeights.eligible EdgeParts.jointMultiplicity
      rw [List.countP_eq_length_filter]
      exact List.filter_sublist.length_le
    have h := AssignmentWeights.expectedUses_le_count
      (List.finRange n) filterBoth (List.finRange s) S.retained S.joint j
      hBS (hFloor a) (fun f hf => by
        have hm := List.mem_filter.mp hf
        have hf' : P.uses f a = true ∧ P.uses f b = true := by
          simpa [filterBoth] using (List.mem_filter.mp hm.1).2
        exact ⟨hJoint f a j hf'.1 hm.2, hZ f⟩) hsize
    have hdiv : (cross a * (D : Rat)) / (B * (s : Rat) * qFloor a) =
        (cross a / (B * qFloor a)) * ((D : Rat) / (s : Rat)) := by
      rw [Rat.mul_assoc B, Rat.mul_comm (s : Rat), ← Rat.mul_assoc, div_mul_div]
    rw [hdiv] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (hRatio a)
      (Rational.div_nonneg Rat.natCast_nonneg hS))

/-- The weighted row of Section 5, evaluated on the fixed sample. -/
noncomputable def fixedWeightedRow (S : FixedSamples P s) (good : Fin n → Fin s → Bool)
    (j : Fin s) (a : Fin m) : Rat :=
  LocalSelection.weightedRemaining ((List.finRange n).filter (fun f => good f j && P.uses f a))
    (fun f => (List.finRange m).filter (P.uses f)) a (fun f => 1 / S.joint f j) (S.selected j)

/-- The retained inverse-weight sum is controlled by the weighted row.
    A nonempty retained sum identifies an edge whose retention enforced the row cap. -/
theorem inverseSum_le_of_row_cap (S : FixedSamples P s) (good : Fin n → Fin s → Bool)
    (cap : Rat) (hcap : 0 ≤ cap)
    (hGood : ∀ f j, S.retained f j = true → good f j = true)
    (hpos : ∀ f j, 0 < S.joint f j)
    (hrow : ∀ f j a, S.retained f j = true → P.uses f a = true →
      fixedWeightedRow P S good j a ≤ cap) :
    ∀ j (a : Fin m),
      ((AssignmentWeights.eligible (List.finRange n) (fun f => P.uses f a) S.retained j).map
        (fun f => 1 / S.joint f j)).sum ≤ cap := by
  classical
  intro j a
  let retained := AssignmentWeights.eligible (List.finRange n) (fun f => P.uses f a) S.retained j
  by_cases hnil : retained = []
  · change (retained.map _).sum ≤ cap
    simpa [hnil] using hcap
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hnil
  have hp := List.mem_filter.mp hf
  have hu := (List.mem_filter.mp hp.1).2
  apply Rat.le_trans _ (hrow f j a hp.2 hu)
  unfold fixedWeightedRow LocalSelection.weightedRemaining ratSum AssignmentWeights.eligible
  rw [List.filter_filter, ← AssignmentWeights.sum_ite_eq_sum_filter,
    ← AssignmentWeights.sum_ite_eq_sum_filter]
  apply Rational.sum_le_sum
  intro e _
  cases he : S.retained e j with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    split
    · split
      · exact Rational.div_nonneg (by decide) (hpos e j)
      · exact Rat.le_refl
    · exact Rat.le_refl
  | true =>
    have hRest : ∀ b ∈ (List.finRange m).filter (P.uses e), b ≠ a → S.selected j b := fun b hb _ =>
      S.retains_parts e j he b (List.mem_filter.mp hb).2
    simp only [hGood e j he, Bool.true_and, if_pos hRest]
    exact Rat.le_refl

/-- An auxiliary pair with no co-occurrence contributes zero. For a pair
    that co-occurs, property (E3) gives the stated threshold. -/
theorem cross_bound_of_codegreePartition {n k : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) (hk : H.Uniform k) (D : Nat) (hD : 0 < D)
    (T : Scales.Thresholds (CodegreePartition.LevelCount k))
    (hT : ∀ i, 0 ≤ T.δ i)
    (a b : Fin (CodegreePartition.partList H hk D T).length) (hab : a ≠ b) :
    ((CodegreePartition.parts H hk D T).jointMultiplicity a b : Rat) ≤
      T.δ (CodegreePartition.labelledPart H hk D T a).level.succ * (D : Rat) := by
  let Q := CodegreePartition.parts H hk D T
  by_cases hex : ∃ f, Q.uses f a = true ∧ Q.uses f b = true
  · obtain ⟨f, ha, hb⟩ := hex
    exact Rat.le_of_lt (CodegreePartition.jointMultiplicity_lt H hk D T hD ha hb hab)
  · have hz : Q.jointMultiplicity a b = 0 := by
      unfold EdgeParts.jointMultiplicity
      apply Std.Internal.List.countP_eq_zero_of_forall
      intro f _ hf
      apply hex
      exact ⟨f, by simpa using hf⟩
    change (Q.jointMultiplicity a b : Rat) ≤ _
    rw [hz]
    exact Rat.mul_nonneg (hT _) Rat.natCast_nonneg

end AlonKim.Occupancy
