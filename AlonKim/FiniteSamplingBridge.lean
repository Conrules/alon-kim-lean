import AlonKim.FiniteAuxiliaryReduction
import AlonKim.RetentionCriterion
import AlonKim.SampleIndices
import AlonKim.SamplingLocalReads
import AlonKim.SamplingProductBlocks

/-! The finite form of the original rounding input, with the independent
proposal and retention rules of Section 5 built from it. -/

namespace AlonKim.Reduction

open LocalSelection
open ProductLaw (Configuration product value)
open CodegreePartition
open RetentionCriterion (edgeParts incidentEligible)

variable {n m k r P M R : Nat} {V : Type} {H : MultiHypergraph n V}

/-- The finite old-round input. The random part of the advice is
already included in each coordinate's law. The decoder is allowed
deterministic advice depending on the entire instance. -/
structure FiniteOldRounds (support : Fin m → List V) (v : Fin m → Rat)
    (r P M R : Nat) (intensity eta C : Rat) where
  Input : Type
  Payload : Type
  laws : Fin P → Fin m → FiniteLaw Input
  mark : Input → Nat
  raw : Input → Payload
  decode : Fin P → Fin m → RadiusView (Fin m) (Nat × Payload) → Prop
  old_matching : ∀ d inputs,
    IsMatching support (radiusDecision (List.finRange m) support (mark ∘ inputs)
      M (raw ∘ inputs) R (decode d))
  mark_activity : ∀ d a,
    ((laws d) a).probability (fun x => 0 < mark x) ≤ intensity * v a
  small_cap : ∀ a, (support a).length ≤ r → ∀ d,
    (product (laws d)).probability (fun o =>
      radiusDecision (List.finRange m) support (mark ∘ value o)
        M (raw ∘ value o) R (decode d) a) ≤ v a / C
  averaged : ∀ a, (support a).length ≤ r →
    (1 - eta) * (P : Rat) * (v a / C) ≤
      ratSum (List.finRange P) (fun d =>
        (product (laws d)).probability (fun o =>
          radiusDecision (List.finRange m) support (mark ∘ value o)
            M (raw ∘ value o) R (decode d) a))

namespace FiniteOldRounds

variable {support : Fin m → List V} {v : Fin m → Rat} {intensity eta C : Rat}
variable (S : FiniteOldRounds support v r P M R intensity eta C)

abbrev oldEvent (d : Fin P) (o : Configuration S.Input m) (a : Fin m) : Prop :=
  radiusDecision (List.finRange m) support (S.mark ∘ value o)
    M (S.raw ∘ value o) R (S.decode d) a

noncomputable def oldMarginal (a : Fin m) (d : Fin P) : Rat :=
  (product (S.laws d)).probability (fun o => S.oldEvent d o a)

noncomputable def deficit (a : Fin m) (d : Fin P) : Rat :=
  if (support a).length ≤ r then 1 - C * S.oldMarginal a d / v a else 0

theorem deficit_nonneg (hC : 0 < C) (hv : ∀ a, 0 < v a) (a : Fin m) (d : Fin P) :
    0 ≤ S.deficit a d := by
  unfold deficit
  split
  · rename_i ha
    have h := (Rational.le_div_iff hC).mp (S.small_cap a ha d)
    have hprod : C * S.oldMarginal a d ≤ v a := by
      rw [Rat.mul_comm]
      exact h
    have hdiv : C * S.oldMarginal a d / v a ≤ 1 :=
      (Rational.div_le_iff (hv a)).mpr (by simpa only [Rat.one_mul] using hprod)
    exact (Rat.le_iff_sub_nonneg _ _).mp hdiv
  · exact Rat.le_refl

theorem deficit_sum_le (hC : 0 < C) (heta : 0 ≤ eta) (hv : ∀ a, 0 < v a) (a : Fin m) :
    ratSum (List.finRange P) (S.deficit a) ≤ eta * (P : Rat) := by
  by_cases ha : (support a).length ≤ r
  · have hp := S.averaged a ha
    let ratio := C / v a
    have hratio : 0 ≤ ratio := Rational.div_nonneg (Rat.le_of_lt hC) (hv a)
    have hinv : (v a / C) * ratio = 1 := by
      have h₁ := Rat.div_mul_cancel (a := v a) (Rat.ne_of_gt hC)
      have h₂ := Rat.div_mul_cancel (a := C) (Rat.ne_of_gt (hv a))
      have h₃ := Rat.div_mul_cancel (a := v a) (Rat.ne_of_gt (hv a))
      dsimp [ratio]
      simp only [Rat.div_def] at h₁ h₂ h₃ ⊢
      have hCinv := Rat.mul_inv_cancel C (Rat.ne_of_gt hC)
      have hvinv := Rat.mul_inv_cancel (v a) (Rat.ne_of_gt (hv a))
      grind
    have hscaled := Rat.mul_le_mul_of_nonneg_right hp hratio
    change ((1 - eta) * (P : Rat) * (v a / C)) * ratio ≤
      ratSum (List.finRange P) (S.oldMarginal a) * ratio at hscaled
    rw [Rat.mul_assoc, hinv, Rat.mul_one] at hscaled
    have hdef : S.deficit a = fun d => 1 + (-ratio) * S.oldMarginal a d := by
      funext d
      unfold deficit
      rw [if_pos ha]
      dsimp [ratio]
      simp only [Rat.div_def, Rat.sub_eq_add_neg]
      grind
    rw [hdef, ratSum_add, ratSum_const, List.length_finRange, Rat.mul_one, ratSum_mul_left]
    grind
  · have hdef : S.deficit a = fun _ => 0 := by funext d; simp [deficit, ha]
    rw [hdef, ratSum_zero]
    exact Rat.mul_nonneg heta Rat.natCast_nonneg

theorem oldMarginal_ge_of_deficit (hC : 0 < C) {a : Fin m} {d : Fin P}
    (ha : (support a).length ≤ r) (hv : 0 < v a) {theta : Rat}
    (hgood : S.deficit a d ≤ theta) : (1 - theta) * v a / C ≤ S.oldMarginal a d := by
  unfold deficit at hgood
  rw [if_pos ha] at hgood
  have h : 1 - theta ≤ C * S.oldMarginal a d / v a := by grind
  have h' := (Rational.le_div_iff hv).mp h
  apply (Rational.div_le_iff hC).mpr
  rwa [Rat.mul_comm (S.oldMarginal a d)] 

/-- Adjoin one independent Bernoulli proposal flag with probability
(theta times the adjusted part weight) to each coordinate. -/
def proposalLaws (theta : Rat) (hp₀ : ∀ a, 0 ≤ theta * v a)
    (hp₁ : ∀ a, theta * v a ≤ 1) : Fin m → FiniteLaw Bool :=
  fun a => bernoulliLaw (theta * v a) (hp₀ a) (hp₁ a)

def groupedLaws (d : Fin P) (bernoulli : Fin m → FiniteLaw Bool) :
    Fin m → FiniteLaw (S.Input × Bool) :=
  fun a => (S.laws d a).product (bernoulli a)

def kernel (d : Fin P) : RadiusSelectionKernel (Fin m) V (S.Input × Bool) S.Payload where
  support := support
  markCap := M
  radius := R
  mark := S.mark ∘ Prod.fst
  raw := S.raw ∘ Prod.fst
  proposes x := x.2 = true
  decidePart := S.decode d

abbrev choice (d : Fin P) (o : Configuration (S.Input × Bool) m) : Fin m → Prop :=
  (S.kernel d).selected (List.finRange m) (value o)

theorem choice_matching (d : Fin P) (o : Configuration (S.Input × Bool) m) :
    IsMatching support (S.choice d o) := by
  apply selected_isMatching
  exact S.old_matching d (fun a => (value o a).1)

private theorem probability_at {A : Type} {m : Nat} (L : Fin m → FiniteLaw A)
    (a : Fin m) (event : A → Prop) :
    (product L).probability (fun o => event (value o a)) = (L a).probability event := by
  classical
  have h := ProductLaw.expectation_value L a (fun x => if event x then (1 : Rat) else 0)
  simpa only [FiniteLaw.expectation_indicator, Rat.one_mul] using h

theorem proposal_probability (d : Fin P) (theta : Rat) (hp₀ : ∀ a, 0 ≤ theta * v a)
    (hp₁ : ∀ a, theta * v a ≤ 1) (a : Fin m) :
    (product (S.groupedLaws d (proposalLaws theta hp₀ hp₁))).probability
      (fun o => (value o a).2 = true) = theta * v a := by
  rw [probability_at _ a (fun x : S.Input × Bool => x.2 = true)]
  change ((S.laws d a).product (bernoulliLaw (theta * v a) (hp₀ a) (hp₁ a))).probability
    (fun x => x.2 = true) = _
  rw [FiniteLaw.probability_product_snd _ _ (fun b : Bool => b = true)]
  exact bernoulliLaw_probability_true _ _ _

theorem activity_le (d : Fin P) (theta : Rat) (hp₀ : ∀ a, 0 ≤ theta * v a)
    (hp₁ : ∀ a, theta * v a ≤ 1) (a : Fin m) :
    ((S.groupedLaws d (proposalLaws theta hp₀ hp₁)) a).probability (S.kernel d).active ≤
      (intensity + theta) * v a := by
  let L := (S.laws d a).product (bernoulliLaw (theta * v a) (hp₀ a) (hp₁ a))
  change L.probability (fun o => 0 < S.mark o.1 ∨ o.2 = true) ≤ _
  have hlo := L.probability_or_le (fun o => 0 < S.mark o.1) (fun o => o.2 = true)
  change _ ≤ ((S.laws d a).product _).probability (fun x => 0 < S.mark x.1) +
    ((S.laws d a).product _).probability (fun x => x.2 = true) at hlo
  rw [FiniteLaw.probability_product_fst _ _ (fun x : S.Input => 0 < S.mark x),
    FiniteLaw.probability_product_snd _ _ (fun b : Bool => b = true),
    bernoulliLaw_probability_true] at hlo
  exact Rat.le_trans hlo (by rw [Rat.add_mul]; exact (Rat.add_le_add_right).mpr (S.mark_activity d a))

private theorem original_probability (d : Fin P) (a : Fin m) (B : Fin m → FiniteLaw Bool) :
    (product (S.groupedLaws d B)).probability
      (fun o => (S.kernel d).oldSelected (List.finRange m) (value o) a) =
      S.oldMarginal a d := by
  unfold groupedLaws oldMarginal
  rw [probability_zipSample]
  have heq : (fun p : Configuration S.Input m × Configuration Bool m =>
      (S.kernel d).oldSelected (List.finRange m) (value (zipSample p.1 p.2)) a) =
      (fun p : Configuration S.Input m × Configuration Bool m => S.oldEvent d p.1 a) := by
    funext p
    unfold RadiusSelectionKernel.oldSelected kernel
    simp only [Function.comp_def, sampleAt_zipSample]
    rfl
  rw [heq]
  exact FiniteLaw.probability_product_fst _ _ (fun o => S.oldEvent d o a)

set_option maxHeartbeats 650000 in
open Classical in
theorem selected_marginal_bounds (d : Fin P) (theta : Rat) (hθ : 0 ≤ theta)
    (hp₁ : ∀ a, theta * v a ≤ 1) (hv : ∀ a, 0 ≤ v a)
    (hLoad : ∀ x, ratSum (List.finRange m) (fun b => if x ∈ support b then v b else 0) ≤ 1)
    (a : Fin m) (ha : (support a).length ≤ k) :
    let law := product (S.groupedLaws d (proposalLaws theta (fun a => Rat.mul_nonneg hθ (hv a)) hp₁))
    let ma := law.probability (fun o => S.choice d o a)
    (1 - (k : Rat) * theta) * S.oldMarginal a d ≤ ma ∧
      (1 - (k : Rat) * theta) * (theta * v a) ≤ ma := by
  classical
  let B := proposalLaws theta (fun a => Rat.mul_nonneg hθ (hv a)) hp₁
  let law := product (S.groupedLaws d B)
  let events (b : Fin m) (x : Configuration (S.Input × Bool) m) := (value x b).2 = true
  let old (o : Configuration (S.Input × Bool) m) :=
    (S.kernel d).oldSelected (List.finRange m) (value o)
  let blocked := closedNeighbours (List.finRange m) support a
  let except := blocked.filter (fun b => @decide (b ≠ a) (Classical.propDecidable _))
  have hprob : ∀ b, law.probability (events b) = theta * v b :=
    fun b => S.proposal_probability d theta (fun a => Rat.mul_nonneg hθ (hv a)) hp₁ b
  have hbudget : ratSum blocked (law.probability ∘ events) ≤ (k : Rat) * theta := by
    have heq : ratSum blocked (law.probability ∘ events) = theta * ratSum blocked v := by
      rw [← ratSum_mul_left]
      exact ratSum_congr fun b _ => hprob b
    rw [heq, Rat.mul_comm (k : Rat)]
    have hc := ratSum_closedNeighbours_mul_weight_le_of_load
      (items := List.finRange m) (support := support) (weight := v)
      a (K := 1) (by decide) (fun b _ => hv b) hLoad
    simp only [Rat.one_mul] at hc
    exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hc (Rat.natCast_le_natCast.mpr ha)) hθ
  have hExcept : ratSum except (law.probability ∘ events) ≤ (k : Rat) * theta := by
    apply Rat.le_trans _ hbudget
    unfold except
    rw [ratSum_filter_where]
    apply ratSum_mono
    intro b _
    split
    · exact Rat.le_refl
    · exact law.probability_nonneg _
  constructor
  · have hind := probability_grouped_old_and_proposal (S.laws d) B
      (fun input => radiusDecision (List.finRange m) support (S.mark ∘ input)
        M (S.raw ∘ input) R (S.decode d) a)
      (fun proposed => ∀ b ∈ blocked, proposed b ≠ true)
    have h := marginal_probability_selected_ge_original law support old events a blocked
      (fun b hb => mem_closedNeighbours.mpr ⟨List.mem_finRange b, hb⟩) hbudget hind
    change (1 - (k : Rat) * theta) * law.probability (fun o => old o a) ≤
      law.probability (fun o => S.choice d o a) at h
    rwa [S.original_probability d a B] at h
  · have hind : law.IndependentFamily events :=
      ProductLaw.independentFamily_coordinate (S.groupedLaws d B)
        (fun _ (x : S.Input × Bool) => x.2 = true)
    have h := marginal_probability_selected_ge_proposal law support old events a except
      hind (by simp [except]) (fun b hba hb => by
        apply List.mem_filter.mpr
        exact ⟨mem_closedNeighbours.mpr ⟨List.mem_finRange b, hb⟩,
          @decide_eq_true (b ≠ a) (Classical.propDecidable _) hba⟩) hExcept
    rw [hprob a] at h
    exact h

end FiniteOldRounds
section Parts

variable (E : EdgeParts H m)

@[simp] theorem mem_edgeParts (f : Fin n) (a : Fin m) :
    a ∈ edgeParts E f ↔ E.uses f a = true := by
  simp [edgeParts]

theorem edgeParts_nonempty (f : Fin n) : (edgeParts E f) ≠ [] := by
  obtain ⟨a, ha, _⟩ := E.cover (List.head_mem (H.nonempty f))
  have hx := (mem_edgeParts E f a).mpr ha
  intro h
  simp [h] at hx

theorem partRank_le (hRank : H.RankLE k) (a : Fin m) : (E.vertices a).length ≤ k := by
  obtain ⟨f, hf⟩ := E.used a
  exact Nat.le_trans ((E.nodup a).length_le_of_subset (fun _ hu => E.contained hf hu)) (hRank f)

theorem parts_isMatching (f : Fin n) : IsMatching E.vertices (· ∈ edgeParts E f) := by
  intro a b ha hb hne hm
  obtain ⟨u, hau, hbu⟩ := hm
  exact hne (E.unique_part ((mem_edgeParts E f a).mp ha) ((mem_edgeParts E f b).mp hb) hau hbu)

open Classical in
theorem weight_le_one_of_load [DecidableEq V] {v : Fin m → Rat}
    (hv : ∀ a, 0 ≤ v a)
    (hLoad : ∀ x, ratSum (List.finRange m) (fun b => if x ∈ E.vertices b then v b else 0) ≤ 1)
    (a : Fin m) : v a ≤ 1 := by
  let x := (E.vertices a).head (E.nonempty a)
  have hx : x ∈ E.vertices a := List.head_mem (E.nonempty a)
  let weight (b : Fin m) := if x ∈ E.vertices b then v b else 0
  have hnonneg : ∀ b ∈ List.finRange m, 0 ≤ weight b := by
    intro b _
    unfold weight
    split
    · exact hv b
    · exact Rat.le_refl
  have hterm := ratSum_ge_term (g := weight) (List.mem_finRange a) hnonneg
  simp only [weight, if_pos hx] at hterm
  exact Rat.le_trans hterm (hLoad x)

end Parts

namespace FiniteOldRounds

variable {v : Fin m → Rat} {intensity eta C : Rat}
variable (E : EdgeParts H m)
variable (S : FiniteOldRounds E.vertices v r P M R intensity eta C)

noncomputable def eligibleIndex (theta : Rat) (f : Fin n) (d : Fin P) : Bool :=
  @decide (∀ a ∈ edgeParts E f, S.deficit a d ≤ theta) (Classical.propDecidable _)

theorem eligibleIndex_spec {theta : Rat} {f : Fin n} {d : Fin P} :
    eligibleIndex E S theta f d = true ↔ ∀ a ∈ edgeParts E f, S.deficit a d ≤ theta := by
  simp [eligibleIndex]

theorem count_eligibleIndices (hRank : H.RankLE k) (hC : 0 < C) (hv : ∀ a, 0 < v a)
    {theta : Rat} (hθ : 0 < theta) (heta : eta = theta * theta) (f : Fin n) :
    (1 - (k : Rat) * theta) * (P : Rat) ≤
      ((List.finRange P).countP (eligibleIndex E S theta f) : Rat) := by
  have hn := RetentionCriterion.edgeParts_length_le E f
  have hdef := S.deficit_nonneg hC hv
  have he0 : 0 ≤ eta := by
    rw [heta]
    exact Rat.mul_nonneg (Rat.le_of_lt hθ) (Rat.le_of_lt hθ)
  have havg := S.deficit_sum_le hC he0 hv
  have h := goodIndexCount_ge_of_deficits (List.finRange P) (edgeParts E f) S.deficit
    hθ (Nat.le_trans hn (hRank f)) (fun a _ d _ => hdef a d) (fun a _ => by
      simpa only [← heta, List.length_finRange] using havg a)
  have he : eligibleIndex E S theta f = (fun d =>
      @decide (∀ a ∈ edgeParts E f, S.deficit a d ≤ theta) (Classical.propDecidable _)) := rfl
  rw [he, List.countP_eq_length_filter]
  simpa only [List.length_finRange, countWhere] using h

open Classical in
theorem joint_floor (d : Fin P) (theta : Rat) (hθ : 0 ≤ theta) (hBudget : (k : Rat) * theta ≤ 1)
    (hp₁ : ∀ a, theta * v a ≤ 1) (hv : ∀ a, 0 ≤ v a)
    (hLoad : ∀ x, ratSum (List.finRange m) (fun b => if x ∈ (E).vertices b then v b else 0) ≤ 1)
    (hRank : H.RankLE k) (f : Fin n) (base : Rat) (hbase : 0 ≤ base)
    (hle : ∀ a ∈ edgeParts E f, base ≤ theta * v a) :
    let law := product (S.groupedLaws d (proposalLaws theta (fun a => Rat.mul_nonneg hθ (hv a)) hp₁))
    (1 - (k : Rat) * theta) * base ^ k ≤ RetentionCriterion.joint E law (S.choice d) f := by
  let B := proposalLaws theta (fun a => Rat.mul_nonneg hθ (hv a)) hp₁
  let law := product (S.groupedLaws d B)
  let events (b : Fin m) (x : Configuration (S.Input × Bool) m) := (value x b).2 = true
  let old (o : Configuration (S.Input × Bool) m) :=
    (S.kernel d).oldSelected (List.finRange m) (value o)
  have hind : law.IndependentFamily events :=
    ProductLaw.independentFamily_coordinate (S.groupedLaws d B)
      (fun _ (x : S.Input × Bool) => x.2 = true)
  have hd : (edgeParts E f).Nodup := (List.nodup_finRange m).filter _
  have hinside (a : Fin m) (ha : a ∈ edgeParts E f) : (E).vertices a ⊆ H.vertices f :=
    fun _ hu => (E).contained ((mem_edgeParts E f a).mp ha) hu
  have hparts : (edgeParts E f).length ≤ k :=
    Nat.le_trans (RetentionCriterion.edgeParts_length_le E f) (hRank f)
  have h1 : base ≤ 1 := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (edgeParts_nonempty E f)
    exact Rat.le_trans (hle a ha) (hp₁ a)
  rw [Rat.mul_comm (k : Rat)]
  exact jointSelectionProbability_ge_of_fractional_load law (List.finRange m) (edgeParts E f)
    (E).vertices (H.vertices f) old events v k theta base hθ
    (by rw [Rat.mul_comm]; exact hBudget) (fun a _ => hv a) List.mem_finRange hLoad
    (fun a _ => S.proposal_probability d theta (fun t => Rat.mul_nonneg hθ (hv t)) hp₁ a)
    hind hd (parts_isMatching E f) (hRank f) hparts hinside hbase h1 hle

end FiniteOldRounds

/-- The constant from the resampling estimate may be chosen before any
specific partition or codegree threshold is known. -/
def resamplingConstant (k M R : Nat) (rate : Rat) : Rat :=
  let K₁ := (1 + 2 * (k * M)) * (2 * (k * M) + 1) ^ R + 2 * k
  let K₂ := 1 + 2 * ratSum (List.range (R + 1))
      (fun length => (rate * (k : Rat)) ^ (length + 1))
  (1 / 2 : Rat) * (K₁ : Rat) * K₂ * (k : Rat)

open Classical in
theorem variance_of_kernel_of_array {Input Data F : Type}
    (laws : Fin m → FiniteLaw Input)
    (kernel : RadiusSelectionKernel (Fin m) V Input Data)
    (edges : List F) (parts : F → List (Fin m)) (a : Fin m)
    (v : Fin m → Rat) (k D : Nat) (rate δ q : Rat)
    (hrate : 0 ≤ rate) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hPartRank : ∀ b, (kernel.support b).length ≤ k) (hnonempty : ∀ b, kernel.support b ≠ [])
    (hold : ∀ inputs, IsMatching kernel.support (kernel.oldSelected (List.finRange m) inputs))
    (hv : ∀ b, 0 ≤ v b)
    (hLoad : ∀ x, ratSum (List.finRange m)
      (fun b => if x ∈ kernel.support b then v b else 0) ≤ 1)
    (hActivity : ∀ b, (laws b).probability kernel.active ≤ rate * v b)
    (hEdgeRank : ∀ f ∈ edges, (parts f).length ≤ k)
    (hDegree : edges.length ≤ D)
    (hCodegree : ∀ b, (countWhere edges (fun f => b ≠ a ∧ b ∈ parts f) : Rat) ≤ δ * (D : Rat)) :
    let law := product laws
    let selected := fun s => kernel.selected (List.finRange m) (value s)
    let Q := jointSelectionProbability law selected parts
    (∀ f ∈ edges, q ≤ Q f) →
    law.variance (fun s => weightedRemaining edges parts a (fun f => (Q f)⁻¹) (selected s)) ≤
      resamplingConstant k kernel.markCap kernel.radius rate * δ * (D : Rat) * (D : Rat) / (q * q) := by
  generalize hL : (List.finRange m).map laws = L
  have hlen : m = L.length := by rw [← hL]; simp
  subst m
  have hget : L.get = laws := by
    funext i
    have heq : L.get i = (List.finRange L.length |>.map laws)[i.val]'(by simp) :=
      List.getElem_of_eq hL.symm (by simp)
    simpa using heq
  subst laws
  rw [ProductLaw.product_of_list_eq]
  exact variance_weightedRemaining_le_of_radius_kernel_codegree
    kernel edges parts a v k D rate δ q hrate hδ hq hPartRank hnonempty hold hv hLoad
    hActivity hEdgeRank hDegree hCodegree

section ActualPartition

variable [DecidableEq V]
variable (H : MultiHypergraph n V) (hu : H.Uniform k) (D : Nat)
variable (T : Scales.Thresholds (LevelCount k))

local notation "E" => parts H hu D T
local notation "Part" => Fin (List.length (partList H hu D T))

noncomputable def partIncrement (theta : Rat) (a : Part) : Rat :=
  Scales.levelIncrement k theta (T.δ (labelledPart H hu D T a).level.castSucc)

noncomputable def partitionWeight (theta : Rat) : Part → Rat :=
  (E).adjustedWeight D theta (increments T theta)

private theorem increment_eq (theta : Rat) (a : Part) :
    increments T theta ((E).partLevel a) = partIncrement H hu D T theta a := by
  unfold increments partIncrement
  exact dif_pos (labelledPart H hu D T a).level.isLt

theorem partitionWeight_ge_increment (hD : 0 < D) {theta : Rat} (hθ : 0 ≤ theta) (a : Part) :
    partIncrement H hu D T theta a / (1 + theta) ≤ partitionWeight H hu D T theta a := by
  have h := (E).adjustedWeight_lower_bound hD hθ (increments T theta) a
  rwa [increment_eq] at h

theorem partitionWeight_pos (hD : 0 < D) {theta : Rat} (hθ : 0 < theta) (a : Part) :
    0 < partitionWeight H hu D T theta a := by
  apply Rational.lt_of_lt_of_le _ (partitionWeight_ge_increment H hu D T hD (Rat.le_of_lt hθ) a)
  apply (Rat.lt_div_iff (Rational.one_add_pos (Rat.le_of_lt hθ))).mpr
  rw [Rat.zero_mul]
  exact (Scales.levelIncrement_spec k hθ _).1

theorem normalizedWeight_le_partitionWeight {theta : Rat} (hθ : 0 < theta) (a : Part) :
    (((E).multiplicity a : Rat) / (D : Rat)) / (1 + theta) ≤ partitionWeight H hu D T theta a := by
  unfold partitionWeight EdgeParts.adjustedWeight
  apply Rational.div_mono _ (Rational.one_add_pos (Rat.le_of_lt hθ))
  have hpos : 0 < partIncrement H hu D T theta a :=
    (Scales.levelIncrement_spec k hθ (T.δ (labelledPart H hu D T a).level.castSucc)).1
  rw [increment_eq]
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  change 0 ≤ (E).weight D a + _ - (E).weight D a
  grind

open Classical in
theorem partitionWeight_load (hD : 0 < D) (hDegree : H.DegreeLE D)
    {theta : Rat} (hθ : 0 < theta) (hTpos : ∀ i, 0 < T.δ i) :
    ∀ z, ratSum (List.finRange (partList H hu D T).length)
      (fun a => if z ∈ (E).vertices a then partitionWeight H hu D T theta a else 0) ≤ 1 := by
  intro z
  have h := sum_adjustedWeight_le_one_of_increments H hu D T hD hDegree hθ z (fun i => hTpos i.castSucc)
  let test (a : Part) := z ∈ (E).vertices a
  have he : (fun a : Part => decide (test a)) =
      (fun a : Part => @decide (test a) (Classical.propDecidable _)) := by
    funext a
    by_cases hp : test a
    · exact (@decide_eq_true _ _ hp).trans (@decide_eq_true _ (Classical.propDecidable _) hp).symm
    · exact (@decide_eq_false _ _ hp).trans (@decide_eq_false _ (Classical.propDecidable _) hp).symm
  change ratSum ((List.finRange _).filter (fun a : Part => decide (test a)))
    (partitionWeight H hu D T theta) ≤ 1 at h
  rw [he, ratSum_filter_where] at h
  have heq := ratSum_congr (items := List.finRange _) (fun (a : Part) _ =>
    congrArg (fun d => @ite Rat (test a) d (partitionWeight H hu D T theta a) 0)
      (Subsingleton.elim (List.instDecidableMemOfLawfulBEq z ((E).vertices a)) (Classical.propDecidable _)))
  exact heq ▸ h

private theorem proposal_weight_le_one (hD : 0 < D) (hDegree : H.DegreeLE D)
    {theta : Rat} (hθ : 0 < theta) (hθ1 : theta < 1) (hTpos : ∀ i, 0 < T.δ i) (a : Part) :
    theta * partitionWeight H hu D T theta a ≤ 1 := by
  have hv := fun b => Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ b)
  have hLoad := partitionWeight_load H hu D T hD hDegree hθ hTpos
  have hv1 := weight_le_one_of_load E hv hLoad a
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hv1 (Rat.le_of_lt hθ))
    (by rw [Rat.mul_one]; exact Rat.le_of_lt hθ1)

variable {theta intensity C : Rat}

set_option Elab.async false in
set_option maxHeartbeats 1000000 in
noncomputable def partitionLaw (rounds : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hD : 0 < D) (hDegree : H.DegreeLE D)
    (hθ : 0 < theta) (hθ1 : theta < 1) (hTpos : ∀ i, 0 < T.δ i) (d : Fin P) :
    Part → FiniteLaw (rounds.Input × Bool) :=
  rounds.groupedLaws d (FiniteOldRounds.proposalLaws (v := partitionWeight H hu D T theta) theta
    (fun (a : Part) => Rat.mul_nonneg (Rat.le_of_lt hθ)
      (Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ a)))
    (proposal_weight_le_one H hu D T hD hDegree hθ hθ1 hTpos))

theorem part_increments_same {f : Fin n} {a b : Part} (ha : a ∈ edgeParts E f)
    (hb : b ∈ edgeParts E f) :
    partIncrement H hu D T theta a = partIncrement H hu D T theta b := by
  rw [← increment_eq, ← increment_eq,
    (E).level_eq ((mem_edgeParts E f a).mp ha), (E).level_eq ((mem_edgeParts E f b).mp hb)]

set_option maxHeartbeats 1000000 in
theorem joint_ge_partitionFloor (rounds : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hD : 0 < D) (hDegree : H.DegreeLE D)
    (hθ : 0 < theta) (hθ1 : theta < 1) (hkθ : (k : Rat) * theta < 1) (hTpos : ∀ i, 0 < T.δ i)
    (d : Fin P) (f : Fin n) (a : Part) (ha : a ∈ edgeParts E f) :
    jointFloorAt k theta T (labelledPart H hu D T a).level ≤
      RetentionCriterion.joint E (product (partitionLaw H hu D T rounds hD hDegree hθ hθ1 hTpos d))
        (rounds.choice d) f := by
  let ν := partIncrement H hu D T theta a
  let base := theta * ν / (1 + theta)
  have hν : 0 ≤ ν := Rat.le_of_lt (Scales.levelIncrement_spec k hθ _).1
  have hbase : 0 ≤ base :=
    Rational.div_nonneg (Rat.mul_nonneg (Rat.le_of_lt hθ) hν) (Rational.one_add_pos (Rat.le_of_lt hθ))
  have hle (b : Part) (hb : b ∈ edgeParts E f) : base ≤ theta * partitionWeight H hu D T theta b := by
    have hu₀ := partitionWeight_ge_increment H hu D T hD (Rat.le_of_lt hθ) b
    rw [← part_increments_same H hu D T ha hb] at hu₀
    have hh := Rat.mul_le_mul_of_nonneg_left hu₀ (Rat.le_of_lt hθ)
    have heq : base = theta * (ν / (1 + theta)) := by dsimp [base]; simp [Rat.div_def, Rat.mul_assoc]
    rwa [heq]
  apply rounds.joint_floor E d theta (Rat.le_of_lt hθ) (Rat.le_of_lt hkθ)
    (proposal_weight_le_one H hu D T hD hDegree hθ hθ1 hTpos)
    (fun b => Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ b))
    _
    hu.rankLE f base hbase hle
  intro x
  have h := partitionWeight_load H hu D T hD hDegree hθ hTpos x
  refine (ratSum_congr (fun b _ => ?_)) ▸ h
  split <;> rfl

/-- The number still used after filtering by an eligible index is
at most its two-part co-occurrence count. -/
theorem incident_codegree_le (eligible : Fin n → Bool) (a b : Part) :
    countWhere (incidentEligible E eligible a) (fun f => b ≠ a ∧ b ∈ edgeParts E f) ≤
      (E).jointMultiplicity a b := by
  classical
  unfold countWhere EdgeParts.jointMultiplicity
  rw [List.countP_eq_length_filter]
  change ((incidentEligible E eligible a).filter _).length ≤ _
  have hnd : (incidentEligible E eligible a).Nodup := (List.nodup_finRange n).filter _
  apply List.Nodup.length_le_of_subset (hnd.filter _)
  intro f hf
  obtain ⟨hf', hcond⟩ := List.mem_filter.mp hf
  have hb := (@of_decide_eq_true (b ≠ a ∧ b ∈ edgeParts E f)
      (Classical.propDecidable _) hcond).2
  obtain ⟨hf'', hc⟩ := List.mem_filter.mp hf'
  exact List.mem_filter.mpr ⟨hf'', Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp hc).2, (mem_edgeParts E f b).mp hb⟩⟩

set_option maxHeartbeats 1000000 in
open Classical in
theorem partition_variance (S : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hD : 0 < D) (hDegree : H.DegreeLE D) (hIntensity : 0 ≤ intensity)
    (hθ : 0 < theta) (hθ1 : theta < 1) (hkθ : (k : Rat) * theta < 1) (hTpos : ∀ i, 0 < T.δ i)
    (d : Fin P) (a : Part)
    (hq : 0 < jointFloorAt k theta T (labelledPart H hu D T a).level) :
    let law := product (partitionLaw H hu D T S hD hDegree hθ hθ1 hTpos d)
    let q := jointFloorAt k theta T (labelledPart H hu D T a).level
    law.variance (RetentionCriterion.row E law (S.eligibleIndex E theta · d) (S.choice d) a) ≤
      resamplingConstant k M R (intensity + theta) * T.δ (labelledPart H hu D T a).level.succ *
        (D : Rat) * (D : Rat) / (q * q) := by
  let L := partitionLaw H hu D T S hD hDegree hθ hθ1 hTpos d
  let law := product L
  let eligible := (S.eligibleIndex E theta · d)
  let w := partitionWeight H hu D T theta
  let δ := T.δ (labelledPart H hu D T a).level.succ
  let q := jointFloorAt k theta T (labelledPart H hu D T a).level
  have hCode (b : Part) :
      (countWhere (incidentEligible E eligible a) (fun f => b ≠ a ∧ b ∈ edgeParts E f) : Rat) ≤
        δ * (D : Rat) := by
    by_cases hb : b = a
    · subst b
      have hz : countWhere (incidentEligible E eligible a) (fun f => a ≠ a ∧ a ∈ edgeParts E f) = 0 := by
        simp [countWhere]
      rw [hz]
      exact Rat.mul_nonneg (Rat.le_of_lt (hTpos _)) Rat.natCast_nonneg
    · exact Rat.le_trans (Rat.natCast_le_natCast.mpr
        (incident_codegree_le H hu D T eligible a b))
        (Occupancy.cross_bound_of_codegreePartition H hu D hD T (fun i => Rat.le_of_lt (hTpos i))
          a b (fun hab => hb hab.symm))
  have hDegree' : (incidentEligible E eligible a).length ≤ D :=
    Nat.le_trans (RetentionCriterion.incidentEligible_length_le E eligible a)
      ((E).multiplicity_le_maxDegree a D hDegree)
  have hPart : ∀ b : Part, ((E).vertices b).length ≤ k := partRank_le E hu.rankLE
  have hEdge (f : Fin n) (_ : f ∈ incidentEligible E eligible a) : (edgeParts E f).length ≤ k :=
    Nat.le_trans (RetentionCriterion.edgeParts_length_le E f) (hu.rankLE f)
  have hfloor (f : Fin n) (hf : f ∈ incidentEligible E eligible a) :
      q ≤ RetentionCriterion.joint E law (S.choice d) f :=
    joint_ge_partitionFloor H hu D T S hD hDegree hθ hθ1 hkθ hTpos d f a
      ((mem_edgeParts E f a).mpr (Bool.and_eq_true_iff.mp (List.mem_filter.mp hf).2).2)
  have hLoad (x : V) :
      ratSum (List.finRange _) (fun b : Part =>
        @ite Rat (x ∈ (E).vertices b) (Classical.propDecidable _) (w b) 0) ≤ 1 := by
    have h := partitionWeight_load H hu D T hD hDegree hθ hTpos x
    refine (ratSum_congr (fun b _ => ?_)) ▸ h
    by_cases hx : x ∈ (E).vertices b <;> simp only [w, hx, if_true, if_false]
  have h := variance_of_kernel_of_array L (S.kernel d) (incidentEligible E eligible a)
    (edgeParts E) a w k D (intensity + theta) δ q (Rat.add_nonneg hIntensity (Rat.le_of_lt hθ))
    (Rat.le_of_lt (hTpos _)) hq hPart (E).nonempty (fun input => S.old_matching d (fun b => (input b).1))
    (fun b => Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ b))
    (by
      intro x
      refine (ratSum_congr (fun b _ => ?_)) ▸ hLoad x
      by_cases hx : x ∈ (E).vertices b
      · have hy : x ∈ (S.kernel d).support b := hx
        simp only [hx, hy, if_true]
      · have hy : x ∉ (S.kernel d).support b := hx
        simp only [hx, hy, if_false])
    (S.activity_le d theta (fun b => Rat.mul_nonneg (Rat.le_of_lt hθ)
      (Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ b)))
      (proposal_weight_le_one H hu D T hD hDegree hθ hθ1 hTpos))
    hEdge hDegree' hCode hfloor
  change law.variance (RetentionCriterion.row E law eligible (S.choice d) a) ≤ _
  have he : RetentionCriterion.row E law eligible (S.choice d) a =
      (fun o => weightedRemaining (incidentEligible E eligible a) (edgeParts E) a
        (fun f => (RetentionCriterion.joint E law (S.choice d) f)⁻¹) (S.choice d o)) := by
    funext o
    simp only [RetentionCriterion.row, Rat.div_def, Rat.one_mul]
  rw [he]
  exact h

def marginalFloorAt (k : Nat) (theta C : Rat) (T : Scales.Thresholds (LevelCount k))
    (i : Fin (LevelCount k)) : Rat :=
  Scales.marginalProbabilityFloor k theta C (Scales.levelIncrement k theta (T.δ i.castSucc))

theorem partitionFloors_pos (hθ : 0 < theta) (hC : 0 < C)
    (hθ1 : theta < 1) (hkθ : (k : Rat) * theta < 1) (i : Fin (LevelCount k)) :
    0 < jointFloorAt k theta T i ∧ 0 < marginalFloorAt k theta C T i := by
  exact Scales.probability_floors_pos k hθ hC
    (Scales.levelIncrement_spec k hθ (T.δ i.castSucc)).1 hθ1 hkθ

set_option maxHeartbeats 1000000 in
theorem partition_marginal_bounds (S : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hD : 0 < D) (hDegree : H.DegreeLE D) (hθ : 0 < theta) (hθ1 : theta < 1)
    (hkθ : (k : Rat) * theta < 1) (hTpos : ∀ i, 0 < T.δ i) (d : Fin P) (a : Part) :
    let law := product (partitionLaw H hu D T S hD hDegree hθ hθ1 hTpos d)
    let m := law.probability (fun o => S.choice d o a)
    (1 - (k : Rat) * theta) * S.oldMarginal a d ≤ m ∧
      marginalFloorAt k theta C T (labelledPart H hu D T a).level ≤ m := by
  have h := S.selected_marginal_bounds d theta (Rat.le_of_lt hθ)
    (proposal_weight_le_one H hu D T hD hDegree hθ hθ1 hTpos)
    (fun b => Rat.le_of_lt (partitionWeight_pos H hu D T hD hθ b))
    (by
      intro x
      have h := partitionWeight_load H hu D T hD hDegree hθ hTpos x
      refine (ratSum_congr (fun b _ => ?_)) ▸ h
      split <;> rfl)
    a (partRank_le E hu.rankLE a)
  refine ⟨h.1, Rat.le_trans ?_ h.2⟩
  let ν := partIncrement H hu D T theta a
  let v := partitionWeight H hu D T theta a
  let U := 1 - (k : Rat) * theta
  have hU : 0 ≤ U := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hkθ)
  have hν : 0 ≤ ν := Rat.le_of_lt (Scales.levelIncrement_spec k hθ _).1
  have hden := Rational.one_add_pos (Rat.le_of_lt hθ)
  have hmin : min theta ((1 - theta) / C) ≤ theta := by grind
  have hv := partitionWeight_ge_increment H hu D T hD (Rat.le_of_lt hθ) a
  change U * min theta ((1 - theta) / C) * ν / (1 + theta) ≤ U * (theta * v)
  have hmul := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hmin hU) hν
  have hdiv := Rational.div_mono hmul hden
  apply Rat.le_trans hdiv
  have heq : U * theta * ν / (1 + theta) = U * (theta * (ν / (1 + theta))) := by
    simp only [Rat.div_def, Rat.mul_assoc]
  rw [heq]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt hθ)) hU

set_option maxHeartbeats 1000000 in
theorem partition_retention (S : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hk : 0 < k) (hD : 0 < D) (hDegree : H.DegreeLE D) (hSimple : H.Simple r)
    (hθ : 0 < theta) (hθ1 : theta < 1) (hkθ : (k : Rat) * theta < 1) (hC : 0 < C)
    (hIntensity : 0 ≤ intensity) {ξ K : Rat} (hT : ValidThresholds k theta C ξ K T)
    (hK : resamplingConstant k M R (intensity + theta) ≤ K)
    (largeCutoff : ∀ i, 1 ≤ marginalFloorAt k theta C T i *
      selectionCoefficient k C theta * (D : Rat))
    (d : Fin P) (f : Fin n) (hf : S.eligibleIndex E theta f d = true) :
    let law := product (partitionLaw H hu D T S hD hDegree hθ hθ1 hT.2.1 d)
    let eligible := (S.eligibleIndex E theta · d)
    let cap := (selectionCoefficient k C theta + 2 * theta) * (D : Rat)
    (1 - theta) * RetentionCriterion.joint E law (S.choice d) f ≤
      law.probability (RetentionCriterion.Retain E law eligible (S.choice d) cap f) := by
  let law := product (partitionLaw H hu D T S hD hDegree hθ hθ1 hT.2.1 d)
  let eligible := (S.eligibleIndex E theta · d)
  let q (g : Fin n) := RetentionCriterion.joint E law (S.choice d) g
  let m (a : Part) := law.probability (fun o => S.choice d o a)
  let i (a : Part) := (labelledPart H hu D T a).level
  let q₀ (a : Part) := jointFloorAt k theta T (i a)
  let m₀ (a : Part) := marginalFloorAt k theta C T (i a)
  have floorPos (a : Part) : 0 < q₀ a ∧ 0 < m₀ a := partitionFloors_pos T hθ hC hθ1 hkθ (i a)
  have hQ (g : Fin n) (a : Part) (ha : a ∈ edgeParts E g) : q₀ a ≤ q g :=
    joint_ge_partitionFloor H hu D T S hD hDegree hθ hθ1 hkθ hT.2.1 d g a ha
  have hq (g : Fin n) : 0 < q g := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (edgeParts_nonempty E g)
    exact Rational.lt_of_lt_of_le (floorPos a).1 (hQ g a ha)
  have hm (a : Part) : (1 - (k : Rat) * theta) * S.oldMarginal a d ≤ m a ∧ m₀ a ≤ m a :=
    partition_marginal_bounds H hu D T S hD hDegree hθ hθ1 hkθ hT.2.1 d a
  have hmpos (a : Part) : 0 < m a := Rational.lt_of_lt_of_le (floorPos a).2 (hm a).2
  have hU : 0 < 1 - (k : Rat) * theta := by grind
  have hW : 0 < 1 - theta := by grind
  have hRatio (a : Part) (ha : a ∈ edgeParts E f) :
      ((E).multiplicity a : Rat) / m a ≤ selectionCoefficient k C theta * (D : Rat) := by
    by_cases hsmall : ((E).vertices a).length ≤ r
    · have hdef := (S.eligibleIndex_spec E).mp hf a ha
      have hold := S.oldMarginal_ge_of_deficit hC hsmall
        (partitionWeight_pos H hu D T hD hθ a) hdef
      apply RetentionCriterion.small_part_ratio_le (Rat.le_of_lt hθ) hC (Rat.natCast_pos.mpr hD)
        (hmpos a) (Rat.mul_pos hU hW) (normalizedWeight_le_partitionWeight H hu D T hθ a)
      have hs := Rat.mul_le_mul_of_nonneg_left hold (Rat.le_of_lt hU)
      have heq : (1 - (k : Rat) * theta) * ((1 - theta) * partitionWeight H hu D T theta a / C) =
          (1 - (k : Rat) * theta) * (1 - theta) * partitionWeight H hu D T theta a / C := by
        simp only [Rat.div_def, Rat.mul_assoc]
      rw [← heq]
      exact Rat.le_trans hs (hm a).1
    · rw [(E).multiplicity_eq_one_of_large hSimple a (Nat.lt_of_not_ge hsmall)]
      apply (Rational.div_le_iff (hmpos a)).mpr
      change (1 : Rat) ≤ selectionCoefficient k C theta * (D : Rat) * m a
      have hA : 0 < selectionCoefficient k C theta := by
        unfold selectionCoefficient
        apply (Rat.lt_div_iff (Rat.mul_pos hU hW)).mpr
        rw [Rat.zero_mul]
        exact Rat.mul_pos hC (Rational.one_add_pos (Rat.le_of_lt hθ))
      have hcut := largeCutoff (i a)
      have hcast : (0 : Rat) ≤ D := Rat.natCast_nonneg
      exact Rat.le_trans (by
        change (1 : Rat) ≤ selectionCoefficient k C theta * (D : Rat) * m₀ a
        rw [Rat.mul_comm _ (m₀ a), ← Rat.mul_assoc]
        exact hcut) (Rat.mul_le_mul_of_nonneg_left (hm a).2 (Rat.mul_nonneg (Rat.le_of_lt hA) hcast))
  have hvar (a : Part) (ha : a ∈ edgeParts E f) :
      law.variance (RetentionCriterion.row E law eligible (S.choice d) a) ≤
        (theta * (D : Rat)) * (theta * (D : Rat)) * m a ∧
      law.variance (RetentionCriterion.row E law eligible (S.choice d) a) ≤
        (theta * q f / (k : Rat)) * ((theta * (D : Rat)) * (theta * (D : Rat))) := by
    let δ := T.δ (i a).succ
    have hb := (hT.2.2 (i a)).2.1
    have hscale : K * δ / (q₀ a * q₀ a) ≤
        min (theta * theta * m₀ a) (theta * theta * theta * q₀ a / (k : Rat)) := by
      simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, marginalFloorAt, δ, m₀, q₀] using hb
    have hvar₀ := partition_variance H hu D T S hD hDegree hIntensity hθ hθ1 hkθ hT.2.1 d a
      (floorPos a).1
    have hvar₁ : law.variance (RetentionCriterion.row E law eligible (S.choice d) a) ≤
        K * δ * (D : Rat) * (D : Rat) / (q₀ a * q₀ a) :=
      Rat.le_trans hvar₀ (Rational.div_mono
        (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right hK (Rat.le_of_lt (hT.2.1 _)))
          Rat.natCast_nonneg) Rat.natCast_nonneg)
        (Rat.mul_pos (floorPos a).1 (floorPos a).1))
    exact RetentionCriterion.variance_budgets_of_threshold (Rat.natCast_pos.mpr hk)
      (Rat.le_of_lt hθ) (hm a).2 (hQ f a ha) hscale hvar₁
  exact RetentionCriterion.retention_probability_ge E law eligible (S.choice d)
    hk hD hu.rankLE hθ hq f hf (fun a _ => hmpos a) hRatio (fun a ha => (hvar a ha).1)
    (fun a ha => (hvar a ha).2)

end ActualPartition

section Experiment

open SamplingLocalReads
open SamplingProductBlocks

variable [DecidableEq V]
variable (H : MultiHypergraph n V) (hu : H.Uniform k) (D : Nat)
variable (T : Scales.Thresholds (LevelCount k))
variable {theta intensity C : Rat}

local notation "E" => parts H hu D T
local notation "m₀" => List.length (partList H hu D T)
local notation "s₀" => Transfer.sampleCount D P

set_option maxHeartbeats 1800000 in
noncomputable def partitionExperiment (S : FiniteOldRounds (E).vertices
    (partitionWeight H hu D T theta) r P M R intensity (theta * theta) C)
    (hk : 0 < k) (hD : 0 < D) (hDegree : H.DegreeLE D) (hSimple : H.Simple r)
    (hθ : 0 < theta) (hθ1 : theta < 1) (hkθ : (k : Rat) * theta < 1) (hC : 0 < C)
    (hIntensity : 0 ≤ intensity) {ξ K : Rat} (hT : ValidThresholds k theta C ξ K T)
    (hK : resamplingConstant k M R (intensity + theta) ≤ K)
    (largeCutoff : ∀ i, 1 ≤ marginalFloorAt k theta C T i *
      selectionCoefficient k C theta * (D : Rat))
    {scale : Rat} (hScale : ∀ i, scale ≤ jointFloorAt k theta T i) :
    RetentionExperiment E s₀ k (2 * (R + 1) + 1) theta
      ((selectionCoefficient k C theta + 2 * theta) * (D : Rat)) scale
      (fun a => jointFloorAt k theta T (labelledPart H hu D T a).level) := by
  classical
  let A := S.Input × Bool
  let cap := (selectionCoefficient k C theta + 2 * theta) * (D : Rat)
  let sample (j : Fin s₀) : Fin P := SampleIndices.index j
  let L (j : Fin s₀) := partitionLaw H hu D T S hD hDegree hθ hθ1 hT.2.1 (sample j)
  let chosen (j : Fin s₀) (o : Configuration A m₀) := S.choice (sample j) o
  let eligible (f : Fin n) (j : Fin s₀) := S.eligibleIndex E theta f (sample j)
  let q (f : Fin n) (j : Fin s₀) := RetentionCriterion.joint E (product (L j)) (chosen j) f
  let retained (f : Fin n) (j : Fin s₀) (o : Configuration A m₀) :=
    RetentionCriterion.Retain E (product (L j)) (eligible · j) (chosen j) cap f o
  let reads (f : Fin n) (j : Fin s₀) (z : Fin (slots m₀ s₀)) : Prop :=
    let c := coordinate m₀ s₀ z
    c.1 = j ∧ ReadsPart E (R + 1) f c.2
  let loc (z : Fin (slots m₀ s₀)) := partLocation E (coordinate m₀ s₀ z).2
  have hQ (f : Fin n) (j : Fin s₀) (a : Fin m₀) (ha : a ∈ edgeParts E f) :
      jointFloorAt k theta T (labelledPart H hu D T a).level ≤ q f j :=
    joint_ge_partitionFloor H hu D T S hD hDegree hθ hθ1 hkθ hT.2.1 (sample j) f a ha
  refine
    { N := slots m₀ s₀
      Input := A
      laws := blockLaws L
      location := loc
      q := q
      eligible := eligible
      selected := fun j o => chosen j (block m₀ s₀ j o)
      retained := fun f j o => @decide (retained f j (block m₀ s₀ j o)) (Classical.propDecidable _)
      reads := fun f j z => @decide (reads f j z) (Classical.propDecidable _)
      depends := ?_
      independent_samples := ?_
      local_reads := ?_
      joint_lower := ?_
      part_joint_lower := ?_
      good_count := ?_
      retention_lower := ?_
      matching := ?_
      parts_selected := ?_
      retained_eligible := ?_
      row_bound := ?_ }
  · intro f j x y agree
    have he : retained f j (block m₀ s₀ j x) ↔ retained f j (block m₀ s₀ j y) := by
      apply retain_congr
      intro a ha g hg b hb
      apply selected_eq_of_agree _ (E).vertices S.mark S.raw M R (S.decode (sample j))
      intro z hz
      rw [value_block, value_block]
      apply agree
      apply @decide_eq_true _ (Classical.propDecidable _)
      change (coordinate m₀ s₀ (embed m₀ s₀ j z)).1 = j ∧
        ReadsPart E (R + 1) f (coordinate m₀ s₀ (embed m₀ s₀ j z)).2
      rw [coordinate_embed]
      exact ⟨rfl, a, ha, g, hg, b, hb, hz⟩
    by_cases hx : retained f j (block m₀ s₀ j x)
    · exact (@decide_eq_true _ (Classical.propDecidable _) hx).trans
        (@decide_eq_true _ (Classical.propDecidable _) (he.mp hx)).symm
    · exact (@decide_eq_false _ (Classical.propDecidable _) hx).trans
        (@decide_eq_false _ (Classical.propDecidable _) (fun hy => hx (he.mpr hy))).symm
  · intro f j l hjl z hz
    apply @decide_eq_false _ (Classical.propDecidable _)
    intro hl
    exact hjl ((@of_decide_eq_true _ (Classical.propDecidable _) hz).1.symm.trans hl.1)
  · intro f j z hz
    exact local_reads E (@of_decide_eq_true _ (Classical.propDecidable _) hz).2
  · intro f j
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (edgeParts_nonempty E f)
    exact Rat.le_trans (hScale _) (hQ f j a ha)
  · exact fun f a j ha => hQ f j a ((mem_edgeParts E f a).mpr ha)
  · intro f
    exact SampleIndices.good_fraction_repeated (S.eligibleIndex E theta f)
      (S.count_eligibleIndices E hu.rankLE hC (partitionWeight_pos H hu D T hD hθ) hθ rfl f)
  · intro f j hj
    have he : (fun o : Configuration A (slots m₀ s₀) =>
        @decide (retained f j (block m₀ s₀ j o)) (Classical.propDecidable _) = true) =
        (fun o => retained f j (block m₀ s₀ j o)) := by
      funext o
      exact propext ⟨@of_decide_eq_true _ (Classical.propDecidable _),
        @decide_eq_true _ (Classical.propDecidable _)⟩
    rw [he, probability_block L j (retained f j)]
    exact partition_retention H hu D T S hk hD hDegree hSimple hθ hθ1 hkθ hC hIntensity hT
      hK largeCutoff (sample j) f hj
  · intro j o a b hab ha hb
    exact S.choice_matching (sample j) (block m₀ s₀ j o) ha hb hab
  · intro f j o h a ha
    exact (@of_decide_eq_true _ (Classical.propDecidable _) h).2.1 a ((mem_edgeParts E f a).mpr ha)
  · intro f j o h
    exact (@of_decide_eq_true _ (Classical.propDecidable _) h).1
  · intro f j o a h ha
    exact (@of_decide_eq_true _ (Classical.propDecidable _) h).2.2 a ((mem_edgeParts E f a).mpr ha)

end Experiment

/-- The exact finite version of the old-round input needed for Section 5.
The family includes the large parts, which can be assigned inactive inputs
by the implementation of the local rounding. -/
def FiniteLocalRoundingFor (r : Nat) : Prop :=
  ∀ theta : Rat, 0 < theta → theta < 1 / 4 →
    ∃ P M R : Nat, 0 < P ∧ ∃ intensity : Rat, 0 ≤ intensity ∧
      ∀ {m : Nat} {V : Type} [DecidableEq V] (support : Fin m → List V) (v : Fin m → Rat),
        (∀ a, support a ≠ []) → (∀ a, (support a).Nodup) → (∀ a, 0 < v a) →
        (∀ x, ratSum (List.finRange m) (fun a => if x ∈ support a then v a else 0) ≤ 1) →
        Nonempty (FiniteOldRounds support v r P M R intensity (theta * theta) (coefficient r))

private theorem positive_common_floor {A : Type} (items : List A) (x : A → Rat)
    (hx : ∀ a ∈ items, 0 < x a) :
    ∃ floor : Rat, 0 < floor ∧ floor ≤ 1 ∧ ∀ a ∈ items, floor ≤ x a := by
  induction items with
  | nil => exact ⟨1, by decide, Rat.le_refl, by simp⟩
  | cons a items ih =>
    obtain ⟨lo, hlo, hlo1, htail⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
    have hxa := hx a List.mem_cons_self
    have hmin₁ : min lo (x a) ≤ lo := by grind
    have hmin₂ : min lo (x a) ≤ x a := by grind
    refine ⟨min lo (x a), by grind, Rat.le_trans hmin₁ hlo1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmin₂
    · exact Rat.le_trans hmin₁ (htail b hb)

private theorem exists_nat_cast_ge (x : Rat) : ∃ a : Nat, x ≤ (a : Rat) := by
  let a := x.ceil.toNat
  have hale : x.ceil ≤ (a : Int) := by dsimp [a]; omega
  exact ⟨a, Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr hale)⟩

set_option maxHeartbeats 1800000 in
/-- Sections 4–5 yield a sampling experiment from a finite local rounding
with the uniform constants of Proposition 3.2. -/
theorem finiteSampling_of_localRounding {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k)
    (rounding : FiniteLocalRoundingFor r) : FiniteSamplingFor k r := by
  intro theta ξ hθ hsmall _hξ
  have hk : 0 < k := by omega
  obtain ⟨hθ1, hkθ, _⟩ := Scales.smallTheta_bounds k hθ hsmall
  have hquart : theta < 1 / 4 := by
    have hden : 0 < 10 * ((k : Rat) + 1) := by grind
    apply Rational.lt_of_lt_of_le hsmall
    apply (Rational.div_le_iff hden).mpr
    grind
  obtain ⟨P, M, R, hP, intensity, hIntensity, rounds⟩ := rounding theta hθ hquart
  let C := coefficient r
  have hC : 0 < C := Rational.lt_of_lt_of_le (by decide) (coefficient_ge_one hr)
  let K := max 1 (resamplingConstant k M R (intensity + theta))
  have hK : 0 < K := by dsimp [K]; grind
  refine ⟨P, 2 * (R + 1) + 1, hP, K, hK, ?_⟩
  intro T hT
  have hFloors (i : Fin (LevelCount k)) := partitionFloors_pos T hθ hC hθ1 hkθ i
  obtain ⟨scale, hscale, hscale1, hScale⟩ :=
    positive_common_floor (List.finRange _) (jointFloorAt k theta T) (fun i _ => (hFloors i).1)
  obtain ⟨lo, hlo, _, hLo⟩ :=
    positive_common_floor (List.finRange _) (marginalFloorAt k theta C T) (fun i _ => (hFloors i).2)
  let A := selectionCoefficient k C theta
  have hA : 0 < A := by
    have hden : 0 < (1 - (k : Rat) * theta) * (1 - theta) := Rat.mul_pos (by grind) (by grind)
    apply (Rat.lt_div_iff hden).mpr
    rw [Rat.zero_mul]
    exact Rat.mul_pos hC (Rational.one_add_pos (Rat.le_of_lt hθ))
  have hLA := Rat.mul_pos hlo hA
  obtain ⟨D₀, hD₀⟩ := exists_nat_cast_ge (1 / (lo * A))
  refine ⟨scale, hscale, hscale1, D₀, ?_⟩
  intro n V inst H D hcut hD hu hSimple hDegree
  let E := parts H hu D T
  let v := partitionWeight H hu D T theta
  obtain ⟨S⟩ := rounds E.vertices v E.nonempty E.nodup
    (partitionWeight_pos H hu D T hD hθ) (partitionWeight_load H hu D T hD hDegree hθ hT.2.1)
  have hlarge (i : Fin (LevelCount k)) : 1 ≤ marginalFloorAt k theta C T i * A * (D : Rat) := by
    have hD' := Rat.le_trans hD₀ (Rat.natCast_le_natCast.mpr hcut)
    have hm := (Rational.div_le_iff hLA).mp hD'
    rw [Rat.mul_comm (D : Rat)] at hm
    exact Rat.le_trans hm (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (hLo i (List.mem_finRange _)) (Rat.le_of_lt hA)) Rat.natCast_nonneg)
  exact ⟨partitionExperiment H hu D T S hk hD hDegree hSimple hθ hθ1 hkθ hC hIntensity
    hT (by dsimp [K]; grind) hlarge (fun i => hScale i (List.mem_finRange _))⟩

end AlonKim.Reduction

