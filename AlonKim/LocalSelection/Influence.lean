import AlonKim.LocalSelection.Rules
import AlonKim.LocalSelection.FiniteProbability

/-!
The weighted sum W(a,d) and the resampling estimates of Lemma 5.1.
-/

namespace AlonKim.LocalSelection

variable {A F Ω : Type}

/-- The rational weighted form of W(a,d). Its list of edges is
the family of good edges restricted to those with part a.
The weight of f in Section 5 is the reciprocal of q(f,d). -/
noncomputable def weightedRemaining (edges : List F) (parts : F → List A)
    (a : A) (weight : F → Rat) (chosen : A → Prop) : Rat :=
  open Classical in ratSum edges (fun f =>
    if ∀ b ∈ parts f, b ≠ a → chosen b then weight f else 0)

/-- The coefficient A(b) for a part b distinct from a, and zero at a.
The edge list is the same one used for weightedRemaining. -/
noncomputable def pairInfluence (edges : List F) (parts : F → List A)
    (a b : A) (weight : F → Rat) : Rat :=
  open Classical in ratSum edges (fun f => if b ≠ a ∧ b ∈ parts f then weight f else 0)

open Classical in
/-- One summand of W(a,d) can change only if another part of its
edge changes selection status. Counting such parts and interchanging
the sums gives the one-sided change bound in Lemma 5.1. -/
theorem weightedRemaining_change_le {edges : List F} {parts : F → List A}
    {a : A} {weight : F → Rat} {first second : A → Prop} {items : List A}
    (complete : ∀ f ∈ edges, parts f ⊆ items)
    (hweight : ∀ f ∈ edges, 0 ≤ weight f) :
    weightedRemaining edges parts a weight first - weightedRemaining edges parts a weight second
    ≤ ratSum items (fun b =>
      if ¬ (first b ↔ second b) then pairInfluence edges parts a b weight else 0) := by
  let term : (A → Prop) → F → Rat := fun chosen f =>
    if ∀ b ∈ parts f, b ≠ a → chosen b then weight f else 0
  let effect : F → A → Rat := fun f b =>
    if ¬ (first b ↔ second b) ∧ b ≠ a ∧ b ∈ parts f then weight f else 0
  have hge f (hf : f ∈ edges) b : 0 ≤ effect f b := by
    unfold effect
    split
    · exact hweight f hf
    · exact Rat.le_refl
  have hsum : ∀ f ∈ edges, term first f ≤ term second f + ratSum items (effect f) := by
    intro f hf
    have he := ratSum_nonneg (items := items) (fun b _ => hge f hf b)
    by_cases hfirst : ∀ b ∈ parts f, b ≠ a → first b
    · by_cases hsecond : ∀ b ∈ parts f, b ≠ a → second b
      · simpa only [term, if_pos hfirst, if_pos hsecond, Rat.add_zero] using
          (Rat.add_le_add_left.mpr he : weight f + 0 ≤ weight f + ratSum items (effect f))
      · have hb : ∃ b, b ∈ parts f ∧ b ≠ a ∧ ¬ second b := by
          simp only [Classical.not_forall] at hsecond
          obtain ⟨b, hb, hne, hn⟩ := hsecond
          exact ⟨b, hb, hne, hn⟩
        obtain ⟨b, hmem, hne, hno⟩ := hb
        have hdiff : ¬ (first b ↔ second b) := fun h => hno (h.mp (hfirst b hmem hne))
        have hc : ¬ (first b ↔ second b) ∧ b ≠ a ∧ b ∈ parts f := ⟨hdiff, hne, hmem⟩
        have ht := ratSum_ge_term (complete f hf hmem) (fun b _ => hge f hf b)
        simpa only [term, if_pos hfirst, if_neg hsecond, Rat.zero_add, effect, if_pos hc] using ht
    · have hs : 0 ≤ term second f := by
        unfold term
        split
        · exact hweight f hf
        · exact Rat.le_refl
      simpa only [term, if_neg hfirst] using Rat.add_nonneg hs he
  have h := ratSum_mono hsum
  rw [ratSum_add, ratSum_swap] at h
  apply Rat.sub_right_le_iff_le_add.mpr
  rw [Rat.add_comm]
  change ratSum edges (term first) ≤ ratSum edges (term second) + _
  refine Rat.le_trans h (Rat.add_le_add_left.mpr ?_)
  apply ratSum_mono
  intro b _
  by_cases hdiff : ¬ (first b ↔ second b)
  · simp only [if_pos hdiff]
    apply ratSum_mono
    intro f _
    simp [effect, hdiff]
  · simp [effect, hdiff, ratSum_zero]

/-- Probability that all parts of an original edge are selected. -/
noncomputable def jointSelectionProbability (law : FiniteLaw Ω)
    (selection : Ω → A → Prop) (parts : F → List A) (f : F) : Rat :=
  law.probability (fun o => ∀ b ∈ parts f, selection o b)

/-- Equation (5.3) in the finite rational model. On outcomes where a
is selected, the test omitting a becomes the full joint event whose
probability cancels the inverse weight of that summand. -/
theorem conditionalExpectation_weightedRemaining (law : FiniteLaw Ω)
    (selection : Ω → A → Prop) (edges : List F) (parts : F → List A) (a : A)
    (hcontains : ∀ f ∈ edges, a ∈ parts f)
    (hjoint : ∀ f ∈ edges, jointSelectionProbability law selection parts f ≠ 0) :
    law.conditionalExpectation
      (fun o => weightedRemaining edges parts a
        (fun f => (jointSelectionProbability law selection parts f)⁻¹) (selection o))
      (fun o => selection o a)
    = (edges.length : Rat) / law.probability (fun o => selection o a) := by
  classical
  let q := jointSelectionProbability law selection parts
  let term : Ω → F → Rat := fun o f =>
    if ∀ b ∈ parts f, b ≠ a → selection o b then (q f)⁻¹ else 0
  let jointMass : F → Ω → Rat := fun f o =>
    if ∀ b ∈ parts f, selection o b then law.mass o else 0
  have hsingle : ∀ f ∈ edges, ∀ o,
      (if selection o a then law.mass o * term o f else 0) = (q f)⁻¹ * jointMass f o := by
    intro f hf o
    by_cases ha : selection o a
    · let hiff := remaining_selected_iff (parts := parts f) ha
      by_cases hj : ∀ b ∈ parts f, selection o b
      · simp only [term, jointMass, if_pos ha, if_pos hj, if_pos (hiff.mpr hj), Rat.mul_comm]
      · simp only [term, jointMass, if_pos ha, if_neg hj, if_neg (mt hiff.mp hj), Rat.mul_zero]
    · have hn : ¬ (∀ b ∈ parts f, selection o b) := fun h => ha (h a (hcontains f hf))
      simp only [jointMass, if_neg ha, if_neg hn, Rat.mul_zero]
  unfold FiniteLaw.conditionalExpectation
  congr 1
  calc
    _ = ratSum law.outcomes (fun o =>
        ratSum edges (fun f => if selection o a then law.mass o * term o f else 0)) := by
      apply ratSum_congr
      intro o _
      by_cases ha : selection o a
      · simp only [if_pos ha, ← ratSum_mul_left, weightedRemaining, term, q]
      · simp only [if_neg ha, ratSum_zero]
    _ = ratSum edges (fun f => ratSum law.outcomes (fun o => (q f)⁻¹ * jointMass f o)) := by
      rw [ratSum_swap]
      exact ratSum_congr fun f hf => ratSum_congr fun o _ => hsingle f hf o
    _ = ratSum edges (fun _ => 1) := by
      apply ratSum_congr
      intro f hf
      rw [ratSum_mul_left]
      have hmass : ratSum law.outcomes (jointMass f) = q f := by
        unfold q jointSelectionProbability FiniteLaw.probability
        apply ratSum_congr
        intro o _
        by_cases hj : ∀ b ∈ parts f, selection o b <;> simp [jointMass, hj]
      rw [hmass]
      exact Rat.inv_mul_cancel (q f) (hjoint f hf)
    _ = edges.length := by simp only [ratSum_const, Rat.mul_one]

/-- The per-part coefficient bound from a bound on how many edges
contain both a and b, and a uniform upper bound on the inverse joint
probability. -/
theorem pairInfluence_le_of_count (edges : List F) (parts : F → List A) (a b : A)
    (weight : F → Rat) {count : Nat} {upperWeight : Rat}
    (hmax : 0 ≤ upperWeight)
    (hcount : countWhere edges (fun f => b ≠ a ∧ b ∈ parts f) ≤ count)
    (hweight : ∀ f ∈ edges, weight f ≤ upperWeight) :
    pairInfluence edges parts a b weight ≤ (count : Rat) * upperWeight := by
  classical
  unfold pairInfluence
  calc
    _ ≤ ratSum edges (fun f => if b ≠ a ∧ b ∈ parts f then upperWeight else 0) := by
      apply ratSum_mono
      intro f hf
      by_cases hab : b ≠ a ∧ b ∈ parts f <;> simp [hab, hweight f hf]
    _ = _ := by
      rw [← ratSum_indicator edges (fun f => b ≠ a ∧ b ∈ parts f) upperWeight]
      exact ratSum_congr fun _ _ => (ite_eq_ite _ _ _).2 trivial
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcount) hmax

/-- The aggregate coefficient bound. Each original edge contributes
its inverse joint probability at most once per part. -/
theorem ratSum_pairInfluence_le_of_rank (edges : List F) (parts : F → List A) (a : A)
    (weight : F → Rat) (items : List A) {k : Nat} {upperWeight : Rat}
    (hnd : items.Nodup) (hk : ∀ f ∈ edges, (parts f).length ≤ k)
    (hmax : 0 ≤ upperWeight) (hweight : ∀ f ∈ edges, weight f ≤ upperWeight) :
    ratSum items (fun b => pairInfluence edges parts a b weight) ≤
      (edges.length : Rat) * ((k : Rat) * upperWeight) := by
  classical
  unfold pairInfluence
  rw [ratSum_swap]
  calc
    _ ≤ ratSum edges (fun _ => (k : Rat) * upperWeight) := by
      apply ratSum_mono
      intro f hf
      let p : A → Prop := fun b => b ≠ a ∧ b ∈ parts f
      have hcnt : countWhere items p ≤ k := by
        unfold countWhere
        refine Nat.le_trans (List.Nodup.length_le_of_subset (l₂ := parts f) ?_ ?_) (hk f hf)
        · exact List.Pairwise.sublist List.filter_sublist hnd
        · intro b hb
          have hp : p b := by simpa using (List.mem_filter.mp hb).2
          exact hp.2
      change ratSum items (fun b => if p b then weight f else 0) ≤ _
      calc
        _ ≤ ratSum items (fun b => if p b then upperWeight else 0) := by
          apply ratSum_mono
          intro b _
          by_cases hb : p b <;> simp [hb, hweight f hf]
        _ = (countWhere items p : Rat) * upperWeight := by
          rw [← ratSum_indicator items p upperWeight]
          exact ratSum_congr fun _ _ => (ite_eq_ite _ _ _).2 trivial
        _ ≤ _ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcnt) hmax
    _ = _ := ratSum_const _ _

open Classical in
/-- The square of the change in W(a,d) is bounded by the sum of the
squared coefficients of the changed parts, times their number bound.
This expresses the Cauchy–Schwarz step of Lemma 5.1 on a single outcome. -/
theorem weightedRemaining_change_sq_le {edges : List F} {parts : F → List A}
    {a : A} {weight : F → Rat} {first second : A → Prop} {items : List A} {K₁ : Nat}
    (complete : ∀ f ∈ edges, parts f ⊆ items)
    (hweight : ∀ f ∈ edges, 0 ≤ weight f)
    (hcount : countWhere items (fun b => ¬ (first b ↔ second b)) ≤ K₁) :
    let diff := weightedRemaining edges parts a weight first -
      weightedRemaining edges parts a weight second
    diff * diff ≤ (K₁ : Rat) * ratSum items (fun b =>
      if ¬ (first b ↔ second b) then
        pairInfluence edges parts a b weight * pairInfluence edges parts a b weight else 0) := by
  let diff := weightedRemaining edges parts a weight first -
    weightedRemaining edges parts a weight second
  let p : A → Prop := fun b => ¬ (first b ↔ second b)
  let x := fun b => pairInfluence edges parts a b weight
  let changed := items.filter (fun b => @decide (p b) (Classical.propDecidable _))
  let s := ratSum changed x
  let q := ratSum changed (fun b => x b * x b)
  have hq : 0 ≤ q := ratSum_nonneg (fun b _ => square_nonneg (x b))
  have hcount' : changed.length ≤ K₁ := hcount
  have hdir : diff ≤ s := by
    unfold s changed
    rw [ratSum_filter_where items p x]
    refine Rat.le_trans (weightedRemaining_change_le complete hweight) ?_
    apply ratSum_mono
    intro b _
    by_cases hb : p b <;> simp [p, x, hb]
  have hrev : -diff ≤ s := by
    unfold s changed
    rw [ratSum_filter_where items p x]
    have h := weightedRemaining_change_le (a := a) (first := second) (second := first) complete hweight
    have hneg : -diff = weightedRemaining edges parts a weight second -
        weightedRemaining edges parts a weight first := by
      dsimp only [diff]
      grind
    rw [hneg]
    refine Rat.le_trans h ?_
    apply ratSum_mono
    intro b _
    by_cases hb : first b ↔ second b
    · have h₁ : ¬¬ (first b ↔ second b) := fun hn => hn hb
      have h₂ : ¬¬ (second b ↔ first b) := fun hn => hn hb.symm
      simp only [p, if_neg h₁, if_neg h₂]
      exact Rat.le_refl
    · have hswap : ¬ (second b ↔ first b) := fun h => hb h.symm
      simp only [p, if_pos hb, if_pos hswap]
      exact Rat.le_refl
  have square_le {y z : Rat} (h : y ≤ z) (hy : 0 ≤ y) : y * y ≤ z * z :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hy)
      (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hy h))
  have hsq : diff * diff ≤ s * s := by
    rcases Rat.le_total (a := 0) (b := diff) with hn | hn
    · exact square_le hdir hn
    · have hpos : 0 ≤ -diff := by grind
      have hs := square_le hrev hpos
      grind
  have hcs : s * s ≤ (changed.length : Rat) * q := ratSum_sq_le_length_mul changed x
  change diff * diff ≤ (K₁ : Rat) * ratSum items (fun b => if p b then x b * x b else 0)
  have hfilter : q = ratSum items (fun b => if p b then x b * x b else 0) := by
    unfold q changed
    rw [ratSum_filter_where items p (fun b => x b * x b)]
    exact ratSum_congr fun _ _ => (ite_eq_ite _ _ _).2 trivial
  rw [← hfilter]
  exact Rat.le_trans hsq (Rat.le_trans hcs
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcount') hq))

open Classical in
/-- The variance calculation in Lemma 5.1 after the resampling
hypotheses: the Efron–Stein inequality, the cardinal bound for each
change set, and the sum of influence probabilities for each part. -/
theorem variance_weightedRemaining_le_of_resample_bounds (law : FiniteLaw Ω)
    {edges : List F} {parts : F → List A} {a : A}
    {weight : F → Rat} {items : List A} {K₁ : Nat} {K₂ : Rat}
    (before : Ω → A → Prop) (after : A → Ω → A → Prop)
    (complete : ∀ f ∈ edges, parts f ⊆ items) (hweight : ∀ f ∈ edges, 0 ≤ weight f)
    (hcard : ∀ z ∈ items, ∀ o ∈ law.outcomes,
      countWhere items (fun b => ¬ (before o b ↔ after z o b)) ≤ K₁)
    (hinfluence : ∀ b ∈ items,
      ratSum items (fun z => law.probability (fun o => ¬ (before o b ↔ after z o b))) ≤ K₂)
    (hEs : law.variance (fun o => weightedRemaining edges parts a weight (before o)) ≤
      (1 / 2 : Rat) * ratSum items (fun z => law.expectation (fun o =>
        let diff := weightedRemaining edges parts a weight (before o) -
          weightedRemaining edges parts a weight (after z o)
        diff * diff))) :
    law.variance (fun o => weightedRemaining edges parts a weight (before o)) ≤
      (1 / 2 : Rat) * (K₁ : Rat) * K₂ * ratSum items (fun b =>
        pairInfluence edges parts a b weight * pairInfluence edges parts a b weight) := by
  let changed : A → A → Ω → Prop := fun z b o => ¬ (before o b ↔ after z o b)
  let x : A → Rat := fun b =>
    pairInfluence edges parts a b weight * pairInfluence edges parts a b weight
  let diffSq : A → Ω → Rat := fun z o =>
    let delta := weightedRemaining edges parts a weight (before o) -
      weightedRemaining edges parts a weight (after z o)
    delta * delta
  let h : A → A → Ω → Rat := fun z b o => if changed z b o then x b else 0
  have hupper : ∀ z ∈ items, law.expectation (diffSq z) ≤
      (K₁ : Rat) * ratSum items (fun b => x b * law.probability (changed z b)) := by
    intro z hz
    calc
      _ ≤ law.expectation (fun o => (K₁ : Rat) * ratSum items (fun b => h z b o)) := by
        apply law.expectation_mono
        intro o ho
        refine Rat.le_trans (weightedRemaining_change_sq_le complete hweight (hcard z hz o ho)) ?_
        apply Rat.mul_le_mul_of_nonneg_left _ (Rat.natCast_le_natCast.mpr (Nat.zero_le K₁))
        apply ratSum_mono
        intro b _
        by_cases hb : changed z b o
        · have hb' : ¬ (before o b ↔ after z o b) := hb
          simp only [h, x, if_pos hb, if_pos hb']
          exact Rat.le_refl
        · have hb' : ¬¬ (before o b ↔ after z o b) := hb
          simp only [h, if_neg hb, if_neg hb']
          exact Rat.le_refl
      _ = _ := by
        rw [law.expectation_const_mul, law.expectation_sum]
        congr 1
        apply ratSum_congr
        intro b _
        rw [← law.expectation_indicator (changed z b) (x b)]
        congr 1
        funext o
        exact (ite_eq_ite _ _ _).2 trivial
  have hsum : ratSum items (fun z => law.expectation (diffSq z)) ≤
      (K₁ : Rat) * (K₂ * ratSum items x) := by
    calc
      _ ≤ ratSum items (fun z =>
          (K₁ : Rat) * ratSum items (fun b => x b * law.probability (changed z b))) :=
        ratSum_mono hupper
      _ = (K₁ : Rat) * ratSum items (fun b =>
          x b * ratSum items (fun z => law.probability (changed z b))) := by
        rw [ratSum_mul_left, ratSum_swap]
        congr 1
        exact ratSum_congr fun b _ => ratSum_mul_left items (x b) _
      _ ≤ (K₁ : Rat) * ratSum items (fun b => K₂ * x b) := by
        apply Rat.mul_le_mul_of_nonneg_left _ (Rat.natCast_le_natCast.mpr (Nat.zero_le K₁))
        apply ratSum_mono
        intro b hb
        rw [Rat.mul_comm K₂]
        exact Rat.mul_le_mul_of_nonneg_left (hinfluence b hb) (square_nonneg _)
      _ = _ := by rw [ratSum_mul_left]
  have halfpos : 0 ≤ (1 / 2 : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_succ 1)))
  refine Rat.le_trans hEs (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsum halfpos) ?_)
  change (1 / 2 : Rat) * ((K₁ : Rat) * (K₂ * ratSum items x)) ≤
    (1 / 2 : Rat) * (K₁ : Rat) * K₂ * ratSum items x
  simp only [Rat.mul_assoc]
  exact Rat.le_refl

/-- Enumerate walks by recording the successive vertices after the
starting vertex. Allowing all walks gives an upper bound on the sum
of nonnegative weights over simple paths. -/
def walks (neighbours : A → List A) : Nat → A → List (List A)
  | 0, _ => [[]]
  | length + 1, a => (neighbours a).flatMap fun b =>
    (walks neighbours length b).map (List.cons b)

/-- A bound on the weighted sum of walks of a specified length
from any vertex, using the neighbourhood-weight bound at each step. -/
theorem ratSum_walkActivityWeight_le {neighbours : A → List A} {upper : A → Rat} {M : Rat}
    (positive : ∀ a, 0 ≤ upper a) (hM : 0 ≤ M)
    (hrow : ∀ a, ratSum (neighbours a) upper ≤ M)
    (length : Nat) (start : A) :
    ratSum (walks neighbours length start) (walkActivityWeight upper) ≤ M ^ length := by
  induction length generalizing start with
  | zero => simp [walks, walkActivityWeight, Rat.add_zero]
  | succ length ih =>
    calc
      _ = ratSum (neighbours start) (fun b =>
          upper b * ratSum (walks neighbours length b) (walkActivityWeight upper)) := by
        simp only [walks, ratSum_flatMap, ratSum_map]
        apply ratSum_congr
        intro b _
        change ratSum (walks neighbours length b)
          (fun path => upper b * walkActivityWeight upper path) = _
        rw [ratSum_mul_left]
      _ ≤ ratSum (neighbours start) (fun b => upper b * M ^ length) :=
        ratSum_mono fun b _ => Rat.mul_le_mul_of_nonneg_left (ih b) (positive b)
      _ = M ^ length * ratSum (neighbours start) upper := by
        rw [← ratSum_mul_left]
        exact ratSum_congr fun _ _ => Rat.mul_comm _ _
      _ ≤ _ := by
        rw [Rat.pow_succ]
        exact Rat.mul_le_mul_of_nonneg_left (hrow start) (Rat.pow_nonneg hM)

def shortWalks (neighbours : A → List A) (limit : Nat) (start : A) : List (List A) :=
  (List.range limit).flatMap fun length => walks neighbours (length + 1) start

theorem ratSum_shortWalkActivityWeight_le {neighbours : A → List A} {upper : A → Rat} {M : Rat}
    (positive : ∀ a, 0 ≤ upper a) (hM : 0 ≤ M)
    (hrow : ∀ a, ratSum (neighbours a) upper ≤ M)
    (limit : Nat) (start : A) :
    ratSum (shortWalks neighbours limit start) (walkActivityWeight upper) ≤
      ratSum (List.range limit) (fun length => M ^ (length + 1)) := by
  unfold shortWalks
  rw [ratSum_flatMap]
  exact ratSum_mono fun length _ => ratSum_walkActivityWeight_le positive hM hrow (length + 1) start

/-- Equation (5.4), assuming a local influence path and its activity
probability bound. Each path has a single endpoint, so summing over
resampled parts counts its probability at most once. A path of
length zero contributes at most one. -/
theorem ratSum_influenceProbability_le_of_paths (law : FiniteLaw Ω)
    (items : List A) (hnd : items.Nodup) (start : A)
    (neighbours : A → List A) (upper : A → Rat) (limit : Nat) (M : Rat)
    (changed : A → Ω → Prop) (activeWalk : List A → Ω → Prop)
    (positive : ∀ a, 0 ≤ upper a) (hM : 0 ≤ M)
    (hrow : ∀ a, ratSum (neighbours a) upper ≤ M)
    (hpath : ∀ z ∈ items, z ≠ start → ∀ o ∈ law.outcomes, changed z o →
      ∃ path ∈ shortWalks neighbours limit start, path.getLast? = some z ∧ activeWalk path o)
    (hprob : ∀ path ∈ shortWalks neighbours limit start,
      law.probability (activeWalk path) ≤ 2 * walkActivityWeight upper path) :
    ratSum items (fun z => law.probability (changed z)) ≤
      1 + 2 * ratSum (List.range limit) (fun length => M ^ (length + 1)) := by
  classical
  let paths := shortWalks neighbours limit start
  let zero : A → Rat := fun z => if z = start then 1 else 0
  let compatible : A → List A → Ω → Prop := fun z path o =>
    path.getLast? = some z ∧ activeWalk path o
  let term : A → List A → Rat := fun z path => law.probability (compatible z path)
  have hpos : ∀ z path, 0 ≤ term z path := fun z path => law.probability_nonneg (compatible z path)
  have hfirst : ∀ z ∈ items, law.probability (changed z) ≤ zero z + ratSum paths (term z) := by
    intro z hz
    by_cases heq : z = start
    · have hn := ratSum_nonneg (items := paths) (fun path _ => hpos z path)
      apply Rat.le_trans (law.probability_le_one (changed z))
      simp only [zero, if_pos heq]
      grind
    · simp only [zero, if_neg heq, Rat.zero_add]
      refine Rat.le_trans (law.probability_mono (hpath z hz heq)) ?_
      exact law.probability_exists_mem_le paths (compatible z)
  have hsecond : ∀ path ∈ paths, ratSum items (fun z => term z path) ≤
      2 * walkActivityWeight upper path := by
    intro path hp
    have hzero (z : A) (hn : path.getLast? ≠ some z) : term z path = 0 := by
      unfold term FiniteLaw.probability
      simp [compatible, hn, ratSum_zero]
    cases hlast : path.getLast? with
    | none =>
      have hsum := ratSum_congr (items := items) (g := fun _ => 0)
        (fun z _ => hzero z (by simp [hlast]))
      rw [hsum, ratSum_zero]
      exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le 2))
        (walkActivityWeight_nonneg positive path)
    | some finish =>
      calc
        _ ≤ ratSum items (fun z => if z = finish then law.probability (activeWalk path) else 0) := by
          apply ratSum_mono
          intro z _
          by_cases heq : z = finish
          · simp only [if_pos heq]
            exact law.probability_mono (fun _ _ h => h.2)
          · rw [if_neg heq, hzero z (by simp [hlast, Ne.symm heq])]
            exact Rat.le_refl
        _ ≤ law.probability (activeWalk path) :=
          ratSum_at_le items hnd finish _ (law.probability_nonneg _)
        _ ≤ _ := hprob path hp
  calc
    _ ≤ ratSum items (fun z => zero z + ratSum paths (term z)) := ratSum_mono hfirst
    _ = ratSum items zero + ratSum paths (fun path => ratSum items (fun z => term z path)) := by
      rw [ratSum_add, ratSum_swap]
    _ ≤ 1 + ratSum paths (fun path => 2 * walkActivityWeight upper path) := by
      have hzero := ratSum_at_le items hnd start 1 (Rat.natCast_le_natCast.mpr (Nat.zero_le 1))
      exact Rat.le_trans (Rat.add_le_add_right.mpr hzero) (Rat.add_le_add_left.mpr (ratSum_mono hsecond))
    _ ≤ _ := by
      rw [ratSum_mul_left]
      exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left
        (ratSum_shortWalkActivityWeight_le positive hM hrow limit start)
        (Rat.natCast_le_natCast.mpr (Nat.zero_le 2)))

/-- Replace the event at the endpoint by its independently resampled
version while leaving all other sites' events in place. -/
def replaceEvent (original replacement : A → Ω → Prop) (endpoint : A) (b : A) (o : Ω) : Prop :=
  (b = endpoint ∧ replacement b o) ∨ (b ≠ endpoint ∧ original b o)

/-- Active simple path, excluding the start from the activity test
and allowing either copy at the resampled endpoint. -/
def ActiveSimplePath (original replacement : A → Ω → Prop) (start : A)
    (path : List A) (o : Ω) : Prop :=
  path.Nodup ∧ start ∉ path ∧ ∃ z, path.getLast? = some z ∧
    (∀ b ∈ path, b ≠ z → original b o) ∧ (original z o ∨ replacement z o)

/-- The path probability in the proof of Lemma 5.1. Original and
resampled activity each contribute one product bound at the
endpoint. All other vertices keep their original activity events. -/
theorem probability_activeSimplePath_le (law : FiniteLaw Ω)
    (original replacement : A → Ω → Prop) (start : A) (path : List A) (upper : A → Rat)
    (h₀ : ∀ b, law.probability (original b) ≤ upper b)
    (h₁ : ∀ b, law.probability (replacement b) ≤ upper b)
    (hInd₀ : law.IndependentFamily original)
    (hInd₁ : ∀ z, law.IndependentFamily (replaceEvent original replacement z)) :
    law.probability (ActiveSimplePath original replacement start path) ≤
      2 * walkActivityWeight upper path := by
  classical
  have hup (b : A) : 0 ≤ upper b := Rat.le_trans (law.probability_nonneg (original b)) (h₀ b)
  have hnonneg : 0 ≤ 2 * walkActivityWeight upper path :=
    Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le 2)) (walkActivityWeight_nonneg hup path)
  by_cases hnd : path.Nodup
  · cases hend : path.getLast? with
    | none =>
      have hz : law.probability (ActiveSimplePath original replacement start path) = 0 := by
        simp [FiniteLaw.probability, ActiveSimplePath, hend, ratSum_zero]
      rwa [hz]
    | some z =>
      let E₀ : Ω → Prop := fun o => ∀ b ∈ path, original b o
      let E₁ : Ω → Prop := fun o => ∀ b ∈ path, replaceEvent original replacement z b o
      have hcover : ∀ o ∈ law.outcomes, ActiveSimplePath original replacement start path o →
          E₀ o ∨ E₁ o := by
        intro o _ h
        obtain ⟨_, _, end' , heq, hmiddle, hlast⟩ := h
        have hz : end' = z := Option.some.inj (heq.symm.trans hend)
        subst end'
        rcases hlast with h | h
        · apply Or.inl
          intro b hb
          by_cases eq : b = z
          · exact eq ▸ h
          · exact hmiddle b hb eq
        · apply Or.inr
          intro b hb
          by_cases eq : b = z
          · exact Or.inl ⟨eq, eq ▸ h⟩
          · exact Or.inr ⟨eq, hmiddle b hb eq⟩
      have hPr₀ : law.probability E₀ ≤ walkActivityWeight upper path :=
        law.probability_all_le_of_independentFamily hInd₀ hnd (fun b _ => h₀ b)
      have hPr₁ : law.probability E₁ ≤ walkActivityWeight upper path := by
        apply law.probability_all_le_of_independentFamily (hInd₁ z) hnd
        intro b _
        by_cases heq : b = z
        · exact Rat.le_trans (law.probability_mono (fun _ _ h => by
            rcases h with h | h
            · exact h.2
            · exact (h.1 heq).elim)) (h₁ b)
        · exact Rat.le_trans (law.probability_mono (fun _ _ h => by
            simpa [replaceEvent, heq] using h)) (h₀ b)
      calc
        _ ≤ law.probability (fun o => E₀ o ∨ E₁ o) := law.probability_mono hcover
        _ ≤ law.probability E₀ + law.probability E₁ := law.probability_or_le E₀ E₁
        _ ≤ walkActivityWeight upper path + walkActivityWeight upper path :=
          Rat.le_trans (Rat.add_le_add_right.mpr hPr₀) (Rat.add_le_add_left.mpr hPr₁)
        _ = _ := by grind
  · have hz : law.probability (ActiveSimplePath original replacement start path) = 0 := by
      simp [FiniteLaw.probability, ActiveSimplePath, hnd, ratSum_zero]
    rwa [hz]

/-- Combining the maximum and aggregate coefficient estimates gives
the final sum-of-squares bound used in Lemma 5.1. -/
theorem ratSum_pairInfluence_sq_le_of_codegree {edges : List F}
    {parts : F → List A} {a : A} {weight : F → Rat} {items : List A}
    {k : Nat} {degree codegree upper : Rat}
    (hnd : items.Nodup) (hrank : ∀ f ∈ edges, (parts f).length ≤ k)
    (hdegree : (edges.length : Rat) ≤ degree) (hcodegree : 0 ≤ codegree) (hupper : 0 ≤ upper)
    (hco : ∀ b ∈ items, (countWhere edges (fun f => b ≠ a ∧ b ∈ parts f) : Rat) ≤ codegree)
    (hweight : ∀ f ∈ edges, 0 ≤ weight f ∧ weight f ≤ upper) :
    ratSum items (fun b => pairInfluence edges parts a b weight * pairInfluence edges parts a b weight)
      ≤ (k : Rat) * codegree * degree * upper * upper := by
  let Acoef := fun b => pairInfluence edges parts a b weight
  have hn (b : A) : 0 ≤ Acoef b := by
    unfold Acoef pairInfluence
    apply ratSum_nonneg
    intro f hf
    split
    · exact (hweight f hf).1
    · exact Rat.le_refl
  have hEach (b : A) (hb : b ∈ items) : Acoef b ≤ codegree * upper := by
    refine Rat.le_trans (pairInfluence_le_of_count edges parts a b weight hupper
      (Nat.le_refl _) (fun f hf => (hweight f hf).2)) ?_
    exact Rat.mul_le_mul_of_nonneg_right (hco b hb) hupper
  have hsum : ratSum items Acoef ≤ degree * ((k : Rat) * upper) := by
    refine Rat.le_trans (ratSum_pairInfluence_le_of_rank edges parts a weight items hnd hrank
      hupper (fun f hf => (hweight f hf).2)) ?_
    exact Rat.mul_le_mul_of_nonneg_right hdegree
      (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le k)) hupper)
  calc
    _ ≤ ratSum items (fun b => (codegree * upper) * Acoef b) :=
      ratSum_mono fun b hb => Rat.mul_le_mul_of_nonneg_right (hEach b hb) (hn b)
    _ = (codegree * upper) * ratSum items Acoef := ratSum_mul_left _ _ _
    _ ≤ (codegree * upper) * (degree * ((k : Rat) * upper)) :=
      Rat.mul_le_mul_of_nonneg_left hsum (Rat.mul_nonneg hcodegree hupper)
    _ = _ := by grind

end AlonKim.LocalSelection
