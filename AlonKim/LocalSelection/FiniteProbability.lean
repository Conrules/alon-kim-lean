import AlonKim.LocalSelection.Sums

/-!
Finite rational probability, expectation, conditional means, and concentration.
-/

namespace AlonKim.LocalSelection

variable {A : Type}

/-- A finite probability distribution with rational masses. Outcome
occurrences in the list carry their individual masses. -/
structure FiniteLaw (Ω : Type) where
  outcomes : List Ω
  mass : Ω → Rat
  mass_nonneg : ∀ o ∈ outcomes, 0 ≤ mass o
  total_mass : ratSum outcomes mass = 1

variable {Ω : Type}

/-- Probability of an event in a finite law. -/
noncomputable def FiniteLaw.probability (law : FiniteLaw Ω) (event : Ω → Prop) : Rat :=
  open Classical in ratSum law.outcomes (fun o => if event o then law.mass o else 0)

/-- The expectation of a random variable, restricted to an event and
divided by the event mass. The probability interpretation requires
positive event mass. -/
noncomputable def FiniteLaw.conditionalExpectation (law : FiniteLaw Ω)
    (value : Ω → Rat) (event : Ω → Prop) : Rat :=
  open Classical in ratSum law.outcomes (fun o => if event o then law.mass o * value o else 0)
    / law.probability event

/-- Expectation over the finite law. -/
def FiniteLaw.expectation (law : FiniteLaw Ω) (value : Ω → Rat) : Rat :=
  ratSum law.outcomes (fun o => law.mass o * value o)

/-- Variance as the expected squared deviation from the mean. -/
def FiniteLaw.variance (law : FiniteLaw Ω) (value : Ω → Rat) : Rat :=
  law.expectation (fun o => (value o - law.expectation value) * (value o - law.expectation value))

theorem FiniteLaw.probability_mono (law : FiniteLaw Ω) {event larger : Ω → Prop}
    (implies : ∀ o ∈ law.outcomes, event o → larger o) :
    law.probability event ≤ law.probability larger := by
  classical
  apply ratSum_mono
  intro o ho
  by_cases he : event o
  · simp [he, implies o ho he]
  · by_cases hl : larger o
    · simpa only [if_neg he, if_pos hl] using law.mass_nonneg o ho
    · simp [he, hl]

theorem FiniteLaw.probability_or_le (law : FiniteLaw Ω) (p q : Ω → Prop) :
    law.probability (fun o => p o ∨ q o) ≤ law.probability p + law.probability q := by
  classical
  unfold FiniteLaw.probability
  rw [← ratSum_add]
  apply ratSum_mono
  intro o ho
  have hm := law.mass_nonneg o ho
  by_cases hp : p o <;> by_cases hq : q o <;> simp [hp, hq, Rat.zero_add, Rat.add_zero] <;> grind

theorem FiniteLaw.probability_exists_mem_le {T : Type} (law : FiniteLaw Ω)
    (items : List T) (event : T → Ω → Prop) :
    law.probability (fun o => ∃ x ∈ items, event x o) ≤ ratSum items (law.probability ∘ event) := by
  classical
  induction items with
  | nil => simp [FiniteLaw.probability, ratSum_zero]
  | cons x xs ih =>
    have heq : (fun o => ∃ y ∈ x :: xs, event y o) =
        (fun o => event x o ∨ ∃ y ∈ xs, event y o) := by
      funext o
      apply propext
      constructor
      · rintro ⟨y, hy, h⟩
        rcases List.mem_cons.mp hy with rfl | hm
        · exact Or.inl h
        · exact Or.inr ⟨y, hm, h⟩
      · rintro (h | ⟨y, hy, h⟩)
        · exact ⟨x, List.mem_cons_self .., h⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    rw [heq, ratSum_cons]
    exact Rat.le_trans (law.probability_or_le _ _) (Rat.add_le_add_left.mpr ih)

theorem FiniteLaw.probability_split (law : FiniteLaw Ω) (p q : Ω → Prop) :
    law.probability p = law.probability (fun o => p o ∧ q o) +
      law.probability (fun o => p o ∧ ¬ q o) := by
  classical
  unfold FiniteLaw.probability
  rw [← ratSum_add]
  apply ratSum_congr
  intro o _
  by_cases hp : p o <;> by_cases hq : q o <;> simp [hp, hq, Rat.zero_add, Rat.add_zero]

/-- The upper-tail Chebyshev bound on any subevent of the tail, in
the multiplication form used before conditioning in Equation (5.5). -/
theorem FiniteLaw.probability_tail_mul_le_variance (law : FiniteLaw Ω)
    (value : Ω → Rat) {event : Ω → Prop} {u : Rat} (hu : 0 ≤ u)
    (htail : ∀ o ∈ law.outcomes, event o → u ≤ value o - law.expectation value) :
    law.probability event * (u * u) ≤ law.variance value := by
  classical
  unfold FiniteLaw.variance FiniteLaw.expectation FiniteLaw.probability
  rw [Rat.mul_comm (ratSum _ _) (u * u), ← ratSum_mul_left]
  apply ratSum_mono
  intro o ho
  by_cases he : event o
  · have h := htail o ho he
    have h' := Rat.le_trans hu h
    have hs := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hu)
      (Rat.mul_le_mul_of_nonneg_right h h')
    simpa only [if_pos he, Rat.mul_comm (u * u), FiniteLaw.expectation] using
      Rat.mul_le_mul_of_nonneg_left hs (law.mass_nonneg o ho)
  · simp only [if_neg he, Rat.mul_zero]
    exact Rat.mul_nonneg (law.mass_nonneg o ho) (square_nonneg _)

theorem FiniteLaw.probability_nonneg (law : FiniteLaw Ω) (event : Ω → Prop) :
    0 ≤ law.probability event := by
  unfold FiniteLaw.probability
  apply ratSum_nonneg
  intro o ho
  split
  · exact law.mass_nonneg o ho
  · exact Rat.le_refl

/-- Finite rational form of the retention bound at the end of Section 5.
Once the means have a margin u below the cutoff and the reported
variance bound holds, each part contributes at most its allotted
conditional failure probability. -/
theorem FiniteLaw.probability_all_safe_ge_of_variance {T : Type} (law : FiniteLaw Ω)
    (parts : List T) (allSelected : Ω → Prop) (value : T → Ω → Rat)
    {k : Nat} {theta u cap : Rat} (hk : 0 < k) (hparts : parts.length ≤ k)
    (hθ : 0 ≤ theta) (hu : 0 < u)
    (hmean : ∀ a ∈ parts, law.expectation (value a) + u ≤ cap)
    (hvariance : ∀ a ∈ parts, law.variance (value a) ≤
      (theta * law.probability allSelected / (k : Rat)) * (u * u)) :
    (1 - theta) * law.probability allSelected ≤
      law.probability (fun o => allSelected o ∧ ∀ a ∈ parts, value a o ≤ cap) := by
  classical
  let q := law.probability allSelected
  let each := theta * q / (k : Rat)
  let bad : T → Ω → Prop := fun a o => allSelected o ∧ cap < value a o
  let safe : Ω → Prop := fun o => ∀ a ∈ parts, value a o ≤ cap
  have hbad (a : T) (ha : a ∈ parts) : law.probability (bad a) ≤ each := by
    apply Rat.le_of_mul_le_mul_right (c := u * u) _ (Rat.mul_pos hu hu)
    apply Rat.le_trans _ (hvariance a ha)
    apply law.probability_tail_mul_le_variance (value a) (Rat.le_of_lt hu)
    intro o _ h
    have hcap : cap < value a o := h.2
    have hm := hmean a ha
    grind
  have hnotSafe : ∀ o ∈ law.outcomes, allSelected o ∧ ¬safe o → ∃ a ∈ parts, bad a o := by
    intro o _ h
    have hn := h.2
    unfold safe at hn
    simp only [Classical.not_forall, Rat.not_le] at hn
    obtain ⟨a, ha, hv⟩ := hn
    exact ⟨a, ha, h.1, hv⟩
  have hsum : ratSum parts (fun a => law.probability (bad a)) ≤ theta * q := by
    have hk' := Rat.natCast_pos.mpr hk
    have hnonneg : 0 ≤ each := by
      unfold each
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg hθ (law.probability_nonneg allSelected))
        (Rat.le_of_lt (Rat.inv_pos.mpr hk'))
    calc
      _ ≤ ratSum parts (fun _ => each) := ratSum_mono hbad
      _ = (parts.length : Rat) * each := ratSum_const _ _
      _ ≤ (k : Rat) * each :=
        Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hparts) hnonneg
      _ = _ := by
        rw [Rat.mul_comm]
        unfold each
        exact Rat.div_mul_cancel (Rat.ne_of_gt hk')
  have hmassBad : law.probability (fun o => allSelected o ∧ ¬safe o) ≤ theta * q :=
    Rat.le_trans (law.probability_mono hnotSafe)
      (Rat.le_trans (law.probability_exists_mem_le parts bad) hsum)
  change (1 - theta) * q ≤ law.probability (fun o => allSelected o ∧ safe o)
  have hsplit := law.probability_split allSelected safe
  change q = _ at hsplit
  have hbudget : (1 - theta) * q = q - theta * q := by grind
  rw [hbudget]
  grind

private noncomputable def FiniteLaw.eventMoment (law : FiniteLaw Ω)
    (event : Ω → Prop) (value : Ω → Rat) : Rat :=
  open Classical in ratSum law.outcomes (fun o => (if event o then law.mass o else 0) * value o)

private theorem FiniteLaw.eventMoment_congr (law : FiniteLaw Ω) (event : Ω → Prop) {x y : Ω → Rat}
    (h : ∀ o ∈ law.outcomes, x o = y o) : law.eventMoment event x = law.eventMoment event y :=
  ratSum_congr fun o ho => congrArg _ (h o ho)

private theorem FiniteLaw.eventMoment_add (law : FiniteLaw Ω) (event : Ω → Prop) (x y : Ω → Rat) :
    law.eventMoment event (fun o => x o + y o) = law.eventMoment event x + law.eventMoment event y := by
  simp only [FiniteLaw.eventMoment, Rat.mul_add, ratSum_add]

private theorem FiniteLaw.eventMoment_const_mul (law : FiniteLaw Ω)
    (event : Ω → Prop) (c : Rat) (x : Ω → Rat) :
    law.eventMoment event (fun o => c * x o) = c * law.eventMoment event x := by
  unfold FiniteLaw.eventMoment
  rw [← ratSum_mul_left]
  exact ratSum_congr fun _ _ => by grind

private theorem FiniteLaw.eventMoment_const (law : FiniteLaw Ω) (event : Ω → Prop) (c : Rat) :
    law.eventMoment event (fun _ => c) = c * law.probability event := by
  unfold FiniteLaw.eventMoment FiniteLaw.probability
  rw [← ratSum_mul_left]
  exact ratSum_congr fun _ _ => Rat.mul_comm _ _

private theorem FiniteLaw.eventMoment_eq_conditional_mul (law : FiniteLaw Ω)
    (event : Ω → Prop) (x : Ω → Rat) (h : law.probability event ≠ 0) :
    law.eventMoment event x = law.conditionalExpectation x event * law.probability event := by
  rw [FiniteLaw.conditionalExpectation, Rat.div_mul_cancel h]
  unfold FiniteLaw.eventMoment
  apply ratSum_congr
  intro o _
  by_cases he : event o <;> simp [he]

/-- Squared form of the bound on the difference between conditional
and unconditional means in Section 5. The proof expands squares in
the finite event and uses nonnegative masses. -/
theorem FiniteLaw.conditional_mean_gap_sq_le (law : FiniteLaw Ω) (value : Ω → Rat)
    (event : Ω → Prop) (hm : law.probability event ≠ 0) :
    ((law.conditionalExpectation value event - law.expectation value) *
      (law.conditionalExpectation value event - law.expectation value)) * law.probability event
      ≤ law.variance value := by
  classical
  let p := law.probability event
  let μ := law.expectation value
  let c := law.conditionalExpectation value event
  let y : Ω → Rat := fun o => value o - μ
  let gap := c - μ
  have hy : law.eventMoment event y = gap * p := by
    have heq : ∀ o ∈ law.outcomes, y o = value o + (-μ) := by
      intro o _
      exact Rat.sub_eq_add_neg _ _
    rw [law.eventMoment_congr event heq, law.eventMoment_add, law.eventMoment_const,
      law.eventMoment_eq_conditional_mul event value hm]
    change c * p + -μ * p = gap * p
    dsimp only [gap]
    grind
  have hrec : law.eventMoment event (fun o => (y o - gap) * (y o - gap)) =
      law.eventMoment event (fun o => y o * y o) - (gap * gap) * p := by
    have hpoly : ∀ o ∈ law.outcomes, (y o - gap) * (y o - gap) =
        y o * y o + ((-2 * gap) * y o + gap * gap) := by
      intro o _
      grind
    rw [law.eventMoment_congr event hpoly, law.eventMoment_add, law.eventMoment_add,
      law.eventMoment_const_mul, law.eventMoment_const, hy]
    grind
  have hsq : 0 ≤ law.eventMoment event (fun o => (y o - gap) * (y o - gap)) := by
    apply ratSum_nonneg
    intro o ho
    by_cases he : event o
    · simpa only [if_pos he] using Rat.mul_nonneg (law.mass_nonneg o ho) (square_nonneg (y o - gap))
    · simp [he]
  have htrunc : law.eventMoment event (fun o => y o * y o) ≤ law.variance value := by
    apply ratSum_mono
    intro o ho
    by_cases he : event o
    · simp [he, y, μ]
    · simpa only [if_neg he, Rat.zero_mul, y, μ] using
        Rat.mul_nonneg (law.mass_nonneg o ho) (square_nonneg (y o))
  change (gap * gap) * p ≤ law.variance value
  rw [hrec] at hsq
  exact Rat.le_trans (by grind) htrunc

theorem FiniteLaw.expectation_mono (law : FiniteLaw Ω) {f g : Ω → Rat}
    (h : ∀ o ∈ law.outcomes, f o ≤ g o) : law.expectation f ≤ law.expectation g :=
  ratSum_mono fun o ho => Rat.mul_le_mul_of_nonneg_left (h o ho) (law.mass_nonneg o ho)

theorem FiniteLaw.expectation_sum {T : Type} (law : FiniteLaw Ω)
    (items : List T) (value : T → Ω → Rat) :
    law.expectation (fun o => ratSum items (fun x => value x o)) =
      ratSum items (fun x => law.expectation (value x)) := by
  unfold FiniteLaw.expectation
  calc
    _ = ratSum law.outcomes (fun o => ratSum items (fun x => law.mass o * value x o)) :=
      ratSum_congr fun o _ => (ratSum_mul_left items _ _).symm
    _ = _ := ratSum_swap _ _ _

theorem FiniteLaw.expectation_const_mul (law : FiniteLaw Ω) (c : Rat) (value : Ω → Rat) :
    law.expectation (fun o => c * value o) = c * law.expectation value := by
  unfold FiniteLaw.expectation
  rw [← ratSum_mul_left]
  exact ratSum_congr fun _ _ => by grind

open Classical in
theorem FiniteLaw.expectation_indicator (law : FiniteLaw Ω) (event : Ω → Prop) (c : Rat) :
    law.expectation (fun o => if event o then c else 0) = c * law.probability event := by
  unfold FiniteLaw.expectation FiniteLaw.probability
  rw [← ratSum_mul_left]
  apply ratSum_congr
  intro o _
  by_cases he : event o <;> simp [he, Rat.mul_comm]

theorem FiniteLaw.expectation_add (law : FiniteLaw Ω) (f g : Ω → Rat) :
    law.expectation (fun o => f o + g o) = law.expectation f + law.expectation g := by
  simp only [FiniteLaw.expectation, Rat.mul_add, ratSum_add]

theorem FiniteLaw.expectation_const (law : FiniteLaw Ω) (c : Rat) :
    law.expectation (fun _ => c) = c := by
  unfold FiniteLaw.expectation
  calc
    _ = ratSum law.outcomes (fun o => c * law.mass o) := ratSum_congr fun _ _ => Rat.mul_comm _ _
    _ = _ := by rw [ratSum_mul_left, law.total_mass, Rat.mul_one]

theorem FiniteLaw.expectation_sub (law : FiniteLaw Ω) (f g : Ω → Rat) :
    law.expectation (fun o => f o - g o) = law.expectation f - law.expectation g := by
  calc
    _ = law.expectation (fun o => f o + (-1) * g o) := by
      unfold FiniteLaw.expectation
      exact ratSum_congr fun _ _ => by grind
    _ = _ := by
      rw [law.expectation_add, law.expectation_const_mul]
      grind

theorem FiniteLaw.variance_moment (law : FiniteLaw Ω) (f : Ω → Rat) :
    law.variance f = law.expectation (fun o => f o * f o) -
      law.expectation f * law.expectation f := by
  let μ := law.expectation f
  calc
    _ = law.expectation (fun o => f o * f o + ((-2 * μ) * f o + μ * μ)) := by
      unfold FiniteLaw.variance FiniteLaw.expectation
      apply ratSum_congr
      intro o _
      change law.mass o * ((f o - μ) * (f o - μ)) =
        law.mass o * (f o * f o + ((-2 * μ) * f o + μ * μ))
      grind
    _ = _ := by
      rw [law.expectation_add, law.expectation_add, law.expectation_const_mul, law.expectation_const]
      change _ = law.expectation (fun o => f o * f o) - μ * μ
      grind

theorem FiniteLaw.variance_nonneg (law : FiniteLaw Ω) (f : Ω → Rat) :
    0 ≤ law.variance f :=
  ratSum_nonneg fun o ho => Rat.mul_nonneg (law.mass_nonneg o ho)
    (square_nonneg (f o - law.expectation f))

theorem FiniteLaw.probability_le_one (law : FiniteLaw Ω) (event : Ω → Prop) :
    law.probability event ≤ 1 := by
  unfold FiniteLaw.probability
  rw [← law.total_mass]
  apply ratSum_mono
  intro o ho
  split
  · exact Rat.le_refl
  · exact law.mass_nonneg o ho

def walkActivityWeight (upper : A → Rat) : List A → Rat
  | [] => 1
  | a :: tail => upper a * walkActivityWeight upper tail

theorem walkActivityWeight_nonneg {upper : A → Rat}
    (positive : ∀ a, 0 ≤ upper a) (path : List A) : 0 ≤ walkActivityWeight upper path := by
  induction path with
  | nil => exact Rat.natCast_le_natCast.mpr (Nat.zero_le 1)
  | cons a tail ih => exact Rat.mul_nonneg (positive a) ih

/-- Nonnegative products preserve pointwise inequalities over a list. -/
private theorem walkActivityWeight_nonneg_of_mem {upper : A → Rat} (path : List A)
    (h : ∀ b ∈ path, 0 ≤ upper b) : 0 ≤ walkActivityWeight upper path := by
  induction path with
  | nil => exact Rat.natCast_le_natCast.mpr (Nat.zero_le 1)
  | cons a tail ih =>
    exact Rat.mul_nonneg (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem walkActivityWeight_mono {lower upper : A → Rat} (path : List A)
    (hzero : ∀ b ∈ path, 0 ≤ lower b) (hle : ∀ b ∈ path, lower b ≤ upper b) :
    walkActivityWeight lower path ≤ walkActivityWeight upper path := by
  induction path with
  | nil => exact Rat.le_refl
  | cons a tail ih =>
    have hn (b : A) (hb : b ∈ tail) := hzero b (List.mem_cons_of_mem _ hb)
    have hu (b : A) (hb : b ∈ tail) := hle b (List.mem_cons_of_mem _ hb)
    have hsum := walkActivityWeight_nonneg_of_mem tail hn
    have hmono := ih hn hu
    have hmain := hle a (List.mem_cons_self ..)
    have hmainpos := Rat.le_trans (hzero a (List.mem_cons_self ..)) hmain
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hmain hsum)
      (Rat.mul_le_mul_of_nonneg_left hmono hmainpos)

/-- A family of events is independent if every intersection indexed
by a duplicate-free list has the corresponding product probability. -/
def FiniteLaw.IndependentFamily (law : FiniteLaw Ω) (events : A → Ω → Prop) : Prop :=
  ∀ items : List A, items.Nodup →
    law.probability (fun o => ∀ a ∈ items, events a o) =
      walkActivityWeight (fun a => law.probability (events a)) items

theorem FiniteLaw.probability_all_le_of_independentFamily (law : FiniteLaw Ω)
    {events : A → Ω → Prop} {upper : A → Rat} {path : List A}
    (hindep : law.IndependentFamily events) (hnd : path.Nodup)
    (hweight : ∀ b ∈ path, law.probability (events b) ≤ upper b) :
    law.probability (fun o => ∀ b ∈ path, events b o) ≤ walkActivityWeight upper path := by
  rw [hindep path hnd]
  exact walkActivityWeight_mono path (fun b _ => law.probability_nonneg (events b)) hweight

/-- A variance bound upgrades the upper bound on the conditional
mean to an upper bound on the unconditional mean, with margin u. -/
theorem FiniteLaw.expectation_le_of_conditional_mean_bound (law : FiniteLaw Ω)
    (value : Ω → Rat) (event : Ω → Prop) {cap u : Rat}
    (hm : 0 < law.probability event) (hu : 0 ≤ u)
    (hc : law.conditionalExpectation value event ≤ cap)
    (hvariance : law.variance value ≤ (u * u) * law.probability event) :
    law.expectation value ≤ cap + u := by
  let low := law.conditionalExpectation value event
  let mean := law.expectation value
  let x := mean - low
  apply Classical.byContradiction
  intro h
  have hb : cap + u < mean := Rat.not_le.mp h
  have hgap : u < x := by
    change u < mean - low
    have hlow : low ≤ cap := hc
    grind
  have hx : 0 < x := by grind
  have hab := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgap) hu
  have hbc := Rat.mul_lt_mul_of_pos_right hgap hx
  have hstrict : u * u < x * x := by grind
  have hS := law.conditional_mean_gap_sq_le value event (Rat.ne_of_gt hm)
  have heq : (low - mean) * (low - mean) = x * x := by
    dsimp [x]
    grind
  change ((low - mean) * (low - mean)) * law.probability event ≤ _ at hS
  rw [heq] at hS
  exact (Rat.not_lt.mpr (Rat.le_trans hS hvariance))
    (Rat.mul_lt_mul_of_pos_right hstrict hm)

/-- Conditional upper-tail estimate in the form used in (5.5). -/
theorem FiniteLaw.probability_conditional_upper_tail_le (law : FiniteLaw Ω)
    (value : Ω → Rat) (event : Ω → Prop) {u cap budget : Rat}
    (hm : 0 < law.probability event) (hu : 0 < u)
    (hmean : law.expectation value + u ≤ cap)
    (hvariance : law.variance value ≤ budget * law.probability event * (u * u)) :
    law.probability (fun o => event o ∧ cap < value o) / law.probability event ≤ budget := by
  let bad : Ω → Prop := fun o => event o ∧ cap < value o
  have hCheb : law.probability bad * (u * u) ≤ law.variance value := by
    apply law.probability_tail_mul_le_variance value (Rat.le_of_lt hu)
    intro o _ ho
    have hcap : cap < value o := ho.2
    grind
  have hscaled := Rat.le_of_mul_le_mul_right
    (Rat.le_trans hCheb hvariance) (Rat.mul_pos hu hu)
  apply Rat.le_of_mul_le_mul_right (c := law.probability event) ?_ hm
  exact (Rat.div_mul_cancel (Rat.ne_of_gt hm)).symm ▸ hscaled

theorem FiniteLaw.probability_true (law : FiniteLaw Ω) :
    law.probability (fun _ => True) = 1 := by
  unfold FiniteLaw.probability
  simpa only [if_pos True.intro] using law.total_mass

open Classical in
/-- The activity estimate for a nonnegative integral mark and a
proposal. The probability of a positive mark is at most its mean. -/
theorem FiniteLaw.probability_active_le (law : FiniteLaw Ω)
    (mark : Ω → Nat) (proposes : Ω → Prop) :
    law.probability (fun o => 0 < mark o ∨ proposes o) ≤
      law.expectation (fun o => (mark o : Rat)) + law.probability proposes := by
  have hMark : law.probability (fun o => 0 < mark o) ≤ law.expectation (fun o => (mark o : Rat)) := by
    rw [← Rat.one_mul (law.probability (fun o => 0 < mark o)), ← law.expectation_indicator]
    apply law.expectation_mono
    intro o _
    by_cases h : 0 < mark o
    · have hnat : (1 : Nat) ≤ mark o := h
      simpa only [if_pos h, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hnat
    · have hnat : (0 : Nat) ≤ mark o := Nat.zero_le _
      simpa only [if_neg h, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hnat
  exact Rat.le_trans (law.probability_or_le _ _) (Rat.add_le_add_right.mpr hMark)

end AlonKim.LocalSelection
