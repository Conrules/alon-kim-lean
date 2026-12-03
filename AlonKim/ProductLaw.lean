import AlonKim.LocalLemma
import AlonKim.Dependencies
import AlonKim.LocalSelection.BinaryProduct

/-! Product laws for the independent random inputs in Section 6. -/

namespace AlonKim.ProductLaw

open LocalSelection (FiniteLaw ratSum ratSum_congr ratSum_mul_left ratSum_map ratSum_flatMap
  ProductSample sampleAt independentLaw walkActivityWeight)

variable {A B : Type}

private theorem sum_mul_right (xs : List A) (f : A → Rat) (c : Rat) :
    ratSum xs (fun a => f a * c) = ratSum xs f * c := by
  simpa only [Rat.mul_comm] using ratSum_mul_left xs c f

abbrev prod (left : FiniteLaw A) (right : FiniteLaw B) := left.product right

/-- Marginalize the product law, summing over the first coordinate. -/
theorem probability_prod (left : FiniteLaw A) (right : FiniteLaw B)
    (event : A × B → Prop) :
    (prod left right).probability event =
      ratSum left.outcomes (fun a => left.mass a * right.probability (fun b => event (a,b))) := by
  classical
  unfold FiniteLaw.probability
  simp only [prod, FiniteLaw.product, ratSum_flatMap, ratSum_map]
  apply ratSum_congr
  intro a _
  rw [← ratSum_mul_left]
  apply ratSum_congr
  intro b _
  by_cases h : event (a,b) <;> simp [h, Rat.mul_zero]

theorem probability_prod_independent (left : FiniteLaw A) (right : FiniteLaw B)
    (p : A → Prop) (q : B → Prop) :
    (prod left right).probability (fun z => p z.1 ∧ q z.2) =
      left.probability p * right.probability q := by
  classical
  rw [probability_prod]
  unfold FiniteLaw.probability
  rw [← sum_mul_right]
  apply ratSum_congr
  intro a _
  by_cases hp : p a
  · simp [hp]
  · simp [hp, ratSum, Rational.sum_const, Rat.mul_zero, Rat.zero_mul]

/-- The outcome for `n` independent inputs of the same type. -/
abbrev Configuration := ProductSample

/-- Outcome value at an input coordinate. -/
abbrev value {A : Type} {n : Nat} (outcome : Configuration A n) (i : Fin n) := sampleAt outcome i

@[simp] theorem value_zero {n : Nat} (a : A) (tail : Configuration A n) :
    value (n := n+1) (a, tail) 0 = a := rfl

@[simp] theorem value_succ {n : Nat} (a : A) (tail : Configuration A n) (i : Fin n) :
    value (n := n+1) (a, tail) i.succ = value tail i := rfl

/-- The independent product for the laws of a finite family of inputs. -/
def product : {n : Nat} → (Fin n → FiniteLaw A) → FiniteLaw (Configuration A n)
  | 0, _ => {
      outcomes := [()]
      mass := fun _ => 1
      mass_nonneg := fun _ _ => by decide
      total_mass := by
        change (1 : Rat) + 0 = 1
        exact Rat.add_zero 1
    }
  | n+1, laws => prod (laws 0) (product (fun i : Fin n => laws i.succ))

/-- The two index presentations represent the same product law. -/
theorem product_of_list_eq (laws : List (FiniteLaw A)) :
    product laws.get = independentLaw laws := by
  induction laws with
  | nil => rfl
  | cons left tail ih =>
    change prod left (product tail.get) = prod left (independentLaw tail)
    rw [ih]

theorem value_mem_outcomes {n : Nat} (laws : Fin n → FiniteLaw A) (o : Configuration A n)
    (ho : o ∈ (product laws).outcomes) (i : Fin n) :
    value o i ∈ (laws i).outcomes := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change o ∈ (laws 0).outcomes.flatMap (fun a =>
      ((product (fun i : Fin n => laws i.succ)).outcomes.map (fun b => (a,b)))) at ho
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ho
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp ht
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact ih (fun i => laws i.succ) tail htail j

theorem expectation_value {n : Nat} (laws : Fin n → FiniteLaw A) (i : Fin n)
    (f : A → Rat) :
    (product laws).expectation (fun o => f (value o i)) = (laws i).expectation f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let tail := product (fun i : Fin n => laws i.succ)
    cases i using Fin.cases with
    | zero =>
      change (prod (laws 0) tail).expectation (fun o => f o.1) = (laws 0).expectation f
      rw [FiniteLaw.expectation_product]
      simp only [FiniteLaw.expectation_const]
    | succ j =>
      change (prod (laws 0) tail).expectation (fun o => f (value o.2 j)) =
        (laws j.succ).expectation f
      rw [FiniteLaw.expectation_product]
      have h := ih (fun i => laws i.succ) j
      change (laws 0).expectation (fun _ => tail.expectation (fun o => f (value o j))) = _
      rw [FiniteLaw.expectation_const, h]

/-- A value is determined by the inputs with mask value true. -/
def DependsOnValue {n : Nat} {C : Sort _} (mask : Fin n → Bool)
    (f : Configuration A n → C) : Prop :=
  ∀ x y, (∀ i, mask i = true → value x i = value y i) → f x = f y

/-- The event-membership specialization of coordinate dependence. -/
def DependsOn {n : Nat} (mask : Fin n → Bool) (event : Configuration A n → Prop) : Prop :=
  DependsOnValue mask event

private theorem expectation_unit {p q : Configuration A 0 → Rat}
    (laws : Fin 0 → FiniteLaw A) :
    (product laws).expectation (fun x => p x * q x) =
      (product laws).expectation p * (product laws).expectation q := by
  have hun (f : Configuration A 0 → Rat) : (product laws).expectation f = f () := by
    change 1 * f () + 0 = f ()
    simp only [Rat.one_mul, Rat.add_zero]
  rw [hun, hun, hun]

private theorem expect_prod_sections_independent (left : FiniteLaw A) (right : FiniteLaw B)
    (p q : A × B → Rat) (a₀ : A)
    (hq : ∀ a b, q (a,b) = q (a₀,b))
    (hind : ∀ a, right.expectation (fun b => p (a,b) * q (a,b)) =
      right.expectation (fun b => p (a,b)) * right.expectation (fun b => q (a,b))) :
    (prod left right).expectation (fun z => p z * q z) =
      (prod left right).expectation p * (prod left right).expectation q := by
  simp only [prod, FiniteLaw.expectation_product]
  let Q := right.expectation (fun b => q (a₀,b))
  have hconst (a : A) : right.expectation (fun b => q (a,b)) = Q :=
    congrArg right.expectation (funext (hq a))
  simp only [hind, hconst]
  rw [left.expectation_const]
  simpa only [Rat.mul_comm] using
    left.expectation_const_mul Q (fun a => right.expectation (fun b => p (a,b)))

private theorem nonempty_of_law (L : FiniteLaw A) : Nonempty A := by
  have h : L.outcomes ≠ [] := by
    intro h
    have hmass := L.total_mass
    simp [h, ratSum] at hmass
  obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨a⟩

private theorem depends_tail {n : Nat} {C : Sort _} {mask : Fin (n+1) → Bool}
    {f : Configuration A (n+1) → C} (h : DependsOnValue mask f) (a : A) :
    DependsOnValue (fun i : Fin n => mask i.succ) (fun tail => f (a,tail)) := by
  intro x y hxy
  apply h (a,x) (a,y)
  intro i
  cases i using Fin.cases with
  | zero => intro _; rfl
  | succ i => exact hxy i

private theorem depends_head_false {n : Nat} {C : Sort _} {mask : Fin (n+1) → Bool}
    {f : Configuration A (n+1) → C} (h : DependsOnValue mask f)
    (hmask : mask 0 = false) (a a₀ : A) (tail : Configuration A n) :
    f (a,tail) = f (a₀,tail) := by
  apply h (a,tail) (a₀,tail)
  intro i
  cases i using Fin.cases with
  | zero => simp [hmask]
  | succ i => intro _; rfl

/-- Functions of disjoint coordinate sets have factorized product expectation. -/
theorem expectation_independent_of_disjoint {n : Nat} (laws : Fin n → FiniteLaw A)
    (S T : Fin n → Bool) (p q : Configuration A n → Rat)
    (hp : DependsOnValue S p) (hq : DependsOnValue T q)
    (disjoint : ∀ i, S i = true → T i = false) :
    (product laws).expectation (fun o => p o * q o) =
      (product laws).expectation p * (product laws).expectation q := by
  induction n with
  | zero => exact expectation_unit laws
  | succ n ih =>
    let tail := product (fun i : Fin n => laws i.succ)
    obtain ⟨a₀⟩ := nonempty_of_law (laws 0)
    have hind (a : A) : tail.expectation (fun b => p (a,b) * q (a,b)) =
        tail.expectation (fun b => p (a,b)) * tail.expectation (fun b => q (a,b)) :=
      ih (fun i => laws i.succ) (fun i => S i.succ) (fun i => T i.succ)
        (fun b => p (a,b)) (fun b => q (a,b)) (depends_tail hp a) (depends_tail hq a)
        (fun i => disjoint i.succ)
    by_cases hT : T 0 = false
    · exact expect_prod_sections_independent (laws 0) tail p q a₀
        (fun a b => depends_head_false hq hT a a₀ b) hind
    · have hS : S 0 = false := by
        cases h : S 0
        · rfl
        · exact (hT (disjoint 0 h)).elim
      have hswap :=
        expect_prod_sections_independent (laws 0) tail q p a₀
          (fun a b => depends_head_false hp hS a a₀ b)
          (fun a => by simpa only [Rat.mul_comm] using hind a)
      change (prod (laws 0) tail).expectation (fun z => p z * q z) =
        (prod (laws 0) tail).expectation p * (prod (laws 0) tail).expectation q
      simpa only [Rat.mul_comm] using hswap

/-- In the product law, events determined by disjoint input sets are independent. -/
theorem probability_independent_of_disjoint {n : Nat} (laws : Fin n → FiniteLaw A)
    (S T : Fin n → Bool) (p q : Configuration A n → Prop)
    (hp : DependsOn S p) (hq : DependsOn T q)
    (disjoint : ∀ i, S i = true → T i = false) :
    (product laws).probability (fun o => p o ∧ q o) =
      (product laws).probability p * (product laws).probability q := by
  classical
  let ind (event : Configuration A n → Prop) (o : Configuration A n) : Rat :=
    if event o then 1 else 0
  have hD {M : Fin n → Bool} {event : Configuration A n → Prop}
      (hm : DependsOn M event) : DependsOnValue M (ind event) := by
    intro x y hxy
    unfold ind
    rw [hm x y hxy]
  have hI : (fun o => ind p o * ind q o) = ind (fun o => p o ∧ q o) := by
    funext o
    by_cases hpo : p o <;> by_cases hqo : q o <;> simp [ind, hpo, hqo, Rat.mul_zero]
  have h := expectation_independent_of_disjoint laws S T (ind p) (ind q) (hD hp) (hD hq) disjoint
  rw [hI] at h
  simpa only [ind, FiniteLaw.expectation_indicator, Rat.one_mul] using h

private theorem independentFamily_of_factorization {Ω J : Type} (law : FiniteLaw Ω)
    (events : J → Ω → Prop)
    (hFactor : ∀ j (T : List J), j ∉ T →
      law.probability (fun o => events j o ∧ ∀ i ∈ T, events i o) =
        law.probability (events j) * law.probability (fun o => ∀ i ∈ T, events i o)) :
    law.IndependentFamily events := by
  intro T hT
  induction T with
  | nil => simpa [FiniteLaw.probability, walkActivityWeight] using law.total_mass
  | cons j T ih =>
    obtain ⟨hj, hnd⟩ := List.nodup_cons.mp hT
    have he : (fun o => ∀ i ∈ j :: T, events i o) =
        (fun o => events j o ∧ ∀ i ∈ T, events i o) := by
      funext o
      apply propext
      exact ⟨fun h => ⟨h j (List.mem_cons_self ..),
        fun i hi => h i (List.mem_cons_of_mem _ hi)⟩,
        fun h i hi => by rcases List.mem_cons.mp hi with rfl | hm
                         · exact h.1
                         · exact h.2 i hm⟩
    rw [he, hFactor j T hj, ih hnd, walkActivityWeight]

/-- A collection of events determined by mutually disjoint sets of inputs
    has the product probability on every duplicate-free index list. -/
theorem independentFamily_of_disjoint {n : Nat} {J : Type} (laws : Fin n → FiniteLaw A)
    (reads : J → Fin n → Bool) (events : J → Configuration A n → Prop)
    (hdepends : ∀ j, DependsOn (reads j) (events j))
    (hdisjoint : ∀ ⦃i j⦄, i ≠ j → ∀ z, reads i z = true → reads j z = false) :
    (product laws).IndependentFamily events := by
  apply independentFamily_of_factorization
  intro j T hj
  let mask := fun z => T.any (fun i => reads i z)
  have hmask : DependsOn mask (fun o => ∀ i ∈ T, events i o) := by
    intro x y h
    have he (i : J) (hi : i ∈ T) : events i x = events i y :=
      hdepends i x y (fun z hz => h z (List.any_eq_true.mpr ⟨i, hi, hz⟩))
    apply propext
    exact ⟨fun hx i hi => he i hi ▸ hx i hi, fun hy i hi => (he i hi).symm ▸ hy i hi⟩
  apply probability_independent_of_disjoint laws (reads j) mask _ _ (hdepends j) hmask
  intro z hz
  cases hm : mask z
  · rfl
  · obtain ⟨i, hi, hiz⟩ := List.any_eq_true.mp hm
    have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    rw [hdisjoint hne z hz] at hiz
    contradiction

/-- One event per input coordinate. -/
theorem independentFamily_coordinate {n : Nat} (laws : Fin n → FiniteLaw A)
    (events : Fin n → A → Prop) :
    (product laws).IndependentFamily (fun i o => events i (value o i)) := by
  apply independentFamily_of_disjoint laws (fun i z => decide (z = i))
  · intro i x y h
    exact congrArg (events i) (h i (decide_eq_true rfl))
  · intro i j hne z hz
    have he := of_decide_eq_true hz
    subst z
    exact decide_eq_false hne

/-- Reading two independent copies at the same coordinate still gives
    an independent family across coordinate labels. This permits activity
    at the replaced coordinate to be the union of its two activity tests. -/
theorem independentFamily_coordinate_pair {n : Nat}
    (leftLaws rightLaws : Fin n → FiniteLaw A) (events : Fin n → A → A → Prop) :
    (prod (product leftLaws) (product rightLaws)).IndependentFamily
      (fun i (z : Configuration A n × Configuration A n) => events i (value z.1 i) (value z.2 i)) := by
  let left := product leftLaws
  let right := product rightLaws
  apply independentFamily_of_factorization
  intro j T hj
  let mask := fun i : Fin n => decide (i = j)
  let maskT := fun i : Fin n => decide (i ∈ T)
  let P (a b : Configuration A n) := events j (value a j) (value b j)
  let Q (a b : Configuration A n) := ∀ i ∈ T, events i (value a i) (value b i)
  have hD : ∀ z, mask z = true → maskT z = false := by
    intro z hz
    have he := of_decide_eq_true hz
    subst z
    exact decide_eq_false hj
  have pRight (a : Configuration A n) : DependsOn mask (P a) := by
    intro x y hv
    exact congrArg (events j (value a j)) (hv j (decide_eq_true rfl))
  have qRight (a : Configuration A n) : DependsOn maskT (Q a) := by
    intro x y hv
    apply propext
    constructor
    · intro h i hi
      exact (hv i (decide_eq_true hi)) ▸ h i hi
    · intro h i hi
      exact (hv i (decide_eq_true hi)).symm ▸ h i hi
  have pLeft : DependsOnValue mask (fun a => right.probability (P a)) := by
    intro x y hv
    apply congrArg right.probability
    funext b
    exact congrArg (fun a => events j a (value b j)) (hv j (decide_eq_true rfl))
  have qLeft : DependsOnValue maskT (fun a => right.probability (Q a)) := by
    intro x y hv
    apply congrArg right.probability
    funext b
    apply propext
    constructor
    · intro h i hi
      exact (hv i (decide_eq_true hi)) ▸ h i hi
    · intro h i hi
      exact (hv i (decide_eq_true hi)).symm ▸ h i hi
  have factor (a : Configuration A n) :
      right.probability (fun b => P a b ∧ Q a b) =
        right.probability (P a) * right.probability (Q a) :=
    probability_independent_of_disjoint rightLaws mask maskT (P a) (Q a) (pRight a) (qRight a) hD
  change (prod left right).probability (fun x => P x.1 x.2 ∧ Q x.1 x.2) =
    (prod left right).probability (fun x => P x.1 x.2) *
      (prod left right).probability (fun x => Q x.1 x.2)
  simp only [probability_prod, factor]
  exact expectation_independent_of_disjoint leftLaws mask maskT
    (fun a => right.probability (P a)) (fun a => right.probability (Q a)) pLeft qLeft hD

/-- Coordinate-pair independence in the list-indexed resampling model. -/
theorem independentFamily_list_coordinate_pair (laws : List (FiniteLaw A))
    (events : Fin laws.length → A → A → Prop) :
    ((independentLaw laws).product (independentLaw laws)).IndependentFamily
      (fun i z => events i (sampleAt z.1 i) (sampleAt z.2 i)) := by
  rw [← product_of_list_eq]
  exact independentFamily_coordinate_pair laws.get laws.get events

private theorem avoids_dependsOn {n : Nat} {J : Type}
    (inputs : J → Fin n → Bool) (bad : J → Configuration A n → Prop)
    (hdepends : ∀ j, DependsOn (inputs j) (bad j)) (T : List J) :
    DependsOn (fun z => T.any (fun j => inputs j z)) (LocalLemma.avoids bad T) := by
  intro x y hxy
  have h (j : J) (hj : j ∈ T) : bad j x = bad j y :=
    hdepends j x y (fun z hz => hxy z (List.any_eq_true.mpr ⟨j, hj, hz⟩))
  apply propext
  exact ⟨fun hx j hj hy => hx j hj ((h j hj).symm ▸ hy),
    fun hy j hj hx => hy j hj ((h j hj) ▸ hx)⟩

/-- A conservative dependency relation, retaining all pairs sharing an input. -/
def sharesInput {n : Nat} {J : Type} (inputs : J → Fin n → Bool) (i j : J) : Bool :=
  (List.finRange n).any (fun z => inputs i z && inputs j z)

/-- All independence premises of the local lemma follow from the disjoint
    sets of independent inputs used by non-neighbouring events. -/
theorem independentOfNonneighbors_sharesInput {n : Nat} {J : Type}
    (laws : Fin n → FiniteLaw A) (inputs : J → Fin n → Bool)
    (bad : J → Configuration A n → Prop) (events : List J)
    (hdepends : ∀ j, DependsOn (inputs j) (bad j)) :
    LocalLemma.independentOfNonneighbors (product laws) bad events (sharesInput inputs) := by
  intro i _ T hT
  apply probability_independent_of_disjoint laws (inputs i)
    (fun z => T.any (fun j => inputs j z)) (bad i) (LocalLemma.avoids bad T)
    (hdepends i) (avoids_dependsOn inputs bad hdepends T)
  intro z hiz
  cases h : T.any (fun j => inputs j z)
  · rfl
  · obtain ⟨j, hj, hjz⟩ := List.any_eq_true.mp h
    have hadj : sharesInput inputs i j = true :=
      List.any_eq_true.mpr ⟨z, List.mem_finRange z, by simp [hiz, hjz]⟩
    rw [(hT j hj).2.2] at hadj
    contradiction

/-- Finite product-law application of the symmetric local lemma with explicit
    incidence bounds on each bad event and on each random input. -/
theorem exists_avoids_of_incidence_bound {n : Nat} {J : Type}
    (laws : Fin n → FiniteLaw A) (inputs : J → Fin n → Bool)
    (bad : J → Configuration A n → Prop) (events : List J)
    (hdepends : ∀ j, DependsOn (inputs j) (bad j)) (hEvent : events.Nodup)
    (D L : Nat)
    (hInputPerEvent : ∀ j ∈ events, ((List.finRange n).filter (inputs j)).length ≤ D)
    (hEventsPerInput : ∀ z : Fin n, (events.filter (fun j => inputs j z)).length ≤ L)
    (hProb : ∀ j ∈ events,
      (product laws).probability (bad j) ≤ 1 / (4 * (((D * L : Nat) : Rat) + 1))) :
    ∃ o ∈ (product laws).outcomes, LocalLemma.avoids bad events o := by
  apply LocalLemma.symmetric_avoids_of_rational_bound (product laws) bad events
    (sharesInput inputs) (D * L) hProb
  · intro j hj
    exact Dependencies.related_length_le events (List.finRange n) inputs j hEvent
      (hInputPerEvent j hj) (fun z _ => hEventsPerInput z)
  · exact independentOfNonneighbors_sharesInput laws inputs bad events hdepends
  · exact hEvent

end AlonKim.ProductLaw
