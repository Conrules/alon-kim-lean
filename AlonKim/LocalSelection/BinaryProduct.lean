import AlonKim.LocalSelection.FiniteProbability

/-! Independent products of finite probability laws. -/

namespace AlonKim.LocalSelection

variable {Ω Ξ : Type}

/-- Independent product of two finite rational probability laws. -/
def FiniteLaw.product (left : FiniteLaw Ω) (right : FiniteLaw Ξ) : FiniteLaw (Ω × Ξ) where
  outcomes := left.outcomes.flatMap fun a => right.outcomes.map fun b => (a, b)
  mass p := left.mass p.1 * right.mass p.2
  mass_nonneg := by
    intro p hp
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact Rat.mul_nonneg (left.mass_nonneg a ha) (right.mass_nonneg b hb)
  total_mass := by
    rw [ratSum_flatMap]
    calc
      _ = ratSum left.outcomes left.mass := by
        apply ratSum_congr
        intro a _
        rw [ratSum_map]
        change ratSum right.outcomes (fun b => left.mass a * right.mass b) = left.mass a
        rw [ratSum_mul_left, right.total_mass, Rat.mul_one]
      _ = 1 := left.total_mass

theorem FiniteLaw.expectation_product (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (f : Ω × Ξ → Rat) :
    (left.product right).expectation f = left.expectation (fun a => right.expectation (fun b => f (a, b))) := by
  unfold FiniteLaw.expectation FiniteLaw.product
  simp only [ratSum_flatMap, ratSum_map]
  apply ratSum_congr
  intro a _
  rw [← ratSum_mul_left]
  exact ratSum_congr fun _ _ => Rat.mul_assoc _ _ _

theorem FiniteLaw.expectation_swap (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (f : Ω → Ξ → Rat) :
    left.expectation (fun a => right.expectation (f a)) =
      right.expectation (fun b => left.expectation (f · b)) := by
  unfold FiniteLaw.expectation
  calc
    _ = ratSum left.outcomes (fun a =>
        ratSum right.outcomes (fun b => (left.mass a * right.mass b) * f a b)) := by
      apply ratSum_congr
      intro a _
      rw [← ratSum_mul_left]
      exact ratSum_congr fun _ _ => (Rat.mul_assoc _ _ _).symm
    _ = ratSum right.outcomes (fun b =>
        ratSum left.outcomes (fun a => (left.mass a * right.mass b) * f a b)) :=
      ratSum_swap _ _ _
    _ = _ := by
      apply ratSum_congr
      intro b _
      rw [← ratSum_mul_left]
      exact ratSum_congr fun _ _ => by grind

/-- A product outcome with one sample for each input law. -/
def ProductSample (S : Type) : Nat → Type
  | 0 => Unit
  | size + 1 => S × ProductSample S size

/-- Product law of a finite sequence of independent input laws. -/
def independentLaw {S : Type} (laws : List (FiniteLaw S)) :
    FiniteLaw (ProductSample S laws.length) :=
  match laws with
  | [] =>
    { outcomes := [()]
      mass := fun _ => 1
      mass_nonneg := by
        intro o _
        exact Rat.natCast_le_natCast.mpr (Nat.zero_le 1)
      total_mass := by
        change ratSum ([()] : List Unit) (fun _ => 1) = 1
        rw [ratSum_cons, ratSum_nil, Rat.add_zero] }
  | first :: rest => first.product (independentLaw rest)

/-- Read one input coordinate of a product sample. -/
def sampleAt {S : Type} : {n : Nat} → ProductSample S n → Fin n → S
  | 0, _, i => Fin.elim0 i
  | _n + 1, sample, i => Fin.cases sample.1 (fun j => sampleAt sample.2 j) i

open Classical in
/-- The first marginal of a product probability law. -/
theorem FiniteLaw.probability_product_fst (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (event : Ω → Prop) :
    (left.product right).probability (fun p => event p.1) = left.probability event := by
  let ind : Ω → Rat := fun a => if event a then 1 else 0
  calc
    _ = (left.product right).expectation (fun p => ind p.1) := by
      simpa only [ind, Rat.one_mul] using
        ((left.product right).expectation_indicator (fun p => event p.1) 1).symm
    _ = left.expectation ind := by
      rw [left.expectation_product]
      simp only [FiniteLaw.expectation_const]
    _ = _ := by simpa only [ind, Rat.one_mul] using left.expectation_indicator event 1

open Classical in
/-- The second marginal of a product probability law. -/
theorem FiniteLaw.probability_product_snd (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (event : Ξ → Prop) :
    (left.product right).probability (fun p => event p.2) = right.probability event := by
  let ind : Ξ → Rat := fun b => if event b then 1 else 0
  calc
    _ = (left.product right).expectation (fun p => ind p.2) := by
      simpa only [ind, Rat.one_mul] using
        ((left.product right).expectation_indicator (fun p => event p.2) 1).symm
    _ = right.expectation ind := by
      rw [left.expectation_product]
      change left.expectation (fun _ => right.expectation ind) = right.expectation ind
      exact left.expectation_const _
    _ = _ := by simpa only [ind, Rat.one_mul] using right.expectation_indicator event 1

theorem FiniteLaw.variance_product_fst (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (value : Ω → Rat) :
    (left.product right).variance (fun p => value p.1) = left.variance value := by
  rw [(left.product right).variance_moment, left.variance_moment]
  simp only [FiniteLaw.expectation_product, FiniteLaw.expectation_const]

end AlonKim.LocalSelection
