import AlonKim.ProductLaw

/-!
Finite laws for adjoining an independent proposal to each old input
group and separating the old matching from the proposal events.
-/

namespace AlonKim.LocalSelection

variable {A B : Type}

/-- A Bernoulli law on a single proposal flag. -/
def bernoulliLaw (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : FiniteLaw Bool where
  outcomes := [false, true]
  mass b := if b then p else 1 - p
  mass_nonneg := by
    intro b _
    cases b <;> simp
    · grind
    · exact h₀
  total_mass := by
    simp only [ratSum_cons, ratSum_nil, Bool.false_eq_true, if_false, if_true, Rat.add_zero]
    grind

theorem bernoulliLaw_probability_true (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (bernoulliLaw p h₀ h₁).probability (fun b => b = true) = p := by
  unfold FiniteLaw.probability bernoulliLaw
  simp [Rat.zero_add, Rat.add_zero]

/-- Group two independently sampled input lists by coordinate. -/
def zipSample : {n : Nat} → ProductSample A n → ProductSample B n → ProductSample (A × B) n
  | 0, _, _ => ()
  | _n + 1, first, second => ((first.1, second.1), zipSample first.2 second.2)

@[simp] theorem sampleAt_zipSample {n : Nat} (first : ProductSample A n)
    (second : ProductSample B n) (i : Fin n) :
    sampleAt (zipSample first second) i = (sampleAt first i, sampleAt second i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih first.2 second.2 j

/-- Grouping independent products by part preserves all finite
expectations. -/
theorem expectation_zipSample {n : Nat} (left : Fin n → FiniteLaw A)
    (right : Fin n → FiniteLaw B) (f : ProductSample (A × B) n → Rat) :
    (ProductLaw.product (fun i => (left i).product (right i))).expectation f =
      ((ProductLaw.product left).product (ProductLaw.product right)).expectation
        (fun p => f (zipSample p.1 p.2)) := by
  induction n with
  | zero =>
    have hc : f = fun _ => f () := by
      funext a
      cases a
      rfl
    rw [hc, FiniteLaw.expectation_const, FiniteLaw.expectation_const]
  | succ n ih =>
    let L := left 0
    let R := right 0
    let lt : Fin n → FiniteLaw A := fun i => left i.succ
    let rt : Fin n → FiniteLaw B := fun i => right i.succ
    let LA := ProductLaw.product lt
    let RB := ProductLaw.product rt
    let tail := fun a b => (ProductLaw.product (fun i => (lt i).product (rt i))).expectation
      (fun t => f ((a, b), t))
    let g := fun a b l r => f ((a, b), zipSample l r)
    have htail (a : A) (b : B) :
        tail a b = LA.expectation (fun l => RB.expectation (g a b l)) := by
      change (ProductLaw.product (fun i => (lt i).product (rt i))).expectation
          (fun t => f ((a, b), t)) = _
      rw [ih lt rt (fun t => f ((a, b), t)), FiniteLaw.expectation_product]
    change ((L.product R).product (ProductLaw.product (fun i => (lt i).product (rt i)))).expectation
        (fun p : (A × B) × ProductSample (A × B) n => f (p.1, p.2)) =
      ((L.product LA).product (R.product RB)).expectation (fun p => f (zipSample p.1 p.2))
    simp only [FiniteLaw.expectation_product]
    change L.expectation (fun a => R.expectation (tail a)) =
      L.expectation (fun a => LA.expectation (fun l =>
        R.expectation (fun b => RB.expectation (g a b l))))
    apply ratSum_congr
    intro a _
    change L.mass a * R.expectation (tail a) =
      L.mass a * LA.expectation (fun l => R.expectation (fun b => RB.expectation (g a b l)))
    have hs : tail a = fun b => LA.expectation (fun l => RB.expectation (g a b l)) := funext (htail a)
    rw [hs, R.expectation_swap LA]

open Classical in
theorem probability_zipSample {n : Nat} (left : Fin n → FiniteLaw A)
    (right : Fin n → FiniteLaw B) (event : ProductSample (A × B) n → Prop) :
    (ProductLaw.product (fun i => (left i).product (right i))).probability event =
      ((ProductLaw.product left).product (ProductLaw.product right)).probability
        (fun p => event (zipSample p.1 p.2)) := by
  let L := ProductLaw.product (fun i => (left i).product (right i))
  let R := (ProductLaw.product left).product (ProductLaw.product right)
  let ind : ProductSample (A × B) n → Rat := fun s => if event s then 1 else 0
  calc
    _ = L.expectation ind := by simpa only [ind, Rat.one_mul] using (L.expectation_indicator event 1).symm
    _ = R.expectation (fun p => ind (zipSample p.1 p.2)) := expectation_zipSample left right ind
    _ = _ := by
      simpa only [ind, Rat.one_mul] using R.expectation_indicator (fun p => event (zipSample p.1 p.2)) 1

/-- In the grouped law, an event using only old inputs is independent
of an event using only the proposal inputs. -/
theorem probability_grouped_old_and_proposal {n : Nat} (left : Fin n → FiniteLaw A)
    (right : Fin n → FiniteLaw B) (old : (Fin n → A) → Prop) (proposal : (Fin n → B) → Prop) :
    let law := ProductLaw.product (fun i => (left i).product (right i))
    let E : ProductSample (A × B) n → Prop := fun s => old (fun i => (sampleAt s i).1)
    let P : ProductSample (A × B) n → Prop := fun s => proposal (fun i => (sampleAt s i).2)
    law.probability (fun s => E s ∧ P s) = law.probability E * law.probability P := by
  let L := ProductLaw.product left
  let R := ProductLaw.product right
  let E : ProductSample (A × B) n → Prop := fun s => old (fun i => (sampleAt s i).1)
  let P : ProductSample (A × B) n → Prop := fun s => proposal (fun i => (sampleAt s i).2)
  change (ProductLaw.product (fun i => (left i).product (right i))).probability (fun s => E s ∧ P s) =
    (ProductLaw.product (fun i => (left i).product (right i))).probability E *
      (ProductLaw.product (fun i => (left i).product (right i))).probability P
  rw [probability_zipSample, probability_zipSample, probability_zipSample]
  simp only [E, P, sampleAt_zipSample]
  change (L.product R).probability (fun p => old (sampleAt p.1) ∧ proposal (sampleAt p.2)) =
    (L.product R).probability (fun p => old (sampleAt p.1)) *
      (L.product R).probability (fun p => proposal (sampleAt p.2))
  rw [L.probability_product_fst R (fun s => old (sampleAt s)),
    L.probability_product_snd R (fun s => proposal (sampleAt s))]
  exact ProductLaw.probability_prod_independent L R (fun s => old (sampleAt s)) (fun s => proposal (sampleAt s))

end AlonKim.LocalSelection
