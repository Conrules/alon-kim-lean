import AlonKim.ProductLaw

/-! Insert deterministic inactive coordinates into a product experiment. -/

namespace AlonKim.MaskedProduct

open ProductLaw (Configuration value product)
open LocalSelection (FiniteLaw ratSum_map)

variable {A B : Type}

inductive Mask : Nat → Type where
  | nil : Mask 0
  | skip {n : Nat} (tail : Mask n) : Mask (n+1)
  | keep {n : Nat} (tail : Mask n) : Mask (n+1)

abbrev Mask.count : {n : Nat} → Mask n → Nat
  | _, .nil => 0
  | _, .skip tail => tail.count
  | _, .keep tail => tail.count + 1

def Mask.embed : {n : Nat} → (S : Mask n) → Fin S.count → Fin n
  | _, .nil, a => Fin.elim0 a
  | _, .skip tail, a => (tail.embed a).succ
  | _, .keep tail, a => Fin.cases 0 (fun b => (tail.embed b).succ) a

def Mask.project : {n : Nat} → (S : Mask n) → Fin n → Option (Fin S.count)
  | _, .nil, a => Fin.elim0 a
  | _, .skip tail, a => Fin.cases none tail.project a
  | _, .keep tail, a => Fin.cases (some 0) (fun b => (tail.project b).map Fin.succ) a

def Mask.test {n : Nat} (S : Mask n) (z : Fin n) : Bool := (S.project z).isSome

def Mask.fromTest : {n : Nat} → (Fin n → Bool) → Mask n
  | 0, _ => .nil
  | n+1, test => if test 0 then
      .keep (fromTest (fun i : Fin n => test i.succ))
    else .skip (fromTest (fun i : Fin n => test i.succ))

@[simp] theorem Mask.test_fromTest {n : Nat} (pred : Fin n → Bool) (z : Fin n) :
    (fromTest pred).test z = pred z := by
  induction n with
  | zero => exact Fin.elim0 z
  | succ n ih =>
    let tail := fromTest (fun i : Fin n => pred i.succ)
    by_cases h : pred 0 = true
    · have he : fromTest pred = tail.keep := if_pos h
      rw [he]
      cases z using Fin.cases with
      | zero => exact h.symm
      | succ z =>
        simpa only [tail, test, project, Fin.cases_succ, Option.isSome_map]
          using ih (fun i : Fin n => pred i.succ) z
    · have he : fromTest pred = tail.skip := if_neg h
      rw [he]
      cases z using Fin.cases with
      | zero =>
        change false = pred 0
        grind
      | succ z =>
        exact ih (fun i : Fin n => pred i.succ) z

@[simp] theorem Mask.project_embed {n : Nat} (S : Mask n) (a : Fin S.count) :
    S.project (S.embed a) = some a := by
  induction S with
  | nil => exact Fin.elim0 a
  | skip S ih => exact ih a
  | keep S ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      simp only [embed, project, Fin.cases_succ, ih, Option.map_some]

theorem Mask.embed_of_project {n : Nat} (S : Mask n) {z : Fin n} {a : Fin S.count}
    (ha : S.project z = some a) : S.embed a = z := by
  induction S with
  | nil => exact Fin.elim0 z
  | skip S ih =>
    cases z using Fin.cases with
    | zero => cases ha
    | succ z => exact congrArg Fin.succ (ih ha)
  | keep S ih =>
    cases z using Fin.cases with
    | zero =>
      have h : 0 = a := Option.some.inj ha
      subst a
      rfl
    | succ z =>
      change (S.project z).map Fin.succ = some a at ha
      cases hp : S.project z with
      | none => simp [hp] at ha
      | some i =>
        have h : i.succ = a := Option.some.inj (by simpa only [hp, Option.map_some] using ha)
        subst a
        exact congrArg Fin.succ (ih hp)

@[simp] theorem Mask.test_embed {n : Nat} (S : Mask n) (a : Fin S.count) :
    S.test (S.embed a) = true := by simp [test]

theorem Mask.filterMap_project {n : Nat} (S : Mask n) (f : Fin S.count → Option B) :
    (List.finRange n).filterMap (fun z => (S.project z).bind f) =
      (List.finRange S.count).filterMap f := by
  induction S with
  | nil => rfl
  | @skip n S ih =>
    rw [List.finRange_succ]
    change (List.finRange n |>.map Fin.succ).filterMap _ = _
    rw [List.filterMap_map]
    exact ih f
  | @keep n S ih =>
    rw [List.finRange_succ]
    change (match f 0 with
      | none => ((List.finRange n).map Fin.succ).filterMap (fun z => ((Mask.keep S).project z).bind f)
      | some b => b :: ((List.finRange n).map Fin.succ).filterMap (fun z => ((Mask.keep S).project z).bind f)) = _
    have htail : ((List.finRange n).map Fin.succ).filterMap (fun z => ((Mask.keep S).project z).bind f) =
        (List.finRange S.count).filterMap (fun z => f z.succ) := by
      rw [List.filterMap_map]
      rw [← ih (fun z => f z.succ)]
      apply congrArg (fun g => (List.finRange n).filterMap g)
      funext a
      change ((S.project a).map Fin.succ).bind f = (S.project a).bind (fun b => f b.succ)
      cases S.project a <;> rfl
    rw [htail]
    conv => rhs; rw [List.finRange_succ]
    rw [List.filterMap_cons, List.filterMap_map]
    rfl

theorem Mask.map_embed_finRange {n : Nat} (S : Mask n) :
    (List.finRange S.count).map S.embed = (List.finRange n).filter S.test := by
  have h := S.filterMap_project (fun a => some (S.embed a))
  have heq : (fun z => (S.project z).bind (fun a => some (S.embed a))) = Option.guard (S.test ·) := by
    funext z
    cases hz : S.project z with
    | none => simp [test, Option.guard, hz]
    | some a => simp only [hz, Option.bind_some, test, Option.isSome_some, Option.guard, if_true]
                exact congrArg some (S.embed_of_project hz)
  rw [heq, List.filterMap_eq_filter, List.filterMap_eq_map'] at h
  exact h.symm

def optionLaw (L : FiniteLaw A) : FiniteLaw (Option A) where
  outcomes := L.outcomes.map some
  mass := fun o => o.elim 0 L.mass
  mass_nonneg := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact L.mass_nonneg b hb
  total_mass := by
    rw [ratSum_map]
    exact L.total_mass

def inactiveLaw (A : Type) : FiniteLaw (Option A) where
  outcomes := [none]
  mass := fun _ => 1
  mass_nonneg := fun _ _ => by decide
  total_mass := Rat.add_zero 1

@[simp] theorem expect_optionLaw (L : FiniteLaw A) (f : Option A → Rat) :
    (optionLaw L).expectation f = L.expectation (fun a => f (some a)) := by
  unfold optionLaw FiniteLaw.expectation
  rw [ratSum_map]
  rfl

@[simp] theorem expect_inactiveLaw (f : Option A → Rat) :
    (inactiveLaw A).expectation f = f none := by
  change 1 * f none + 0 = f none
  simp only [Rat.one_mul, Rat.add_zero]

def Mask.extend : {n : Nat} → (S : Mask n) → Configuration A S.count → Configuration (Option A) n
  | _, .nil, _ => ()
  | _, .skip tail, x => (none, tail.extend x)
  | _, .keep tail, x => (some x.1, tail.extend x.2)

def Mask.laws : {n : Nat} → (S : Mask n) → (Fin S.count → FiniteLaw A) → Fin n → FiniteLaw (Option A)
  | _, .nil, _, a => Fin.elim0 a
  | _, .skip tail, L, a => Fin.cases (inactiveLaw A) (tail.laws L) a
  | _, .keep tail, L, a => Fin.cases (optionLaw (L 0)) (tail.laws (fun i => L i.succ)) a

theorem Mask.value_extend {n : Nat} (S : Mask n) (x : Configuration A S.count) (a : Fin n) :
    value (S.extend x) a = (S.project a).map (value x) := by
  induction S with
  | nil => exact Fin.elim0 a
  | skip S ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact ih x a
  | keep S ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      change value (S.extend x.2) a = ((S.project a).map Fin.succ).map (value x)
      rw [ih]
      cases S.project a <;> rfl

theorem Mask.laws_apply {n : Nat} (S : Mask n) (L : Fin S.count → FiniteLaw A) (a : Fin n) :
    S.laws L a = (S.project a).elim (inactiveLaw A) (fun i => optionLaw (L i)) := by
  induction S with
  | nil => exact Fin.elim0 a
  | skip S ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact ih L a
  | keep S ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      change S.laws (fun i => L i.succ) a =
        ((S.project a).map Fin.succ).elim (inactiveLaw A) (fun i => optionLaw (L i))
      rw [ih]
      cases S.project a <;> rfl

theorem Mask.expectation_extend {n : Nat} (S : Mask n) (L : Fin S.count → FiniteLaw A)
    (f : Configuration (Option A) n → Rat) :
    (product (S.laws L)).expectation f =
      (product L).expectation (fun x => f (S.extend x)) := by
  induction S with
  | nil =>
    have he : f = (fun _ => f ()) := by funext x; cases x; rfl
    change 1 * f () + 0 = 1 * f () + 0
    rfl
  | skip S ih =>
    change ((inactiveLaw A).product (product (S.laws L))).expectation f = _
    exact (FiniteLaw.expectation_product (inactiveLaw A) _ (fun x => f (x.1,x.2))).trans
      ((expect_inactiveLaw (fun a => (product (S.laws L)).expectation (fun x => f (a,x)))).trans
        (ih L (fun x => f (none,x))))
  | @keep n S ih =>
    let left := L 0
    let right := fun (i : Fin S.count) => L i.succ
    let X := product (S.laws right)
    let Y := product right
    change ((optionLaw left).product X).expectation f =
      (left.product Y).expectation (fun x => f (some x.1, S.extend x.2))
    exact (FiniteLaw.expectation_product (optionLaw left) X (fun x => f (x.1,x.2))).trans
      ((expect_optionLaw left (fun a => X.expectation (fun x => f (a,x)))).trans
        ((congrArg left.expectation (funext fun a => ih right (fun x => f (some a,x)))).trans
          (FiniteLaw.expectation_product left Y (fun x => f (some x.1, S.extend x.2))).symm))

theorem Mask.probability_extend {n : Nat} (S : Mask n) (L : Fin S.count → FiniteLaw A)
    (event : Configuration (Option A) n → Prop) :
    (product (S.laws L)).probability event =
      (product L).probability (fun x => event (S.extend x)) := by
  classical
  have h := S.expectation_extend L (fun x => if event x then (1 : Rat) else 0)
  simpa only [FiniteLaw.expectation_indicator, Rat.one_mul] using h

end AlonKim.MaskedProduct
