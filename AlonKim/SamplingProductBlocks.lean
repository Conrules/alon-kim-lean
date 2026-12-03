import AlonKim.ProductLaw

/-! Consecutive blocks of independent inputs, one block per sampling round. -/

namespace AlonKim.SamplingProductBlocks

open LocalSelection (FiniteLaw)
open ProductLaw (Configuration value product)

variable {A : Type}

abbrev stack : Nat → Nat → Nat
  | 0, n => n
  | m+1, n => stack m n + 1

def frontIndex : (m n : Nat) → Fin m → Fin (stack m n)
  | 0, _, i => Fin.elim0 i
  | m+1, n, i => Fin.cases 0 (fun j => (frontIndex m n j).succ) i

def backIndex : (m n : Nat) → Fin n → Fin (stack m n)
  | 0, _, i => i
  | m+1, n, i => (backIndex m n i).succ

def stackedCases {m n : Nat} {B : Type} (front : Fin m → B) (back : Fin n → B) :
    Fin (stack m n) → B :=
  match m with
  | 0 => back
  | m+1 => Fin.cases (front 0) (stackedCases (fun i : Fin m => front i.succ) back)

@[simp] theorem stackedCases_front (m n : Nat) {B : Type}
    (front : Fin m → B) (back : Fin n → B) (a : Fin m) :
    stackedCases front back (frontIndex m n a) = front a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      simp only [frontIndex, Fin.cases_succ, stackedCases]
      exact ih (fun i => front i.succ) a

@[simp] theorem stackedCases_back (m n : Nat) {B : Type}
    (front : Fin m → B) (back : Fin n → B) (a : Fin n) :
    stackedCases front back (backIndex m n a) = back a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [backIndex, stackedCases, Fin.cases_succ]
    exact ih (fun i => front i.succ)

def take (m n : Nat) : Configuration A (stack m n) → Configuration A m :=
  match m with
  | 0 => fun _ => ()
  | m+1 => fun x => (x.1, take m n x.2)

def drop (m n : Nat) : Configuration A (stack m n) → Configuration A n :=
  match m with
  | 0 => fun x => x
  | m+1 => fun x => drop m n x.2

@[simp] theorem value_take (m n : Nat) (x : Configuration A (stack m n)) (a : Fin m) :
    value (take m n x) a = value x (frontIndex m n a) := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact ih x.2 a

@[simp] theorem value_drop (m n : Nat) (x : Configuration A (stack m n)) (a : Fin n) :
    value (drop m n x) a = value x (backIndex m n a) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih x.2

theorem expectation_take (m n : Nat) (laws : Fin (stack m n) → FiniteLaw A)
    (f : Configuration A m → Rat) :
    (product laws).expectation (fun x => f (take m n x)) =
      (product (fun i => laws (frontIndex m n i))).expectation f := by
  induction m with
  | zero =>
    change (product laws).expectation (fun _ => f ()) = _
    rw [FiniteLaw.expectation_const]
    change f () = 1 * f () + 0
    simp only [Rat.one_mul, Rat.add_zero]
  | succ m ih =>
    let L := laws 0
    let R := fun (i : Fin (stack m n)) => laws i.succ
    let R' := fun (i : Fin m) => R (frontIndex m n i)
    change (L.product (product R)).expectation (fun x => f (x.1, take m n x.2)) =
      (L.product (product R')).expectation f
    exact (FiniteLaw.expectation_product L (product R) (fun x => f (x.1, take m n x.2))).trans
      ((congrArg L.expectation (funext fun a => ih R (fun b => f (a,b)))).trans
        (FiniteLaw.expectation_product L (product R') (fun x => f (x.1,x.2))).symm)

theorem expectation_drop (m n : Nat) (laws : Fin (stack m n) → FiniteLaw A)
    (f : Configuration A n → Rat) :
    (product laws).expectation (fun x => f (drop m n x)) =
      (product (fun i => laws (backIndex m n i))).expectation f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let L := laws 0
    let R := fun (i : Fin (stack m n)) => laws i.succ
    change (L.product (product R)).expectation (fun x => f (drop m n x.2)) = _
    rw [FiniteLaw.expectation_product]
    change L.expectation (fun _ => (product R).expectation (fun x => f (drop m n x))) = _
    rw [FiniteLaw.expectation_const]
    exact ih R

abbrev slots (m : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => stack m (slots m s)

def embed (m : Nat) : (s : Nat) → Fin s → Fin m → Fin (slots m s)
  | 0, j, _ => Fin.elim0 j
  | s+1, j, a => Fin.cases (frontIndex m (slots m s) a)
      (fun l => backIndex m (slots m s) (embed m s l a)) j

def coordinate (m : Nat) : (s : Nat) → Fin (slots m s) → Fin s × Fin m
  | 0 => Fin.elim0
  | s+1 => stackedCases (fun a => (0, a)) (fun i =>
      let p := coordinate m s i
      (p.1.succ, p.2))

@[simp] theorem coordinate_embed (m s : Nat) (j : Fin s) (a : Fin m) :
    coordinate m s (embed m s j a) = (j,a) := by
  induction s with
  | zero => exact Fin.elim0 j
  | succ s ih =>
    cases j using Fin.cases with
    | zero => simp only [coordinate, embed, Fin.cases_zero, stackedCases_front]
    | succ j => simp only [coordinate, embed, Fin.cases_succ, stackedCases_back, ih]

def block (m : Nat) : (s : Nat) → Fin s → Configuration A (slots m s) → Configuration A m
  | 0, j => Fin.elim0 j
  | s+1, j => Fin.cases (take m (slots m s))
      (fun l x => block m s l (drop m (slots m s) x)) j

@[simp] theorem value_block (m s : Nat) (j : Fin s) (o : Configuration A (slots m s)) (a : Fin m) :
    value (block m s j o) a = value o (embed m s j a) := by
  induction s with
  | zero => exact Fin.elim0 j
  | succ s ih =>
    cases j using Fin.cases with
    | zero => exact value_take m (slots m s) o a
    | succ j =>
      change value (block m s j (drop m (slots m s) o)) a =
        value o (backIndex m (slots m s) (embed m s j a))
      rw [ih, value_drop]

theorem expectation_block (m s : Nat) (laws : Fin (slots m s) → FiniteLaw A)
    (j : Fin s) (f : Configuration A m → Rat) :
    (product laws).expectation (fun x => f (block m s j x)) =
      (product (fun i => laws (embed m s j i))).expectation f := by
  induction s with
  | zero => exact Fin.elim0 j
  | succ s ih =>
    cases j using Fin.cases with
    | zero => exact expectation_take m (slots m s) laws f
    | succ j =>
      change (product laws).expectation (fun x => f (block m s j (drop m (slots m s) x))) =
        (product (fun i => laws (backIndex m (slots m s) (embed m s j i)))).expectation f
      exact (expectation_drop m (slots m s) laws (fun x => f (block m s j x))).trans (ih _ j)

def blockLaws {m s : Nat} (laws : Fin s → Fin m → FiniteLaw A) :
    Fin (slots m s) → FiniteLaw A :=
  fun i => let p := coordinate m s i; laws p.1 p.2

theorem probability_block {m s : Nat} (laws : Fin s → Fin m → FiniteLaw A)
    (j : Fin s) (event : Configuration A m → Prop) :
    (product (blockLaws laws)).probability (fun x => event (block m s j x)) =
      (product (laws j)).probability event := by
  classical
  let ind (x : Configuration A m) : Rat := if event x then 1 else 0
  have h := expectation_block m s (blockLaws laws) j ind
  simpa only [blockLaws, coordinate_embed, ind, FiniteLaw.expectation_indicator, Rat.one_mul] using h

end AlonKim.SamplingProductBlocks
