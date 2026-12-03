import Lean

/-!
Finite counts and rational sums shared by the selection arguments.
-/

namespace AlonKim.LocalSelection

/-- The number of entries of a finite list satisfying a predicate. -/
noncomputable def countWhere {T : Type} (items : List T) (p : T → Prop) : Nat :=
  open Classical in (items.filter (fun x => decide (p x))).length

open Classical in
theorem countWhere_cons {T : Type} (a : T) (items : List T) (p : T → Prop) :
    countWhere (a :: items) p = countWhere items p + (if p a then 1 else 0) := by
  classical
  by_cases ha : p a <;> simp [countWhere, ha]

theorem countWhere_mono {T : Type} {items : List T} {p q : T → Prop}
    (h : ∀ x ∈ items, p x → q x) : countWhere items p ≤ countWhere items q := by
  classical
  unfold countWhere
  simp only [← List.countP_eq_length_filter]
  exact List.countP_mono_left (by simpa only [decide_eq_true_eq] using h)

theorem countWhere_or_le {T : Type} (items : List T) (p q : T → Prop) :
    countWhere items (fun x => p x ∨ q x) ≤ countWhere items p + countWhere items q := by
  classical
  induction items with
  | nil => simp [countWhere]
  | cons a items ih =>
    simp only [countWhere_cons]
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] <;> omega

/-- A finite sum over the given list, including all labelled occurrences. -/
def ratSum {T : Type} (items : List T) (weight : T → Rat) : Rat :=
  (items.map weight).sum

@[simp] theorem ratSum_nil {T : Type} (g : T → Rat) : ratSum [] g = 0 := rfl

@[simp] theorem ratSum_cons {T : Type} (x : T) (xs : List T) (g : T → Rat) :
    ratSum (x :: xs) g = g x + ratSum xs g := rfl

theorem ratSum_congr {T : Type} {items : List T} {f g : T → Rat}
    (h : ∀ x ∈ items, f x = g x) : ratSum items f = ratSum items g := by
  unfold ratSum
  rw [List.map_congr_left h]

theorem ratSum_mono {T : Type} {items : List T} {f g : T → Rat}
    (h : ∀ x ∈ items, f x ≤ g x) : ratSum items f ≤ ratSum items g := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact Rat.le_trans (Rat.add_le_add_right.mpr hx) (Rat.add_le_add_left.mpr hxs)

theorem ratSum_nonneg {T : Type} {items : List T} {f : T → Rat}
    (h : ∀ x ∈ items, 0 ≤ f x) : 0 ≤ ratSum items f := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    exact Rat.add_nonneg (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem ratSum_ge_term {T : Type} {items : List T} {g : T → Rat} {x : T}
    (hx : x ∈ items) (h : ∀ y ∈ items, 0 ≤ g y) : g x ≤ ratSum items g := by
  induction items with
  | nil => cases hx
  | cons y ys ih =>
    have hn (z : T) (hz : z ∈ ys) := h z (List.mem_cons_of_mem _ hz)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simpa only [ratSum_cons, Rat.add_zero] using
        (Rat.add_le_add_left.mpr (ratSum_nonneg hn) : g x + 0 ≤ g x + ratSum ys g)
    · exact Rat.le_trans (ih hx hn) (by
        simpa only [ratSum_cons, Rat.zero_add] using
          (Rat.add_le_add_right.mpr (h y (List.mem_cons_self ..)) :
            0 + ratSum ys g ≤ g y + ratSum ys g))

theorem ratSum_add {T : Type} (items : List T) (f g : T → Rat) :
    ratSum items (fun x => f x + g x) = ratSum items f + ratSum items g := by
  induction items with
  | nil => simp [Rat.zero_add]
  | cons x xs ih =>
    simp only [ratSum_cons, ih, Rat.add_assoc]
    rw [Rat.add_left_comm (g x)]

theorem ratSum_mul_left {T : Type} (items : List T) (c : Rat) (g : T → Rat) :
    ratSum items (fun x => c * g x) = c * ratSum items g := by
  induction items with
  | nil => simp
  | cons x xs ih => simp only [ratSum_cons, ih, Rat.mul_add]

theorem ratSum_zero {T : Type} (items : List T) :
    ratSum items (fun _ => 0) = 0 := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp [ih, Rat.zero_add]

theorem ratSum_swap {T U : Type} (items : List T) (others : List U) (g : T → U → Rat) :
    ratSum items (fun x => ratSum others (g x)) = ratSum others (fun y => ratSum items (g · y)) := by
  induction items with
  | nil => simp [ratSum_zero]
  | cons x xs ih =>
    simp only [ratSum_cons, ih, ratSum_add]

theorem ratSum_const {T : Type} (items : List T) (c : Rat) :
    ratSum items (fun _ => c) = (items.length : Rat) * c := by
  induction items with
  | nil => simp [List.length_nil]
  | cons x xs ih =>
    rw [ratSum_cons, ih, List.length_cons, Rat.natCast_add, Rat.add_mul]
    change c + (xs.length : Rat) * c = (xs.length : Rat) * c + (1 : Rat) * c
    rw [Rat.one_mul, Rat.add_comm]

theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hp := Rat.mul_nonneg hn hn
    grind

open Classical in
theorem ratSum_indicator {T : Type} (items : List T) (p : T → Prop) (c : Rat) :
    ratSum items (fun x => if p x then c else 0) = (countWhere items p : Rat) * c := by
  induction items with
  | nil => simp [countWhere]
  | cons x xs ih =>
    rw [ratSum_cons, countWhere_cons, Rat.natCast_add, Rat.add_mul, ih]
    by_cases hp : p x
    · simp only [if_pos hp]
      change _ = _ + (1 : Rat) * c
      rw [Rat.one_mul, Rat.add_comm]
    · simp [hp, Rat.zero_add, Rat.add_zero]

theorem ratSum_sq_le_length_mul {T : Type} (items : List T) (x : T → Rat) :
    ratSum items x * ratSum items x ≤ (items.length : Rat) * ratSum items (fun b => x b * x b) := by
  by_cases hempty : items = []
  · simp [hempty]
  let n := (items.length : Rat)
  let s := ratSum items x
  let q := ratSum items (fun b => x b * x b)
  have hn : 0 < n := by
    apply Rat.natCast_pos.mpr
    cases items with
    | nil => exact (hempty rfl).elim
    | cons b bs => simp
  have hsum : ratSum items (fun b => (n * x b - s) * (n * x b - s)) =
      n * (n * q - s * s) := by
    calc
      _ = ratSum items (fun b => (n * n) * (x b * x b) + ((-2 * n * s) * x b + s * s)) := by
        exact ratSum_congr fun _ _ => by grind
      _ = _ := by
        rw [ratSum_add, ratSum_add, ratSum_mul_left, ratSum_mul_left, ratSum_const]
        change (n * n) * q + ((-2 * n * s) * s + n * (s * s)) = _
        grind
  have hnq : 0 ≤ n * (n * q - s * s) :=
    hsum ▸ ratSum_nonneg (fun b _ => square_nonneg (n * x b - s))
  have hnm : 0 ≤ n * q - s * s := by
    apply Rat.le_of_mul_le_mul_left _ hn
    simpa only [Rat.mul_zero] using hnq
  change s * s ≤ n * q
  grind

private theorem ratSum_filter {T : Type} (items : List T) (p : T → Bool) (weight : T → Rat) :
    ratSum (items.filter p) weight = ratSum items (fun b => if p b then weight b else 0) := by
  induction items with
  | nil => rfl
  | cons b bs ih =>
    cases hp : p b <;> simp [hp, ih, Rat.zero_add]

open Classical in
theorem ratSum_filter_where {T : Type} (items : List T) (p : T → Prop) (x : T → Rat) :
    ratSum (items.filter (fun b => decide (p b))) x = ratSum items (fun b => if p b then x b else 0) := by
  rw [ratSum_filter]
  apply ratSum_congr
  intro b _
  by_cases hb : p b <;> simp [hb]

private theorem ratSum_append {T : Type} (xs ys : List T) (f : T → Rat) :
    ratSum (xs ++ ys) f = ratSum xs f + ratSum ys f := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp [ih, Rat.add_assoc]

theorem ratSum_map {T U : Type} (xs : List T) (f : T → U) (g : U → Rat) :
    ratSum (xs.map f) g = ratSum xs (g ∘ f) := by
  simp only [ratSum, List.map_map]

theorem ratSum_flatMap {T U : Type} (xs : List T) (f : T → List U) (g : U → Rat) :
    ratSum (xs.flatMap f) g = ratSum xs (fun x => ratSum (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratSum_append, ih]

theorem countWhere_eq_le_one {T : Type} (items : List T) (hnd : items.Nodup) (a : T) :
    countWhere items (· = a) ≤ 1 := by
  unfold countWhere
  refine List.Nodup.length_le_of_subset (l₂ := [a]) (List.Pairwise.sublist List.filter_sublist hnd) ?_
  intro x hx
  have he : x = a := by simpa using (List.mem_filter.mp hx).2
  exact List.mem_singleton.mpr he

open Classical in
theorem ratSum_at_le {T : Type} (items : List T) (hnd : items.Nodup) (a : T)
    (c : Rat) (hc : 0 ≤ c) :
    ratSum items (fun x => if x = a then c else 0) ≤ c := by
  rw [ratSum_indicator]
  calc
    _ ≤ (1 : Rat) * c :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (countWhere_eq_le_one items hnd a)) hc
    _ = c := Rat.one_mul _

open Classical in
theorem countWhere_add_compl {T : Type} (items : List T) (p : T → Prop) :
    countWhere items p + countWhere items (fun b => ¬ p b) = items.length := by
  induction items with
  | nil => simp [countWhere]
  | cons a tail ih =>
    simp only [countWhere_cons, List.length_cons]
    by_cases ha : p a <;> simp [ha] <;> omega

theorem countWhere_exists_mem_le {T U : Type} (items : List T) (parts : List U)
    (bad : U → T → Prop) :
    countWhere items (fun d => ∃ a ∈ parts, bad a d) ≤
      (parts.map (fun a => countWhere items (bad a))).sum := by
  induction parts with
  | nil => simp [countWhere]
  | cons a tail ih =>
    have heq : (fun d => ∃ b ∈ a :: tail, bad b d) =
        (fun d => bad a d ∨ ∃ b ∈ tail, bad b d) := by
      funext d
      apply propext
      constructor
      · rintro ⟨b, hb, hbad⟩
        rcases List.mem_cons.mp hb with rfl | ht
        · exact Or.inl hbad
        · exact Or.inr ⟨b, ht, hbad⟩
      · rintro (hbad | ⟨b, hb, hbad⟩)
        · exact ⟨a, List.mem_cons_self .., hbad⟩
        · exact ⟨b, List.mem_cons_of_mem _ hb, hbad⟩
    rw [heq]
    exact Nat.le_trans (countWhere_or_le items _ _) (Nat.add_le_add_left ih _)

theorem ratSum_cast_nat_sum {T : Type} (items : List T) (f : T → Nat) :
    ((items.map f).sum : Rat) = ratSum items (fun x => (f x : Rat)) := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp [Rat.natCast_add, ih]

end AlonKim.LocalSelection
