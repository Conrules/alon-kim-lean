import Lean
import Init.Data.Rat.Lemmas

namespace AlonKim.Rational

theorem add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

theorem le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b :=
  (Rat.not_lt.mp h)

theorem lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr hbc (Rat.le_trans hca hab))

theorem lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr hab (Rat.le_trans hbc hca))

theorem lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt (Rat.le_of_lt hab) hbc

theorem one_add_pos {θ : Rat} (hθ : 0 ≤ θ) : 0 < 1 + θ :=
  lt_of_lt_of_le (by decide : (0 : Rat) < 1)
    (by simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1)).mpr hθ)

theorem square_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := (Rat.le_neg_iff).mpr (by simpa using h)
    have hmul := Rat.mul_nonneg hneg hneg
    grind

theorem div_le_iff {a b c : Rat} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  rw [← Rat.not_lt, Rat.lt_div_iff hb, Rat.not_lt]

theorem le_div_iff {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

theorem div_mono {a b d : Rat} (h : a ≤ b) (hd : 0 < d) : a / d ≤ b / d := by
  apply (div_le_iff hd).mpr
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)]

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  exact (le_div_iff hb).mpr (by simpa using ha)

theorem natCast_add (a b : Nat) :
    ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact Rat.intCast_add (a : Int) (b : Int)

theorem natCast_mul (a b : Nat) :
    ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  exact Rat.intCast_mul (a : Int) (b : Int)

theorem sum_le_sum {xs : List A} {f g : A → Rat}
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem sum_nonneg {xs : List A} {f : A → Rat}
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem sum_const (xs : List A) (c : Rat) :
    (xs.map (fun _ => c)).sum = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, natCast_add,
      Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul, Rat.add_comm]

theorem sum_add (xs : List A) (f g : A → Rat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.zero_add 0).symm
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

theorem sum_append (xs ys : List Rat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons a xs ih => simp only [List.cons_append, List.sum_cons, ih, Rat.add_assoc]

theorem sum_div (xs : List A) (f : A → Rat) (d : Rat) :
    (xs.map (fun a => f a / d)).sum = (xs.map f).sum / d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem sum_mul (xs : List A) (f : A → Rat) (c : Rat) :
    (xs.map (fun a => f a * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]

theorem sum_sub (xs : List A) (f g : A → Rat) :
    (xs.map (fun a => f a - g a)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.sub_self.symm
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem sum_swap (xs : List A) (ys : List B) (f : A → B → Rat) :
    (xs.map (fun a => (ys.map (f a)).sum)).sum =
      (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil => simp [sum_const]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add, ← ih]

theorem sum_filter (xs : List A) (p : A → Bool) (f : A → Rat) :
    ((xs.filter p).map f).sum = (xs.map (fun a => if p a then f a else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h, ih, Rat.zero_add]

theorem sum_perm {xs ys : List A} (h : xs.Perm ys) (f : A → Rat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b xs =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_left_comm _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Finite Cauchy--Schwarz with one vector equal to one. -/
theorem sum_sq_le_length_mul (xs : List A) (f : A → Rat) :
    (xs.map f).sum * (xs.map f).sum ≤
      (xs.length : Rat) * (xs.map (fun a => f a * f a)).sum := by
  let S := (xs.map f).sum
  let Q := (xs.map (fun a => f a * f a)).sum
  have h (a : A) : 2 * f a * S ≤ (xs.length : Rat) * (f a * f a) + Q := by
    have inner : (xs.map (fun b => f b * (2 * f a))).sum ≤
        (xs.map (fun b => f a * f a + f b * f b)).sum := by
      apply sum_le_sum
      intro b _
      have hsq := square_nonneg (f a - f b)
      grind
    rw [sum_mul, sum_add, sum_const] at inner
    simpa only [S, Q, Rat.mul_comm S] using inner
  have outer : (xs.map (fun a => f a * (2 * S))).sum ≤
      (xs.map (fun a => f a * f a * (xs.length : Rat) + Q)).sum := by
    apply sum_le_sum
    intro a _
    have ha := h a
    grind
  rw [sum_mul, sum_add, sum_mul, sum_const] at outer
  change S * S ≤ (xs.length : Rat) * Q
  change S * (2 * S) ≤ Q * (xs.length : Rat) + (xs.length : Rat) * Q at outer
  have hh : 2 * (S * S) ≤ 2 * ((xs.length : Rat) * Q) := by
    grind
  exact Rat.le_of_mul_le_mul_left hh (by decide)

theorem sum_natCast (xs : List A) (f : A → Nat) :
    (xs.map (fun a => (f a : Rat))).sum = ((xs.map f).sum : Rat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, natCast_add]

theorem sum_single [DecidableEq A] {xs : List A} (hn : xs.Nodup)
    {a : A} (ha : a ∈ xs) (w : A → Rat) :
    (xs.map (fun b => if a = b then w b else 0)).sum = w a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    by_cases h : a = b
    · subst b
      have hz : (xs.map (fun b => if a = b then w b else 0)).sum = 0 := by
        have heq : xs.map (fun b => if a = b then w b else 0) = xs.map (fun _ => 0) := by
          apply List.map_congr_left
          intro c hc
          have hne : a ≠ c := by
            intro hac
            rw [hac] at hnot
            exact hnot hc
          rw [if_neg hne]
        rw [heq, sum_const, Rat.mul_zero]
      simp [hz, Rat.add_zero]
    · simp only [if_neg h, Rat.zero_add]
      exact ih hxs ((List.mem_cons.mp ha).resolve_left h)

/-- Group a finite sum by a label, counting repeated occurrences. -/
theorem sum_group [DecidableEq B] (xs : List A) {labels : List B}
    (hn : labels.Nodup) (label : A → B) (hr : ∀ a ∈ xs, label a ∈ labels)
    (w : B → Rat) :
    (xs.map (fun a => w (label a))).sum =
      (labels.map (fun b => (xs.countP (fun a => decide (label a = b)) : Rat) * w b)).sum := by
  induction xs with
  | nil => simp [sum_const]
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih (fun c hc => hr c (List.mem_cons_of_mem a hc))]
    have hmap :
        labels.map (fun b => ((a :: xs).countP (fun a => decide (label a = b)) : Rat) * w b) =
        labels.map (fun b =>
          (xs.countP (fun a => decide (label a = b)) : Rat) * w b +
          (if label a = b then w b else 0)) := by
      apply List.map_congr_left
      intro b _
      simp only [List.countP_cons, decide_eq_true_eq, natCast_add, Rat.add_mul]
      by_cases h : label a = b <;> simp [h]
    rw [hmap, sum_add, sum_single hn (hr a (by simp)) w, Rat.add_comm]

end AlonKim.Rational
