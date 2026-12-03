import Lean

namespace AlonKim.FiniteList

/-- Enumerate the same elements once each, retaining their last occurrences. -/
def distinct [DecidableEq A] : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then distinct xs else a :: distinct xs

@[simp] theorem mem_distinct [DecidableEq A] {xs : List A} {a : A} :
    a ∈ distinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases hb : b ∈ xs
    · simp only [distinct, if_pos hb, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (· ▸ hb) id⟩
    · simp [distinct, hb, ih]

theorem nodup_distinct [DecidableEq A] (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons b xs ih =>
    by_cases hb : b ∈ xs
    · simpa [distinct, hb] using ih
    · simpa [distinct, hb] using ih

/-- Index a duplicate-free enumeration by its positions. -/
theorem getElem_injective {xs : List A} (h : xs.Nodup) :
    Function.Injective (fun i : Fin xs.length => xs[i.val]) := by
  intro i j hij
  apply Fin.ext
  exact (List.getElem_inj h).mp hij

theorem countP_le_one_of_unique {xs : List A} {p : A → Bool} (hn : xs.Nodup)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    cases ha : p a
    · rw [List.countP_cons, ha]
      simpa using ih hxs
        (fun b hb c hc => h b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    · have hz : xs.countP p = 0 := by
        apply Std.Internal.List.countP_eq_zero_of_forall
        intro b hb hp
        have hab := h a (by simp) b (List.mem_cons_of_mem a hb) ha hp
        rw [hab] at hnot
        exact hnot hb
      simp [ha, hz]

/-- Finite incidence sums can be counted in either order. -/
theorem sum_countP_swap (es : List E) (as : List A) (p : E → A → Bool) :
    (as.map (fun a => es.countP (fun e => p e a))).sum =
      (es.map (fun e => as.countP (p e))).sum := by
  induction es with
  | nil =>
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.countP_nil, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
      have ih' : (as.map (fun _ => 0)).sum = 0 := ih
      omega
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at *
      rw [ih]
      omega

theorem sum_indicator_mul (xs : List A) (p : A → Bool) (c : Nat) :
    (xs.map (fun a => if p a then c else 0)).sum = xs.countP p * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.add_mul]
    cases p a <;> simp [Nat.add_comm]

theorem sum_const_nat (xs : List A) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

end AlonKim.FiniteList
