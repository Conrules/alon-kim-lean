import AlonKim.Rational
import AlonKim.LocalSelection.FiniteProbability

/-! Normalization and expected occupancy bounds in Section 6.
These statements use rational selection probabilities and finite sums. -/

namespace AlonKim.AssignmentWeights

variable {E J : Type}

open LocalSelection (FiniteLaw ratSum)

/-- The normalizer `Z_f` for one original edge. -/
def normalizer (samples : List J) (retain : J → Bool) (q : J → Rat) : Rat :=
  ((samples.filter retain).map (fun j => 1 / q j)).sum

/-- An original edge assigns zero probability to unretained samples. -/
def weight (samples : List J) (retain : J → Bool) (q : J → Rat) (j : J) : Rat :=
  if retain j then (1 / q j) / normalizer samples retain q else 0

theorem sum_ite_eq_sum_filter (xs : List E) (p : E → Bool) (f : E → Rat) :
    (xs.map (fun x => if p x then f x else 0)).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp, ih, Rat.zero_add]

theorem weight_eq_of_retained {q : J → Rat} {samples : List J} {retain : J → Bool}
    {j : J} (hj : retain j = true) :
    weight samples retain q j = 1 / (q j * normalizer samples retain q) := by
  simp only [weight, hj, if_true, Rat.div_def, Rat.inv_mul_rev]
  rw [Rat.mul_assoc, Rat.mul_comm (q j)⁻¹]

theorem exists_retained {q : J → Rat} {samples : List J} {retain : J → Bool}
    (hZ : 0 < normalizer samples retain q) : ∃ j ∈ samples, retain j = true := by
  have hne : samples.filter retain ≠ [] := by
    intro h
    simp [normalizer, h] at hZ
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨j, (List.mem_filter.mp hj).1, (List.mem_filter.mp hj).2⟩

theorem weight_nonneg {q : J → Rat} {samples : List J} {retain : J → Bool}
    (hZ : 0 < normalizer samples retain q) {j : J}
    (hq : retain j = true → 0 < q j) : 0 ≤ weight samples retain q j := by
  unfold weight
  split
  · rename_i hj
    exact Rational.div_nonneg (Rational.div_nonneg (by decide) (hq hj)) hZ
  · exact Rat.le_refl

theorem sum_weight_eq_one {q : J → Rat} {samples : List J} {retain : J → Bool}
    (hZ : 0 < normalizer samples retain q) :
    (samples.map (weight samples retain q)).sum = 1 := by
  unfold weight
  rw [sum_ite_eq_sum_filter, Rational.sum_div]
  change normalizer samples retain q / normalizer samples retain q = 1
  rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hZ)]

/-- A normalized assignment samples only retained indices. -/
def assignmentLaw (samples : List J) (retain : J → Bool) (q : J → Rat)
    (hZ : 0 < normalizer samples retain q) (hq : ∀ j, retain j = true → 0 < q j) :
    FiniteLaw J where
  outcomes := samples.filter retain
  mass := weight samples retain q
  mass_nonneg j _ := weight_nonneg hZ (hq j)
  total_mass := by
    unfold ratSum
    have hEq : (samples.filter retain).map (weight samples retain q) =
        (samples.filter retain).map (fun j => (1 / q j) / normalizer samples retain q) := by
      apply List.map_congr_left
      intro j hj
      simp only [weight, (List.mem_filter.mp hj).2, if_true]
    rw [hEq, Rational.sum_div]
    change normalizer samples retain q / normalizer samples retain q = 1
    rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hZ)]

open Classical in
private theorem sum_single_occurrence (xs : List J) (hnd : xs.Nodup)
    (mass : J → Rat) (j : J) (event : J → Prop) (hEvent : ∀ i, event i ↔ i = j) :
    ratSum xs (fun i => if event i then mass i else 0) =
      if j ∈ xs then mass j else 0 := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.nodup_cons.mp hnd
    rw [LocalSelection.ratSum_cons, ih his]
    by_cases he : i = j
    · subst i
      simp [hi, Rat.add_zero, hEvent]
    · simp [he, Ne.symm he, Rat.zero_add, hEvent]

/-- The probability of an assigned sample is exactly its normalized weight. -/
theorem assignmentLaw_probability {s : Nat} (retain : Fin s → Bool) (q : Fin s → Rat)
    (hZ : 0 < normalizer (List.finRange s) retain q) (hq) (j : Fin s) :
    (assignmentLaw (List.finRange s) retain q hZ hq).probability (fun i => i = j) =
      weight (List.finRange s) retain q j := by
  classical
  let L := assignmentLaw (List.finRange s) retain q hZ hq
  have hnd : L.outcomes.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  change L.probability (fun i => i = j) = weight _ _ _ j
  unfold FiniteLaw.probability
  rw [sum_single_occurrence L.outcomes hnd L.mass j _ (fun _ => Iff.rfl)]
  have hmem : j ∈ L.outcomes ↔ retain j = true := by
    simp [L, assignmentLaw, List.mem_finRange]
  cases hj : retain j with
  | false =>
    have hn : j ∉ L.outcomes := fun h => by simpa [hj] using hmem.mp h
    simp only [if_neg hn, weight, hj, Bool.false_eq_true]
    rfl
  | true =>
    rw [if_pos (hmem.mpr hj)]
    rfl

private theorem div_antitone_denom {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hbc : b ≤ c) : a / c ≤ a / b := by
  have hc : 0 < c := Rat.not_le.mp (fun hc' => (Rat.not_le.mpr hb) (Rat.le_trans hbc hc'))
  apply (Rational.div_le_iff hc).mpr
  have h := Rat.mul_le_mul_of_nonneg_left hbc (Rational.div_nonneg ha hb)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h

/-- Edge labels whose incidence contributes to the weighted sum in sample `j`. -/
def eligible (edges : List E) (uses : E → Bool) (retained : E → J → Bool) (j : J) : List E :=
  (edges.filter uses).filter (fun f => retained f j)

/-- Sum of the assignment probabilities for incidences with a fixed part or pair.
    Taking `uses` to be membership of a single part gives expected degree;
    membership of both parts gives expected codegree. -/
def expectedUses (edges : List E) (uses : E → Bool) (samples : List J)
    (retained : E → J → Bool) (q : E → J → Rat) (j : J) : Rat :=
  ((edges.filter uses).map (fun f => weight samples (retained f) (q f) j)).sum

/-- Section 6's normalization bound, before replacing the inverse-probability
    sum by `W_{a,d_j}`. -/
theorem expectedUses_le_inverseSum (edges : List E) (uses : E → Bool) (samples : List J)
    (retained : E → J → Bool) (q : E → J → Rat) (j : J) {B : Rat} (hB : 0 < B)
    (good : ∀ f ∈ eligible edges uses retained j, 0 < q f j ∧
      B ≤ normalizer samples (retained f) (q f)) :
    expectedUses edges uses samples retained q j ≤
      ((eligible edges uses retained j).map (fun f => 1 / q f j)).sum / B := by
  unfold expectedUses weight
  rw [sum_ite_eq_sum_filter]
  change ((eligible edges uses retained j).map
    (fun f => (1 / q f j) / normalizer samples (retained f) (q f))).sum ≤ _
  rw [← Rational.sum_div]
  apply Rational.sum_le_sum
  intro f hf
  obtain ⟨hp, hZ⟩ := good f hf
  exact div_antitone_denom (Rational.div_nonneg (by decide) hp) hB hZ

/-- When each joint probability is at least `qMin`, the codegree estimate is
    bounded by the number of eligible edge occurrences divided by `B*qMin`. -/
theorem expectedUses_le_count (edges : List E) (uses : E → Bool) (samples : List J)
    (retained : E → J → Bool) (q : E → J → Rat) (j : J) {B qMin M : Rat}
    (hB : 0 < B) (hMin : 0 < qMin)
    (good : ∀ f ∈ eligible edges uses retained j, qMin ≤ q f j ∧
      B ≤ normalizer samples (retained f) (q f))
    (hSize : ((eligible edges uses retained j).length : Rat) ≤ M) :
    expectedUses edges uses samples retained q j ≤ M / (B * qMin) := by
  have hweight := expectedUses_le_inverseSum edges uses samples retained q j hB (fun f hf => by
    obtain ⟨hq, hz⟩ := good f hf
    exact ⟨Rat.not_le.mp (fun h => (Rat.not_le.mpr hMin) (Rat.le_trans hq h)), hz⟩)
  have hinv := Rational.sum_le_sum (xs := eligible edges uses retained j)
    (f := fun f => 1 / q f j) (g := fun _ => 1 / qMin)
    (fun f hf => div_antitone_denom (by decide) hMin (good f hf).1)
  rw [Rational.sum_const] at hinv
  have hscaled := Rat.le_trans hinv (Rat.mul_le_mul_of_nonneg_right hSize
    (Rational.div_nonneg (by decide) hMin))
  have hfinal := Rat.le_trans hweight (Rational.div_mono hscaled hB)
  have hEq : M * (1 / qMin) / B = M / (B * qMin) := by
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_assoc _ _ _
  rwa [hEq] at hfinal

end AlonKim.AssignmentWeights
