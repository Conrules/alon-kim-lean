import AlonKim.Hypergraph
import AlonKim.Rational
import AlonKim.FiniteList

/-! Incidence counting for properties (E1)–(E3) of Section 4. -/

namespace AlonKim

variable {n m : Nat} {V : Type}

/-- The output of partitioning each edge occurrence. Equal labelled parts
are represented by the same index even when used by different edges. -/
structure EdgeParts (H : MultiHypergraph n V) (m : Nat) where
  level : Fin n → Nat
  partLevel : Fin m → Nat
  vertices : Fin m → List V
  nodup : ∀ a, (vertices a).Nodup
  nonempty : ∀ a, vertices a ≠ []
  uses : Fin n → Fin m → Bool
  level_eq : ∀ {e a}, uses e a = true → partLevel a = level e
  contained : ∀ {e a v}, uses e a = true → v ∈ vertices a → v ∈ H.vertices e
  cover : ∀ {e v}, v ∈ H.vertices e → ∃ a, uses e a = true ∧ v ∈ vertices a
  unique_part : ∀ {e a b v}, uses e a = true → uses e b = true →
    v ∈ vertices a → v ∈ vertices b → a = b
  used : ∀ a, ∃ e, uses e a = true
  same_label : ∀ {a b}, partLevel a = partLevel b →
    (∀ v, v ∈ vertices a ↔ v ∈ vertices b) → a = b

namespace EdgeParts

variable {H : MultiHypergraph n V} (P : EdgeParts H m)

def multiplicity (a : Fin m) : Nat :=
  (List.finRange n).countP (fun e => P.uses e a)

def jointMultiplicity (a b : Fin m) : Nat :=
  (List.finRange n).countP (fun e => P.uses e a && P.uses e b)

private theorem countP_eq_one_of_unique {xs : List α} {p : α → Bool} {a : α}
    (hn : xs.Nodup) (ha : a ∈ xs) (hp : p a = true)
    (hu : ∀ b ∈ xs, p b = true → b = a) :
    xs.countP p = 1 := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    rw [List.countP_cons]
    by_cases hb : b = a
    · subst b
      have hz : bs.countP p = 0 := by
        apply Std.Internal.List.countP_eq_zero_of_forall
        intro c hc hpc
        have hca := hu c (List.mem_cons_of_mem _ hc) hpc
        exact hnot (hca ▸ hc)
      simp [hp, hz]
    · have ha' : a ∈ bs := (List.mem_cons.mp ha).resolve_left (Ne.symm hb)
      have hpb : p b = false := by
        cases h : p b
        · rfl
        · exact (hb (hu b (by simp) h)).elim
      rw [hpb, ih htail ha' (fun c hc => hu c (List.mem_cons_of_mem _ hc))]
      decide

variable [DecidableEq V]

/-- Each incident edge contributes once to exactly one part at the vertex
(E1, before division by the bound `D`). -/
theorem sum_multiplicity_eq_degree (v : V) :
    (((List.finRange m).filter (fun a => decide (v ∈ P.vertices a))).map
      P.multiplicity).sum = H.degree v := by
  unfold multiplicity MultiHypergraph.degree
  rw [FiniteList.sum_countP_swap]
  let as := (List.finRange m).filter (fun a => decide (v ∈ P.vertices a))
  change ((List.finRange n).map (fun e => as.countP (P.uses e))).sum = _
  have hcount (e : Fin n) : as.countP (P.uses e) =
      (if decide (v ∈ H.vertices e) then 1 else 0) := by
    by_cases hv : v ∈ H.vertices e
    · obtain ⟨a, huse, hva⟩ := P.cover hv
      rw [if_pos (decide_eq_true hv)]
      apply countP_eq_one_of_unique (a := a)
      · exact (List.nodup_finRange m).filter _
      · simp [as, hva]
      · exact huse
      · intro b hb huseb
        have hvb : v ∈ P.vertices b := by simpa [as] using hb
        exact P.unique_part huseb huse hvb hva
    · rw [if_neg (fun h => hv (of_decide_eq_true h))]
      apply Std.Internal.List.countP_eq_zero_of_forall
      intro a ha huse
      have hva : v ∈ P.vertices a := by simpa [as] using ha
      exact hv (P.contained huse hva)
  simp only [hcount]
  rw [FiniteList.sum_indicator_mul, Nat.mul_one]

/-- A part of size greater than `r` occurs in exactly one labelled edge
(E2). -/
theorem multiplicity_eq_one_of_large {r : Nat} (hs : H.Simple r) (a : Fin m)
    (ha : r < (P.vertices a).length) : P.multiplicity a = 1 := by
  obtain ⟨e, he⟩ := P.used a
  apply countP_eq_one_of_unique (a := e) (List.nodup_finRange n) (List.mem_finRange _) he
  intro f _ hf
  by_cases hfe : f = e
  · exact hfe
  · have hb := hs.common_length_le hfe (P.nodup a)
      (fun _ hv => P.contained hf hv) (fun _ hv => P.contained he hv)
    omega

/-- Any edge using both parts contains every chosen pair of their vertices
(the counting step of E3). -/
theorem jointMultiplicity_le_codegree {a b : Fin m} {u v : V}
    (hu : u ∈ P.vertices a) (hv : v ∈ P.vertices b) :
    P.jointMultiplicity a b ≤ H.codegree u v := by
  unfold jointMultiplicity MultiHypergraph.codegree
  apply List.countP_mono_left
  intro e _ he
  obtain ⟨hea, heb⟩ := Bool.and_eq_true_iff.mp he
  exact decide_eq_true (And.intro (P.contained hea hu) (P.contained heb hv))

/-- The unadjusted weight from Section 4. -/
def weight (D : Nat) (a : Fin m) : Rat :=
  (P.multiplicity a : Rat) / (D : Rat)

def incident (v : V) : List (Fin m) :=
  (List.finRange m).filter (fun a => decide (v ∈ P.vertices a))

theorem sum_weight_eq_normalized_degree (D : Nat) (v : V) :
    ((P.incident v).map (P.weight D)).sum = (H.degree v : Rat) / (D : Rat) := by
  unfold weight incident
  rw [Rational.sum_div, Rational.sum_natCast, sum_multiplicity_eq_degree]

theorem sum_weight_le_one {D : Nat} (hD : 0 < D) (hd : H.DegreeLE D) (v : V) :
    ((P.incident v).map (P.weight D)).sum ≤ 1 := by
  rw [sum_weight_eq_normalized_degree, Rational.div_le_iff (Rat.natCast_pos.mpr hD),
    Rat.one_mul]
  exact Rat.natCast_le_natCast.mpr (hd v)

/-- The adjusted weight of E4. -/
def adjustedWeight (D : Nat) (θ : Rat) (ν : Nat → Rat) (a : Fin m) : Rat :=
  (P.weight D a + ν (P.partLevel a)) / (1 + θ)

/-- Adding total mass at most θ at each vertex and then renormalizing
preserves feasible weights (E4). -/
theorem sum_adjustedWeight_le_one {D : Nat} (hD : 0 < D) (hd : H.DegreeLE D)
    {θ : Rat} (hθ : 0 ≤ θ) (ν : Nat → Rat) (v : V)
    (hν : ((P.incident v).map (fun a => ν (P.partLevel a))).sum ≤ θ) :
    ((P.incident v).map (P.adjustedWeight D θ ν)).sum ≤ 1 := by
  unfold adjustedWeight
  rw [Rational.sum_div, Rational.sum_add,
    Rational.div_le_iff (Rational.one_add_pos hθ), Rat.one_mul]
  exact Rational.add_le_add (P.sum_weight_le_one hD hd v) hν

omit [DecidableEq V] in
theorem adjustedWeight_lower_bound {D : Nat} (hD : 0 < D)
    {θ : Rat} (hθ : 0 ≤ θ) (ν : Nat → Rat) (a : Fin m) :
    ν (P.partLevel a) / (1 + θ) ≤ P.adjustedWeight D θ ν a := by
  apply Rational.div_mono _ (Rational.one_add_pos hθ)
  have hw : 0 ≤ P.weight D a :=
    Rational.div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr hD)
  simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := ν (P.partLevel a))).mpr hw

/-- The explicit per-level count and increment budget of E4. -/
theorem sum_adjustedWeight_le_one_of_level_bounds {D : Nat} (hD : 0 < D)
    (hd : H.DegreeLE D) {θ : Rat} (hθ : 0 ≤ θ) (ν : Nat → Rat) (v : V)
    {L : Nat} (hL : 0 < L) (hlevels : ∀ a, P.partLevel a < L)
    (F : Nat → Nat) (hν : ∀ i < L, 0 ≤ ν i)
    (hcount : ∀ i < L,
      (P.incident v).countP (fun a => decide (P.partLevel a = i)) ≤ F i)
    (hbudget : ∀ i < L, (F i : Rat) * ν i ≤ θ / (L : Rat)) :
    ((P.incident v).map (P.adjustedWeight D θ ν)).sum ≤ 1 := by
  apply P.sum_adjustedWeight_le_one hD hd hθ ν v
  rw [Rational.sum_group (P.incident v) List.nodup_range P.partLevel
    (fun a _ => List.mem_range.mpr (hlevels a)) ν]
  have hsum : ((List.range L).map (fun _ => θ / (L : Rat))).sum = θ := by
    rw [Rational.sum_const, List.length_range, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hL))]
  rw [← hsum]
  apply Rational.sum_le_sum
  intro i hi
  have hi' : i < L := List.mem_range.mp hi
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hcount i hi')) (hν i hi'))
    (hbudget i hi')

end EdgeParts
end AlonKim
