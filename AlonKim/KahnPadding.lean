import AlonKim.BaseCases

/-! The private-vertex reduction in Section 2. -/

namespace AlonKim.MultiHypergraph

variable {n k : Nat} {V : Type}
variable (H : MultiHypergraph n V) (hk : H.RankLE k)

abbrev PaddedVertex (n : Nat) (V : Type) := Sum V (Fin n × Nat)

def NoParallel (H : MultiHypergraph n V) : Prop :=
  ∀ ⦃e f⦄, (∀ v, v ∈ H.vertices e ↔ v ∈ H.vertices f) → e = f

private def paddedVertices (e : Fin n) : List (PaddedVertex n V) :=
  ((H.vertices e).map Sum.inl) ++
    ((List.range (k + 1 - (H.vertices e).length)).map (fun i => Sum.inr (e, i)))

/-- Each edge receives at least one private vertex, because the target
uniformity is one more than the rank bound. -/
def pad : MultiHypergraph n (PaddedVertex n V) where
  vertices := paddedVertices (k := k) H
  nodup e := by
    unfold paddedVertices
    apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map Sum.inl (fun _ _ h heq => h (Sum.inl.inj heq)) (H.nodup e)
    · exact List.Pairwise.map (fun i => Sum.inr (e, i))
        (fun _ _ h heq => h (congrArg Prod.snd (Sum.inr.inj heq))) List.nodup_range
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      intro heq
      cases heq
  nonempty e := by
    have hmem : Sum.inr (e, 0) ∈ paddedVertices (k := k) H e := by
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨0, List.mem_range.mpr (by have := hk e; omega), rfl⟩
    intro hnil
    simp [hnil] at hmem

theorem pad_uniform : (H.pad hk).Uniform (k + 1) := by
  intro e
  change (paddedVertices (k := k) H e).length = _
  simp only [paddedVertices, List.length_append, List.length_map, List.length_range]
  have := hk e
  omega

@[simp] theorem mem_pad_old (e : Fin n) (v : V) :
    Sum.inl v ∈ (H.pad hk).vertices e ↔ v ∈ H.vertices e := by
  change Sum.inl v ∈ paddedVertices (k := k) H e ↔ _
  simp [paddedVertices]

@[simp] theorem mem_pad_private (e f : Fin n) (i : Nat) :
    Sum.inr (f, i) ∈ (H.pad hk).vertices e ↔ e = f ∧ i < k + 1 - (H.vertices e).length := by
  change Sum.inr (f, i) ∈ paddedVertices (k := k) H e ↔ _
  simp [paddedVertices, and_comm, eq_comm]
  constructor
  · rintro ⟨j, ⟨rfl, h⟩, hj⟩
    exact ⟨h, hj⟩
  · rintro ⟨h, hi⟩
    exact ⟨i, ⟨rfl, h⟩, hi⟩

theorem pad_noParallel : (H.pad hk).NoParallel := by
  intro e f heq
  have ha : Sum.inr (e, 0) ∈ (H.pad hk).vertices e :=
    (H.mem_pad_private hk e e 0).mpr ⟨rfl, by have := hk e; omega⟩
  exact ((H.mem_pad_private hk f e 0).mp ((heq (Sum.inr (e, 0))).mp ha)).1.symm

theorem pad_intersects_iff {e f : Fin n} (hef : e ≠ f) :
    (H.pad hk).Intersects e f ↔ H.Intersects e f := by
  constructor
  · rintro ⟨u | ⟨g, i⟩, he, hf⟩
    · exact ⟨u, (H.mem_pad_old hk e u).mp he, (H.mem_pad_old hk f u).mp hf⟩
    · exact (hef (((H.mem_pad_private hk e g i).mp he).1.trans
        ((H.mem_pad_private hk f g i).mp hf).1.symm)).elim
  · rintro ⟨v, he, hf⟩
    exact ⟨Sum.inl v, (H.mem_pad_old hk e v).mpr he, (H.mem_pad_old hk f v).mpr hf⟩

theorem colorable_of_pad {q : Nat} (hcolor : (H.pad hk).Colorable q) : H.Colorable q := by
  obtain ⟨color, hproper⟩ := hcolor
  exact ⟨color, fun {_ _} hef hmeet =>
    hproper hef ((H.pad_intersects_iff hk hef).mpr hmeet)⟩

variable [DecidableEq V]

theorem pad_degree_old (v : V) : (H.pad hk).degree (Sum.inl v) = H.degree v := by
  unfold degree
  apply List.countP_congr
  intro e _
  simp

theorem pad_codegree_old (u v : V) :
    (H.pad hk).codegree (Sum.inl u) (Sum.inl v) = H.codegree u v := by
  unfold codegree
  apply List.countP_congr
  intro e _
  simp

theorem pad_degree_private_le_one (f : Fin n) (i : Nat) :
    (H.pad hk).degree (Sum.inr (f, i)) ≤ 1 := by
  unfold degree
  apply FiniteList.countP_le_one_of_unique (List.nodup_finRange n)
  intro e _ g _ he hg
  simp only [decide_eq_true_eq] at he hg
  exact ((H.mem_pad_private hk e f i).mp he).1.trans ((H.mem_pad_private hk g f i).mp hg).1.symm

end AlonKim.MultiHypergraph

namespace AlonKim.Reduction

/-- The simple uniform input from which Section 2 deduces its rank form. -/
def SimpleUniformKahn (k : Nat) : Prop :=
  ∀ α : Rat, 0 < α → ∃ ξ : Rat, 0 < ξ ∧ ∃ d₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (d : Rat),
      (d₀ : Rat) ≤ d → H.Uniform k → H.NoParallel →
      DegreeRatLE H d → CodegreeRatLE H (ξ * d) →
      ∃ q : Nat, (q : Rat) ≤ (1 + α) * d ∧ H.Colorable q

/-- Kahn's rank-at-most-k statement follows from the simple
((k+1))-uniform statement by private-vertex padding. -/
theorem kahn_of_simpleUniform {k : Nat} (h : SimpleUniformKahn (k + 1)) : Kahn k := by
  intro α hα
  obtain ⟨ξ, hξ, d₀, hsimple⟩ := h α hα
  refine ⟨ξ, hξ, max 1 (max d₀ ξ.den), ?_⟩
  intro n V inst H d hd hk hdeg hcodeg
  have cutoff (j : Nat) (hj : j ≤ max 1 (max d₀ ξ.den)) : (j : Rat) ≤ d :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr hj) hd
  have hone : (1 : Rat) ≤ d := cutoff 1 (Nat.le_max_left _ _)
  have hden : (ξ.den : Rat) ≤ d :=
    cutoff ξ.den (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hξd : (1 : Rat) ≤ ξ * d :=
    Rat.le_trans (one_le_mul_of_den_le hξ (Nat.le_refl _))
      (Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt hξ))
  have hpdeg : DegreeRatLE (H.pad hk) d := by
    intro v
    cases v with
    | inl u => rw [H.pad_degree_old hk u]; exact hdeg u
    | inr p =>
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr (H.pad_degree_private_le_one hk p.1 p.2)) hone
  have hpcodeg : CodegreeRatLE (H.pad hk) (ξ * d) := by
    intro u v huv
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        rw [H.pad_codegree_old hk u v]
        exact hcodeg (fun h => huv (congrArg Sum.inl h))
      | inr p =>
        have h1 := (H.pad hk).codegree_le_degree (Sum.inl u) (Sum.inr p)
        exact Rat.le_trans (Rat.natCast_le_natCast.mpr
          (Nat.le_trans h1 (H.pad_degree_private_le_one hk p.1 p.2))) hξd
    | inr p =>
      rw [(H.pad hk).codegree_comm (Sum.inr p) v]
      have h1 := (H.pad hk).codegree_le_degree v (Sum.inr p)
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr
        (Nat.le_trans h1 (H.pad_degree_private_le_one hk p.1 p.2))) hξd
  have hsmall : (d₀ : Rat) ≤ d :=
    cutoff d₀ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  obtain ⟨q, hq, hcolor⟩ := hsimple (H.pad hk) d hsmall
    (H.pad_uniform hk) (H.pad_noParallel hk) hpdeg hpcodeg
  exact ⟨q, hq, H.colorable_of_pad hk hcolor⟩

end AlonKim.Reduction
