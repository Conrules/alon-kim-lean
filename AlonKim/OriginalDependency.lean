import AlonKim.Partition

/-! Counting the original edges that can share a local random input in
the first application of the local lemma in Section 6. -/

namespace AlonKim.OriginalDependency

open Scales CodegreePartition

variable {V : Type} [DecidableEq V] {n k : Nat}

def Adjacent (H : MultiHypergraph n V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e : Fin n, u ∈ H.vertices e ∧ v ∈ H.vertices e

omit [DecidableEq V] in
theorem adjacent_symm {H : MultiHypergraph n V} {u v : V}
    (h : Adjacent H u v) : Adjacent H v u := by
  obtain ⟨hne, e, hu, hv⟩ := h
  exact ⟨hne.symm, e, hv, hu⟩

def neighbors (H : MultiHypergraph n V) (u : V) : List V :=
  (vertexUniverse H).filter (fun v => decide (v ≠ u ∧ 1 ≤ H.codegree u v))

theorem adjacent_mem_neighbors {H : MultiHypergraph n V} {u v : V}
    (h : Adjacent H u v) : v ∈ neighbors H u := by
  obtain ⟨hne, e, hu, hv⟩ := h
  apply List.mem_filter.mpr
  refine ⟨mem_vertexUniverse H hv, decide_eq_true ⟨hne.symm, ?_⟩⟩
  unfold MultiHypergraph.codegree
  rw [List.countP_eq_length_filter]
  exact (List.length_filter_pos_iff).mpr
    ⟨e, List.mem_finRange _, decide_eq_true ⟨hu, hv⟩⟩

private theorem countP_le_sum_of_pos {xs : List A} (p : A → Bool) (f : A → Nat)
    (h : ∀ a ∈ xs, p a = true → 1 ≤ f a) : xs.countP p ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    cases ha : p a
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      omega
    · have := h a List.mem_cons_self ha
      simp only [if_true]
      omega

theorem neighbors_length_le (H : MultiHypergraph n V) (hk : H.Uniform k)
    {D : Nat} (hD : H.DegreeLE D) (u : V) :
    (neighbors H u).length ≤ (k - 1) * D := by
  let U := (vertexUniverse H).filter (fun v => decide (v ≠ u))
  let enough := fun v => decide (1 ≤ H.codegree u v)
  have hb := countP_le_sum_of_pos (xs := U) enough (H.codegree u)
    (fun v _ hv => of_decide_eq_true hv)
  have hlen : (neighbors H u).length = U.countP enough := by
    unfold neighbors U enough
    rw [List.countP_eq_length_filter, List.filter_filter]
    have heq : (fun v => decide (v ≠ u ∧ 1 ≤ H.codegree u v)) =
        (fun v => decide (1 ≤ H.codegree u v) && decide (v ≠ u)) := by
      funext v
      by_cases h₁ : v ≠ u <;> by_cases h₂ : 1 ≤ H.codegree u v <;> simp [h₁, h₂]
    rw [heq]
  rw [hlen]
  exact Nat.le_trans hb (sum_codegree_le H hk hD u)

omit [DecidableEq V] in
private theorem walk_concat {H : MultiHypergraph n V}
    {u v w : V} {xs ys : List V}
    (h : Walk (Adjacent H) u v xs) (h' : Walk (Adjacent H) v w ys) :
    ∃ zs, Walk (Adjacent H) u w zs ∧ zs.length + 1 = xs.length + ys.length := by
  induction h with
  | single u =>
    exact ⟨ys, h', by simp [Nat.add_comm]⟩
  | @step u v x tail hadj htail ih =>
    obtain ⟨zs, hz, hl⟩ := ih h'
    refine ⟨u :: zs, .step hadj hz, ?_⟩
    simp only [List.length_cons]
    omega

omit [DecidableEq V] in
private theorem walk_reverse {H : MultiHypergraph n V} {u v : V} {xs : List V}
    (h : Walk (Adjacent H) u v xs) :
    ∃ ys, Walk (Adjacent H) v u ys ∧ ys.length = xs.length := by
  induction h with
  | single u => exact ⟨[u], .single u, rfl⟩
  | @step u v w tail hEdge hPath ih =>
    obtain ⟨ys, hy, hl⟩ := ih
    have last : Walk (Adjacent H) v u [v, u] := .step (adjacent_symm hEdge) (.single u)
    obtain ⟨zs, hz, hsize⟩ := walk_concat hy last
    refine ⟨zs, hz, ?_⟩
    simp only [List.length_cons, List.length_nil] at *
    omega

def NearEdges (H : MultiHypergraph n V) (R : Nat) (e f : Fin n) : Prop :=
  ∃ u ∈ H.vertices e, ∃ v ∈ H.vertices f,
    ∃ path, Walk (Adjacent H) u v path ∧ path.length ≤ R + 1

omit [DecidableEq V] in
/-- Events whose inputs are each supported in a radius-(R) neighbourhood
of their original edge can share an input only within radius (2R). -/
theorem nearEdges_of_common_input (H : MultiHypergraph n V) {R : Nat} {e f : Fin n}
    {location : V}
    (he : ∃ u ∈ H.vertices e, ∃ path, Walk (Adjacent H) u location path ∧ path.length ≤ R + 1)
    (hf : ∃ v ∈ H.vertices f, ∃ path, Walk (Adjacent H) v location path ∧ path.length ≤ R + 1) :
    NearEdges H (2 * R) e f := by
  obtain ⟨u, hu, xs, hx, hxl⟩ := he
  obtain ⟨v, hv, ys, hy, hyl⟩ := hf
  obtain ⟨ys', hy', hyl'⟩ := walk_reverse hy
  obtain ⟨zs, hz, hzl⟩ := walk_concat hx hy'
  exact ⟨u, hu, v, hv, zs, hz, by omega⟩

noncomputable def nearbyEdges (H : MultiHypergraph n V) (R : Nat) (e : Fin n) :
    List (Fin n) :=
  open Classical in (List.finRange n).filter (fun f => decide (NearEdges H R e f))

omit [DecidableEq V] in
theorem mem_nearbyEdges {H : MultiHypergraph n V} {R : Nat} {e f : Fin n} :
    f ∈ nearbyEdges H R e ↔ NearEdges H R e f := by
  classical
  simp [nearbyEdges]

theorem nearbyEdges_length_le (H : MultiHypergraph n V) (hk : H.Uniform k)
    {D : Nat} (hD : H.DegreeLE D) (R : Nat) (e : Fin n) :
    (nearbyEdges H R e).length ≤ (k * ballSizeBound ((k - 1) * D) R) * D := by
  let ball := (H.vertices e).flatMap (fun u => ballVertices (neighbors H) u R)
  let atVertex (v : V) := (List.finRange n).filter (fun f => decide (v ∈ H.vertices f))
  have hsub : nearbyEdges H R e ⊆ ball.flatMap atVertex := by
    intro f hf
    obtain ⟨u, hu, v, hv, path, hpath, hlen⟩ := mem_nearbyEdges.mp hf
    have hvBall : v ∈ ball := List.mem_flatMap.mpr ⟨u, hu,
      hpath.mem_ballVertices (neighbors H) (fun {_ _} h => adjacent_mem_neighbors h) hlen⟩
    exact List.mem_flatMap.mpr ⟨v, hvBall, List.mem_filter.mpr
      ⟨List.mem_finRange _, decide_eq_true hv⟩⟩
  have hn : (nearbyEdges H R e).Nodup := (List.nodup_finRange n).filter _
  have hCount (v : V) : (atVertex v).length ≤ D := by
    unfold atVertex
    rw [← List.countP_eq_length_filter]
    exact hD v
  have hBall : ball.length ≤ k * ballSizeBound ((k - 1) * D) R := by
    have h := length_flatMap_le (H.vertices e) (fun u => ballVertices (neighbors H) u R)
      (ballSizeBound ((k - 1) * D) R)
      (fun u _ => length_ballVertices_le (neighbors H) _ (neighbors_length_le H hk hD) R u)
    rwa [hk e] at h
  exact Nat.le_trans (hn.length_le_of_subset hsub)
    (Nat.le_trans (length_flatMap_le ball atVertex D (fun v _ => hCount v))
      (Nat.mul_le_mul_right D hBall))

theorem ballSizeBound_le_pow (B R : Nat) : ballSizeBound B R ≤ (B + 1) ^ R := by
  induction R with
  | zero => exact Nat.le_refl _
  | succ R ih =>
    have hPos : 1 ≤ (B + 1) ^ R := Nat.pow_pos (by omega)
    have h := Nat.mul_le_mul_left B ih
    rw [ballSizeBound, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((B + 1) ^ R) B]
    omega

/-- Polynomial dependency bound, uniform in the number of original edges. -/
theorem nearbyEdges_length_le_polynomial (H : MultiHypergraph n V) (hk : H.Uniform k)
    (hk0 : 0 < k) {D : Nat} (hD0 : 0 < D) (hD : H.DegreeLE D) (R : Nat) (e : Fin n) :
    (nearbyEdges H R e).length ≤ k ^ (R + 1) * D ^ (R + 1) := by
  apply Nat.le_trans (nearbyEdges_length_le H hk hD R e)
  have hBD : (k - 1) * D + 1 ≤ k * D := by
    have heq : (k - 1) * D + D = k * D := by
      have heq := congrArg (fun x => x * D) (Nat.sub_add_cancel (show 1 ≤ k from hk0))
      simpa only [Nat.add_mul, Nat.one_mul] using heq
    omega
  have hpow : ballSizeBound ((k - 1) * D) R ≤ (k * D) ^ R := by
    exact Nat.le_trans (ballSizeBound_le_pow _ _) (Nat.pow_le_pow_left hBD R)
  apply Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left k hpow))
  have heq : k * (k * D) ^ R * D = k ^ (R + 1) * D ^ (R + 1) := by
    rw [← Nat.mul_pow, Nat.pow_succ]
    ac_rfl
  exact Nat.le_of_eq heq

end AlonKim.OriginalDependency
