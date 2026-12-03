import AlonKim.IncidenceMatrix
import AlonKim.Partition

/-! The separate vertex and member rows of the layered matrix in Section 3.1. -/

namespace AlonKim.LayerMatrix

open GradientEstimates IncidenceMatrix

variable {V : Type} [DecidableEq V] {n L : Nat}

abbrev Row (V : Type) (n L : Nat) := Sum (V × Fin L) (Fin n)
abbrev Column (n L : Nat) := Fin n × Fin L

def columns (n L : Nat) : List (Column n L) :=
  (List.finRange n).flatMap fun a => (List.finRange L).map (a, ·)

def rows (H : MultiHypergraph n V) (L : Nat) : List (Row V n L) :=
  ((CodegreePartition.vertexUniverse H).flatMap fun v =>
    (List.finRange L).map fun j => Sum.inl (v, j)) ++
    (List.finRange n).map Sum.inr

theorem columns_length (n L : Nat) : (columns n L).length = n * L := by
  unfold columns
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, FiniteList.sum_const_nat]

theorem col_mem (c : Column n L) : c ∈ columns n L := by
  exact List.mem_flatMap.mpr ⟨c.1, List.mem_finRange _, List.mem_map.mpr
    ⟨c.2, List.mem_finRange _, by cases c; rfl⟩⟩

theorem vertexRow_mem (H : MultiHypergraph n V) (v : V) (j : Fin L)
    (hv : v ∈ CodegreePartition.vertexUniverse H) : Sum.inl (v, j) ∈ rows H L :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr
    ⟨j, List.mem_finRange _, rfl⟩⟩)

theorem memberRow_mem (H : MultiHypergraph n V) (a : Fin n) :
    Sum.inr a ∈ rows H L :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)

theorem columns_nodup (n L : Nat) : (columns n L).Nodup := by
  unfold columns List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.Pairwise.map (a, ·) (fun _ _ h heq => h (congrArg Prod.snd heq))
      (List.nodup_finRange L)
  · apply (List.nodup_finRange n).imp
    intro a b h x hx y hy heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst heq)

theorem rows_nodup (H : MultiHypergraph n V) (L : Nat) : (rows H L).Nodup := by
  have hu : (CodegreePartition.vertexUniverse H).Nodup := FiniteList.nodup_distinct _
  unfold rows List.Nodup
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      exact List.Pairwise.map (fun j => Sum.inl (v, j))
        (fun _ _ h heq => h (congrArg Prod.snd (Sum.inl.inj heq))) (List.nodup_finRange L)
    · apply hu.imp
      intro v w h a ha b hb heq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact h (congrArg Prod.fst (Sum.inl.inj heq))
  · exact List.Pairwise.map Sum.inr (fun _ _ h heq => h (Sum.inr.inj heq)) (List.nodup_finRange n)
  · intro a ha b hb heq
    obtain ⟨v, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hb
    cases heq

def rowAt (H : MultiHypergraph n V) {L : Nat}
    (i : Fin (rows H L).length) : Row V n L :=
  (rows H L)[i.val]

def columnAt {n L : Nat} (j : Fin (columns n L).length) : Column n L :=
  (columns n L)[j.val]

def incidence (H : MultiHypergraph n V) : Row V n L → Column n L → Prop
  | Sum.inl (v, j), (a, h) => j = h ∧ v ∈ H.vertices a
  | Sum.inr a, (b, _) => a = b

private instance instDecidableIncidence (H : MultiHypergraph n V)
    (i : Row V n L) (j : Column n L) : Decidable (incidence H i j) := by
  cases i <;> cases j <;> unfold incidence <;> infer_instance

def matrix (H : MultiHypergraph n V) (L : Nat) :
    Matrix (rows H L).length (columns n L).length :=
  fun i j => decide (incidence H (rowAt H i) (columnAt j))

def rhs (H : MultiHypergraph n V) (L : Nat) (weight : Fin n → Rat) :
    Vec (rows H L).length :=
  fun i => match rowAt H i with
    | Sum.inl _ => 1
    | Sum.inr a => (L : Rat) * weight a

def initial (n L : Nat) (weight : Fin n → Rat) : Vec (columns n L).length :=
  fun j => weight (columnAt j).1

def incidentEdges (H : MultiHypergraph n V) (v : V) : List (Fin n) :=
  (List.finRange n).filter (fun e => decide (v ∈ H.vertices e))

def rowColumns (H : MultiHypergraph n V) : Row V n L → List (Column n L)
  | Sum.inl (v, j) => (incidentEdges H v).map (·, j)
  | Sum.inr a => (List.finRange L).map (a, ·)

def columnRows (H : MultiHypergraph n V) (c : Column n L) : List (Row V n L) :=
  (H.vertices c.1).map (fun v => Sum.inl (v, c.2)) ++ [Sum.inr c.1]

theorem mem_rowColumns_iff (H : MultiHypergraph n V) (i : Row V n L) (c : Column n L) :
    c ∈ rowColumns H i ↔ incidence H i c := by
  obtain ⟨a, j⟩ := c
  cases i with
  | inl pair =>
    obtain ⟨v, h⟩ := pair
    simp [rowColumns, incidence, incidentEdges, eq_comm, and_comm]
    constructor
    · rintro ⟨b, ⟨rfl, hj⟩, hb⟩
      exact ⟨hj, hb⟩
    · rintro ⟨hj, ha⟩
      exact ⟨a, ⟨rfl, hj⟩, ha⟩
  | inr b => simp [rowColumns, incidence, eq_comm]

omit [DecidableEq V] in
theorem mem_columnRows_iff (H : MultiHypergraph n V) (i : Row V n L) (c : Column n L) :
    i ∈ columnRows H c ↔ incidence H i c := by
  obtain ⟨a, j⟩ := c
  cases i with
  | inl pair =>
    obtain ⟨v, h⟩ := pair
    simp [columnRows, incidence, eq_comm, and_comm]
    constructor
    · rintro ⟨w, ⟨rfl, hj⟩, hw⟩
      exact ⟨hj, hw⟩
    · rintro ⟨hj, hv⟩
      exact ⟨v, ⟨rfl, hj⟩, hv⟩
  | inr b => simp [columnRows, incidence]

private theorem rowColumns_nodup (H : MultiHypergraph n V) (i : Row V n L) :
    (rowColumns H i).Nodup := by
  cases i with
  | inl pair =>
    exact List.Pairwise.map (·, pair.2) (fun _ _ h heq => h (congrArg Prod.fst heq))
      ((List.nodup_finRange n).filter _)
  | inr a =>
    exact List.Pairwise.map (a, ·) (fun _ _ h heq => h (congrArg Prod.snd heq))
      (List.nodup_finRange L)

omit [DecidableEq V] in
private theorem columnRows_nodup (H : MultiHypergraph n V) (c : Column n L) :
    (columnRows H c).Nodup := by
  unfold columnRows List.Nodup
  apply List.pairwise_append.mpr
  refine ⟨?_, by simp, ?_⟩
  · exact List.Pairwise.map (fun v => Sum.inl (v, c.2))
      (fun _ _ h heq => h (congrArg Prod.fst (Sum.inl.inj heq))) (H.nodup c.1)
  · intro a ha b hb heq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb] at heq
    cases heq

theorem mapped_nonzeroColumns (H : MultiHypergraph n V) (L : Nat)
    (i : Fin (rows H L).length) :
    List.Perm ((nonzeroColumns (matrix H L) i).map columnAt) (rowColumns H (rowAt H i)) := by
  have hinj : Function.Injective (@columnAt n L) :=
    FiniteList.getElem_injective (columns_nodup n L)
  have hn : ((nonzeroColumns (matrix H L) i).map columnAt).Nodup :=
    List.Pairwise.map columnAt (fun _ _ h heq => h (hinj heq))
    ((List.nodup_finRange (columns n L).length).filter (matrix H L i))
  apply (List.perm_ext_iff_of_nodup hn (rowColumns_nodup H _)).mpr
  intro c
  rw [mem_rowColumns_iff]
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true ((List.mem_filter.mp hj).2)
  · intro h
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (col_mem c)
    let j' : Fin (columns n L).length := ⟨j, hj⟩
    refine List.mem_map.mpr ⟨j', List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, heq⟩
    unfold matrix
    apply decide_eq_true
    have heq' : columnAt j' = c := heq
    rwa [heq']

theorem mapped_nonzeroRows (H : MultiHypergraph n V) (L : Nat)
    (j : Fin (columns n L).length) :
    List.Perm ((nonzeroRows (matrix H L) j).map (rowAt H)) (columnRows H (columnAt j)) := by
  have hinj : Function.Injective (rowAt H (L := L)) :=
    FiniteList.getElem_injective (rows_nodup H L)
  have hn : ((nonzeroRows (matrix H L) j).map (rowAt H)).Nodup :=
    List.Pairwise.map (rowAt H) (fun _ _ h heq => h (hinj heq))
    ((List.nodup_finRange (rows H L).length).filter (fun i => matrix H L i j))
  apply (List.perm_ext_iff_of_nodup hn (columnRows_nodup H _)).mpr
  intro i
  constructor
  · intro h
    apply (mem_columnRows_iff H i (columnAt j)).mpr
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true ((List.mem_filter.mp hh).2)
  · intro h
    have hi : i ∈ rows H L := by
      unfold columnRows at h
      rcases List.mem_append.mp h with hv | he
      · obtain ⟨v, hvSource, rfl⟩ := List.mem_map.mp hv
        exact vertexRow_mem H v (columnAt j).2 (CodegreePartition.mem_vertexUniverse H hvSource)
      · rw [List.mem_singleton.mp he]
        exact memberRow_mem H _
    obtain ⟨h', hh', heq⟩ := List.getElem_of_mem hi
    let i' : Fin (rows H L).length := ⟨h', hh'⟩
    refine List.mem_map.mpr ⟨i', List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, heq⟩
    unfold matrix
    apply decide_eq_true
    have heq' : rowAt H i' = i := heq
    rw [heq']
    exact (mem_columnRows_iff H i (columnAt j)).mp h

theorem nonzeroColumns_le (H : MultiHypergraph n V) (L M : Nat)
    (hD : H.DegreeLE M) (i : Fin (rows H L).length) :
    (nonzeroColumns (matrix H L) i).length ≤ max M L := by
  have h := (mapped_nonzeroColumns H L i).length_eq
  rw [List.length_map] at h
  rw [h]
  cases hrow : rowAt H i with
  | inl p =>
    simp only [rowColumns, List.length_map, incidentEdges, ← List.countP_eq_length_filter]
    exact Nat.le_trans (hD p.1) (Nat.le_max_left _ _)
  | inr a => simpa [rowColumns] using Nat.le_max_right M L

theorem nonzeroRows_le (H : MultiHypergraph n V) (L r : Nat)
    (hr : H.RankLE r) (j : Fin (columns n L).length) :
    (nonzeroRows (matrix H L) j).length ≤ r + 1 := by
  have h := (mapped_nonzeroRows H L j).length_eq
  rw [List.length_map] at h
  rw [h]
  simpa [columnRows] using Nat.succ_le_succ (hr (columnAt j).1)

def FractionalLoadLE (H : MultiHypergraph n V) (weight : Fin n → Rat) : Prop :=
  ∀ v, ((incidentEdges H v).map weight).sum ≤ 1

theorem degree_le_of_min_weight (H : MultiHypergraph n V) {M : Nat} (hM : 0 < M)
    (weight : Fin n → Rat) (hw : FractionalLoadLE H weight)
    (hmin : ∀ a, 1 / (M : Rat) ≤ weight a) :
    H.DegreeLE M := by
  intro v
  have h := Rational.sum_le_sum (xs := incidentEdges H v) (fun a _ => hmin a)
  rw [Rational.sum_const] at h
  have hm := Rat.le_trans h (hw v)
  have hM' := Rat.natCast_pos.mpr hM
  have hp := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hM')
  rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hM'), Rat.mul_one, Rat.one_mul] at hp
  exact Rat.natCast_le_natCast.mp (by
    simpa only [incidentEdges, ← List.countP_eq_length_filter, MultiHypergraph.degree] using hp)

theorem rows_length (H : MultiHypergraph n V) (L : Nat) :
    (rows H L).length = (CodegreePartition.vertexUniverse H).length * L + n := by
  unfold rows
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, FiniteList.sum_const_nat]

theorem rows_length_le (H : MultiHypergraph n V) {r : Nat} (hr : H.RankLE r)
    {L : Nat} (hL : 0 < L) : (rows H L).length ≤ (r + 1) * (n * L) := by
  rw [rows_length]
  have hU : (CodegreePartition.vertexUniverse H).length ≤ n * r := by
    have hn : (CodegreePartition.vertexUniverse H).Nodup := FiniteList.nodup_distinct _
    have h := hn.length_le_of_subset (l₂ := (List.finRange n).flatMap H.vertices)
      (fun _ ha => FiniteList.mem_distinct.mp ha)
    rw [List.length_flatMap] at h
    have hsum (xs : List (Fin n)) : (xs.map (fun a => (H.vertices a).length)).sum ≤ xs.length * r := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hr a
        omega
    exact Nat.le_trans h (by simpa only [List.length_finRange] using hsum (List.finRange n))
  have hnL : n ≤ n * L := by
    have h := Nat.mul_le_mul_left n hL
    simpa using h
  have hmain := Nat.add_le_add (Nat.mul_le_mul_right L hU) hnL
  have heq : n * r * L + n * L = (r + 1) * (n * L) := by
    rw [Nat.add_mul, Nat.one_mul]
    ac_rfl
  simpa only [heq] using hmain

/-- The copy of the fractional matching in each layer satisfies the
vertex constraints and all member rows with equality. -/
theorem initial_feasible (H : MultiHypergraph n V) (L : Nat) (weight : Fin n → Rat)
    (hw : FractionalLoadLE H weight) (i : Fin (rows H L).length) :
    apply (matrix H L) (initial n L weight) i ≤ rhs H L weight i := by
  have h := Rational.sum_perm (mapped_nonzeroColumns H L i) (fun c => weight c.1)
  rw [List.map_map] at h
  change apply (matrix H L) (initial n L weight) i =
    ((rowColumns H (rowAt H i)).map (fun c => weight c.1)).sum at h
  rw [h]
  unfold rhs
  cases hrow : rowAt H i with
  | inl p =>
    simpa [rowColumns, List.map_map, Function.comp_def] using hw p.1
  | inr a =>
    simp [rowColumns, List.map_map, Function.comp_def, Rational.sum_const]

end AlonKim.LayerMatrix
