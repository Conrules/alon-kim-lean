import AlonKim.FiniteList
import AlonKim.Peeling
import AlonKim.Scales

namespace AlonKim.HallDeficiency

/-! Finite Hall matching and its deficiency form, as used in Section 3.2. -/

variable {C R : Type} [DecidableEq C] [DecidableEq R]

def neighbors (rows : C → List R) (columns : List C) : List R :=
  FiniteList.distinct (columns.flatMap rows)

omit [DecidableEq C] in
theorem mem_neighbors {rows : C → List R} {columns : List C} {r : R} :
    r ∈ neighbors rows columns ↔ ∃ c ∈ columns, r ∈ rows c := by
  simp [neighbors, List.mem_flatMap]

omit [DecidableEq C] in
theorem neighbors_nodup (rows : C → List R) (columns : List C) :
    (neighbors rows columns).Nodup :=
  FiniteList.nodup_distinct _

def outside (forbidden : List R) (rows : C → List R) (c : C) : List R :=
  (rows c).filter (fun r => decide (r ∉ forbidden))

omit [DecidableEq C] in
theorem mem_outside {forbidden : List R} {rows : C → List R} {c : C} {r : R} :
    r ∈ outside forbidden rows c ↔ r ∈ rows c ∧ r ∉ forbidden := by
  simp [outside]

omit [DecidableEq C] in
theorem mem_neighbors_outside {forbidden : List R} {rows : C → List R}
    {columns : List C} {r : R} :
    r ∈ neighbors (outside forbidden rows) columns ↔
      r ∈ neighbors rows columns ∧ r ∉ forbidden := by
  constructor
  · intro h
    obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp h
    obtain ⟨hrow, hforbidden⟩ := mem_outside.mp hrc
    exact ⟨mem_neighbors.mpr ⟨c, hc, hrow⟩, hforbidden⟩
  · rintro ⟨hn, hforbidden⟩
    obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp hn
    exact mem_neighbors.mpr ⟨c, hc, mem_outside.mpr ⟨hrc, hforbidden⟩⟩

omit [DecidableEq C] in
private theorem neighbors_length_le_outside_add (forbidden : List R) (rows : C → List R)
    (columns : List C) :
    (neighbors rows columns).length ≤
      forbidden.length + (neighbors (outside forbidden rows) columns).length := by
  have hsub : neighbors rows columns ⊆ forbidden ++ neighbors (outside forbidden rows) columns := by
    intro r hr
    apply List.mem_append.mpr
    by_cases h : r ∈ forbidden
    · exact Or.inl h
    · exact Or.inr (mem_neighbors_outside.mpr ⟨hr, h⟩)
  simpa only [List.length_append] using (neighbors_nodup rows columns).length_le_of_subset hsub

private theorem nodup_append_of_disjoint {T : Type} {xs ys : List T}
    (hx : xs.Nodup) (hy : ys.Nodup) (hxy : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x tail ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨?_, ih htail (fun y hy' => hxy y (List.mem_cons_of_mem x hy'))⟩
    intro hm
    exact (List.mem_append.mp hm).elim hnot (hxy x (List.mem_cons_self ..))

omit [DecidableEq C] in
private theorem neighbors_append_length (rows : C → List R) (S U : List C) :
    (neighbors rows (S ++ U)).length =
      (neighbors rows S).length + (neighbors (outside (neighbors rows S) rows) U).length := by
  let left := neighbors rows S
  let right := neighbors (outside left rows) U
  have hnodup : (left ++ right).Nodup :=
    nodup_append_of_disjoint (neighbors_nodup rows S)
      (neighbors_nodup (outside left rows) U) (fun r hr hright =>
        (mem_neighbors_outside.mp hright).2 hr)
  have hmem (r : R) : r ∈ neighbors rows (S ++ U) ↔ r ∈ left ++ right := by
    constructor
    · intro hr
      obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp hr
      apply List.mem_append.mpr
      rcases List.mem_append.mp hc with hcS | hcU
      · exact Or.inl (mem_neighbors.mpr ⟨c, hcS, hrc⟩)
      · by_cases hl : r ∈ left
        · exact Or.inl hl
        · exact Or.inr (mem_neighbors_outside.mpr ⟨mem_neighbors.mpr ⟨c, hcU, hrc⟩, hl⟩)
    · intro hr
      have hrow : r ∈ neighbors rows S ∨ r ∈ neighbors rows U :=
        (List.mem_append.mp hr).elim Or.inl (fun h => Or.inr (mem_neighbors_outside.mp h).1)
      obtain ⟨c, hc, hrc⟩ := hrow.elim
        (fun h =>
          let ⟨c, hc, hrc⟩ := mem_neighbors.mp h
          show ∃ c ∈ S ++ U, r ∈ rows c from ⟨c, List.mem_append.mpr (Or.inl hc), hrc⟩)
        (fun h =>
          let ⟨c, hc, hrc⟩ := mem_neighbors.mp h
          show ∃ c ∈ S ++ U, r ∈ rows c from ⟨c, List.mem_append.mpr (Or.inr hc), hrc⟩)
      exact mem_neighbors.mpr ⟨c, hc, hrc⟩
  have h1 := (neighbors_nodup rows (S ++ U)).length_le_of_subset (fun {r} hr => (hmem r).mp hr)
  have h2 := hnodup.length_le_of_subset (fun {r} hr => (hmem r).mpr hr)
  rw [List.length_append] at h1 h2
  exact Nat.le_antisymm h1 h2

structure Transversal (rows : C → List R) (columns : List C) where
  assignment : C → Option R
  incident : ∀ c ∈ columns, ∃ r ∈ rows c, assignment c = some r
  unique : ∀ c ∈ columns, ∀ c' ∈ columns, ∀ r,
    assignment c = some r → assignment c' = some r → c = c'

def outsideColumns (S columns : List C) : List C :=
  columns.filter (fun c => decide (c ∉ S))

omit [DecidableEq R] in
theorem mem_outsideColumns {S columns : List C} {c : C} :
    c ∈ outsideColumns S columns ↔ c ∈ columns ∧ c ∉ S := by
  simp [outsideColumns]

omit [DecidableEq R] in
private theorem outsideColumns_length {S columns : List C}
    (hS : S.Nodup) (hn : columns.Nodup) (hsub : S ⊆ columns) :
    columns.length = S.length + (outsideColumns S columns).length := by
  let p (c : C) : Bool := decide (c ∈ S)
  have hsub1 : columns.filter p ⊆ S := by
    intro c hc
    exact of_decide_eq_true ((List.mem_filter.mp hc).2)
  have hsub2 : S ⊆ columns.filter p := by
    intro c hc
    exact List.mem_filter.mpr ⟨hsub hc, decide_eq_true hc⟩
  have hlength1 := List.Nodup.length_le_of_subset (List.Pairwise.filter p hn) hsub1
  have hlength2 := hS.length_le_of_subset hsub2
  have heq := Nat.le_antisymm hlength1 hlength2
  have h := List.length_eq_countP_add_countP p (l := columns)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, heq] at h
  simpa only [p, decide_eq_true_eq, outsideColumns] using h

private def combine (rows : C → List R) (columns S : List C) (forbidden : List R)
    (left : Transversal rows S)
    (hleft : ∀ c ∈ S, ∀ r, left.assignment c = some r → r ∈ forbidden)
    (right : Transversal (outside forbidden rows) (outsideColumns S columns)) :
    Transversal rows columns where
  assignment := fun c => if c ∈ S then left.assignment c else right.assignment c
  incident := by
    intro c hc
    by_cases hs : c ∈ S
    · simpa only [if_pos hs] using left.incident c hs
    · obtain ⟨r, hr, heq⟩ := right.incident c (mem_outsideColumns.mpr ⟨hc, hs⟩)
      exact ⟨r, (mem_outside.mp hr).1, by simpa only [if_neg hs] using heq⟩
  unique := by
    intro c hc c' hc' r he hc'e
    have row_right (d : C) (hd : d ∈ outsideColumns S columns) (ha : right.assignment d = some r) :
        r ∉ forbidden := by
      obtain ⟨q, hq, hq'⟩ := right.incident d hd
      have eq : q = r := Option.some.inj (hq'.symm.trans ha)
      exact (mem_outside.mp (eq ▸ hq)).2
    by_cases hs : c ∈ S
    · rw [if_pos hs] at he
      by_cases hs' : c' ∈ S
      · rw [if_pos hs'] at hc'e
        exact left.unique c hs c' hs' r he hc'e
      · rw [if_neg hs'] at hc'e
        exact (row_right c' (mem_outsideColumns.mpr ⟨hc', hs'⟩) hc'e (hleft c hs r he)).elim
    · rw [if_neg hs] at he
      by_cases hs' : c' ∈ S
      · rw [if_pos hs'] at hc'e
        exact (row_right c (mem_outsideColumns.mpr ⟨hc, hs⟩) he (hleft c' hs' r hc'e)).elim
      · rw [if_neg hs'] at hc'e
        exact right.unique c (mem_outsideColumns.mpr ⟨hc, hs⟩)
          c' (mem_outsideColumns.mpr ⟨hc', hs'⟩) r he hc'e

def HallCondition (rows : C → List R) (columns : List C) : Prop :=
  ∀ S : List C, S.Nodup → S ⊆ columns → S.length ≤ (neighbors rows S).length

private theorem hall_complement_of_tight {rows : C → List R} {columns S : List C}
    (hS : S.Nodup) (hsub : S ⊆ columns) (hHall : HallCondition rows columns)
    (htight : S.length = (neighbors rows S).length) :
    HallCondition (outside (neighbors rows S) rows) (outsideColumns S columns) := by
  intro U hU hUsub
  have hUS : ∀ x ∈ S, x ∉ U := by
    intro x hx hxu
    exact (mem_outsideColumns.mp (hUsub hxu)).2 hx
  have hn := nodup_append_of_disjoint hS hU hUS
  have hsubset : S ++ U ⊆ columns := by
    intro c hc
    exact (List.mem_append.mp hc).elim (fun h => hsub h)
      (fun h => (mem_outsideColumns.mp (hUsub h)).1)
  have h := hHall (S ++ U) hn hsubset
  rw [List.length_append, neighbors_append_length, ← htight] at h
  omega

/-- Hall's theorem, proved by induction using a nonempty proper tight subset
when it exists. If there is no such subset, one column can be matched first. -/
theorem exists_transversal (rows : C → List R) (columns : List C)
    (hn : columns.Nodup) (hHall : HallCondition rows columns) :
    Nonempty (Transversal rows columns) := by
  classical
  suffices go : ∀ n (rows : C → List R) (columns : List C), columns.length = n →
      columns.Nodup → HallCondition rows columns → Nonempty (Transversal rows columns) by
    exact go columns.length rows columns rfl hn hHall
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rows columns hlen hn hHall
    by_cases hempty : columns = []
    · subst columns
      exact ⟨⟨fun _ => none, by simp, by simp⟩⟩
    by_cases htight : ∃ S : List C, S.Nodup ∧ S ⊆ columns ∧ 0 < S.length ∧
        S.length < columns.length ∧ S.length = (neighbors rows S).length
    · obtain ⟨S, hS, hsSub, hSpos, hSlt, hSget⟩ := htight
      let T := outsideColumns S columns
      have hlenST : columns.length = S.length + T.length := outsideColumns_length hS hn hsSub
      have hTlt : T.length < n := by omega
      have hTnodup : T.Nodup := List.Pairwise.filter _ hn
      have hleft : HallCondition rows S := by
        intro U hU hUS
        exact hHall U hU (fun {c} hc => hsSub (hUS hc))
      have hright := hall_complement_of_tight hS hsSub hHall hSget
      obtain ⟨left⟩ := ih S.length (by omega) rows S rfl hS hleft
      obtain ⟨right⟩ := ih T.length hTlt (outside (neighbors rows S) rows) T rfl hTnodup hright
      refine ⟨combine rows columns S (neighbors rows S) left ?_ right⟩
      intro c hc r hr
      obtain ⟨q, hq, heq⟩ := left.incident c hc
      have hqr : q = r := Option.some.inj (heq.symm.trans hr)
      exact mem_neighbors.mpr ⟨c, hc, hqr ▸ hq⟩
    · let a := columns.head hempty
      let S := [a]
      let T := outsideColumns S columns
      have hS : S.Nodup := by simp [S]
      have hSsub : S ⊆ columns := by
        intro c hc
        have heq : c = a := by simpa [S] using hc
        rw [heq]
        exact List.head_mem hempty
      have hTnodup : T.Nodup := List.Pairwise.filter _ hn
      have hST : columns.length = 1 + T.length := outsideColumns_length hS hn hSsub
      have hTlt : T.length < n := by omega
      have hSrow := hHall S hS hSsub
      have hpos : 0 < (neighbors rows S).length := by
        have : S.length = 1 := rfl
        omega
      have hne : neighbors rows S ≠ [] := List.length_pos_iff.mp hpos
      let b := (neighbors rows S).head hne
      have hbN : b ∈ neighbors rows S := List.head_mem hne
      have hb : b ∈ rows a := by simpa [mem_neighbors, S] using hbN
      let left : Transversal rows S :=
        ⟨fun _ => some b, by simpa [S] using hb, by simp [S]⟩
      have hright : HallCondition (outside [b] rows) T := by
        intro U hU hUsub
        by_cases hu0 : U = []
        · simp [hu0]
        have hUT : U.length ≤ T.length := hU.length_le_of_subset hUsub
        have hUcols : U ⊆ columns := by
          intro c hc
          exact (mem_outsideColumns.mp (hUsub hc)).1
        have hUne : 0 < U.length := List.length_pos_iff.mpr hu0
        have hUne' : U.length < columns.length := by omega
        have hUrows := hHall U hU hUcols
        have hUstrict : U.length ≠ (neighbors rows U).length :=
          fun h => htight ⟨U, hU, hUcols, hUne, hUne', h⟩
        have hloss := neighbors_length_le_outside_add [b] rows U
        simp only [List.length_cons, List.length_nil] at hloss
        omega
      obtain ⟨right⟩ := ih T.length hTlt (outside [b] rows) T rfl hTnodup hright
      refine ⟨combine rows columns S [b] left ?_ right⟩
      intro c _ r hr
      have heq : b = r := Option.some.inj hr
      simp [← heq]

/-- An injective assignment to the original rows after discarding at most `b` columns. -/
structure NearTransversal (rows : C → List R) (columns : List C) (b : Nat) where
  discarded : List C
  subset : discarded ⊆ columns
  nodup : discarded.Nodup
  bound : discarded.length ≤ b
  matching : Transversal rows (outsideColumns discarded columns)

private def realRow {b : Nat} (x : Option (R ⊕ Fin b)) : Option R :=
  match x with
  | some (.inl r) => some r
  | _ => none

private def extraRow {b : Nat} (x : Option (R ⊕ Fin b)) : Option (Fin b) :=
  match x with
  | some (.inr i) => some i
  | _ => none

omit [DecidableEq R] in
private theorem extraRow_eq {b : Nat} {x : Option (R ⊕ Fin b)} {i : Fin b}
    (h : extraRow x = some i) : x = some (.inr i) := by
  rcases x with _ | (_ | j) <;> simp [extraRow] at h ⊢
  exact h

omit [DecidableEq R] in
private theorem realRow_eq {b : Nat} {x : Option (R ⊕ Fin b)} {r : R}
    (h : realRow x = some r) : x = some (.inl r) := by
  rcases x with _ | (q | _) <;> simp [realRow] at h ⊢
  exact h

omit [DecidableEq R] in
/-- Restrict any transversal on extra rows indexed by `Fin b` to the original
rows. No more than `b` columns can lose their assignments. -/
def Transversal.dropExtraRows {b : Nat} {rows : C → List R} {lifted : C → List (R ⊕ Fin b)}
    {columns : List C} (hn : columns.Nodup) (T : Transversal lifted columns)
    (hrow : ∀ c ∈ columns, ∀ r, Sum.inl r ∈ lifted c → r ∈ rows c) :
    NearTransversal rows columns b := by
  let extra (c : C) : Option (Fin b) := extraRow (T.assignment c)
  let discarded := columns.filter (fun c => (extra c).isSome)
  have hsub : discarded ⊆ columns := by
    intro c hc
    exact (List.mem_filter.mp hc).1
  refine ⟨discarded, hsub, List.Pairwise.filter _ hn, ?_, ?_⟩
  · have hnodup : (columns.filterMap extra).Nodup := by
      apply List.pairwise_filterMap.mpr
      apply List.Pairwise.imp_of_mem _ hn
      intro x y hx hy hne i hi j hj heq
      subst j
      exact hne (T.unique x hx y hy _ (extraRow_eq hi) (extraRow_eq hj))
    have hsubset : columns.filterMap extra ⊆ List.finRange b := by
      intro i _
      exact List.mem_finRange i
    have hlength := hnodup.length_le_of_subset hsubset
    rw [List.length_finRange, List.length_filterMap_eq_countP, List.countP_eq_length_filter] at hlength
    exact hlength
  · refine ⟨fun c => realRow (T.assignment c), ?_, ?_⟩
    · intro c hc
      obtain ⟨hcol, hkeep⟩ := mem_outsideColumns.mp hc
      obtain ⟨r, hr, hassigned⟩ := T.incident c hcol
      cases r with
      | inl r => exact ⟨r, hrow c hcol r hr, by simp [hassigned, realRow]⟩
      | inr i =>
        exact (hkeep (List.mem_filter.mpr ⟨hcol, by simp [extra, extraRow, hassigned]⟩)).elim
    · intro c hc c' hc' r ha ha'
      exact T.unique c (mem_outsideColumns.mp hc).1 c' (mem_outsideColumns.mp hc').1 _
        (realRow_eq ha) (realRow_eq ha')

private def augmentedRows (b : Nat) (rows : C → List R) (c : C) : List (R ⊕ Fin b) :=
  (rows c).map Sum.inl ++ (List.finRange b).map Sum.inr

omit [DecidableEq C] in
private theorem augmented_neighbors_length_ge (b : Nat) (rows : C → List R)
    {S : List C} (hne : S ≠ []) :
    (neighbors rows S).length + b ≤ (neighbors (augmentedRows b rows) S).length := by
  let original : List (R ⊕ Fin b) := (neighbors rows S).map Sum.inl
  let added : List (R ⊕ Fin b) := (List.finRange b).map Sum.inr
  have hnodup : (original ++ added).Nodup :=
    nodup_append_of_disjoint
      ((neighbors_nodup rows S).map Sum.inl (fun _ _ hne h => hne (Sum.inl.inj h)))
      ((List.nodup_finRange b).map Sum.inr (fun _ _ hne h => hne (Sum.inr.inj h))) (by
        intro v hv hadded
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hadded
        simp [original] at hv)
  have hsubset : original ++ added ⊆ neighbors (augmentedRows b rows) S := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨c, hc, hvc⟩ := mem_neighbors.mp hv
      exact mem_neighbors.mpr ⟨c, hc, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, hvc, rfl⟩))⟩
    · exact mem_neighbors.mpr ⟨S.head hne, List.head_mem hne, List.mem_append.mpr (Or.inr hr)⟩
  have h := hnodup.length_le_of_subset hsubset
  simpa only [List.length_append, original, added, List.length_map, List.length_finRange] using h

/-- The deficiency form of Hall: if every set of columns is short at most
`b` distinct rows, at most `b` columns need to be discarded. -/
theorem exists_nearTransversal (rows : C → List R) (columns : List C) (b : Nat)
    (hn : columns.Nodup)
    (hdef : ∀ S : List C, S.Nodup → S ⊆ columns →
      S.length ≤ (neighbors rows S).length + b) :
    Nonempty (NearTransversal rows columns b) := by
  have hHall : HallCondition (augmentedRows b rows) columns := by
    intro S hS hsub
    by_cases hne : S = []
    · simp [hne]
    · exact Nat.le_trans (hdef S hS hsub) (augmented_neighbors_length_ge b rows hne)
  obtain ⟨T⟩ := exists_transversal _ _ hn hHall
  refine ⟨T.dropExtraRows hn ?_⟩
  intro c _ r hmem
  rcases List.mem_append.mp hmem with h | h
  · simpa using h
  · simp at h

/-- The deficiency is an integer, so a rational upper bound can be rounded down. -/
theorem exists_nearTransversal_of_rat_bound (rows : C → List R) (columns : List C)
    (hn : columns.Nodup) (bound : Rat) (hbound : 0 ≤ bound)
    (hdef : ∀ S : List C, S.Nodup → S ⊆ columns →
      (S.length : Rat) ≤ ((neighbors rows S).length : Rat) + bound) :
    ∃ b : Nat, (b : Rat) ≤ bound ∧ Nonempty (NearTransversal rows columns b) := by
  let b := bound.floor.toNat
  have hfloor : 0 ≤ bound.floor := Rat.le_floor_iff.mpr (by simpa using hbound)
  have hfloorEq : (b : Int) = bound.floor := Int.toNat_of_nonneg hfloor
  have hb : (b : Rat) ≤ bound := by
    have h : ((b : Int) : Rat) ≤ bound := by rw [hfloorEq]; exact Rat.floor_le _
    exact h
  refine ⟨b, hb, exists_nearTransversal rows columns b hn ?_⟩
  intro S hS hsub
  have h := hdef S hS hsub
  have hRat : (((S.length : Int) - ((neighbors rows S).length : Int) : Int) : Rat) ≤ bound := by
    have h' : (S.length : Rat) - (neighbors rows S).length ≤ bound := by grind
    simpa only [Rat.intCast_sub, Rat.intCast_natCast] using h'
  have hInt := Rat.le_floor_iff.mpr hRat
  rw [← hfloorEq] at hInt
  omega

omit [DecidableEq R] in
/-- Add the already marked columns to a partial transversal's deletion list. -/
def NearTransversal.restoreMarked {rows : C → List R} {columns marked : List C} {b : Nat}
    (keep : NearTransversal rows (outsideColumns marked columns) b)
    (hm : marked.Nodup) (hsub : marked ⊆ columns) :
    NearTransversal rows columns (marked.length + b) where
  discarded := marked ++ keep.discarded
  subset := by
    intro c hc
    exact (List.mem_append.mp hc).elim (fun h => hsub h)
      (fun h => (mem_outsideColumns.mp (keep.subset h)).1)
  nodup := nodup_append_of_disjoint hm keep.nodup
    (fun c hc h => (mem_outsideColumns.mp (keep.subset h)).2 hc)
  bound := by simpa only [List.length_append] using Nat.add_le_add_left keep.bound marked.length
  matching := by
    have hsubset : outsideColumns (marked ++ keep.discarded) columns ⊆
        outsideColumns keep.discarded (outsideColumns marked columns) := by
      intro c hc
      obtain ⟨hcol, hnd⟩ := mem_outsideColumns.mp hc
      exact mem_outsideColumns.mpr
        ⟨mem_outsideColumns.mpr ⟨hcol, fun h => hnd (List.mem_append.mpr (Or.inl h))⟩,
        fun h => hnd (List.mem_append.mpr (Or.inr h))⟩
    exact ⟨keep.matching.assignment, fun c hc => keep.matching.incident c (hsubset hc),
      fun c hc c' hc' => keep.matching.unique c (hsubset hc) c' (hsubset hc')⟩

omit [DecidableEq R] in
/-- Combine two discard steps, keeping track of the sum of their budgets. -/
def NearTransversal.comp {rows : C → List R} {columns : List C} {b b' : Nat}
    (first : NearTransversal rows columns b)
    {R' : Type} {rows' : C → List R'}
    (second : NearTransversal rows' (outsideColumns first.discarded columns) b') :
    NearTransversal rows' columns (b + b') :=
  let combined := second.restoreMarked first.nodup first.subset
  ⟨combined.discarded, combined.subset, combined.nodup,
    Nat.le_trans combined.bound (Nat.add_le_add_right first.bound b'), combined.matching⟩

/-- Discard the marked columns, the integer Hall deficiency, and columns
assigned to member rows. The three contributions add to the deletion budget. -/
theorem exists_vertex_nearTransversal {n : Nat} (rows : C → List R)
    (allRows : C → List (R ⊕ Fin n)) (columns marked : List C)
    (hn : columns.Nodup) (hm : marked.Nodup) (hmark : marked ⊆ columns)
    (deficiency : Rat) (hdef_pos : 0 ≤ deficiency)
    (hdef : ∀ S : List C, S.Nodup → S ⊆ outsideColumns marked columns →
      (S.length : Rat) ≤ ((neighbors allRows S).length : Rat) + deficiency)
    (hrow : ∀ c ∈ columns, ∀ r, Sum.inl r ∈ allRows c → r ∈ rows c) :
    ∃ b : Nat, (b : Rat) ≤ deficiency ∧
      Nonempty (NearTransversal rows columns (marked.length + b + n)) := by
  let unmarked := outsideColumns marked columns
  have hunmarked : unmarked.Nodup := List.Pairwise.filter _ hn
  obtain ⟨b, hb, ⟨near⟩⟩ :=
    exists_nearTransversal_of_rat_bound allRows unmarked hunmarked deficiency hdef_pos hdef
  have hkept : (outsideColumns near.discarded unmarked).Nodup := List.Pairwise.filter _ hunmarked
  let vertexOnly := near.matching.dropExtraRows hkept (by
    intro c hc r hr
    exact hrow c (mem_outsideColumns.mp (mem_outsideColumns.mp hc).1).1 r hr)
  refine ⟨b, hb, ?_⟩
  have h := (near.comp vertexOnly).restoreMarked hm hmark
  rw [← Nat.add_assoc] at h
  exact ⟨h⟩

def columnsInLayer {L : Nat} (columns : List C) (layer : C → Fin L) (j : Fin L) : List C :=
  columns.filter (fun c => decide (layer c = j))

omit [DecidableEq C] [DecidableEq R] in
theorem mem_columnsInLayer {L : Nat} {columns : List C} {layer : C → Fin L}
    {j : Fin L} {c : C} :
    c ∈ columnsInLayer columns layer j ↔ c ∈ columns ∧ layer c = j := by
  simp [columnsInLayer]

omit [DecidableEq C] [DecidableEq R] in
theorem sum_columnsInLayer_length {L : Nat} (columns : List C) (layer : C → Fin L) :
    ((List.finRange L).map (fun j => (columnsInLayer columns layer j).length)).sum =
      columns.length := by
  unfold columnsInLayer
  simp only [← List.countP_eq_length_filter]
  rw [FiniteList.sum_countP_swap]
  have heq :
      columns.map (fun c => (List.finRange L).countP (fun j => decide (layer c = j))) =
        columns.map (fun _ => 1) := by
    apply List.map_congr_left
    intro c _
    have hle := FiniteList.countP_le_one_of_unique (List.nodup_finRange L)
      (p := fun j => decide (layer c = j)) (by
        intro j _ j' _ hj hj'
        exact (of_decide_eq_true hj).symm.trans (of_decide_eq_true hj'))
    have hpos := (List.countP_pos_iff
      (l := List.finRange L) (p := fun j => decide (layer c = j))).mpr
      ⟨layer c, List.mem_finRange _, decide_eq_true rfl⟩
    omega
  rw [heq]
  clear heq
  induction columns with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

omit [DecidableEq R] in
/-- Forget the layer coordinate of the representative rows after fixing one layer. -/
def NearTransversal.projectLayer {L b : Nat} {columns : List C} {rows : C → List (R × Fin L)}
    (T : NearTransversal rows columns b) (layer : C → Fin L) (support : C → List R)
    (hrow : ∀ c ∈ columns, ∀ p ∈ rows c, p.2 = layer c ∧ p.1 ∈ support c)
    (j : Fin L) : NearTransversal support (columnsInLayer columns layer j)
      (columnsInLayer T.discarded layer j).length := by
  let discarded := columnsInLayer T.discarded layer j
  have hdiscard : discarded ⊆ columnsInLayer columns layer j := by
    intro c hc
    obtain ⟨hm, hl⟩ := mem_columnsInLayer.mp hc
    exact mem_columnsInLayer.mpr ⟨T.subset hm, hl⟩
  refine ⟨discarded, hdiscard, List.Pairwise.filter _ T.nodup, Nat.le_refl _, ?_⟩
  have hkeep : outsideColumns discarded (columnsInLayer columns layer j) ⊆
      outsideColumns T.discarded columns := by
    intro c hc
    obtain ⟨hcol, hnot⟩ := mem_outsideColumns.mp hc
    obtain ⟨hc, hj⟩ := mem_columnsInLayer.mp hcol
    exact mem_outsideColumns.mpr ⟨hc, fun hc' => hnot (mem_columnsInLayer.mpr ⟨hc', hj⟩)⟩
  refine ⟨fun c => (T.matching.assignment c).map Prod.fst, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, heq⟩ := T.matching.incident c (hkeep hc)
    exact ⟨p.1, (hrow c (mem_outsideColumns.mp (hkeep hc)).1 p hp).2, by simp [heq]⟩
  · intro c hc c' hc' r hassign hassign'
    obtain ⟨p, hp, hpAssign⟩ := T.matching.incident c (hkeep hc)
    obtain ⟨q, hq, hqAssign⟩ := T.matching.incident c' (hkeep hc')
    rw [hpAssign, Option.map_some] at hassign
    rw [hqAssign, Option.map_some] at hassign'
    have hpq1 : p.1 = q.1 := Option.some.inj (hassign.trans hassign'.symm)
    have hpj : p.2 = j := (hrow c (mem_outsideColumns.mp (hkeep hc)).1 p hp).1.trans
      (mem_columnsInLayer.mp (mem_outsideColumns.mp hc).1).2
    have hqj : q.2 = j := (hrow c' (mem_outsideColumns.mp (hkeep hc')).1 q hq).1.trans
      (mem_columnsInLayer.mp (mem_outsideColumns.mp hc').1).2
    have hpq : p = q := Prod.ext hpq1 (hpj.trans hqj.symm)
    exact T.matching.unique c (hkeep hc) c' (hkeep hc') p hpAssign (hpq ▸ hqAssign)

omit [DecidableEq R] in
/-- A layer's transversal supplies exactly the input assumed by the parallel peeling argument. -/
def NearTransversal.toPeeling {rows : C → List R} {columns : List C} {b : Nat}
    (T : NearTransversal rows columns b) (defaultVertex : R) :
    Peeling.AlmostRepresented rows columns b where
  discarded := T.discarded
  bound := T.bound
  representative := fun c => (T.matching.assignment c).getD defaultVertex
  incident := by
    intro c hc hkeep
    obtain ⟨r, hr, heq⟩ := T.matching.incident c (mem_outsideColumns.mpr ⟨hc, hkeep⟩)
    simpa [heq] using hr
  unique := by
    intro c hc c' hc' hkeep hkeep' heq
    have hcol := mem_outsideColumns.mpr ⟨hc, hkeep⟩
    have hcol' := mem_outsideColumns.mpr ⟨hc', hkeep'⟩
    obtain ⟨r, _, hr⟩ := T.matching.incident c hcol
    obtain ⟨r', _, hr'⟩ := T.matching.incident c' hcol'
    simp [hr, hr'] at heq
    exact T.matching.unique c hcol c' hcol' r hr (heq ▸ hr')

/-- The sum of per-layer deletion budgets is bounded by the number of marked
columns, the rational Hall deficiency, and the number of member rows. -/
theorem exists_layer_nearTransversals {n L : Nat} (support : C → List R)
    (vertexRows : C → List (R × Fin L)) (allRows : C → List ((R × Fin L) ⊕ Fin n))
    (layer : C → Fin L) (columns marked : List C)
    (hn : columns.Nodup) (hm : marked.Nodup) (hmark : marked ⊆ columns)
    (deficiency : Rat) (hdef_pos : 0 ≤ deficiency)
    (hdef : ∀ S : List C, S.Nodup → S ⊆ outsideColumns marked columns →
      (S.length : Rat) ≤ ((neighbors allRows S).length : Rat) + deficiency)
    (hrows : ∀ c ∈ columns, ∀ r, Sum.inl r ∈ allRows c → r ∈ vertexRows c)
    (hvertex : ∀ c ∈ columns, ∀ p ∈ vertexRows c, p.2 = layer c ∧ p.1 ∈ support c) :
    ∃ b : Fin L → Nat,
      (((List.finRange L).map b).sum : Rat) ≤ (marked.length : Rat) + deficiency + (n : Rat) ∧
      ∀ j, Nonempty (NearTransversal support (columnsInLayer columns layer j) (b j)) := by
  obtain ⟨b, hb, ⟨T⟩⟩ :=
    exists_vertex_nearTransversal vertexRows allRows columns marked hn hm hmark
      deficiency hdef_pos hdef hrows
  refine ⟨fun j => (columnsInLayer T.discarded layer j).length, ?_, ?_⟩
  · rw [sum_columnsInLayer_length]
    have hT : (T.discarded.length : Rat) ≤ (marked.length : Rat) + (b : Rat) + (n : Rat) := by
      exact_mod_cast T.bound
    grind
  · intro j
    exact ⟨T.projectLayer layer support hvertex j⟩

abbrev ColumnIn (columns : List C) := {c : C // c ∈ columns}

def rowAdjacent (rows : C → List R) (c d : C) : Prop :=
  c ≠ d ∧ ∃ r ∈ rows c, r ∈ rows d

def rowAdjacentIn (rows : C → List R) (columns : List C) (c d : ColumnIn columns) : Prop :=
  rowAdjacent rows c.val d.val

/-- Connectedness in the column graph induced by this subfamily. -/
def ConnectedColumns (rows : C → List R) (columns : List C) : Prop :=
  ∃ start : ColumnIn columns, ∀ c : ColumnIn columns,
    Scales.Connected (rowAdjacentIn rows columns) start c

omit [DecidableEq C] [DecidableEq R] in
noncomputable def component (rows : C → List R) (columns : List C) (start : ColumnIn columns) :
    List C :=
  columns.filter (fun c => @decide (∃ hc : c ∈ columns,
    Scales.Connected (rowAdjacentIn rows columns) start ⟨c, hc⟩) (Classical.propDecidable _))

omit [DecidableEq C] [DecidableEq R] in
theorem mem_component {rows : C → List R} {columns : List C} {start : ColumnIn columns} {c : C} :
    c ∈ component rows columns start ↔ ∃ hc : c ∈ columns,
      Scales.Connected (rowAdjacentIn rows columns) start ⟨c, hc⟩ := by
  classical
  simp only [component, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.choose, h⟩⟩

omit [DecidableEq C] [DecidableEq R] in
private theorem connected_of_closed_subset {X : Type} {adj : X → X → Prop} {P : X → Prop}
    (closed : ∀ x y, P x → adj x y → P y) {x y : X}
    (path : Scales.Connected adj x y) (hx : P x) :
    ∃ hy : P y,
      Scales.Connected (fun u v : {z : X // P z} => adj u.val v.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction path with
  | refl x => exact ⟨hx, .refl _⟩
  | @step x z y hadj _ ih =>
    obtain ⟨hy, hrest⟩ := ih (closed x z hx hadj)
    exact ⟨hy, .step hadj hrest⟩

omit [DecidableEq C] [DecidableEq R] in
theorem component_connected (rows : C → List R) (columns : List C) (start : ColumnIn columns) :
    ConnectedColumns rows (component rows columns start) := by
  let Previous (c : ColumnIn columns) : Prop := Scales.Connected (rowAdjacentIn rows columns) start c
  let lift (c : {d : ColumnIn columns // Previous d}) : ColumnIn (component rows columns start) :=
    ⟨c.val.val, mem_component.mpr ⟨c.val.property, c.property⟩⟩
  let root : {d : ColumnIn columns // Previous d} := ⟨start, .refl start⟩
  refine ⟨lift root, ?_⟩
  intro c
  obtain ⟨hc, hpath⟩ := mem_component.mp c.property
  have closed (x y : ColumnIn columns) (hx : Previous x) (hxy : rowAdjacentIn rows columns x y) :
      Previous y := hx.trans (.step hxy (.refl y))
  obtain ⟨h, hp⟩ := connected_of_closed_subset closed hpath (.refl start)
  exact hp.map lift (fun {_ _} h => h)

private theorem component_rows_disjoint {rows : C → List R} {columns : List C}
    (start : ColumnIn columns) :
    ∀ r ∈ neighbors rows (component rows columns start),
      r ∉ neighbors rows (outsideColumns (component rows columns start) columns) := by
  intro r hr hr'
  obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp hr
  obtain ⟨d, hd, hrd⟩ := mem_neighbors.mp hr'
  obtain ⟨hc', hpath⟩ := mem_component.mp hc
  obtain ⟨hd', hdnot⟩ := mem_outsideColumns.mp hd
  have hne : c ≠ d := fun h => hdnot (h ▸ hc)
  have hstep : rowAdjacentIn rows columns ⟨c, hc'⟩ ⟨d, hd'⟩ := ⟨hne, r, hrc, hrd⟩
  exact hdnot (mem_component.mpr ⟨hd', hpath.trans (.step hstep (.refl _))⟩)

omit [DecidableEq C] in
/-- Checking the same expansion factor on connected subfamilies suffices
for all subfamilies. Components share no representative rows. -/
theorem neighbor_bound_of_connected_subfamilies (rows : C → List R) (columns : List C)
    (factor : Rat)
    (hconnected : ∀ S : List C, S.Nodup → S ⊆ columns → ConnectedColumns rows S →
      factor * (S.length : Rat) ≤ ((neighbors rows S).length : Rat)) :
    ∀ S : List C, S.Nodup → S ⊆ columns →
      factor * (S.length : Rat) ≤ ((neighbors rows S).length : Rat) := by
  classical
  suffices go : ∀ n (S : List C), S.length = n → S.Nodup → S ⊆ columns →
      factor * (S.length : Rat) ≤ ((neighbors rows S).length : Rat) by
    intro S hn hsub
    exact go S.length S rfl hn hsub
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hlen hn hsub
    by_cases hne : S = []
    · subst S
      simp [Rat.mul_zero, neighbors, FiniteList.distinct]
    let start : ColumnIn S := ⟨S.head hne, List.head_mem hne⟩
    let H := component rows S start
    let T := outsideColumns H S
    have hHS : H ⊆ S := by
      intro c hc
      exact (mem_component.mp hc).choose
    have hTS : T ⊆ S := by
      intro c hc
      exact (mem_outsideColumns.mp hc).1
    have hHn : H.Nodup := List.Pairwise.filter _ hn
    have hTn : T.Nodup := List.Pairwise.filter _ hn
    have hsplit : S.length = H.length + T.length := outsideColumns_length hHn hn hHS
    have hHpos : 0 < H.length := List.length_pos_of_mem
      (a := start.val) (mem_component.mpr ⟨start.property, .refl _⟩)
    have hTlt : T.length < n := by omega
    have hHbound := hconnected H hHn (fun {c} hc => hsub (hHS hc))
      (component_connected rows S start)
    have hTbound := ih T.length hTlt T rfl hTn (fun {c} hc => hsub (hTS hc))
    have hdisj := component_rows_disjoint (rows := rows) start
    have hnd := nodup_append_of_disjoint (neighbors_nodup rows H) (neighbors_nodup rows T) hdisj
    have hneigh : neighbors rows H ++ neighbors rows T ⊆ neighbors rows S := by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp h
        exact mem_neighbors.mpr ⟨c, hHS hc, hrc⟩
      · obtain ⟨c, hc, hrc⟩ := mem_neighbors.mp h
        exact mem_neighbors.mpr ⟨c, hTS hc, hrc⟩
    have hsize := hnd.length_le_of_subset hneigh
    rw [List.length_append] at hsize
    have hsize' : ((neighbors rows H).length : Rat) + ((neighbors rows T).length : Rat) ≤
        ((neighbors rows S).length : Rat) := by exact_mod_cast hsize
    rw [hsplit, Rat.natCast_add, Rat.mul_add]
    exact Rat.le_trans (Rational.add_le_add hHbound hTbound) hsize'

/-- A marked column belongs to a connected deficient family, all of whose
members satisfy the approximate stationarity test. -/
def Marked (rows : C → List R) (columns : List C) (nearStationary : C → Prop) (ξ : Rat)
    (c : C) : Prop :=
  ∃ S : List C, S.Nodup ∧ S ⊆ columns ∧ c ∈ S ∧ ConnectedColumns rows S ∧
    (∀ d ∈ S, nearStationary d) ∧
      ((neighbors rows S).length : Rat) < (1 - ξ) * (S.length : Rat)

omit [DecidableEq C] in
noncomputable def markedColumns (rows : C → List R) (columns : List C)
    (nearStationary : C → Prop) (ξ : Rat) : List C :=
  columns.filter (fun c => @decide (Marked rows columns nearStationary ξ c)
    (Classical.propDecidable _))

omit [DecidableEq C] in
theorem mem_markedColumns {rows : C → List R} {columns : List C} {nearStationary : C → Prop}
    {ξ : Rat} {c : C} :
    c ∈ markedColumns rows columns nearStationary ξ ↔
      c ∈ columns ∧ Marked rows columns nearStationary ξ c := by
  simp [markedColumns]

omit [DecidableEq C] in
private theorem unmarked_expansion {rows : C → List R} {columns positives : List C}
    {nearStationary : C → Prop} {ξ : Rat} (hpos : positives ⊆ columns)
    (hnear : ∀ c ∈ positives, nearStationary c)
    (unmarked : List C) (hunmarked : unmarked ⊆ positives)
    (hnot : ∀ c ∈ unmarked, ¬ Marked rows columns nearStationary ξ c) :
    ∀ S : List C, S.Nodup → S ⊆ unmarked →
      (1 - ξ) * (S.length : Rat) ≤ ((neighbors rows S).length : Rat) := by
  apply neighbor_bound_of_connected_subfamilies rows unmarked
  intro S hn hsub hconn
  apply Rational.le_of_not_lt
  intro hbad
  let start := hconn.choose
  have hmem : start.val ∈ unmarked := hsub start.property
  exact hnot start.val hmem
    ⟨S, hn, fun {c} hc => hpos (hunmarked (hsub hc)), start.property, hconn,
      fun c hc => hnear c (hunmarked (hsub hc)), hbad⟩

/-- Removing the marked positive columns gives Hall deficiency at most `ξN`. -/
theorem unmarked_deficiency_le {rows : C → List R} {columns positives : List C}
    {nearStationary : C → Prop} {ξ : Rat} (hξ : 0 ≤ ξ)
    (hpos : positives ⊆ columns) (hnear : ∀ c ∈ positives, nearStationary c)
    (S : List C) (hn : S.Nodup)
    (hsub : S ⊆ outsideColumns (markedColumns rows columns nearStationary ξ) positives) :
    (S.length : Rat) ≤ ((neighbors rows S).length : Rat) + ξ * (columns.length : Rat) := by
  let unmarked := outsideColumns (markedColumns rows columns nearStationary ξ) positives
  have h1 : unmarked ⊆ positives := by
    intro c hc
    exact (mem_outsideColumns.mp hc).1
  have h2 : ∀ c ∈ unmarked, ¬ Marked rows columns nearStationary ξ c := by
    intro c hc hm
    have hc' := mem_outsideColumns.mp hc
    exact hc'.2 (mem_markedColumns.mpr ⟨hpos hc'.1, hm⟩)
  have hBound := unmarked_expansion hpos hnear unmarked h1 h2 S hn hsub
  have hsubAll : S ⊆ columns := by
    intro c hc
    exact hpos (h1 (hsub hc))
  have hN : (S.length : Rat) ≤ (columns.length : Rat) := by
    exact_mod_cast hn.length_le_of_subset hsubAll
  have hM := Rat.mul_le_mul_of_nonneg_left hN hξ
  grind

/-- The per-layer representative bound of Section 3.2, with all three
discard counts in the manuscript. -/
theorem exists_layer_nearTransversals_of_marking {n L : Nat} (support : C → List R)
    (vertexRows : C → List (R × Fin L)) (rows : C → List ((R × Fin L) ⊕ Fin n))
    (layer : C → Fin L) (columns positives : List C)
    (hn : positives.Nodup) (hpos : positives ⊆ columns)
    (nearStationary : C → Prop) (hnear : ∀ c ∈ positives, nearStationary c)
    (ξ : Rat) (hξ : 0 ≤ ξ)
    (hrows : ∀ c ∈ positives, ∀ r, Sum.inl r ∈ rows c → r ∈ vertexRows c)
    (hvertex : ∀ c ∈ positives, ∀ p ∈ vertexRows c, p.2 = layer c ∧ p.1 ∈ support c) :
    ∃ b : Fin L → Nat,
      (((List.finRange L).map b).sum : Rat) ≤
        ((markedColumns rows columns nearStationary ξ).length : Rat) +
          ξ * (columns.length : Rat) + (n : Rat) ∧
      ∀ j, Nonempty (NearTransversal support (columnsInLayer positives layer j) (b j)) := by
  let marked := markedColumns rows columns nearStationary ξ
  let markedPositive := positives.filter (fun c => decide (c ∈ marked))
  have hnodup : markedPositive.Nodup := List.Pairwise.filter _ hn
  have hsub : markedPositive ⊆ positives := by
    intro c hc
    exact (List.mem_filter.mp hc).1
  have hsubMarked : markedPositive ⊆ marked := by
    intro c hc
    exact of_decide_eq_true ((List.mem_filter.mp hc).2)
  have hbound : ∀ S : List C, S.Nodup → S ⊆ outsideColumns markedPositive positives →
      (S.length : Rat) ≤ ((neighbors rows S).length : Rat) + ξ * (columns.length : Rat) := by
    intro S hS hSsub
    apply unmarked_deficiency_le hξ hpos hnear S hS
    intro c hc
    have hc' := mem_outsideColumns.mp (hSsub hc)
    refine mem_outsideColumns.mpr ⟨hc'.1, fun hm => hc'.2 ?_⟩
    exact List.mem_filter.mpr ⟨hc'.1, decide_eq_true hm⟩
  have hξN : 0 ≤ ξ * (columns.length : Rat) :=
    Rat.mul_nonneg hξ (by exact_mod_cast Nat.zero_le columns.length)
  obtain ⟨b, hb, hTransversal⟩ := exists_layer_nearTransversals support vertexRows rows layer
    positives markedPositive hn hnodup hsub (ξ * (columns.length : Rat)) hξN hbound hrows hvertex
  have hcount : (markedPositive.length : Rat) ≤ (marked.length : Rat) := by
    exact_mod_cast hnodup.length_le_of_subset hsubMarked
  exact ⟨b, by grind, hTransversal⟩

end AlonKim.HallDeficiency
