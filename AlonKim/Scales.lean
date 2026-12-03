import Lean

namespace AlonKim.Scales

/-! The choice of a level and the component partition in Section 4. -/

/-- The number of two-element subsets of a set of size `k`. -/
def pairCount : Nat → Nat
  | 0 => 0
  | k + 1 => k + pairCount k

theorem twice_pairCount (k : Nat) : 2 * pairCount k = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [pairCount, Nat.succ_sub_one] at *
      rw [Nat.mul_add, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem pairCount_eq (k : Nat) : pairCount k = k * (k - 1) / 2 := by
  have h := twice_pairCount k
  omega

/-- Enumerate one orientation for each pair of positions in a list. -/
def vertexPairs {V : Type} : List V → List (V × V)
  | [] => []
  | u :: us => us.map (fun v => (u, v)) ++ vertexPairs us

@[simp] theorem length_vertexPairs {V : Type} (edge : List V) :
    (vertexPairs edge).length = pairCount edge.length := by
  induction edge with
  | nil => rfl
  | cons u us ih => simp [vertexPairs, pairCount, ih]

theorem mem_vertexPairs_or_rev {V : Type} {edge : List V} {u v : V}
    (hu : u ∈ edge) (hv : v ∈ edge) (hne : u ≠ v) :
    (u, v) ∈ vertexPairs edge ∨ (v, u) ∈ vertexPairs edge := by
  induction edge with
  | nil => simp at hu
  | cons w ws ih =>
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (hne rfl).elim
      · left
        simp [vertexPairs, hv]
    · rcases hv with rfl | hv
      · right
        simp [vertexPairs, hu]
      · simpa only [vertexPairs, List.mem_append, ← or_assoc] using
          (show
            (u, v) ∈ ws.map (fun x => (w, x)) ∨
              (u, v) ∈ vertexPairs ws ∨
              (v, u) ∈ ws.map (fun x => (w, x)) ∨
              (v, u) ∈ vertexPairs ws from
            (ih hu hv).elim (fun h => Or.inr (Or.inl h))
              (fun h => Or.inr (Or.inr (Or.inr h))))

/-- `i.castSucc` and `i.succ` are the two consecutive threshold indices. -/
structure Thresholds (m : Nat) where
  δ : Fin (m + 1) → Rat
  decreasing : ∀ ⦃i j⦄, i ≤ j → δ j ≤ δ i

/-- Adjacent inequalities suffice to construct a decreasing threshold sequence. -/
def Thresholds.ofAdjacent {m : Nat} (δ : Fin (m + 1) → Rat)
    (h : ∀ i : Fin m, δ i.succ ≤ δ i.castSucc) : Thresholds m where
  δ := δ
  decreasing := by
    have hdiff : ∀ n, ∀ i j : Fin (m + 1), j.val = i.val + n → δ j ≤ δ i := by
      intro n
      induction n with
      | zero =>
        intro i j hd
        have hji : j = i := Fin.ext (by simpa using hd)
        rw [hji]
        exact Rat.le_refl
      | succ n ih =>
        intro i j hd
        let previous : Fin m := ⟨j.val - 1, by omega⟩
        have hs : previous.succ = j := by
          apply Fin.ext
          simp only [Fin.val_succ, previous]
          omega
        have hp : previous.castSucc.val = i.val + n := by
          simp only [Fin.val_castSucc, previous]
          omega
        calc
          δ j = δ previous.succ := congrArg δ hs.symm
          _ ≤ δ previous.castSucc := h previous
          _ ≤ δ i := ih i previous.castSucc hp
    intro i j hij
    exact hdiff (j.val - i.val) i j (by omega)

def InBand {m : Nat} (thresholds : Thresholds m) (i : Fin m) (x : Rat) : Prop :=
  thresholds.δ i.succ ≤ x ∧ x < thresholds.δ i.castSucc

theorem band_unique {m : Nat} (thresholds : Thresholds m) {i j : Fin m} {x : Rat}
    (hi : InBand thresholds i x) (hj : InBand thresholds j x) : i = j := by
  apply Classical.byContradiction
  intro hne
  have horder : i < j ∨ j < i := by omega
  rcases horder with hlt | hgt
  · have hpos : i.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact hlt
    have hbound := thresholds.decreasing hpos
    have hx := hi.1
    have hy := hj.2
    grind
  · have hpos : j.succ ≤ i.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact hgt
    have hbound := thresholds.decreasing hpos
    have hx := hj.1
    have hy := hi.2
    grind

def BandEmpty {m : Nat} (thresholds : Thresholds m) (rates : List Rat)
    (i : Fin m) : Prop :=
  ∀ x ∈ rates, ¬ InBand thresholds i x

theorem exists_empty_band {m : Nat} (thresholds : Thresholds m) (rates : List Rat)
    (hcount : rates.length < m) : ∃ i : Fin m, BandEmpty thresholds rates i := by
  classical
  apply Classical.byContradiction
  intro h
  let findBand (x : Rat) : Option (Fin m) :=
    if hex : ∃ i : Fin m, InBand thresholds i x then some hex.choose else none
  have hsubset : List.finRange m ⊆ rates.filterMap findBand := by
    intro i hi
    have hit : ∃ x ∈ rates, InBand thresholds i x := by
      apply Classical.byContradiction
      intro hnone
      apply h
      refine ⟨i, ?_⟩
      intro x hx hix
      exact hnone ⟨x, hx, hix⟩
    obtain ⟨x, hx, hix⟩ := hit
    refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
    have hex : ∃ j : Fin m, InBand thresholds j x := ⟨i, hix⟩
    simp [findBand, dif_pos hex, band_unique thresholds hex.choose_spec hix]
  have hcover := (List.nodup_finRange m).length_le_of_subset hsubset
  have hfilter := List.length_filterMap_le (f := findBand) (l := rates)
  simp only [List.length_finRange] at hcover
  omega

private theorem exists_least_fin {P : Nat → Prop} {m : Nat} (h : ∃ i < m, P i) :
    ∃ i < m, P i ∧ ∀ j < i, ¬ P j := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    by_cases hsmaller : ∃ i < m, P i
    · obtain ⟨i, hi, hp, hleast⟩ := ih hsmaller
      exact ⟨i, by omega, hp, hleast⟩
    · obtain ⟨i, hi, hp⟩ := h
      have hnot : ¬ i < m := fun hlt => hsmaller ⟨i, hlt, hp⟩
      have heq : i = m := by omega
      subst i
      exact ⟨m, by omega, hp, fun j hj hpj => hsmaller ⟨j, hj, hpj⟩⟩

theorem exists_least_empty_band {m : Nat} (thresholds : Thresholds m)
    (rates : List Rat) (hcount : rates.length < m) :
    ∃ i : Fin m, BandEmpty thresholds rates i ∧
      ∀ j : Fin m, j < i → ¬ BandEmpty thresholds rates j := by
  obtain ⟨i, hi⟩ := exists_empty_band thresholds rates hcount
  let P (n : Nat) : Prop := ∃ h : n < m, BandEmpty thresholds rates ⟨n, h⟩
  have hex : ∃ n < m, P n := ⟨i.val, i.isLt, i.isLt, hi⟩
  obtain ⟨n, hn, ⟨_, hp⟩, hleast⟩ := exists_least_fin hex
  exact ⟨⟨n, hn⟩, hp, fun j hji hj => hleast j.val hji ⟨j.isLt, hj⟩⟩

def normalizedCodegree {V : Type} (d : V → V → Nat) (D : Nat) (u v : V) : Rat :=
  (d u v : Rat) / (D : Rat)

def edgeRates {V : Type} (d : V → V → Nat) (D : Nat) (edge : List V) : List Rat :=
  (vertexPairs edge).map (fun pair => normalizedCodegree d D pair.1 pair.2)

theorem exists_edge_level {V : Type} (d : V → V → Nat) (D k : Nat)
    (edge : List V) (hsize : edge.length = k)
    (thresholds : Thresholds (pairCount k + 1)) :
    ∃ i : Fin (pairCount k + 1), BandEmpty thresholds (edgeRates d D edge) i ∧
      ∀ j : Fin (pairCount k + 1), j < i → ¬ BandEmpty thresholds (edgeRates d D edge) j :=
  exists_least_empty_band thresholds (edgeRates d D edge) (by simp [edgeRates, hsize])

/-- The same least empty-band rule is used on every original edge. -/
noncomputable def edgeLevel {V : Type} {k : Nat} (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds (pairCount k + 1)) (edge : List V)
    (hsize : edge.length = k) : Fin (pairCount k + 1) :=
  (exists_edge_level d D k edge hsize thresholds).choose

theorem edgeLevel_empty {V : Type} {k : Nat} (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds (pairCount k + 1)) (edge : List V)
    (hsize : edge.length = k) :
    BandEmpty thresholds (edgeRates d D edge) (edgeLevel d D thresholds edge hsize) :=
  (exists_edge_level d D k edge hsize thresholds).choose_spec.1

theorem edgeLevel_minimal {V : Type} {k : Nat} (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds (pairCount k + 1)) (edge : List V)
    (hsize : edge.length = k) {j : Fin (pairCount k + 1)}
    (hj : j < edgeLevel d D thresholds edge hsize) :
    ¬ BandEmpty thresholds (edgeRates d D edge) j :=
  (exists_edge_level d D k edge hsize thresholds).choose_spec.2 j hj

theorem normalizedCodegree_symm {V : Type} {d : V → V → Nat}
    (hd : ∀ u v, d u v = d v u) (D : Nat) (u v : V) :
    normalizedCodegree d D u v = normalizedCodegree d D v u := by
  unfold normalizedCodegree
  rw [hd u v]

theorem empty_band_avoids_codegree {V : Type} {m : Nat} {d : V → V → Nat}
    (hd : ∀ u v, d u v = d v u) {D : Nat} {edge : List V}
    {thresholds : Thresholds m} {i : Fin m}
    (hband : BandEmpty thresholds (edgeRates d D edge) i)
    {u v : V} (hu : u ∈ edge) (hv : v ∈ edge) (hne : u ≠ v) :
    ¬ InBand thresholds i (normalizedCodegree d D u v) := by
  rcases mem_vertexPairs_or_rev hu hv hne with hp | hp
  · exact hband _ (List.mem_map.mpr ⟨(u, v), hp, rfl⟩)
  · rw [normalizedCodegree_symm hd D u v]
    exact hband _ (List.mem_map.mpr ⟨(v, u), hp, rfl⟩)

/-- Reflexive transitive closure, described by walks in the threshold graph. -/
inductive Connected {V : Type} (adj : V → V → Prop) : V → V → Prop where
  | refl (u : V) : Connected adj u u
  | step {u v w : V} (edge : adj u v) (tail : Connected adj v w) :
      Connected adj u w

theorem Connected.trans {V : Type} {adj : V → V → Prop} {u v w : V}
    (huv : Connected adj u v) (hvw : Connected adj v w) : Connected adj u w := by
  induction huv with
  | refl => exact hvw
  | step h _ ih => exact .step h (ih hvw)

theorem Connected.symm {V : Type} {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) {u v : V}
    (huv : Connected adj u v) : Connected adj v u := by
  induction huv with
  | refl u => exact .refl u
  | @step u v w h _ ih => exact ih.trans (.step (hsym u v h) (.refl u))

theorem Connected.map {V W : Type} {adj : V → V → Prop} {adj' : W → W → Prop}
    {u v : V} (connected : Connected adj u v) (f : V → W)
    (hf : ∀ ⦃u v⦄, adj u v → adj' (f u) (f v)) : Connected adj' (f u) (f v) := by
  induction connected with
  | refl u => exact .refl (f u)
  | step hadj _ ih => exact .step (hf hadj) ih

abbrev EdgeVertex {V : Type} (edge : List V) := {u : V // u ∈ edge}

def ThresholdAdjacent {V : Type} (d : V → V → Nat) (D : Nat) (δ : Rat) (u v : V) : Prop :=
  u ≠ v ∧ δ ≤ normalizedCodegree d D u v

/-- An edge of the induced threshold graph on the vertices of `edge`. -/
def Adjacent {V : Type} {m : Nat} {edge : List V} (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds m) (i : Fin m) (u v : EdgeVertex edge) : Prop :=
  ThresholdAdjacent d D (thresholds.δ i.castSucc) u.val v.val

theorem adjacent_symm {V : Type} {m : Nat} {edge : List V} {d : V → V → Nat}
    (hd : ∀ u v, d u v = d v u) {D : Nat} {thresholds : Thresholds m} {i : Fin m}
    (u v : EdgeVertex edge) (h : Adjacent d D thresholds i u v) :
    Adjacent d D thresholds i v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  rw [normalizedCodegree_symm hd D v.val u.val]
  exact h.2

/-- Parts with the same support and different levels have different labels. -/
structure Part (V : Type) (m : Nat) where
  level : Fin m
  support : V → Prop

/-- The labelled component of `u` at the specified level. -/
def partAt {V : Type} {m : Nat} {edge : List V} (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds m) (i : Fin m) (u : EdgeVertex edge) : Part V m :=
  ⟨i, fun v => ∃ hv : v ∈ edge, Connected (Adjacent d D thresholds i) u ⟨v, hv⟩⟩

def IsPart {V : Type} {m : Nat} (edge : List V) (d : V → V → Nat) (D : Nat)
    (thresholds : Thresholds m) (i : Fin m) (a : Part V m) : Prop :=
  ∃ u : EdgeVertex edge, partAt d D thresholds i u = a

theorem partAt_eq_of_connected {V : Type} {m : Nat} {edge : List V}
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat}
    {thresholds : Thresholds m} {i : Fin m} {u v : EdgeVertex edge}
    (h : Connected (Adjacent d D thresholds i) u v) :
    partAt d D thresholds i u = partAt d D thresholds i v := by
  apply congrArg (Part.mk i)
  funext x
  apply propext
  constructor
  · rintro ⟨hx, hux⟩
    exact ⟨hx, (h.symm (adjacent_symm hd)).trans hux⟩
  · rintro ⟨hx, hvx⟩
    exact ⟨hx, h.trans hvx⟩

theorem IsPart.level_eq {V : Type} {m : Nat} {edge : List V} {d : V → V → Nat}
    {D : Nat} {thresholds : Thresholds m} {i : Fin m} {a : Part V m}
    (ha : IsPart edge d D thresholds i a) : a.level = i := by
  obtain ⟨u, rfl⟩ := ha
  rfl

theorem IsPart.nonempty {V : Type} {m : Nat} {edge : List V} {d : V → V → Nat}
    {D : Nat} {thresholds : Thresholds m} {i : Fin m} {a : Part V m}
    (ha : IsPart edge d D thresholds i a) : ∃ v, a.support v := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨u.val, u.property, .refl u⟩

theorem IsPart.support_subset {V : Type} {m : Nat} {edge : List V} {d : V → V → Nat}
    {D : Nat} {thresholds : Thresholds m} {i : Fin m} {a : Part V m}
    (ha : IsPart edge d D thresholds i a) {v : V} (hav : a.support v) : v ∈ edge := by
  obtain ⟨u, rfl⟩ := ha
  exact hav.choose

theorem exists_unique_part_of_vertex {V : Type} {m : Nat} {edge : List V}
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat}
    {thresholds : Thresholds m} {i : Fin m} {v : V} (hv : v ∈ edge) :
    ∃ a : Part V m, IsPart edge d D thresholds i a ∧ a.support v ∧
      ∀ b : Part V m, IsPart edge d D thresholds i b → b.support v → b = a := by
  let v' : EdgeVertex edge := ⟨v, hv⟩
  refine ⟨partAt d D thresholds i v', ?_, ?_, ?_⟩
  · exact ⟨v', rfl⟩
  · exact ⟨hv, .refl v'⟩
  · rintro b ⟨u, rfl⟩ ⟨_, huv⟩
    exact partAt_eq_of_connected hd huv

/-- The small cross-codegree between distinct parts in one edge, namely (E3). -/
theorem cross_codegree_lt {V : Type} {m : Nat} {edge : List V}
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat} (hD : 0 < D)
    {thresholds : Thresholds m} {i : Fin m}
    (hband : BandEmpty thresholds (edgeRates d D edge) i)
    {a b : Part V m} (ha : IsPart edge d D thresholds i a)
    (hb : IsPart edge d D thresholds i b) (hne : a ≠ b)
    {u v : V} (hu : a.support u) (hv : b.support v) :
    (d u v : Rat) < thresholds.δ i.succ * (D : Rat) := by
  have huv : u ≠ v := by
    rintro rfl
    obtain ⟨c, _, _, huniq⟩ := exists_unique_part_of_vertex hd (ha.support_subset hu)
      (thresholds := thresholds) (i := i) (D := D)
    exact hne ((huniq a ha hu).trans (huniq b hb hv).symm)
  obtain ⟨aRep, rfl⟩ := ha
  obtain ⟨bRep, rfl⟩ := hb
  obtain ⟨huMember, hcu⟩ := hu
  obtain ⟨hvMember, hcv⟩ := hv
  have hno : ¬ thresholds.δ i.castSucc ≤ normalizedCodegree d D u v := by
    intro hhigh
    have hadj : Adjacent d D thresholds i ⟨u, huMember⟩ ⟨v, hvMember⟩ := ⟨huv, hhigh⟩
    have hconn := hcu.trans (.step hadj (hcv.symm (adjacent_symm hd)))
    exact hne (partAt_eq_of_connected hd hconn)
  have havoid := empty_band_avoids_codegree hd hband huMember hvMember huv
  have hlower : normalizedCodegree d D u v < thresholds.δ i.succ := by
    have hupper : normalizedCodegree d D u v < thresholds.δ i.castSucc := by grind
    have hlow : ¬ thresholds.δ i.succ ≤ normalizedCodegree d D u v :=
      fun h => havoid ⟨h, hupper⟩
    grind
  have hpos : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  exact (Rat.div_lt_iff hpos).mp hlower

/-- At the chosen level, the cross-codegree bound can be read from the part label. -/
theorem cross_codegree_lt_at_edgeLevel {V : Type} {k : Nat} {edge : List V}
    (hsize : edge.length = k) {d : V → V → Nat} (hd : ∀ u v, d u v = d v u)
    {D : Nat} (hD : 0 < D) {thresholds : Thresholds (pairCount k + 1)}
    {a b : Part V (pairCount k + 1)}
    (ha : IsPart edge d D thresholds (edgeLevel d D thresholds edge hsize) a)
    (hb : IsPart edge d D thresholds (edgeLevel d D thresholds edge hsize) b)
    (hne : a ≠ b) {u v : V} (hu : a.support u) (hv : b.support v) :
    (d u v : Rat) < thresholds.δ a.level.succ * (D : Rat) := by
  rw [ha.level_eq]
  exact cross_codegree_lt hd hD (edgeLevel_empty d D thresholds edge hsize) ha hb hne hu hv

theorem normalized_ge_iff_of_pos {V : Type} (d : V → V → Nat) {D : Nat}
    (hD : 0 < D) (u v : V) (δ : Rat) :
    δ ≤ normalizedCodegree d D u v ↔ δ * (D : Rat) ≤ (d u v : Rat) := by
  have hpos : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have h := Rat.div_lt_iff (a := (d u v : Rat)) (c := δ) hpos
  unfold normalizedCodegree
  grind

/-- The neighbors of `v` at one threshold in a finite vertex enumeration. -/
def thresholdNeighbors {V : Type} [DecidableEq V] (vertices : List V)
    (d : V → V → Nat) (D : Nat) (δ : Rat) (v : V) : List V :=
  (vertices.filter (fun u => decide (u ≠ v))).filter
    (fun u => decide (δ ≤ normalizedCodegree d D v u))

private theorem weighted_filter_bound {V : Type} (vertices : List V) (p : V → Bool)
    (weight : V → Rat) (lower : Rat)
    (hnonneg : ∀ v ∈ vertices, 0 ≤ weight v)
    (hlower : ∀ v ∈ vertices, p v = true → lower ≤ weight v) :
    ((vertices.filter p).length : Rat) * lower ≤ (vertices.map weight).sum := by
  induction vertices with
  | nil => simp
  | cons v tail ih =>
    have htail : ((tail.filter p).length : Rat) * lower ≤ (tail.map weight).sum :=
      ih (fun u hu => hnonneg u (List.mem_cons_of_mem v hu))
        (fun u hu hp => hlower u (List.mem_cons_of_mem v hu) hp)
    cases hv : p v with
    | false =>
      have hw := hnonneg v (List.mem_cons_self ..)
      simp only [List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      grind
    | true =>
      have hw := hlower v (List.mem_cons_self ..) hv
      simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons, Rat.natCast_add,
        Rat.add_mul, List.map_cons, List.sum_cons]
      grind

private theorem sum_rat_nat_cast {V : Type} (vertices : List V) (f : V → Nat) :
    (vertices.map (fun u => (f u : Rat))).sum = ((vertices.map f).sum : Rat) := by
  induction vertices with
  | nil => rfl
  | cons v tail ih => simp [ih]

/-- The degree bound for the threshold graph, from the incidence sum in Section 4. -/
theorem threshold_degree_le {V : Type} [DecidableEq V] (vertices : List V)
    (d : V → V → Nat) {D k : Nat} (hD : 0 < D) {δ : Rat} (hδ : 0 < δ) (v : V)
    (htotal : ((vertices.filter (fun u => decide (u ≠ v))).map (d v)).sum ≤
      (k - 1) * D) :
    ((thresholdNeighbors vertices d D δ v).length : Rat) ≤ ((k - 1 : Nat) : Rat) / δ := by
  have hpos : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have hfilter := weighted_filter_bound (vertices.filter (fun u => decide (u ≠ v)))
    (fun u => decide (δ ≤ normalizedCodegree d D v u)) (fun u => (d v u : Rat))
    (δ * (D : Rat))
    (by intro u _; exact_mod_cast Nat.zero_le (d v u))
    (by
      intro u _ h
      exact (normalized_ge_iff_of_pos d hD v u δ).mp (of_decide_eq_true h))
  change ((thresholdNeighbors vertices d D δ v).length : Rat) * (δ * (D : Rat)) ≤ _ at hfilter
  rw [sum_rat_nat_cast, ← Rat.mul_assoc] at hfilter
  have htotal' : (((vertices.filter (fun u => decide (u ≠ v))).map (d v)).sum : Rat) ≤
      ((k - 1 : Nat) : Rat) * (D : Rat) := by exact_mod_cast htotal
  have hprod := Rat.le_trans hfilter htotal'
  have hraw := Rat.le_of_mul_le_mul_right hprod hpos
  apply Classical.byContradiction
  intro hnot
  have hlt : ((k - 1 : Nat) : Rat) / δ <
      ((thresholdNeighbors vertices d D δ v).length : Rat) := by grind
  have hcontradiction := (Rat.div_lt_iff hδ).mp hlt
  grind

/-- The vertex list of a walk, including both endpoints. -/
inductive Walk {V : Type} (adj : V → V → Prop) : V → V → List V → Prop where
  | single (u : V) : Walk adj u u [u]
  | step {u v w : V} {tail : List V} (edge : adj u v) (walk : Walk adj v w tail) :
      Walk adj u w (u :: tail)

theorem Walk.length_pos {V : Type} {adj : V → V → Prop}
    {u v : V} {xs : List V} (walk : Walk adj u v xs) : 0 < xs.length := by
  cases walk <;> simp

theorem Walk.dropTo {V : Type} {adj : V → V → Prop}
    {u v w : V} {xs : List V} (walk : Walk adj u v xs) (h : w ∈ xs) :
    ∃ ys, Walk adj w v ys ∧ List.Sublist ys xs := by
  induction walk with
  | single u =>
    have hw : w = u := by simpa using h
    subst w
    exact ⟨[u], .single u, List.Sublist.refl _⟩
  | @step u v x tail hadj walkTail ih =>
    rcases List.mem_cons.mp h with heq | hmem
    · subst w
      exact ⟨u :: tail, .step hadj walkTail, List.Sublist.refl _⟩
    · obtain ⟨ys, hy, hsub⟩ := ih hmem
      exact ⟨ys, hy, hsub.cons u⟩

theorem Connected.exists_nodup_walk {V : Type} {adj : V → V → Prop}
    {u v : V} (h : Connected adj u v) :
    ∃ xs, Walk adj u v xs ∧ xs.Nodup := by
  classical
  induction h with
  | refl u => exact ⟨[u], .single u, by simp⟩
  | @step u v w hadj _ ih =>
    obtain ⟨xs, hw, hn⟩ := ih
    by_cases hm : u ∈ xs
    · obtain ⟨ys, hy, hsub⟩ := hw.dropTo hm
      exact ⟨ys, hy, hsub.nodup hn⟩
    · exact ⟨u :: xs, .step hadj hw, List.nodup_cons.mpr ⟨hm, hn⟩⟩

theorem Walk.map {V W : Type} {adj : V → V → Prop} {adj' : W → W → Prop}
    {u v : V} {xs : List V} (walk : Walk adj u v xs) (f : V → W)
    (hf : ∀ ⦃u v⦄, adj u v → adj' (f u) (f v)) : Walk adj' (f u) (f v) (xs.map f) := by
  induction walk with
  | single u => exact .single (f u)
  | step hadj _ ih => exact .step (hf hadj) ih

/-- A list covering the radius-`r` ball. Walks to the same vertex may produce repeats. -/
def ballVertices {V : Type} (neighbors : V → List V) (center : V) : Nat → List V
  | 0 => [center]
  | r + 1 => center :: (neighbors center).flatMap (fun u => ballVertices neighbors u r)

/-- A uniform upper bound for the size of the ball enumeration. -/
def ballSizeBound (maxDegree : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => 1 + maxDegree * ballSizeBound maxDegree r

theorem length_flatMap_le {V W : Type} (xs : List V) (f : V → List W) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem length_ballVertices_le {V : Type} (neighbors : V → List V) (B : Nat)
    (hB : ∀ u, (neighbors u).length ≤ B) (r : Nat) (v : V) :
    (ballVertices neighbors v r).length ≤ ballSizeBound B r := by
  induction r generalizing v with
  | zero => simp [ballVertices, ballSizeBound]
  | succ r ih =>
    have h := length_flatMap_le (neighbors v) (fun u => ballVertices neighbors u r)
      (ballSizeBound B r) (fun u _ => ih u)
    have hmul := Nat.mul_le_mul_right (ballSizeBound B r) (hB v)
    simp only [ballVertices, List.length_cons, ballSizeBound]
    omega

theorem Walk.mem_ballVertices {V : Type} {adj : V → V → Prop}
    {u v : V} {xs : List V} (walk : Walk adj u v xs) (neighbors : V → List V)
    (hneighbors : ∀ ⦃u v⦄, adj u v → v ∈ neighbors u) {r : Nat} (hr : xs.length ≤ r + 1) :
    v ∈ ballVertices neighbors u r := by
  induction walk generalizing r with
  | single u =>
    cases r <;> simp [ballVertices]
  | @step u v w tail hadj walkTail ih =>
    cases r with
    | zero =>
      have hpos := walkTail.length_pos
      change tail.length + 1 ≤ 0 + 1 at hr
      omega
    | succ r =>
      simp only [ballVertices, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨v, hneighbors hadj, ih (by simp at hr; omega)⟩

theorem mem_thresholdNeighbors {V : Type} [DecidableEq V] {vertices : List V}
    {d : V → V → Nat} {D : Nat} {δ : Rat} {u v : V} :
    v ∈ thresholdNeighbors vertices d D δ u ↔
      v ∈ vertices ∧ ThresholdAdjacent d D δ u v := by
  simp only [thresholdNeighbors, List.mem_filter, decide_eq_true_eq, ThresholdAdjacent]
  exact ⟨fun ⟨⟨hm, hne⟩, h⟩ => ⟨hm, hne.symm, h⟩,
    fun ⟨hm, hne, h⟩ => ⟨⟨hm, hne.symm⟩, h⟩⟩

/-- Every support vertex of a part through `u` lies in a bounded-radius ball about `u`. -/
theorem part_support_mem_ball {V : Type} [DecidableEq V] {m : Nat}
    {vertices edge : List V} (hvertices : ∀ v ∈ edge, v ∈ vertices)
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat}
    {thresholds : Thresholds m} {i : Fin m} {a : Part V m}
    (ha : IsPart edge d D thresholds i a) {u v : V} (hu : a.support u) (hv : a.support v)
    {k : Nat} (hsize : edge.length ≤ k + 1) :
    v ∈ ballVertices (thresholdNeighbors vertices d D (thresholds.δ i.castSucc)) u k := by
  obtain ⟨rep, rfl⟩ := ha
  obtain ⟨huEdge, hrepU⟩ := hu
  obtain ⟨hvEdge, hrepV⟩ := hv
  have huv := (hrepU.symm (adjacent_symm hd)).trans hrepV
  obtain ⟨path, hpath, hn⟩ := huv.exists_nodup_walk
  have hn' : (path.map Subtype.val).Nodup := by
    exact hn.map Subtype.val (fun x y hne heq => hne (Subtype.ext heq))
  have hsub : path.map Subtype.val ⊆ edge := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact x.property
  have hlen := hn'.length_le_of_subset hsub
  have hbound := Nat.le_trans hlen hsize
  let adj (x y : V) : Prop :=
    y ∈ vertices ∧ ThresholdAdjacent d D (thresholds.δ i.castSucc) x y
  have hpath' : Walk adj u v (path.map Subtype.val) :=
    hpath.map Subtype.val (fun {x y} hxy => ⟨hvertices y.val y.property, hxy⟩)
  exact hpath'.mem_ballVertices
    (thresholdNeighbors vertices d D (thresholds.δ i.castSucc))
    (fun {_ _} hxy => mem_thresholdNeighbors.mpr hxy) hbound

/-- Enumerate supports of a finite list's sublists, with repetitions allowed. -/
private def sublists {V : Type} : List V → List (List V)
  | [] => [[]]
  | v :: tail => sublists tail ++ (sublists tail).map (v :: ·)

private theorem length_sublists {V : Type} (xs : List V) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons v tail ih =>
    simp only [sublists, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ]
    omega

private theorem filter_mem_sublists {V : Type} (xs : List V) (p : V → Bool) :
    xs.filter p ∈ sublists xs := by
  induction xs with
  | nil => simp [sublists]
  | cons v tail ih => cases hp : p v <;> simp [sublists, hp, ih]

/-- All labelled vertex subsets of a candidate ball, counted with possible duplicates. -/
private def partCandidates {V : Type} {m : Nat} (i : Fin m) (ball : List V) :
    List (Part V m) := (sublists ball).map (fun xs => ⟨i, fun x => x ∈ xs⟩)

private theorem mem_partCandidates {V : Type} {m : Nat} {i : Fin m} {ball : List V}
    {a : Part V m} (hi : a.level = i) (hball : ∀ v, a.support v → v ∈ ball) :
    a ∈ partCandidates i ball := by
  classical
  obtain ⟨ai, support⟩ := a
  change ai = i at hi
  subst ai
  let p (v : V) : Bool := decide (support v)
  apply List.mem_map.mpr
  refine ⟨ball.filter p, filter_mem_sublists ball p, ?_⟩
  apply congrArg (Part.mk i)
  funext x
  apply propext
  change x ∈ ball.filter p ↔ support x
  simp only [p, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hball x h, h⟩⟩

/-- One uniform choice of `F_i` in Section 4, using the size of the ball enumeration. -/
def partCountBound (maxDegree k : Nat) : Nat := 2 ^ ballSizeBound maxDegree k

theorem parts_through_vertex_le {V E : Type} [DecidableEq V] {m : Nat}
    (vertices : List V) (edges : E → List V) (levels : E → Fin m)
    (hvertices : ∀ e v, v ∈ edges e → v ∈ vertices)
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat}
    {thresholds : Thresholds m} (i : Fin m) (u : V) {k B : Nat}
    (hsize : ∀ e, (edges e).length ≤ k + 1)
    (hdegree : ∀ v, (thresholdNeighbors vertices d D (thresholds.δ i.castSucc) v).length ≤ B)
    (parts : List (Part V m)) (hnodup : parts.Nodup)
    (hparts : ∀ a ∈ parts, a.level = i ∧ a.support u ∧
      ∃ e, IsPart (edges e) d D thresholds (levels e) a) :
    parts.length ≤ partCountBound B k := by
  let neighbors := thresholdNeighbors vertices d D (thresholds.δ i.castSucc)
  let ball := ballVertices neighbors u k
  have hsub : parts ⊆ partCandidates i ball := by
    intro a ha
    obtain ⟨hi, hau, e, he⟩ := hparts a ha
    have hlevel : levels e = i := he.level_eq.symm.trans hi
    rw [hlevel] at he
    exact mem_partCandidates hi (fun _ hav =>
      part_support_mem_ball (hvertices e) hd he hau hav (hsize e))
  have hlen := hnodup.length_le_of_subset hsub
  simp only [partCandidates, List.length_map, length_sublists] at hlen
  exact Nat.le_trans hlen (Nat.pow_le_pow_right (by decide)
    (length_ballVertices_le neighbors B hdegree k u))

/-- A natural degree bound depending only on the uniformity and threshold. -/
def naturalDegreeBound (k : Nat) (δ : Rat) : Nat := (((k - 1 : Nat) : Rat) / δ).ceil.toNat

theorem threshold_degree_le_nat {V : Type} [DecidableEq V] (vertices : List V)
    (d : V → V → Nat) {D k : Nat} (hD : 0 < D) {δ : Rat} (hδ : 0 < δ) (v : V)
    (htotal : ((vertices.filter (fun u => decide (u ≠ v))).map (d v)).sum ≤
      (k - 1) * D) :
    (thresholdNeighbors vertices d D δ v).length ≤ naturalDegreeBound k δ := by
  have h := threshold_degree_le vertices d hD hδ v htotal
  have hceil := Rat.le_trans h (Rat.le_ceil (x := ((k - 1 : Nat) : Rat) / δ))
  have hInt : (thresholdNeighbors vertices d D δ v).length ≤
      (((k - 1 : Nat) : Rat) / δ).ceil := by exact_mod_cast hceil
  unfold naturalDegreeBound
  omega

/-- A bound depending only on the uniformity and the threshold at this level. -/
theorem parts_through_vertex_le_uniform {V E : Type} [DecidableEq V] {m : Nat}
    (vertices : List V) (edges : E → List V) (levels : E → Fin m)
    (hvertices : ∀ e v, v ∈ edges e → v ∈ vertices)
    {d : V → V → Nat} (hd : ∀ u v, d u v = d v u) {D : Nat} (hD : 0 < D)
    {thresholds : Thresholds m} (i : Fin m) (hδ : 0 < thresholds.δ i.castSucc)
    (u : V) {k : Nat} (hsize : ∀ e, (edges e).length ≤ k)
    (htotal : ∀ v, ((vertices.filter (fun w => decide (w ≠ v))).map (d v)).sum ≤
      (k - 1) * D)
    (parts : List (Part V m)) (hnodup : parts.Nodup)
    (hparts : ∀ a ∈ parts, a.level = i ∧ a.support u ∧
      ∃ e, IsPart (edges e) d D thresholds (levels e) a) :
    parts.length ≤ partCountBound (naturalDegreeBound k (thresholds.δ i.castSucc)) k :=
  parts_through_vertex_le vertices edges levels hvertices hd i u
    (fun e => Nat.le_succ_of_le (hsize e))
    (fun v => threshold_degree_le_nat vertices d hD hδ v (htotal v))
    parts hnodup hparts

private theorem rat_div_le_iff {a b c : Rat} (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hlt := Rat.lt_div_iff (a := c) (b := a) h
  grind

private theorem rat_le_div_iff {a b c : Rat} (h : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hlt := Rat.div_lt_iff (a := b) (c := a) h
  grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  apply (Rat.lt_div_iff hb).mpr
  simpa [Rat.zero_mul] using ha

private def thresholdSequence (cap : Rat → Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => min (thresholdSequence cap n / 2) (cap (thresholdSequence cap n)) / 2

private theorem thresholdSequence_pos (cap : Rat → Rat)
    (hcap : ∀ δ : Rat, 0 < δ → 0 < cap δ) (n : Nat) : 0 < thresholdSequence cap n := by
  induction n with
  | zero =>
    change (0 : Rat) < 1
    decide
  | succ n ih =>
    change 0 < min (thresholdSequence cap n / 2) (cap (thresholdSequence cap n)) / 2
    have hhalf := rat_div_pos ih (by decide : (0 : Rat) < 2)
    have hcap' := hcap (thresholdSequence cap n) ih
    have hmin : (0 : Rat) < min (thresholdSequence cap n / 2) (cap (thresholdSequence cap n)) := by
      grind
    exact rat_div_pos hmin (by decide)

/-- At each stage a positive cap is computed using the current threshold only. -/
theorem exists_successive_thresholds (m : Nat) (cap : Rat → Rat)
    (hcap : ∀ δ : Rat, 0 < δ → 0 < cap δ) :
    ∃ thresholds : Thresholds m, thresholds.δ 0 = 1 ∧ (∀ j, 0 < thresholds.δ j) ∧
      ∀ i : Fin m, thresholds.δ i.succ < thresholds.δ i.castSucc / 2 ∧
        thresholds.δ i.succ ≤ cap (thresholds.δ i.castSucc) := by
  let δ (i : Fin (m + 1)) : Rat := thresholdSequence cap i.val
  have hlocal (i : Fin m) :
      δ i.succ < δ i.castSucc / 2 ∧ δ i.succ ≤ cap (δ i.castSucc) := by
    let current := thresholdSequence cap i.val
    have hcurr : 0 < current := thresholdSequence_pos cap hcap i.val
    have hcp : 0 < cap current := hcap current hcurr
    have hhalf : 0 < current / 2 := rat_div_pos hcurr (by decide)
    have hmi : 0 < min (current / 2) (cap current) := by grind
    have hlt : min (current / 2) (cap current) / 2 < min (current / 2) (cap current) := by
      apply (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).mpr
      grind
    change min (current / 2) (cap current) / 2 < current / 2 ∧
      min (current / 2) (cap current) / 2 ≤ cap current
    grind
  let thresholds : Thresholds m := Thresholds.ofAdjacent δ (by
    intro i
    have hh := (hlocal i).1
    have hcurr : 0 < δ i.castSucc := thresholdSequence_pos cap hcap i.val
    have hlt : δ i.castSucc / 2 < δ i.castSucc := by
      apply (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).mpr
      grind
    grind)
  exact ⟨thresholds, rfl, fun i => thresholdSequence_pos cap hcap i.val, hlocal⟩

/-- Successive rational thresholds satisfying both inequalities after the variance estimate. -/
theorem exists_thresholds_for_resampling (m k : Nat) (hk : 0 < k)
    (q mstar : Rat → Rat) (hq : ∀ δ : Rat, 0 < δ → 0 < q δ)
    (hm : ∀ δ : Rat, 0 < δ → 0 < mstar δ)
    {K θ ξ B : Rat} (hK : 0 < K) (hθ : 0 < θ) (hξ : 0 < ξ) (hB : 0 < B) :
    ∃ thresholds : Thresholds m, thresholds.δ 0 = 1 ∧ (∀ j, 0 < thresholds.δ j) ∧
      ∀ i : Fin m,
        let δ := thresholds.δ i.castSucc
        let next := thresholds.δ i.succ
        next < δ / 2 ∧
          K * next / (q δ) ^ (2 : Nat) ≤ min (θ ^ (2 : Nat) * mstar δ)
            (θ ^ (3 : Nat) * q δ / (k : Rat)) ∧
          next / (B * q δ) ≤ ξ / 4 := by
  let varianceTarget (δ : Rat) : Rat :=
    min (θ ^ (2 : Nat) * mstar δ) (θ ^ (3 : Nat) * q δ / (k : Rat))
  let cap (δ : Rat) : Rat :=
    min (varianceTarget δ * (q δ) ^ (2 : Nat) / K) ((ξ / 4) * (B * q δ))
  have hk' : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
  have hcap (δ : Rat) (hδ : 0 < δ) : 0 < cap δ := by
    have hT1 : 0 < θ ^ (2 : Nat) * mstar δ := Rat.mul_pos (Rat.pow_pos hθ) (hm δ hδ)
    have hT2 : 0 < θ ^ (3 : Nat) * q δ / (k : Rat) :=
      rat_div_pos (Rat.mul_pos (Rat.pow_pos hθ) (hq δ hδ)) hk'
    have hTar : 0 < varianceTarget δ := by grind
    have hC1 : 0 < varianceTarget δ * (q δ) ^ (2 : Nat) / K :=
      rat_div_pos (Rat.mul_pos hTar (Rat.pow_pos (hq δ hδ))) hK
    have hC2 : 0 < (ξ / 4) * (B * q δ) :=
      Rat.mul_pos (rat_div_pos hξ (by decide)) (Rat.mul_pos hB (hq δ hδ))
    grind
  obtain ⟨thresholds, h0, hpos, hsucc⟩ := exists_successive_thresholds m cap hcap
  refine ⟨thresholds, h0, hpos, ?_⟩
  intro i
  let δ := thresholds.δ i.castSucc
  let next := thresholds.δ i.succ
  obtain ⟨hh, hbound⟩ := hsucc i
  change next ≤ cap δ at hbound
  have hq' := hq δ (hpos i.castSucc)
  have hcap1 : next ≤ varianceTarget δ * (q δ) ^ (2 : Nat) / K := by grind
  have hcap2 : next ≤ (ξ / 4) * (B * q δ) := by grind
  refine ⟨hh, ?_, ?_⟩
  · apply (rat_div_le_iff (Rat.pow_pos hq')).mpr
    rw [Rat.mul_comm K next]
    exact (rat_le_div_iff hK).mp hcap1
  · exact (rat_div_le_iff (Rat.mul_pos hB hq')).mpr hcap2

/-- The chosen small positive weight added to every part at this threshold. -/
def levelIncrement (k : Nat) (θ δ : Rat) : Rat :=
  min (1 / 4) (θ / ((pairCount k + 1) * partCountBound (naturalDegreeBound k δ) k : Nat))

theorem levelIncrement_spec (k : Nat) {θ : Rat} (hθ : 0 < θ) (δ : Rat) :
    0 < levelIncrement k θ δ ∧ levelIncrement k θ δ ≤ 1 / 4 ∧
      levelIncrement k θ δ ≤
        θ / ((pairCount k + 1) * partCountBound (naturalDegreeBound k δ) k : Nat) := by
  have hparts : 0 < partCountBound (naturalDegreeBound k δ) k := by
    unfold partCountBound
    exact Nat.pow_pos (by decide)
  have hdenNat : 0 < (pairCount k + 1) * partCountBound (naturalDegreeBound k δ) k :=
    Nat.mul_pos (Nat.zero_lt_succ _) hparts
  have hdiv : 0 < θ / ((pairCount k + 1) * partCountBound (naturalDegreeBound k δ) k : Nat) :=
    rat_div_pos hθ (by exact_mod_cast hdenNat)
  have hquart : (0 : Rat) < 1 / 4 := rat_div_pos (by decide) (by decide)
  unfold levelIncrement
  grind

def jointProbabilityFloor (k : Nat) (θ ν : Rat) : Rat :=
  (1 - (k : Rat) * θ) * (θ * ν / (1 + θ)) ^ k

def marginalProbabilityFloor (k : Nat) (θ C ν : Rat) : Rat :=
  (1 - (k : Rat) * θ) * min θ ((1 - θ) / C) * ν / (1 + θ)

def retentionCoefficient (k : Nat) (θ : Rat) : Rat :=
  (1 - (k : Rat) * θ) * (1 - θ) - θ

theorem smallTheta_bounds (k : Nat) {θ : Rat} (hθ : 0 < θ)
    (hsmall : θ < 1 / (10 * ((k : Rat) + 1))) :
    θ < 1 ∧ (k : Rat) * θ < 1 ∧ 0 < retentionCoefficient k θ := by
  have hk : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
  have hden : 0 < 10 * ((k : Rat) + 1) := by grind
  have hscaled := (Rat.lt_div_iff hden).mp hsmall
  have htenths : ((k : Rat) + 1) * θ < 1 / 10 := by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 10)).mpr
    have hEq : ((k : Rat) + 1) * θ * 10 = θ * (10 * ((k : Rat) + 1)) := by grind
    rw [hEq]
    exact hscaled
  rw [Rat.add_mul, Rat.one_mul] at htenths
  have hnonneg := Rat.mul_le_mul_of_nonneg_right hk (by grind : (0 : Rat) ≤ θ)
  rw [Rat.zero_mul] at hnonneg
  have hθsmall : θ < 1 / 10 := by grind
  have hkθsmall : (k : Rat) * θ < 1 / 10 := by grind
  have hA : (9 : Rat) / 10 < 1 - (k : Rat) * θ := by grind
  have hB : (9 : Rat) / 10 < 1 - θ := by grind
  have hAB : (9 : Rat) / 10 * (9 / 10) < (1 - (k : Rat) * θ) * (1 - θ) := by
    have h₁ := Rat.mul_lt_mul_of_pos_left hB
      (rat_div_pos (by decide) (by decide) : (0 : Rat) < 9 / 10)
    have h₂ := Rat.mul_lt_mul_of_pos_right hA (by grind : (0 : Rat) < 1 - θ)
    grind
  unfold retentionCoefficient
  grind

theorem probability_floors_pos (k : Nat) {θ C ν : Rat} (hθ : 0 < θ) (hC : 0 < C)
    (hν : 0 < ν) (htheta : θ < 1) (hkθ : (k : Rat) * θ < 1) :
    0 < jointProbabilityFloor k θ ν ∧ 0 < marginalProbabilityFloor k θ C ν := by
  have hpos : 0 < 1 - (k : Rat) * θ := by grind
  have hden : 0 < 1 + θ := by grind
  have hratio : 0 < (1 - θ) / C := rat_div_pos (by grind) hC
  have hmin : 0 < min θ ((1 - θ) / C) := by grind
  exact ⟨Rat.mul_pos hpos (Rat.pow_pos (rat_div_pos (Rat.mul_pos hθ hν) hden)),
    rat_div_pos (Rat.mul_pos (Rat.mul_pos hpos hmin) hν) hden⟩

/-- The partition thresholds with the exact rational probability floors used in Section 5. -/
theorem exists_partition_thresholds (k : Nat) (hk : 0 < k) {K θ C ξ : Rat}
    (hK : 0 < K) (hθ : 0 < θ) (hC : 0 < C) (hξ : 0 < ξ)
    (hsmall : θ < 1 / (10 * ((k : Rat) + 1))) :
    ∃ thresholds : Thresholds (pairCount k + 1),
      thresholds.δ 0 = 1 ∧ (∀ j, 0 < thresholds.δ j) ∧
      ∀ i : Fin (pairCount k + 1),
        let δ := thresholds.δ i.castSucc
        let next := thresholds.δ i.succ
        let ν := levelIncrement k θ δ
        let q := jointProbabilityFloor k θ ν
        let mstar := marginalProbabilityFloor k θ C ν
        next < δ / 2 ∧
          K * next / q ^ (2 : Nat) ≤ min (θ ^ (2 : Nat) * mstar)
            (θ ^ (3 : Nat) * q / (k : Rat)) ∧
          next / (retentionCoefficient k θ * q) ≤ ξ / 4 := by
  obtain ⟨hθ1, hkθ, hB⟩ := smallTheta_bounds k hθ hsmall
  have hpos (δ : Rat) :
      0 < jointProbabilityFloor k θ (levelIncrement k θ δ) ∧
      0 < marginalProbabilityFloor k θ C (levelIncrement k θ δ) :=
    probability_floors_pos k hθ hC (levelIncrement_spec k hθ δ).1 hθ1 hkθ
  exact exists_thresholds_for_resampling (pairCount k + 1) k hk
    (fun δ => jointProbabilityFloor k θ (levelIncrement k θ δ))
    (fun δ => marginalProbabilityFloor k θ C (levelIncrement k θ δ))
    (fun δ _ => (hpos δ).1) (fun δ _ => (hpos δ).2) hK hθ hξ hB

end AlonKim.Scales
