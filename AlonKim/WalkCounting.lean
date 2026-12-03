import AlonKim.HallDeficiency
import AlonKim.LocalSelection.FiniteProbability

namespace AlonKim.WalkCounting

/-! The connected-family counting argument following the small-ball bound in Section 3.2. -/

open Scales

private theorem walk_start_mem {X : Type} {adj : X → X → Prop}
    {s t : X} {xs : List X} (walk : Walk adj s t xs) : s ∈ xs := by
  cases walk <;> exact List.mem_cons_self ..

/-- Insert the two steps `u → v → u` at an occurrence of `u` on the walk. -/
theorem insert_excursion {X : Type} {adj : X → X → Prop}
    {s t u v : X} {xs : List X} (walk : Walk adj s t xs) (hu : u ∈ xs)
    (huv : adj u v) (hvu : adj v u) :
    ∃ ys, Walk adj s t ys ∧ ys.length = xs.length + 2 ∧
      ∀ x, x ∈ ys ↔ x ∈ xs ∨ x = v := by
  induction walk with
  | single a =>
    have h : u = a := by simpa using hu
    subst u
    refine ⟨[a, v, a], .step huv (.step hvu (.single a)), rfl, ?_⟩
    intro x
    simp [or_left_comm, or_comm]
  | @step a b c tail hab rest ih =>
    rcases List.mem_cons.mp hu with heq | htail
    · subst u
      refine ⟨a :: v :: a :: tail, .step huv (.step hvu (.step hab rest)), ?_, ?_⟩
      · simp
      · intro x
        simp [or_left_comm, or_comm]
    · obtain ⟨ys, hy, hlen, hmem⟩ := ih htail
      refine ⟨a :: ys, .step hab hy, ?_, ?_⟩
      · simp only [List.length_cons, hlen]
      · intro x
        simp only [List.mem_cons, hmem, or_assoc]

private theorem connected_crosses {X : Type} {adj : X → X → Prop} {s t : X}
    (path : Connected adj s t) (visited : X → Prop) (hs : visited s) (ht : ¬ visited t) :
    ∃ u v, visited u ∧ ¬ visited v ∧ adj u v := by
  classical
  induction path with
  | refl => exact (ht hs).elim
  | @step a b c hab _ ih =>
    by_cases hb : visited b
    · exact ih hb ht
    · exact ⟨a, b, hs, hb, hab⟩

private theorem length_eq_of_same_support {X : Type} {xs ys : List X}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm (hx.length_le_of_subset (fun {x} hx => (hmem x).mp hx))
    (hy.length_le_of_subset (fun {x} hy => (hmem x).mpr hy))

/-- A connected set of `d` vertices can be visited by a closed walk of exactly
`2(d−1)` steps from each vertex in the set. -/
theorem exists_closed_covering_walk {X : Type} [DecidableEq X] (adj : X → X → Prop)
    (hsymm : ∀ u v, adj u v → adj v u)
    (vertices : List X) (hn : vertices.Nodup) {center : X} (hc : center ∈ vertices)
    (hconn : ∀ x : {x : X // x ∈ vertices},
      Connected (fun u v : {x : X // x ∈ vertices} => adj u.val v.val) ⟨center, hc⟩ x) :
    ∃ xs, Walk adj center center xs ∧ xs.length = 2 * (vertices.length - 1) + 1 ∧
      ∀ x, x ∈ xs ↔ x ∈ vertices := by
  classical
  have grow : ∀ n, n < vertices.length →
      ∃ xs, Walk adj center center xs ∧ xs.length = 2 * n + 1 ∧
        (FiniteList.distinct xs).length = n + 1 ∧ xs ⊆ vertices := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨[center], .single center, rfl, rfl, by simpa using hc⟩
    | succ n ih =>
      intro hn'
      obtain ⟨xs, hwalk, hlen, hvisited, hsub⟩ := ih (by omega)
      have hunvisited : ∃ x ∈ vertices, x ∉ xs := by
        apply Classical.byContradiction
        intro hnot
        have hcover : vertices ⊆ FiniteList.distinct xs := by
          intro z hz
          apply FiniteList.mem_distinct.mpr
          exact Classical.byContradiction (fun h => hnot ⟨z, hz, h⟩)
        have hcount := hn.length_le_of_subset hcover
        omega
      obtain ⟨z, hz, hz'⟩ := hunvisited
      let visited (u : {x : X // x ∈ vertices}) : Prop := u.val ∈ xs
      obtain ⟨u, v, hu, hv, huv⟩ := connected_crosses (hconn ⟨z, hz⟩) visited
        (walk_start_mem hwalk) hz'
      obtain ⟨ys, hy, hnewlen, hmem⟩ := insert_excursion hwalk hu huv (hsymm _ _ huv)
      have hdisj : v.val ∉ FiniteList.distinct xs := fun h => hv (FiniteList.mem_distinct.mp h)
      have he : (FiniteList.distinct ys).length = (v.val :: FiniteList.distinct xs).length := by
        apply length_eq_of_same_support (FiniteList.nodup_distinct _)
          (List.nodup_cons.mpr ⟨hdisj, FiniteList.nodup_distinct _⟩)
        intro x
        simpa only [FiniteList.mem_distinct, List.mem_cons, or_comm] using hmem x
      refine ⟨ys, hy, by omega, ?_, ?_⟩
      · rw [he, List.length_cons, hvisited]
      · intro x hx
        rcases (hmem x).mp hx with hx' | rfl
        · exact hsub hx'
        · exact v.property
  have hpos := List.length_pos_of_mem hc
  obtain ⟨xs, hwalk, hlen, hnum, hsub⟩ := grow (vertices.length - 1) (by omega)
  refine ⟨xs, hwalk, hlen, fun x => ⟨fun h => hsub h, ?_⟩⟩
  intro hx
  apply Classical.byContradiction
  intro hnot
  have hmem : x ∉ FiniteList.distinct xs := fun h => hnot (FiniteList.mem_distinct.mp h)
  have hnd : (x :: FiniteList.distinct xs).Nodup :=
    List.nodup_cons.mpr ⟨hmem, FiniteList.nodup_distinct _⟩
  have hsub' : x :: FiniteList.distinct xs ⊆ vertices := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hsub (FiniteList.mem_distinct.mp hy')
  have hle := hnd.length_le_of_subset hsub'
  simp only [List.length_cons] at hle
  omega

/-- Enumerate walks with a specified start and number of steps. -/
def walksFrom {X : Type} (neighbors : X → List X) (start : X) : Nat → List (List X)
  | 0 => [[start]]
  | n + 1 => (neighbors start).flatMap (fun v => (walksFrom neighbors v n).map (start :: ·))

theorem length_walksFrom_le {X : Type} (neighbors : X → List X) (D : Nat)
    (hD : ∀ x, (neighbors x).length ≤ D) (n : Nat) (start : X) :
    (walksFrom neighbors start n).length ≤ D ^ n := by
  induction n generalizing start with
  | zero => simp [walksFrom]
  | succ n ih =>
    change ((neighbors start).flatMap (fun v => (walksFrom neighbors v n).map (start :: ·))).length ≤ _
    have h := length_flatMap_le (neighbors start)
      (fun v => (walksFrom neighbors v n).map (start :: ·)) (D ^ n) (by
        intro v _
        simpa only [List.length_map] using ih v)
    have hm := Nat.mul_le_mul_right (D ^ n) (hD start)
    rw [Nat.pow_succ, Nat.mul_comm (D ^ n) D]
    exact Nat.le_trans h hm

theorem walk_mem_walksFrom {X : Type} {adj : X → X → Prop} {s t : X} {xs : List X}
    (walk : Walk adj s t xs) (neighbors : X → List X)
    (hN : ∀ ⦃x y⦄, adj x y → y ∈ neighbors x)
    {n : Nat} (hlen : xs.length = n + 1) :
    xs ∈ walksFrom neighbors s n := by
  induction walk generalizing n with
  | single u =>
    have hn : n = 0 := by simpa using hlen.symm
    subst n
    simp [walksFrom]
  | @step u v w tail hadj rest ih =>
    cases n with
    | zero =>
      have hpos := rest.length_pos
      simp only [List.length_cons] at hlen
      omega
    | succ n =>
      have ht : tail.length = n + 1 := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      apply List.mem_flatMap.mpr
      exact ⟨v, hN hadj, List.mem_map.mpr ⟨tail, ih ht, rfl⟩⟩

section Columns

variable {C R : Type} [DecidableEq C] [DecidableEq R]

open HallDeficiency

/-- The column graph induced by the entire family. -/
def columnNeighbors (rows : C → List R) (columns : List C) (a : C) : List C :=
  if a ∈ columns then
    columns.filter (fun c => decide (a ≠ c) && (rows a).any (fun r => decide (r ∈ rows c)))
  else []

theorem mem_columnNeighbors {rows : C → List R} {columns : List C} {a c : C} :
    c ∈ columnNeighbors rows columns a ↔ a ∈ columns ∧ c ∈ columns ∧ rowAdjacent rows a c := by
  by_cases ha : a ∈ columns <;> simp [columnNeighbors, ha, rowAdjacent, List.any_eq_true]

/-- At most `r+1` rows per column and `Dstar` columns per row give a bound
`(r+1) Dstar` on the degree of the column graph. -/
theorem column_degree_bound (rows : C → List R) (columns : List C) (hn : columns.Nodup)
    (r Dstar : Nat)
    (hrank : ∀ a ∈ columns, (rows a).length ≤ r + 1)
    (hrow : ∀ i : R, (columns.filter (fun c => decide (i ∈ rows c))).length ≤ Dstar)
    (a : C) : (columnNeighbors rows columns a).length ≤ (r + 1) * Dstar := by
  by_cases ha : a ∈ columns
  · let perRow (i : R) := columns.filter (fun c => decide (i ∈ rows c))
    have hN : (columnNeighbors rows columns a).Nodup := by
      unfold columnNeighbors
      rw [if_pos ha]
      exact List.Pairwise.filter _ hn
    have hsub : columnNeighbors rows columns a ⊆ (rows a).flatMap perRow := by
      intro c hc
      obtain ⟨_, hc', _, i, hia, hic⟩ := mem_columnNeighbors.mp hc
      exact List.mem_flatMap.mpr ⟨i, hia, List.mem_filter.mpr ⟨hc', decide_eq_true hic⟩⟩
    have hc := hN.length_le_of_subset hsub
    have hs := length_flatMap_le (rows a) perRow Dstar (fun i _ => hrow i)
    exact Nat.le_trans hc (Nat.le_trans hs (Nat.mul_le_mul_right Dstar (hrank a ha)))
  · simp [columnNeighbors, ha]

/-- Incidence predicates for supports of walks from a fixed column. -/
def supportCandidates (rows : C → List R) (columns : List C) (center : C) (d : Nat) :
    List (C → Prop) :=
  (walksFrom (columnNeighbors rows columns) center (2 * (d - 1))).map
    (fun xs => fun c => c ∈ xs)

theorem length_supportCandidates_le (rows : C → List R) (columns : List C) (center : C)
    (d B : Nat) (hB : ∀ c, (columnNeighbors rows columns c).length ≤ B) :
    (supportCandidates rows columns center d).length ≤ (1 + B) ^ (2 * d) := by
  unfold supportCandidates
  rw [List.length_map]
  have hbound := length_walksFrom_le (columnNeighbors rows columns) B hB (2 * (d - 1)) center
  have hbase : B ≤ 1 + B := by omega
  have hpos : 0 < 1 + B := by omega
  exact Nat.le_trans hbound (Nat.le_trans (Nat.pow_le_pow_left hbase _)
    (Nat.pow_le_pow_right hpos (by omega)))

theorem connected_in_supportCandidates (rows : C → List R) (columns S : List C)
    (hn : S.Nodup) (hsub : S ⊆ columns) (hS : ConnectedColumns rows S)
    {center : C} (hc : center ∈ S) :
    (fun c => c ∈ S) ∈ supportCandidates rows columns center S.length := by
  have hsym : ∀ a b, rowAdjacent rows a b → rowAdjacent rows b a := by
    rintro a b ⟨hne, r, hra, hrb⟩
    exact ⟨hne.symm, r, hrb, hra⟩
  obtain ⟨start, hstart⟩ := hS
  have hconn (x : ColumnIn S) :
      Connected (rowAdjacentIn rows S) ⟨center, hc⟩ x :=
    ((hstart ⟨center, hc⟩).symm (fun a b h => hsym a.val b.val h)).trans (hstart x)
  let adj (a b : C) := a ∈ columns ∧ b ∈ columns ∧ rowAdjacent rows a b
  have hsymm : ∀ a b, adj a b → adj b a := fun a b h => ⟨h.2.1, h.1, hsym a b h.2.2⟩
  have hconn' (x : ColumnIn S) :
      Connected (fun a b : ColumnIn S => adj a.val b.val) ⟨center, hc⟩ x :=
    (hconn x).map id (fun {a b} hab => ⟨hsub a.property, hsub b.property, hab⟩)
  obtain ⟨xs, hx, hlen, hmem⟩ := exists_closed_covering_walk adj hsymm S hn hc hconn'
  have hout := walk_mem_walksFrom hx (columnNeighbors rows columns)
    (fun {_ _} h => mem_columnNeighbors.mpr h) hlen
  apply List.mem_map.mpr
  refine ⟨xs, hout, ?_⟩
  funext c
  exact propext (hmem c)

/-! The small-ball estimate is an explicit input to the following finite probability argument. -/

open LocalSelection

private def positiveSizes : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: (positiveSizes n).map (· + 1)

private theorem mem_positiveSizes {d n : Nat} (hd : 0 < d) (hle : d ≤ n) :
    d ∈ positiveSizes n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases heq : d = 1
    · subst d
      exact List.mem_cons_self ..
    · apply List.mem_cons_of_mem 1
      exact List.mem_map.mpr ⟨d - 1, ih (by omega) (by omega), by omega⟩

private def validWitness (rows : C → List R) (columns : List C) (ξ : Rat)
    (center : C) (d : Nat) (P : C → Prop) : Prop :=
  ∃ S : List C, S.Nodup ∧ S ⊆ columns ∧ center ∈ S ∧ ConnectedColumns rows S ∧
    S.length = d ∧ ((neighbors rows S).length : Rat) < (1 - ξ) * (S.length : Rat) ∧
      (fun c => c ∈ S) = P

/-- Sum the per-family bounds over the finite walks that can witness a marked column. -/
theorem probability_marked_le_sum {Ω : Type} (law : FiniteLaw Ω)
    (rows : C → List R) (columns : List C) (near : Ω → C → Prop) (ξ : Rat) (center : C)
    (B : Nat) (hB : ∀ c, (columnNeighbors rows columns c).length ≤ B)
    (bound : Nat → Rat) (h0 : ∀ d, 0 ≤ bound d)
    (hsmall : ∀ S : List C, S.Nodup → S ⊆ columns → ConnectedColumns rows S →
      ((neighbors rows S).length : Rat) < (1 - ξ) * (S.length : Rat) →
      law.probability (fun o => ∀ c ∈ S, near o c) ≤ bound S.length) :
    law.probability (fun o => Marked rows columns (near o) ξ center) ≤
      ratSum (positiveSizes columns.length) (fun d => ((1 + B : Nat) : Rat) ^ (2 * d) * bound d) := by
  classical
  let witness (d : Nat) (P : C → Prop) (o : Ω) : Prop :=
    validWitness rows columns ξ center d P ∧ ∀ c, P c → near o c
  let event (d : Nat) (o : Ω) : Prop :=
    ∃ P ∈ supportCandidates rows columns center d, witness d P o
  have hclass : law.probability (fun o => Marked rows columns (near o) ξ center) ≤
      law.probability (fun o => ∃ d ∈ positiveSizes columns.length, event d o) := by
    apply law.probability_mono
    intro o _ hmarked
    obtain ⟨S, hn, hsub, hcenter, hconn, hnear, hbad⟩ := hmarked
    exact ⟨S.length, mem_positiveSizes (List.length_pos_of_mem hcenter) (hn.length_le_of_subset hsub),
      (fun c => c ∈ S), connected_in_supportCandidates rows columns S hn hsub hconn hcenter,
      ⟨S, hn, hsub, hcenter, hconn, rfl, hbad, rfl⟩, hnear⟩
  apply Rat.le_trans hclass (Rat.le_trans (law.probability_exists_mem_le _ event) ?_)
  apply ratSum_mono
  intro d _
  change law.probability (event d) ≤ ((1 + B : Nat) : Rat) ^ (2 * d) * bound d
  have hsingle (P : C → Prop) : law.probability (witness d P) ≤ bound d := by
    by_cases hval : validWitness rows columns ξ center d P
    · obtain ⟨S, hn, hsub, _, hconn, hlen, hbad, hP⟩ := hval
      have hmono : law.probability (witness d P) ≤
          law.probability (fun o => ∀ c ∈ S, near o c) := by
        apply law.probability_mono
        intro o _ hw c hc
        exact hw.2 c (hP ▸ hc)
      exact Rat.le_trans hmono (hlen ▸ hsmall S hn hsub hconn hbad)
    · have hmono : law.probability (witness d P) ≤ law.probability (fun _ => False) :=
        law.probability_mono (fun _ _ hw => hval hw.1)
      have hzero : law.probability (fun _ => False) = 0 := by
        simp [FiniteLaw.probability, ratSum_zero]
      rw [hzero] at hmono
      exact Rat.le_trans hmono (h0 d)
  have hsum := law.probability_exists_mem_le (supportCandidates rows columns center d) (witness d)
  have hconst :
      ratSum (supportCandidates rows columns center d) (law.probability ∘ witness d) ≤
        ratSum (supportCandidates rows columns center d) (fun _ => bound d) :=
    ratSum_mono (fun P _ => hsingle P)
  rw [ratSum_const] at hconst
  have hsize := length_supportCandidates_le rows columns center d B hB
  have hsize' : ((supportCandidates rows columns center d).length : Rat) ≤
      ((1 + B : Nat) : Rat) ^ (2 * d) := by exact_mod_cast hsize
  exact Rat.le_trans hsum (Rat.le_trans hconst (Rat.mul_le_mul_of_nonneg_right hsize' (h0 d)))

private theorem geometricSum_le (n : Nat) (β : Rat) (hβ : 0 ≤ β) (hsmall : β < 1) :
    ratSum (positiveSizes n) (fun d => β ^ d) ≤ β / (1 - β) := by
  have hden : 0 < 1 - β := by grind
  have hconst : β + (β / (1 - β)) * β = β / (1 - β) := by
    have hc : (β / (1 - β)) * (1 - β) = β := Rat.div_mul_cancel (Rat.ne_of_gt hden)
    grind
  induction n with
  | zero =>
    change 0 ≤ β / (1 - β)
    exact Rational.div_nonneg hβ hden
  | succ n ih =>
    change β ^ (1 : Nat) + ratSum ((positiveSizes n).map (· + 1)) (fun d => β ^ d) ≤ _
    have hmul :
        ratSum ((positiveSizes n).map (· + 1)) (fun d => β ^ d) =
          ratSum (positiveSizes n) (fun d => β ^ d) * β := by
      unfold ratSum
      rw [List.map_map]
      change ((positiveSizes n).map (fun d => β ^ (d + 1))).sum = _
      simp only [Rat.pow_succ, Rational.sum_mul]
    rw [Rat.pow_one, hmul, ← hconst]
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right ih hβ)

private theorem mul_powers (a b : Rat) (d : Nat) :
    a ^ (2 * d) * b ^ d = (a ^ (2 : Nat) * b) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, show 2 * d + 2 = 2 * d + 1 + 1 by omega,
      Rat.pow_succ a (2 * d + 1), Rat.pow_succ a (2 * d), Rat.pow_succ b d,
      Rat.pow_succ (a ^ (2 : Nat) * b) d, ← ih, Rat.pow_succ a 1, Rat.pow_one]
    grind

/-- The expected marked count is bounded by the geometric series associated
with the per-family probability estimate `η ^ d`. -/
theorem expected_marked_le_geometric {Ω : Type} (law : FiniteLaw Ω)
    (rows : C → List R) (columns : List C) (near : Ω → C → Prop) (ξ : Rat)
    (B : Nat) (hB : ∀ c, (columnNeighbors rows columns c).length ≤ B)
    (η : Rat) (hη : 0 ≤ η)
    (hβ : ((1 + B : Nat) : Rat) ^ (2 : Nat) * η < 1)
    (hsmall : ∀ S : List C, S.Nodup → S ⊆ columns → ConnectedColumns rows S →
      ((neighbors rows S).length : Rat) < (1 - ξ) * (S.length : Rat) →
      law.probability (fun o => ∀ c ∈ S, near o c) ≤ η ^ S.length) :
    let β := ((1 + B : Nat) : Rat) ^ (2 : Nat) * η
    law.expectation (fun o => ((markedColumns rows columns (near o) ξ).length : Rat)) ≤
      (columns.length : Rat) * (β / (1 - β)) := by
  classical
  let β := ((1 + B : Nat) : Rat) ^ (2 : Nat) * η
  have hβ0 : 0 ≤ β := Rat.mul_nonneg
    (Rat.pow_nonneg (by exact_mod_cast Nat.zero_le (1 + B))) hη
  have hterm (c : C) : law.probability (fun o => Marked rows columns (near o) ξ c) ≤ β / (1 - β) := by
    have h := probability_marked_le_sum law rows columns near ξ c B hB (fun d => η ^ d)
      (fun _ => Rat.pow_nonneg hη) hsmall
    simp only [mul_powers] at h
    exact Rat.le_trans h (geometricSum_le columns.length β hβ0 hβ)
  have hcount (o : Ω) : ((markedColumns rows columns (near o) ξ).length : Rat) =
      ratSum columns (fun c => if Marked rows columns (near o) ξ c then 1 else 0) := by
    rw [ratSum_indicator, Rat.mul_one]
    rfl
  have heq :
      law.expectation (fun o => ((markedColumns rows columns (near o) ξ).length : Rat)) =
        ratSum columns (fun c => law.probability (fun o => Marked rows columns (near o) ξ c)) := by
    rw [show (fun o => ((markedColumns rows columns (near o) ξ).length : Rat)) =
      (fun o => ratSum columns (fun c => if Marked rows columns (near o) ξ c then 1 else 0))
        from funext hcount, law.expectation_sum]
    simp only [law.expectation_indicator, Rat.one_mul]
  change _ ≤ (columns.length : Rat) * (β / (1 - β))
  rw [heq, ← ratSum_const]
  exact ratSum_mono (fun c _ => hterm c)

/-- The required per-family decay depends only on the column degree bound
and the target marked proportion, independent of the number of columns. -/
theorem exists_rate_for_expected_marked (B : Nat) {ω : Rat} (hω : 0 < ω) :
    ∃ η : Rat, 0 < η ∧
      let β := ((1 + B : Nat) : Rat) ^ (2 : Nat) * η
      β < 1 ∧ β / (1 - β) ≤ ω := by
  let A := ((1 + B : Nat) : Rat) ^ (2 : Nat)
  let β := ω / (1 + ω)
  have hA : 0 < A := Rat.pow_pos (by exact_mod_cast (show 0 < 1 + B by omega))
  have hden : 0 < 1 + ω := by grind
  have hβ : 0 < β := (Rat.lt_div_iff hden).mpr (by grind)
  have hβ1 : β < 1 := (Rat.div_lt_iff hden).mpr (by grind)
  let η := β / A
  have hη : 0 < η := (Rat.lt_div_iff hA).mpr (by grind)
  refine ⟨η, hη, ?_⟩
  change A * η < 1 ∧ A * η / (1 - A * η) ≤ ω
  have heq : A * η = β := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hA)
  rw [heq]
  refine ⟨hβ1, ?_⟩
  apply (Rational.div_le_iff (by grind : 0 < 1 - β)).mpr
  have hc : β * (1 + ω) = ω := Rat.div_mul_cancel (Rat.ne_of_gt hden)
  grind

theorem exists_expected_marked_bound {Ω : Type} (law : FiniteLaw Ω)
    (rows : C → List R) (columns : List C) (near : Ω → C → Prop) (ξ : Rat)
    (B : Nat) (hB : ∀ c, (columnNeighbors rows columns c).length ≤ B)
    {ω : Rat} (hω : 0 < ω) :
    ∃ η : Rat, 0 < η ∧
      ((∀ S : List C, S.Nodup → S ⊆ columns → ConnectedColumns rows S →
        ((neighbors rows S).length : Rat) < (1 - ξ) * (S.length : Rat) →
        law.probability (fun o => ∀ c ∈ S, near o c) ≤ η ^ S.length) →
      law.expectation (fun o => ((markedColumns rows columns (near o) ξ).length : Rat)) ≤
        ω * (columns.length : Rat)) := by
  obtain ⟨η, hη, hβ, hfrac⟩ := exists_rate_for_expected_marked B hω
  refine ⟨η, hη, ?_⟩
  intro hsmall
  apply Rat.le_trans (expected_marked_le_geometric law rows columns near ξ B hB η
    (Rat.le_of_lt hη) hβ hsmall)
  rw [Rat.mul_comm ω]
  exact Rat.mul_le_mul_of_nonneg_left hfrac (by exact_mod_cast Nat.zero_le columns.length)

end Columns

end AlonKim.WalkCounting
