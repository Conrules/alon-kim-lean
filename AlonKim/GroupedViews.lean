import AlonKim.SamplingLocalReads

/-!
# Restricting local views and combining grouped decisions

A group identifier is part of a member's local data. Restricting a view
to a group preserves its radius. Deleting a lower candidate in the
presence of a higher candidate takes one more step in the original view.
-/

namespace AlonKim.LocalSelection

variable {A Data : Type}

/-- Obtain a smaller view without making further queries. -/
def RadiusView.truncate : Nat → RadiusView A Data → RadiusView A Data
  | 0, .node data _ => .node data []
  | r + 1, .node data branches => .node data
      (branches.map (fun b => (b.1, b.2.truncate r)))

@[simp]
theorem RadiusView.truncate_rootData (r : Nat) (v : RadiusView A Data) :
    (v.truncate r).rootData = v.rootData := by
  cases r <;> cases v <;> rfl

theorem truncate_radiusView (items : List A) (adj : A → A → Prop) (data : A → Option Data)
    {r s : Nat} (h : r ≤ s) (a : A) :
    (radiusView items adj data s a).truncate r = radiusView items adj data r a := by
  induction r generalizing s a with
  | zero =>
    cases s with
    | zero => rfl
    | succ s => cases ha : data a <;> simp [radiusView, ha, RadiusView.truncate]
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      have h' : r ≤ s := Nat.le_of_succ_le_succ h
      cases ha : data a with
      | none => simp [radiusView, ha, RadiusView.truncate]
      | some d =>
        simp only [radiusView, ha, RadiusView.truncate, List.map_map]
        apply congrArg (RadiusView.node (some d))
        exact List.map_congr_left (fun b _ => congrArg (Prod.mk b) (ih h' b))

/-- Remove precisely those branches whose data fail the local group test. -/
def RadiusView.filterData (test : Data → Bool) : Nat → RadiusView A Data → RadiusView A Data
  | 0, .node data _ => .node (data.filter test) []
  | r + 1, .node data branches =>
    match data.filter test with
    | none => .node none []
    | some d => .node (some d) (branches.filterMap (fun b =>
      if (b.2.rootData.filter test).isSome then some (b.1, b.2.filterData test r) else none))

theorem filterData_radiusView (items : List A) (adj : A → A → Prop) (data : A → Option Data)
    (test : Data → Bool) (r : Nat) (a : A) :
    (radiusView items adj data r a).filterData test r =
      radiusView items adj (fun a => (data a).filter test) r a := by
  classical
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    cases hraw : data a with
    | none => simp [radiusView, hraw, RadiusView.filterData]
    | some d =>
      cases htest : test d with
      | false => simp [radiusView, hraw, htest, RadiusView.filterData, Option.filter]
      | true =>
        simp only [radiusView, hraw, RadiusView.filterData, Option.filter_some, htest,
          if_true, List.filterMap_map]
        apply congrArg (RadiusView.node (some d))
        unfold visibleNeighbours
        rw [List.filterMap_filter, ← List.filterMap_eq_map', List.filterMap_filter]
        apply congrArg (fun f => items.filterMap f)
        funext b
        by_cases hab : adj a b <;> cases hb : data b <;> simp_all [Option.filter]

/-- Recode the payloads without changing which members or edges are visible. -/
def RadiusView.mapData {Output : Type} (f : Data → Output) :
    Nat → RadiusView A Data → RadiusView A Output
  | 0, .node data _ => .node (data.map f) []
  | r + 1, .node data branches =>
    .node (data.map f) (branches.map (fun b => (b.1, b.2.mapData f r)))

theorem mapData_radiusView {Output : Type} (items : List A) (adj : A → A → Prop)
    (data : A → Option Data) (f : Data → Output) (r : Nat) (a : A) :
    (radiusView items adj data r a).mapData f r =
      radiusView items adj (fun a => (data a).map f) r a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    cases ha : data a with
    | none => simp [radiusView, RadiusView.mapData, ha]
    | some d =>
      simp only [radiusView, RadiusView.mapData, ha, Option.map_some, List.map_map]
      apply congrArg (RadiusView.node (some (f d)))
      have hN : visibleNeighbours items adj data a =
          visibleNeighbours items adj (fun a => (data a).map f) a := by
        unfold visibleNeighbours
        exact List.filter_congr fun b _ => by cases hb : data b <;> simp [hb]
      rw [hN]
      exact List.map_congr_left (fun b _ => congrArg (Prod.mk b) (ih b))

/-- A decoder for one radius-`r` candidate decision, including arbitrary
group-specific restriction inside the view. -/
def groupCandidate (group : Data → Option Int)
    (decode : Int → A → RadiusView A Data → Prop) (r : Nat) (a : A)
    (v : RadiusView A Data) : Prop :=
  ∃ j, v.rootData.bind group = some j ∧
    decode j a (v.filterData (fun d => decide (group d = some j)) r)

/-- Whether the group of the second view is strictly higher than that
of the first view. An absent or deleted member does not belong to a group. -/
def higherGroup (group : Data → Option Int) (v w : RadiusView A Data) : Prop :=
  ∃ j k, v.rootData.bind group = some j ∧ w.rootData.bind group = some k ∧ j < k

/-- A local decoder for the final merge. The neighbour test reads each
neighbour's candidate decision, prior to any deletions in this merge. -/
def combinedGroupCandidate (group : Data → Option Int)
    (decode : Int → A → RadiusView A Data → Prop) (r : Nat) (a : A)
    (v : RadiusView A Data) : Prop :=
  groupCandidate group decode r a (v.truncate r) ∧
    match v with
    | .node _ branches =>
      ∀ b ∈ branches, higherGroup group v b.2 → ¬ groupCandidate group decode r b.1 b.2

theorem combinedGroupCandidate_requires_root (group : Data → Option Int)
    (decode : Int → A → RadiusView A Data → Prop) (r : Nat) (a : A) (v : RadiusView A Data)
    (h : combinedGroupCandidate group decode r a v) : v.rootData ≠ none := by
  obtain ⟨j, hj, _⟩ := h.1
  intro hn
  simp [hn] at hj

/-- Merging matches the exact rule of Section 3.3, and the one extra
query traverses only retained conflict edges. -/
theorem combinedGroupCandidate_radiusView
    (items : List A) (adj : A → A → Prop) (data : A → Option Data)
    (group : Data → Option Int) (decode : Int → A → RadiusView A Data → Prop)
    (r : Nat) (a : A) :
    let candidate (b : A) := groupCandidate group decode r b (radiusView items adj data r b)
    combinedGroupCandidate group decode r a (radiusView items adj data (r + 1) a) ↔
      candidate a ∧ ¬ ∃ b ∈ items, adj a b ∧
        higherGroup group (radiusView items adj data r a) (radiusView items adj data r b) ∧
        candidate b := by
  dsimp only [combinedGroupCandidate]
  rw [truncate_radiusView items adj data (Nat.le_succ r) a]
  cases ha : data a with
  | none =>
    have hnone : ¬ groupCandidate group decode r a (radiusView items adj data r a) := by
      simp [groupCandidate, ha]
    simp [hnone]
  | some d =>
    rw [radiusView, ha]
    simp only [List.mem_map, higherGroup]
    simp only [radiusView_rootData, ha]
    constructor
    · intro ⟨ha', hb'⟩
      refine ⟨ha', fun ⟨b, hb, hab, hhigh, hcb⟩ => ?_⟩
      have hdata : data b ≠ none := by
        intro hnone
        obtain ⟨_, _, _, hk, _⟩ := hhigh
        simp [hnone] at hk
      have hMem := mem_visibleNeighbours.mpr ⟨hb, hab, hdata⟩
      have hhigh' : ∃ j k, (some d).bind group = some j ∧
          (radiusView items adj data r b).rootData.bind group = some k ∧ j < k := by
        simpa only [radiusView_rootData] using hhigh
      exact hb' (b, radiusView items adj data r b) ⟨b, hMem, rfl⟩ hhigh' hcb
    · intro ⟨ha', hNo⟩
      refine ⟨ha', fun pair hMem hHigh hBC => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hMem
      change ∃ j k, (some d).bind group = some j ∧
        (radiusView items adj data r b).rootData.bind group = some k ∧ j < k at hHigh
      exact hNo ⟨b, (mem_visibleNeighbours.mp hb).1, (mem_visibleNeighbours.mp hb).2.1,
        (by simpa only [radiusView_rootData] using hHigh), hBC⟩

end AlonKim.LocalSelection
