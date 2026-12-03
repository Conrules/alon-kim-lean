import AlonKim.Reduction
import AlonKim.PartWeights

/-! The deterministic part of Section 6, after samples and assignments have
been fixed. Every assigned original edge supplies one auxiliary edge label. -/

namespace AlonKim.Reduction

/-- The sampled part system, with duplicate-free finite lists of its parts. -/
structure SampleAssignment {n : Nat} {V B : Type} (H : MultiHypergraph n V) (s : Nat) where
  system : Transfer.AuxiliarySystem (Fin n) V B s
  parts : Fin n → List B
  parts_nodup : ∀ e, (parts e).Nodup
  part_iff : ∀ e a, system.edgePart e a ↔ a ∈ parts e
  support_iff : ∀ e v, system.support e v ↔ v ∈ H.vertices e

namespace SampleAssignment

variable {n s : Nat} {V B : Type} {H : MultiHypergraph n V}
variable (A : SampleAssignment (B := B) H s)

/-- Original edge labels assigned to the sample. -/
def fibre (j : Fin s) : List (Fin n) :=
  (List.finRange n).filter (fun e => decide (A.system.group e = j))

theorem mem_fibre (j : Fin s) (e : Fin n) : e ∈ A.fibre j ↔ A.system.group e = j := by
  simp [fibre, List.mem_finRange]

theorem fibre_nodup (j : Fin s) : (A.fibre j).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

/-- Recover the original edge from its position in this sample. -/
def originalLabel (j : Fin s) (i : Fin (A.fibre j).length) : A.system.family j :=
  ⟨(A.fibre j)[i.val], (A.mem_fibre j _).mp (List.getElem_mem i.isLt)⟩

/-- The map `φ_j` of Lemma 1.2. -/
def auxiliaryLabel (j : Fin s) (e : A.system.family j) : Fin (A.fibre j).length :=
  ⟨(A.fibre j).idxOf e.val, List.idxOf_lt_length_of_mem ((A.mem_fibre j e.val).mpr e.property)⟩

theorem original_auxiliaryLabel (j : Fin s) (e : A.system.family j) :
    A.originalLabel j (A.auxiliaryLabel j e) = e := by
  apply Subtype.ext
  exact List.getElem_idxOf (A.auxiliaryLabel j e).isLt

theorem auxiliary_originalLabel (j : Fin s) (i : Fin (A.fibre j).length) :
    A.auxiliaryLabel j (A.originalLabel j i) = i := by
  apply Fin.ext
  have hr := congrArg Subtype.val (A.original_auxiliaryLabel j (A.originalLabel j i))
  exact (List.getElem_inj (A.fibre_nodup j)).mp hr

instance [DecidableEq B] (j : Fin s) : DecidableEq (A.system.samplePart j) :=
  inferInstanceAs (DecidableEq { a : B // A.system.selected j a })

private def chosen (j : Fin s) (e : A.system.family j) (a : B) (ha : A.system.edgePart e.val a) :
    A.system.samplePart j :=
  ⟨a, e.property ▸ A.system.used_part_selected e.val a ha⟩

private def selectedParts (j : Fin s) (e : A.system.family j) : List (A.system.samplePart j) :=
  (A.parts e.val).pmap (A.chosen j e) (fun a ha => (A.part_iff e.val a).mpr ha)

theorem mem_selectedParts (j : Fin s) (e : A.system.family j) (a : A.system.samplePart j) :
    a ∈ A.selectedParts j e ↔ A.system.sampleSupport j e a := by
  simp only [selectedParts, List.mem_pmap]
  constructor
  · rintro ⟨b, hb, hba⟩
    have h : b = a.val := congrArg Subtype.val hba
    exact (A.part_iff e.val a.val).mpr (h ▸ hb)
  · intro ha
    exact ⟨a.val, (A.part_iff e.val a.val).mp ha, Subtype.ext rfl⟩

private theorem selectedParts_nodup (j : Fin s) (e : A.system.family j) :
    (A.selectedParts j e).Nodup := by
  apply List.Pairwise.pmap (A.parts_nodup e.val)
  intro a _ b _ hab h
  exact hab (congrArg Subtype.val h)

private theorem selectedParts_nonempty (j : Fin s) (e : A.system.family j) :
    A.selectedParts j e ≠ [] := by
  intro hempty
  have he : ∃ v, v ∈ H.vertices e.val :=
    List.exists_mem_of_ne_nil (H.vertices e.val) (H.nonempty e.val)
  obtain ⟨v, hv⟩ := he
  obtain ⟨a, ha, _⟩ := (A.system.support_iff e.val v).mp ((A.support_iff e.val v).mpr hv)
  have hmem : A.chosen j e a ha ∈ A.selectedParts j e :=
    (A.mem_selectedParts j e (A.chosen j e a ha)).mpr ha
  simp [hempty] at hmem

/-- Vertices are selected parts. Auxiliary edge positions retain their original
    occurrences through the inverse maps `originalLabel` and `auxiliaryLabel`. -/
def graph (j : Fin s) : MultiHypergraph (A.fibre j).length (A.system.samplePart j) where
  vertices i := A.selectedParts j (A.originalLabel j i)
  nodup i := A.selectedParts_nodup j (A.originalLabel j i)
  nonempty i := A.selectedParts_nonempty j (A.originalLabel j i)

theorem graph_rankLE {k : Nat} (hRank : H.RankLE k) (j : Fin s) : (A.graph j).RankLE k := by
  intro i
  change (A.selectedParts j (A.originalLabel j i)).length ≤ k
  rw [selectedParts, List.length_pmap]
  exact Nat.le_trans (A.system.sample_edge_size_le (A.originalLabel j i).val
    (A.parts _) (H.vertices _) (A.parts_nodup _) (fun a => (A.part_iff _ a).mpr)
    (fun v => (A.support_iff _ v).mp)) (hRank _)

theorem label_intersects_iff (j : Fin s) (e f : A.system.family j) :
    (A.graph j).Intersects (A.auxiliaryLabel j e) (A.auxiliaryLabel j f) ↔
      H.Intersects e.val f.val := by
  have hanalog : (A.graph j).Intersects (A.auxiliaryLabel j e) (A.auxiliaryLabel j f) ↔
      intersects (A.system.sampleSupport j) e f := by
    simp only [MultiHypergraph.Intersects, graph, original_auxiliaryLabel, mem_selectedParts, intersects]
  rw [hanalog, A.system.sample_intersects_iff j]
  simp only [intersects, MultiHypergraph.Intersects, A.support_iff]

/-- Assemble the data of Lemma 1.2 once the sample bounds are proved. -/
def toAuxiliaryFamily [DecidableEq B] {k : Nat} (rank : H.RankLE k) : AuxiliaryFamily H k s where
  group := A.system.group
  Vertex := A.system.samplePart
  decEq _ := inferInstance
  count j := (A.fibre j).length
  graph := A.graph
  rankLE := A.graph_rankLE rank
  edge j e := A.auxiliaryLabel j e
  injective j e f h := by
    rw [← A.original_auxiliaryLabel j e, ← A.original_auxiliaryLabel j f, h]
  surjective j i := ⟨A.originalLabel j i, A.auxiliary_originalLabel j i⟩
  preserves j e f _ h := (A.label_intersects_iff j e f).mpr h

private theorem countP_finRange_getElem {α : Type} (xs : List α) (p : α → Bool) :
    (List.finRange xs.length).countP (fun i => p xs[i.val]) = xs.countP p := by
  have hmap : (List.finRange xs.length).map (fun i => xs[i.val]) = xs := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  calc
    _ = ((List.finRange xs.length).map (fun i => xs[i.val])).countP p :=
      List.countP_map.symm
    _ = _ := by rw [hmap]

/-- Degree counts the assigned original edge occurrences containing this part. -/
theorem graph_degree [DecidableEq B] (j : Fin s) (a : A.system.samplePart j) :
    (A.graph j).degree a = (A.fibre j).countP (fun e => decide (a.val ∈ A.parts e)) := by
  rw [MultiHypergraph.degree]
  conv => rhs; rw [← countP_finRange_getElem]
  apply List.countP_congr
  intro i _
  simp only [decide_eq_true_eq]
  exact (A.mem_selectedParts j (A.originalLabel j i) a).trans (A.part_iff _ _)

/-- Codegree counts the assigned original edge occurrences containing both parts. -/
theorem graph_codegree [DecidableEq B] (j : Fin s) (a b : A.system.samplePart j) :
    (A.graph j).codegree a b =
      (A.fibre j).countP (fun e => decide (a.val ∈ A.parts e ∧ b.val ∈ A.parts e)) := by
  rw [MultiHypergraph.codegree]
  conv => rhs; rw [← countP_finRange_getElem]
  apply List.countP_congr
  intro i _
  simp only [decide_eq_true_eq]
  exact and_congr
    ((A.mem_selectedParts j (A.originalLabel j i) a).trans (A.part_iff _ _))
    ((A.mem_selectedParts j (A.originalLabel j i) b).trans (A.part_iff _ _))

/-- The remaining degree and codegree bounds can be expressed directly as bounds
    on the original edge labels assigned to each sample. -/
theorem auxiliaryFamily_of_counts [DecidableEq B] {k : Nat} (rank : H.RankLE k)
    (d c : Rat)
    (hdegree : ∀ j (a : A.system.samplePart j),
      ((A.fibre j).countP (fun e => decide (a.val ∈ A.parts e)) : Rat) ≤ d)
    (hcodegree : ∀ j (a b : A.system.samplePart j), a ≠ b →
      ((A.fibre j).countP (fun e => decide (a.val ∈ A.parts e ∧ b.val ∈ A.parts e)) : Rat) ≤ c) :
    ∃ X : AuxiliaryFamily H k s,
      ∀ j, (@DegreeRatLE (X.count j) (X.Vertex j) (X.decEq j) (X.graph j) d) ∧
        @CodegreeRatLE (X.count j) (X.Vertex j) (X.decEq j) (X.graph j) c := by
  refine ⟨A.toAuxiliaryFamily rank, fun j => ?_⟩
  change DegreeRatLE (A.graph j) d ∧ CodegreeRatLE (A.graph j) c
  constructor
  · intro a
    unfold DegreeRatLE at *
    rw [A.graph_degree]
    exact hdegree j a
  · intro a b hab
    unfold CodegreeRatLE at *
    rw [A.graph_codegree]
    exact hcodegree j a b hab

end SampleAssignment
end AlonKim.Reduction

namespace AlonKim.EdgeParts

variable {n m s : Nat} {V : Type} {H : MultiHypergraph n V}
variable (P : EdgeParts H m)

/-- Feed the actual blocks from Section 4 into the Section 6 construction.
    The final matching and the assignment to a sample containing every part
    of the edge are the data supplied by Sections 5–6. -/
def toSampleAssignment (group : Fin n → Fin s) (selected : Fin s → Fin m → Prop)
    (assigned : ∀ e a, P.uses e a = true → selected (group e) a)
    (disjoint : ∀ j ⦃a b⦄, a ≠ b → selected j a → selected j b →
      ¬ intersects (fun c v => v ∈ P.vertices c) a b) :
    Reduction.SampleAssignment (B := Fin m) H s where
  system := {
    support := fun e v => v ∈ H.vertices e
    edgePart := fun e a => P.uses e a = true
    partSupport := fun a v => v ∈ P.vertices a
    group := group
    selected := selected
    support_iff := fun _ _ => ⟨P.cover, fun ⟨_, ha, hv⟩ => P.contained ha hv⟩
    part_nonempty := fun _ a _ => List.exists_mem_of_ne_nil _ (P.nonempty a)
    used_part_selected := assigned
    selected_disjoint := disjoint
  }
  parts e := (List.finRange m).filter (P.uses e)
  parts_nodup _ := List.filter_sublist.nodup (List.nodup_finRange m)
  part_iff e a := by simp [List.mem_finRange]
  support_iff _ _ := Iff.rfl

variable [DecidableEq V]

/-- A degree event can only use choices of original edges through one fixed
    vertex of its part. The same bound applies to each codegree event. -/
theorem multiplicity_le_maxDegree (a : Fin m) (D : Nat) (hD : H.DegreeLE D) :
    P.multiplicity a ≤ D := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (P.nonempty a)
  apply Nat.le_trans _ (hD v)
  unfold multiplicity MultiHypergraph.degree
  apply List.countP_mono_left
  intro e _ he
  exact decide_eq_true (P.contained he hv)

theorem jointMultiplicity_le_maxDegree (a b : Fin m) (D : Nat) (hD : H.DegreeLE D) :
    P.jointMultiplicity a b ≤ D := by
  apply Nat.le_trans _ (P.multiplicity_le_maxDegree a D hD)
  unfold jointMultiplicity multiplicity
  apply List.countP_mono_left
  intro e _ he
  cases ha : P.uses e a <;> simp_all

end AlonKim.EdgeParts
