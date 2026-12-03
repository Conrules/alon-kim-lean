import Lean
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Rat.Lemmas

namespace AlonKim

/-- Edge occurrences are indexed by the type `E` even when their supports coincide. -/
def intersects (support : E → V → Prop) (e f : E) : Prop :=
  ∃ v, support e v ∧ support f v

/-- Distinct intersecting edge occurrences must have different colours. -/
def properColoring (support : E → V → Prop) (colour : E → C) : Prop :=
  ∀ ⦃e f⦄, e ≠ f → intersects support e f → colour e ≠ colour f

namespace Transfer

/-- The data remaining after every original edge has been assigned to a sample in
    Section 6. The Boolean decisions in the paper specify the predicates
    `selected` and `edgePart`. Labels identify parts, so disjointness of selected
    parts also applies to distinct labels for identical underlying vertex sets. -/
structure AuxiliarySystem (E V B : Type) (s : Nat) where
  support : E → V → Prop
  edgePart : E → B → Prop
  partSupport : B → V → Prop
  group : E → Fin s
  selected : Fin s → B → Prop
  support_iff : ∀ e v, support e v ↔ ∃ a, edgePart e a ∧ partSupport a v
  part_nonempty : ∀ e a, edgePart e a → ∃ v, partSupport a v
  used_part_selected : ∀ e a, edgePart e a → selected (group e) a
  selected_disjoint : ∀ j ⦃a b⦄, a ≠ b → selected j a → selected j b →
    ¬ intersects partSupport a b

namespace AuxiliarySystem

variable {E V B : Type} {s : Nat}

/-- The label-preserving bijection is the identity on this subtype of edge labels. -/
def family (A : AuxiliarySystem E V B s) (j : Fin s) : Type :=
  { e : E // A.group e = j }

/-- An auxiliary vertex is a selected part of the sample. -/
def samplePart (A : AuxiliarySystem E V B s) (j : Fin s) : Type :=
  { a : B // A.selected j a }

def sampleSupport (A : AuxiliarySystem E V B s) (j : Fin s)
    (e : A.family j) (a : A.samplePart j) : Prop :=
  A.edgePart e.val a.val

/-- Section 6: the original and auxiliary edge occurrences in a family have the
    same intersection relation, giving (B2) of Lemma 1.2 and its converse. -/
theorem sample_intersects_iff (A : AuxiliarySystem E V B s) (j : Fin s)
    (e f : A.family j) :
    intersects (A.sampleSupport j) e f ↔ intersects A.support e.val f.val := by
  constructor
  · rintro ⟨a, ha, hb⟩
    obtain ⟨v, hv⟩ := A.part_nonempty e.val a.val ha
    exact ⟨v, (A.support_iff e.val v).mpr ⟨a.val, ha, hv⟩,
      (A.support_iff f.val v).mpr ⟨a.val, hb, hv⟩⟩
  · rintro ⟨v, hvE, hvF⟩
    obtain ⟨a, ha, hav⟩ := (A.support_iff e.val v).mp hvE
    obtain ⟨b, hb, hbv⟩ := (A.support_iff f.val v).mp hvF
    have sa : A.selected j a := e.property ▸ A.used_part_selected e.val a ha
    have sb : A.selected j b := f.property ▸ A.used_part_selected f.val b hb
    have hab : a = b := by
      by_cases h : a = b
      · exact h
      · exact (A.selected_disjoint j h sa sb ⟨v, hav, hbv⟩).elim
    subst b
    exact ⟨⟨a, sa⟩, ha, hb⟩

/-- The rank bound in Section 6. Choose one original vertex per part. The chosen
    vertices lie in the original edge and are distinct by disjointness. -/
theorem sample_edge_size_le (A : AuxiliarySystem E V B s) (e : E) (parts : List B)
    (vertices : List V) (noDuplicate : parts.Nodup)
    (partInEdge : ∀ a ∈ parts, A.edgePart e a)
    (covers : ∀ v, A.support e v → v ∈ vertices) :
    parts.length ≤ vertices.length := by
  classical
  let vertex (a : B) (ha : A.edgePart e a) : V :=
    Classical.choose (A.part_nonempty e a ha)
  have hvertex (a : B) (ha : A.edgePart e a) : A.partSupport a (vertex a ha) :=
    Classical.choose_spec (A.part_nonempty e a ha)
  let representatives := parts.pmap vertex partInEdge
  have distinct : representatives.Nodup := by
    apply List.Pairwise.pmap noDuplicate partInEdge
    intro a ha b hb hab he
    exact A.selected_disjoint (A.group e) hab (A.used_part_selected e a ha)
      (A.used_part_selected e b hb) ⟨vertex a ha, hvertex a ha, he ▸ hvertex b hb⟩
  have included : representatives ⊆ vertices := by
    intro v hv
    rw [List.mem_pmap] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact covers _ ((A.support_iff e _).mpr
      ⟨a, partInEdge a ha, hvertex a (partInEdge a ha)⟩)
  simpa [representatives] using distinct.length_le_of_subset included

end AuxiliarySystem

/-- The exact total palette size for a finite list of auxiliary colourings. -/
def colorCount : {s : Nat} → (Fin s → Nat) → Nat
  | 0, _ => 0
  | s+1, q => q 0 + colorCount (fun j : Fin s => q j.succ)

theorem colorCount_eq_sum {s : Nat} (q : Fin s → Nat) :
    colorCount q = ((List.finRange s).map q).sum := by
  induction s with
  | zero => simp [colorCount]
  | succ s ih => simp [colorCount, List.finRange_succ, List.map_map, Function.comp_def, ih]

/-- Place the first palette at the start and shift the remaining palettes past it. -/
def packColor : {s : Nat} → (q : Fin s → Nat) →
    (Σ j : Fin s, Fin (q j)) → Fin (colorCount q)
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | s+1, q, ⟨j, c⟩ =>
      Fin.cases (motive := fun j => Fin (q j) → Fin (colorCount q))
        (fun c => Fin.castAdd (colorCount (fun j : Fin s => q j.succ)) c)
        (fun j c => Fin.natAdd (q 0) (packColor (fun j : Fin s => q j.succ) ⟨j, c⟩)) j c

theorem packColor_injective {s : Nat} (q : Fin s → Nat)
    (a b : Σ j : Fin s, Fin (q j)) (h : packColor q a = packColor q b) : a = b := by
  induction s with
  | zero => exact Fin.elim0 a.1
  | succ s ih =>
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    cases i using Fin.cases <;> cases j using Fin.cases
    · have hv := congrArg Fin.val h
      have hxy : x = y := Fin.ext hv
      exact congrArg (fun c : Fin (q 0) => (⟨0, c⟩ : Σ j : Fin (s + 1), Fin (q j))) hxy
    · have hv := congrArg Fin.val h
      change x.val = q 0 + _ at hv
      have hx := x.isLt
      omega
    · have hv := congrArg Fin.val h
      change q 0 + _ = y.val at hv
      have hy := y.isLt
      omega
    · have hv := congrArg Fin.val h
      have hp := Fin.ext (Nat.add_left_cancel hv)
      have he := ih (fun j => q j.succ) ⟨_, x⟩ ⟨_, y⟩ hp
      exact congrArg (fun c : Σ j : Fin s, Fin (q j.succ) =>
        (⟨c.1.succ, c.2⟩ : Σ j : Fin (s + 1), Fin (q j))) he

/-- If all samples admit at most `d` colours then the total is at most `s * d`. -/
theorem colorCount_le_mul {s : Nat} (q : Fin s → Nat) (d : Nat)
    (bound : ∀ j, q j ≤ d) : colorCount q ≤ s * d := by
  induction s with
  | zero => simp [colorCount]
  | succ s ih =>
    change q 0 + colorCount (fun j : Fin s => q j.succ) ≤ (s + 1) * d
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (s * d) d]
    exact Nat.add_le_add (bound 0) (ih (fun j => q j.succ) (fun j => bound j.succ))

private theorem colorCount_le_rat_mul {s : Nat} (q : Fin s → Nat) (d : Rat)
    (bound : ∀ j, ((q j : Nat) : Rat) ≤ d) :
    (colorCount q : Rat) ≤ (s : Rat) * d := by
  induction s with
  | zero => simp [colorCount]
  | succ s ih =>
    have htail := ih (fun j => q j.succ) (fun j => bound j.succ)
    have hzero := bound 0
    simp only [colorCount, Rat.natCast_add]
    change (q 0 : Rat) + (colorCount (fun j : Fin s => q j.succ) : Rat) ≤
      ((s : Rat) + 1) * d
    rw [Rat.add_mul, Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hzero)
      (by simpa [Rat.add_comm d] using (Rat.add_le_add_left (c := d)).mpr htail)

/-- The numerical budget at the end of Theorem 1.1 for rational parameters.
    The per-sample input is the bound supplied by Kahn's theorem in the paper. -/
theorem colorCount_lt_finalBudget {s : Nat} (q : Fin s → Nat) (D : Nat)
    (C ρ α ε : Rat) (hs : 0 < s) (hD : 0 < D)
    (margin : (1 + α) * (C + ρ) < C + ε)
    (bound : ∀ j, (q j : Rat) ≤ (1 + α) * ((C + ρ) * (D : Rat) / (s : Rat))) :
    (colorCount q : Rat) < (C + ε) * (D : Rat) := by
  have hsRat : (s : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hs)
  have hbound := colorCount_le_rat_mul q _ bound
  have cancel :
      (s : Rat) * ((1 + α) * ((C + ρ) * (D : Rat) / (s : Rat))) =
        ((1 + α) * (C + ρ)) * (D : Rat) := by
    rw [Rat.mul_comm (s : Rat), Rat.mul_assoc, Rat.div_mul_cancel hsRat, ← Rat.mul_assoc]
  rw [cancel] at hbound
  have hmargin := Rat.mul_lt_mul_of_pos_right margin (Rat.natCast_pos.mpr hD)
  exact Rat.not_le.mp (fun hreverse => (Rat.not_le.mpr hmargin) (Rat.le_trans hreverse hbound))

/-- The sample count used in Section 6, written using the integer square root. -/
def sampleCount (D P : Nat) : Nat := P * (D.sqrt / P)

/-- Section 6: `s ≤ √D`. -/
theorem sampleCount_sq_le (D P : Nat) : sampleCount D P * sampleCount D P ≤ D := by
  have h : sampleCount D P ≤ D.sqrt := Nat.mul_div_le D.sqrt P
  exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le D)

/-- Section 6: `√D / 2 ≤ s` for sufficiently large `D`. -/
theorem le_double_sampleCount_sq (D P : Nat) (hP : 0 < P)
    (hD : P * P ≤ D) :
    D ≤ (2 * sampleCount D P) * (2 * sampleCount D P) := by
  have hlarge : P ≤ D.sqrt := by
    by_cases h : P ≤ D.sqrt
    · exact h
    · have hsucc : D.sqrt + 1 ≤ P := by omega
      have hproduct := Nat.mul_le_mul hsucc hsucc
      have hstrict : D < (D.sqrt + 1) * (D.sqrt + 1) := Nat.lt_succ_sqrt D
      omega
  have hs : P ≤ sampleCount D P := by
    have hdiv : 1 ≤ D.sqrt / P := (Nat.le_div_iff_mul_le hP).mpr (by simpa using hlarge)
    simpa [sampleCount] using Nat.mul_le_mul_left P hdiv
  have hmod := Nat.mod_lt D.sqrt hP
  have hadd : D.sqrt % P + sampleCount D P = D.sqrt := Nat.mod_add_div D.sqrt P
  have hhalf : D.sqrt + 1 ≤ 2 * sampleCount D P := by omega
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt D) (Nat.mul_le_mul hhalf hhalf))

section

variable {E V : Type} {s : Nat}
variable (group : E → Fin s) (q : Fin s → Nat)
variable (colour : ∀ j, { e : E // group e = j } → Fin (q j))

/-- Combine colourings on the fibres of the assignment map. -/
def mergedColor (e : E) : Fin (colorCount q) :=
  packColor q ⟨group e, colour (group e) ⟨e, rfl⟩⟩

private theorem colour_val_at (e : E) (j : Fin s) (hj : group e = j) :
    (colour (group e) ⟨e, rfl⟩).val = (colour j ⟨e, hj⟩).val := by
  subst j
  rfl

/-- The last step of Theorem 1.1: within each fibre use conflict preservation,
    and between fibres use distinct palettes. This states the direction of (B2)
    needed in the paper, so it also applies to externally supplied auxiliary graphs. -/
theorem mergedColor_proper (support : E → V → Prop) {W : Fin s → Type}
    (auxSupport : ∀ j, { e : E // group e = j } → W j → Prop)
    (preserves : ∀ j (e f : {e : E // group e = j}),
      e ≠ f → intersects support e.val f.val → intersects (auxSupport j) e f)
    (localProper : ∀ j, properColoring (auxSupport j) (colour j)) :
    properColoring support (mergedColor group q colour) := by
  intro e f hef hint hpacked
  have hpair := packColor_injective q _ _ hpacked
  have hj : group e = group f := congrArg Sigma.fst hpair
  let e' : { e' : E // group e' = group e } := ⟨e, rfl⟩
  let f' : { e' : E // group e' = group e } := ⟨f, hj.symm⟩
  have hef' : e' ≠ f' := fun h => hef (congrArg Subtype.val h)
  have hint' := preserves (group e) e' f' hef' hint
  have hc : (colour (group e) e').val = (colour (group f) ⟨f, rfl⟩).val :=
    congrArg (fun c : Σ j : Fin s, Fin (q j) => c.2.val) hpair
  have hc' : colour (group e) e' = colour (group e) f' :=
    Fin.ext (hc.trans (colour_val_at group q colour f (group e) hj.symm))
  exact localProper (group e) hef' hint' hc'

end

/-- Specialize the palette composition to the selected auxiliary parts of Section 6. -/
theorem AuxiliarySystem.merge {E V B : Type} {s : Nat} (A : AuxiliarySystem E V B s)
    (q : Fin s → Nat) (colour : ∀ j, A.family j → Fin (q j))
    (localProper : ∀ j, properColoring (A.sampleSupport j) (colour j)) :
    properColoring A.support (mergedColor A.group q colour) :=
  mergedColor_proper A.group q colour A.support A.sampleSupport
    (fun j e f _ h => (A.sample_intersects_iff j e f).mpr h) localProper

end Transfer
end AlonKim
