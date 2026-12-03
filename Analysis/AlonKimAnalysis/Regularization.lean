import AlonKimAnalysis.RealMain
import AlonKim.Partition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange

/-! Completing a simple uniform hypergraph to a regular one, using
copies and affine lines across the copies. -/

namespace AlonKim.Analysis

open AlonKim

noncomputable section

/-- Read the cardinality of a predicate on a finite type without choosing
an order of its elements. -/
def countWhere {I : Type} [Fintype I] (p : I → Prop) : Nat :=
  open Classical in (Finset.univ.filter p).card

private theorem countWhere_eq_card {I : Type} [Fintype I] (p : I → Prop)
    [Fintype {i // p i}] : countWhere p = Fintype.card {i // p i} := by
  classical
  let s : Finset I := Finset.univ.filter p
  have h : ∀ i, i ∈ s ↔ p i := by simp [s]
  change s.card = _
  exact (Fintype.card_ofFinset s h).symm.trans
    (@Fintype.card_congr _ _ (Fintype.ofFinset s h) _ (Equiv.refl _))

private theorem countWhere_equiv {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : I → Prop) (q : J → Prop) (h : ∀ i, p i ↔ q (e i)) :
    countWhere p = countWhere q := by
  classical
  rw [countWhere_eq_card, countWhere_eq_card]
  exact Fintype.card_congr (e.subtypeEquiv h)

private theorem countWhere_sum {I J : Type} [Fintype I] [Fintype J]
    (p : I ⊕ J → Prop) :
    countWhere p = countWhere (p ∘ Sum.inl) + countWhere (p ∘ Sum.inr) := by
  classical
  rw [countWhere_eq_card, countWhere_eq_card, countWhere_eq_card]
  let e : {a // p a} ≃ {i // (p ∘ Sum.inl) i} ⊕ {j // (p ∘ Sum.inr) j} :=
    { toFun := fun ⟨a, ha⟩ =>
        match a with
        | Sum.inl i => Sum.inl ⟨i, ha⟩
        | Sum.inr j => Sum.inr ⟨j, ha⟩
      invFun := fun
        | Sum.inl i => ⟨Sum.inl i.val, i.property⟩
        | Sum.inr j => ⟨Sum.inr j.val, j.property⟩
      left_inv := by rintro ⟨i | j, h⟩ <;> rfl
      right_inv := by rintro (i | j) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

private theorem countWhere_congr {I : Type} [Fintype I] {p q : I → Prop}
    (h : ∀ i, p i ↔ q i) : countWhere p = countWhere q :=
  countWhere_equiv (Equiv.refl I) p q h

private theorem countWhere_le_one {I : Type} [Fintype I] {p : I → Prop}
    (h : ∀ i j, p i → p j → i = j) : countWhere p ≤ 1 := by
  classical
  unfold countWhere
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private theorem nat_countP_finRange_eq {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun i => decide (p i)) = countWhere p := by
  classical
  rw [List.countP_eq_length_filter]
  symm
  unfold countWhere
  have hn := (List.nodup_finRange n).filter (fun i => decide (p i))
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp

private theorem degree_eq_countWhere {n : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) (v : V) : H.degree v = countWhere (fun e => v ∈ H.vertices e) :=
  nat_countP_finRange_eq _

private theorem codegree_eq_countWhere {n : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) (v w : V) :
    H.codegree v w = countWhere (fun e => v ∈ H.vertices e ∧ w ∈ H.vertices e) :=
  nat_countP_finRange_eq _

section Construction

variable {n k p D : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V)

/-- Only vertices used in an edge need to be completed. -/
abbrev UsedVertex := {v : V // v ∈ CodegreePartition.vertexUniverse H}

instance : Fintype (UsedVertex H) :=
  Fintype.ofFinset (CodegreePartition.vertexUniverse H).toFinset
    (fun _ => List.mem_toFinset)

abbrev Copy (k p : Nat) := Fin k × ZMod p
abbrev Vertex (k p : Nat) := Copy k p × UsedVertex H
abbrev OldLabel (k p : Nat) := Copy k p × Fin n
abbrev NewLabel (p D : Nat) := Σ v : UsedVertex H, Fin (D - H.degree v) × ZMod p
abbrev Label (k p D : Nat) := OldLabel (n := n) k p ⊕ NewLabel H p D

private def withUsedVertex (e : Fin n) (v : {v : V // v ∈ H.vertices e}) : UsedVertex H :=
  ⟨v, CodegreePartition.mem_vertexUniverse H v.property⟩

private def oldVertices (e : OldLabel (n := n) k p) : List (Vertex H k p) :=
  (H.vertices e.2).attach.map (fun v => (e.1, withUsedVertex H e.2 v))

private def newVertices (e : NewLabel H p D) : List (Vertex H k p) :=
  (List.finRange k).map (fun t => ((t, e.2.2 + (e.2.1.val : ZMod p) * (t.val : ZMod p)), e.1))

private theorem old_mem (u : Vertex H k p) (e : OldLabel (n := n) k p) :
    u ∈ oldVertices H e ↔ u.1 = e.1 ∧ u.2.val ∈ H.vertices e.2 := by
  classical
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, v.property⟩
  · rintro ⟨hu, hv⟩
    refine List.mem_map.mpr ⟨⟨u.2.val, hv⟩, by simp, ?_⟩
    exact Prod.ext hu.symm (Subtype.ext rfl)

private theorem new_mem (u : Vertex H k p) (e : NewLabel H p D) :
    u ∈ newVertices H (k := k) e ↔
      u.2 = e.1 ∧ u.1.2 = e.2.2 + (e.2.1.val : ZMod p) * (u.1.1.val : ZMod p) := by
  classical
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hu, hv⟩
    refine List.mem_map.mpr ⟨u.1.1, by simp, ?_⟩
    exact Prod.ext (Prod.ext rfl hv.symm) hu.symm

private def lists (e : Label H k p D) : List (Vertex H k p) :=
  e.elim (oldVertices H) (newVertices H)

variable [Fact p.Prime]

private def labelEquiv : Label H k p D ≃ Fin (Fintype.card (Label H k p D)) :=
  Fintype.equivFin _

/-- The regular extension; the natural edge indices reindex the old
copies and the new affine-line edges. -/
def regularExtension (hk : 0 < k) : MultiHypergraph (Fintype.card (Label H k p D)) (Vertex H k p)
    where
  vertices e := lists H ((labelEquiv H).symm e)
  nodup e := by
    cases h : (labelEquiv H).symm e with
    | inl e' =>
      change (oldVertices H e').Nodup
      apply ((H.nodup e'.2).attach).map
      intro a b hab
      exact Subtype.ext (congrArg (fun q : Vertex H k p => q.2.val) hab)
    | inr e' =>
      change (newVertices H (k := k) e').Nodup
      apply (List.nodup_finRange k).map
      intro a b hab
      exact congrArg (fun q : Vertex H k p => q.1.1) hab
  nonempty e := by
    cases h : (labelEquiv H).symm e with
    | inl e' =>
      simpa [lists, oldVertices] using H.nonempty e'.2
    | inr e' =>
      simp [lists, newVertices, hk.ne']

@[simp]
theorem extension_vertices (hk : 0 < k) (e : Label H k p D) :
    (regularExtension H hk).vertices (labelEquiv H e) = lists H e := by
  simp [regularExtension]

theorem extension_uniform (hk : 0 < k) (hu : H.Uniform k) :
    (regularExtension H (p := p) (D := D) hk).Uniform k := by
  intro e
  obtain ⟨s, rfl⟩ := (labelEquiv H).surjective e
  rw [extension_vertices]
  cases s with
  | inl e' => simpa [lists, oldVertices] using hu e'.2
  | inr e' => simp [lists, newVertices]

private theorem old_degree (u : Vertex H k p) :
    countWhere (fun e : OldLabel (n := n) k p => u ∈ oldVertices H e) = H.degree u.2.val := by
  classical
  rw [degree_eq_countWhere, countWhere_eq_card, countWhere_eq_card]
  apply Fintype.card_congr
  refine ⟨fun e => ⟨e.val.2, (old_mem H u e).mp e.property |>.2⟩,
    fun e => ⟨(u.1, e.val), (old_mem H u (u.1, e.val)).mpr ⟨rfl, e.property⟩⟩, ?_, ?_⟩
  · intro e
    exact Subtype.ext (Prod.ext ((old_mem H u e).mp e.property).1 rfl)
  · intro e
    rfl

private theorem new_degree (u : Vertex H k p) :
    countWhere (fun e : NewLabel H p D => u ∈ newVertices H e) = D - H.degree u.2.val := by
  classical
  have key : {e : NewLabel H p D // u ∈ newVertices H e} ≃ Fin (D - H.degree u.2.val) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      have he := (new_mem H u e.val).mp e.property
      exact Fin.cast (congrArg (fun v : UsedVertex H => D - H.degree v.val) he.1.symm) e.val.2.1
    · intro a
      let e : NewLabel H p D := ⟨u.2, a, u.1.2 - (a.val : ZMod p) * (u.1.1.val : ZMod p)⟩
      exact ⟨e, (new_mem H u e).mpr ⟨rfl, by dsimp [e]; ring⟩⟩
    · rintro ⟨⟨v, a, b⟩, he⟩
      obtain ⟨h, heq⟩ := (new_mem H u ⟨v, a, b⟩).mp he
      change u.2 = v at h
      subst v
      apply Subtype.ext
      have hval : u.1.2 - (a.val : ZMod p) * (u.1.1.val : ZMod p) = b := by
        simp only at heq
        rw [heq]
        ring
      simp [hval]
    · intro a
      rfl
  rw [countWhere_eq_card]
  exact (Fintype.card_congr key).trans (Fintype.card_fin _)

theorem extension_regular {D : Nat} (hk : 0 < k) (hd : H.DegreeLE D)
    (u : Vertex H k p) : (regularExtension H (D := D) hk).degree u = D := by
  rw [degree_eq_countWhere]
  have h := countWhere_equiv (labelEquiv H (k := k) (p := p) (D := D))
    (fun e => u ∈ lists H e) (fun e => u ∈ (regularExtension H hk).vertices e)
    (fun e => by rw [extension_vertices])
  rw [← h, countWhere_sum]
  change countWhere (fun e => u ∈ oldVertices H e) + countWhere (fun e => u ∈ newVertices H e) = _
  rw [old_degree, new_degree]
  exact Nat.add_sub_of_le (hd u.2.val)

private theorem castFin_injective {s : Nat} (hs : s ≤ p) :
    Function.Injective (fun i : Fin s => (i.val : ZMod p)) := by
  intro a b hab
  have ha := lt_of_lt_of_le a.isLt hs
  have hb := lt_of_lt_of_le b.isLt hs
  apply Fin.ext
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg ZMod.val hab

omit [Fact p.Prime] in
private theorem new_two_periods {u w : Vertex H k p} (huw : u ≠ w) (e : NewLabel H p D)
    (hu : u ∈ newVertices H e) (hw : w ∈ newVertices H e) : u.1.1 ≠ w.1.1 := by
  rcases (new_mem H u e).mp hu with ⟨h₁, h₂⟩
  rcases (new_mem H w e).mp hw with ⟨h₃, h₄⟩
  intro ht
  apply huw
  apply Prod.ext _ (h₁.trans h₃.symm)
  apply Prod.ext ht
  rw [h₂, h₄, ht]

private theorem new_unique_of_pair (hk : k ≤ p) (hD : D ≤ p) {u w : Vertex H k p} (huw : u ≠ w)
    (e f : NewLabel H p D)
    (heu : u ∈ newVertices H e) (hew : w ∈ newVertices H e)
    (hfu : u ∈ newVertices H f) (hfw : w ∈ newVertices H f) : e = f := by
  have ht := new_two_periods H huw e heu hew
  rcases e with ⟨v, a, b⟩
  rcases f with ⟨z, c, d⟩
  obtain ⟨hev, heu⟩ := (new_mem H u ⟨v, a, b⟩).mp heu
  obtain ⟨_, hew⟩ := (new_mem H w ⟨v, a, b⟩).mp hew
  obtain ⟨hfv, hfu⟩ := (new_mem H u ⟨z, c, d⟩).mp hfu
  obtain ⟨_, hfw⟩ := (new_mem H w ⟨z, c, d⟩).mp hfw
  have hvz : v = z := hev.symm.trans hfv
  subst z
  simp only at heu hew hfu hfw
  have htimes :
      ((a.val : ZMod p) - (c.val : ZMod p)) * ((u.1.1.val : ZMod p) - (w.1.1.val : ZMod p)) = 0 := by
    calc
      _ = ((b + (a.val : ZMod p) * (u.1.1.val : ZMod p)) -
            (d + (c.val : ZMod p) * (u.1.1.val : ZMod p))) -
          ((b + (a.val : ZMod p) * (w.1.1.val : ZMod p)) -
            (d + (c.val : ZMod p) * (w.1.1.val : ZMod p))) := by ring
      _ = 0 := by simp [← heu, ← hfu, ← hew, ← hfw]
  have htime :
      (u.1.1.val : ZMod p) - (w.1.1.val : ZMod p) ≠ 0 :=
    fun h => ht (castFin_injective hk (sub_eq_zero.mp h))
  have hac : a = c := castFin_injective ((Nat.sub_le D _).trans hD)
    (sub_eq_zero.mp ((mul_eq_zero.mp htimes).resolve_right htime))
  subst c
  have hbd : b = d := add_right_cancel (heu.symm.trans hfu)
  subst d
  rfl

private theorem countWhere_false {I : Type} [Fintype I] (p : I → Prop)
    (hp : ∀ i, ¬p i) : countWhere p = 0 := by
  classical
  have h : (Finset.univ.filter p : Finset I) = ∅ := by
    ext i
    simp [hp i]
  unfold countWhere
  rw [h, Finset.card_empty]

/-- Copies preserve original codegrees, and pairs between distinct copies
have co-degree at most one. -/
theorem extension_codegree (hk : 0 < k) (hkp : k ≤ p) (hD : D ≤ p) {u w : Vertex H k p}
    (huw : u ≠ w) :
    (regularExtension H (D := D) hk).codegree u w ≤
      if u.1 = w.1 then H.codegree u.2.val w.2.val else 1 := by
  rw [codegree_eq_countWhere]
  have hcode := countWhere_equiv (labelEquiv H (k := k) (p := p) (D := D))
    (fun e => u ∈ lists H e ∧ w ∈ lists H e)
    (fun e => u ∈ (regularExtension H hk).vertices e ∧ w ∈ (regularExtension H hk).vertices e)
    (fun e => by simp only [extension_vertices])
  rw [← hcode, countWhere_sum]
  change countWhere (fun e => u ∈ oldVertices H e ∧ w ∈ oldVertices H e) +
    countWhere (fun e => u ∈ newVertices H e ∧ w ∈ newVertices H e) ≤ _
  by_cases hs : u.1 = w.1
  · rw [if_pos hs]
    have hnew : countWhere (fun e : NewLabel H p D => u ∈ newVertices H e ∧ w ∈ newVertices H e) = 0 :=
      countWhere_false _ (fun e h => new_two_periods H huw e h.1 h.2 (congrArg Prod.fst hs))
    rw [hnew, add_zero, codegree_eq_countWhere]
    apply Eq.le
    classical
    rw [countWhere_eq_card, countWhere_eq_card]
    apply Fintype.card_congr
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨e, he, hf⟩
      exact ⟨e.2, (old_mem H u e).mp he |>.2, (old_mem H w e).mp hf |>.2⟩
    · rintro ⟨e, he, hf⟩
      exact ⟨(u.1, e), (old_mem H u _).mpr ⟨rfl, he⟩, (old_mem H w _).mpr ⟨hs.symm, hf⟩⟩
    · rintro ⟨e, he, _⟩
      exact Subtype.ext (Prod.ext ((old_mem H u e).mp he).1 rfl)
    · rintro ⟨e, he, hf⟩
      rfl
  · rw [if_neg hs]
    have hold : countWhere (fun e : OldLabel (n := n) k p => u ∈ oldVertices H e ∧ w ∈ oldVertices H e) = 0 :=
      countWhere_false _ (fun e h => hs (((old_mem H u e).mp h.1).1.trans
        ((old_mem H w e).mp h.2).1.symm))
    rw [hold, zero_add]
    exact countWhere_le_one (fun e f he hf => new_unique_of_pair H hkp hD huw e f he.1 he.2 hf.1 hf.2)

omit [Fact p.Prime] in
private theorem cannot_coincide_old_new (hk : 2 ≤ k) (e : OldLabel (n := n) k p) (f : NewLabel H p D)
    (heq : ∀ u, u ∈ oldVertices H e ↔ u ∈ newVertices H f) : False := by
  let t₀ : Fin k := ⟨0, by omega⟩
  let t₁ : Fin k := ⟨1, by omega⟩
  let newPoint (t : Fin k) : Vertex H k p :=
    ((t, f.2.2 + (f.2.1.val : ZMod p) * (t.val : ZMod p)), f.1)
  have h (t : Fin k) : t = e.1.1 := by
    have hin : newPoint t ∈ newVertices H f := (new_mem H _ f).mpr ⟨rfl, rfl⟩
    exact congrArg Prod.fst ((old_mem H _ e).mp ((heq _).mpr hin)).1
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val ((h t₀).trans (h t₁).symm)
  omega

theorem extension_noParallel (hk : 2 ≤ k) (hkp : k ≤ p) (hD : D ≤ p)
    (hs : H.NoParallel) : (regularExtension H (k := k) (p := p) (D := D) (by omega)).NoParallel := by
  classical
  intro i j h
  apply (labelEquiv H).symm.injective
  change ∀ u, u ∈ lists H ((labelEquiv H).symm i) ↔ u ∈ lists H ((labelEquiv H).symm j) at h
  generalize (labelEquiv H).symm i = e at h ⊢
  generalize (labelEquiv H).symm j = f at h ⊢
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      have heq (u : Vertex H k p) : u ∈ oldVertices H e ↔ u ∈ oldVertices H f := h u
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (H.nonempty e.2)
      let u : Vertex H k p := (e.1, ⟨v, CodegreePartition.mem_vertexUniverse H hv⟩)
      have hc := ((old_mem H u f).mp ((heq u).mp ((old_mem H u e).mpr ⟨rfl, hv⟩))).1
      have he : e.2 = f.2 := hs (fun v => by
        constructor
        · intro hv
          let u : Vertex H k p := (e.1, ⟨v, CodegreePartition.mem_vertexUniverse H hv⟩)
          exact (old_mem H u f).mp ((heq u).mp ((old_mem H u e).mpr ⟨rfl, hv⟩)) |>.2
        · intro hv
          let u : Vertex H k p := (f.1, ⟨v, CodegreePartition.mem_vertexUniverse H hv⟩)
          exact (old_mem H u e).mp ((heq u).mpr ((old_mem H u f).mpr ⟨rfl, hv⟩)) |>.2)
      exact congrArg Sum.inl (Prod.ext (show e.1 = f.1 from hc) he)
    | inr f => exact (cannot_coincide_old_new H hk e f h).elim
  | inr e =>
    cases f with
    | inl f => exact (cannot_coincide_old_new H hk f e (fun u => (h u).symm)).elim
    | inr f =>
      let t₀ : Fin k := ⟨0, by omega⟩
      let t₁ : Fin k := ⟨1, by omega⟩
      let newPoint (t : Fin k) : Vertex H k p :=
        ((t, e.2.2 + (e.2.1.val : ZMod p) * (t.val : ZMod p)), e.1)
      have hm (t : Fin k) : newPoint t ∈ newVertices H e := (new_mem H _ e).mpr ⟨rfl, rfl⟩
      have hneq : newPoint t₀ ≠ newPoint t₁ := by
        intro neq
        have h01 : (0 : Nat) = 1 := congrArg (fun x : Vertex H k p => x.1.1.val) neq
        omega
      exact congrArg Sum.inr (new_unique_of_pair H hkp hD hneq e f (hm _) (hm _)
        ((h (newPoint t₀)).mp (hm _)) ((h (newPoint t₁)).mp (hm _)))

/-- Inject the edges of the original graph into its distinguished copy. -/
def extension_edge (hk : 0 < k) : Fin n ↪ Fin (Fintype.card (Label H k p D)) where
  toFun e := labelEquiv H (Sum.inl ((⟨0, hk⟩, 0), e))
  inj' := fun _ _ h => congrArg Prod.snd (Sum.inl.inj ((labelEquiv H).injective h))

/-- The original used vertices have distinguished representatives. -/
def extension_vertex (hk : 0 < k) (v : UsedVertex H) : Vertex H k p :=
  ((⟨0, hk⟩, 0), v)

@[simp]
theorem extension_incidence (hk : 0 < k) (v : UsedVertex H) (e : Fin n) :
    extension_vertex H (p := p) hk v ∈
      (regularExtension H (p := p) (D := D) hk).vertices (extension_edge H hk e) ↔
      v.val ∈ H.vertices e := by
  change extension_vertex H hk v ∈
    (regularExtension H hk).vertices (labelEquiv H (Sum.inl ((⟨0, hk⟩, 0), e))) ↔ _
  rw [extension_vertices]
  exact (old_mem H _ _).trans (and_iff_right rfl)

theorem extension_coloring_restrict (hk : 0 < k) {q : Nat}
    (h : (regularExtension H (p := p) (D := D) hk).Colorable q) : H.Colorable q := by
  obtain ⟨color, hc⟩ := h
  let c : Copy k p := (⟨0, hk⟩, 0)
  let index (e : Fin n) : Fin (Fintype.card (Label H k p D)) := labelEquiv H (Sum.inl (c, e))
  refine ⟨color ∘ index, ?_⟩
  rintro e f hef ⟨v, he, hf⟩
  apply hc
  · intro h
    have hpair := Sum.inl.inj ((labelEquiv H).injective h)
    exact hef (congrArg Prod.snd hpair)
  · let u : Vertex H k p := (c, ⟨v, CodegreePartition.mem_vertexUniverse H he⟩)
    refine ⟨u, ?_, ?_⟩
    · change u ∈ (regularExtension H hk).vertices (labelEquiv H (Sum.inl (c, e)))
      rw [extension_vertices]
      exact (old_mem H u (c, e)).mpr ⟨rfl, he⟩
    · change u ∈ (regularExtension H hk).vertices (labelEquiv H (Sum.inl (c, f)))
      rw [extension_vertices]
      exact (old_mem H u (c, f)).mpr ⟨rfl, hf⟩

end Construction

/-- The ordinary edge-colouring conclusion on exactly regular simple
uniform hypergraphs. This is the regular case of Pippenger–Spencer. -/
def RegularUniformEdgeColoring (k : Nat) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ξ : ℝ, 0 < ξ ∧ ∃ D₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (G : MultiHypergraph n V) (D : Nat),
      D₀ ≤ D → G.Uniform k → G.NoParallel →
      (∀ v, G.degree v = D) → CodegreeLE G (ξ * (D : ℝ)) →
      ∃ q : Nat, (q : ℝ) ≤ (1 + α) * (D : ℝ) ∧ G.Colorable q

/-- Exactly regular ordinary edge-colouring suffices for the simple
uniform input in the manuscript. The extension is finite and it adds
at most one common edge to pairs of vertices in different copies. -/
theorem simpleUniformKahn_of_regularColoring {k : Nat} (hk : 2 ≤ k)
    (hRegular : RegularUniformEdgeColoring k) : SimpleUniformKahnReal k := by
  classical
  intro α hα
  obtain ⟨ξ, hξ, D₀, hRegular⟩ := hRegular α hα
  let cutoff := max 2 (max D₀ ⌈1 / ξ⌉₊)
  refine ⟨ξ / 2, by positivity, cutoff, ?_⟩
  intro n V inst H d hd hUniform hSimple hDeg hCo
  have hd₀ : 0 ≤ d := (Nat.cast_nonneg cutoff).trans hd
  let D := ⌊d⌋₊
  have hD : cutoff ≤ D := (Nat.le_floor_iff hd₀).mpr hd
  have hD₀ : D₀ ≤ D := (le_max_left D₀ _).trans ((le_max_right 2 _).trans hD)
  have hD₂ : 2 ≤ D := (le_max_left 2 _).trans hD
  have hDfloor : ((D : Nat) : ℝ) ≤ d := Nat.floor_le hd₀
  have hDceil : d < (D : ℝ) + 1 := Nat.lt_floor_add_one d
  have hDhalf : d / 2 ≤ (D : ℝ) := by
    have hcast : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD₂
    linarith
  have h1ξ : (1 : ℝ) ≤ ξ * (D : ℝ) := by
    have hceil : ⌈1 / ξ⌉₊ ≤ D := (le_max_right D₀ _).trans ((le_max_right 2 _).trans hD)
    have hdiv : (1 : ℝ) / ξ ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [mul_comm ξ]
    exact (div_le_iff₀ hξ).mp hdiv
  have hdegD : H.DegreeLE D := fun v => (Nat.le_floor_iff hd₀).mpr (hDeg v)
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (max k D)
  have : Fact p.Prime := ⟨hpPrime⟩
  have hkp : k ≤ p := (le_max_left _ _).trans hp
  have hDp : D ≤ p := (le_max_right _ _).trans hp
  let G := regularExtension H (p := p) (D := D) (show 0 < k by omega)
  have hG_co : CodegreeLE G (ξ * (D : ℝ)) := by
    intro u w huw
    have hpairs := extension_codegree H (p := p) (D := D) (by omega) hkp hDp huw
    by_cases hs : u.1 = w.1
    · have hne : u.2.val ≠ w.2.val := fun h => huw (Prod.ext hs (Subtype.ext h))
      rw [if_pos hs] at hpairs
      have hco_cast : (G.codegree u w : ℝ) ≤ H.codegree u.2.val w.2.val := by exact_mod_cast hpairs
      apply hco_cast.trans ((hCo hne).trans ?_)
      convert mul_le_mul_of_nonneg_left hDhalf hξ.le using 1
      ring
    · rw [if_neg hs] at hpairs
      have hco_cast : (G.codegree u w : ℝ) ≤ 1 := by exact_mod_cast hpairs
      exact hco_cast.trans h1ξ
  obtain ⟨q, hq, hCol⟩ := hRegular G D hD₀ (extension_uniform H (by omega) hUniform)
    (extension_noParallel H hk hkp hDp hSimple)
    (extension_regular H (by omega) hdegD) hG_co
  exact ⟨q, hq.trans (mul_le_mul_of_nonneg_left hDfloor (by positivity)),
    extension_coloring_restrict H (by omega) hCol⟩

end

end AlonKim.Analysis
