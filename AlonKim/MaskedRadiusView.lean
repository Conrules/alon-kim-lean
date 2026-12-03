import AlonKim.MaskedProduct
import AlonKim.SamplingLocalReads

/-! Restriction of retained conflict views to a fixed set of part labels. -/

namespace AlonKim.MaskedProduct

open LocalSelection

variable {n : Nat} {V Data : Type}

def Mask.trimView (S : Mask n) : Nat → RadiusView (Fin n) Data → RadiusView (Fin S.count) Data
  | 0, .node data _ => .node data []
  | R+1, .node data branches => .node data (branches.filterMap (fun branch =>
      (S.project branch.1).map (fun a => (a, S.trimView R branch.2))))

@[simp] theorem Mask.trimView_root (S : Mask n) (R : Nat) (view : RadiusView (Fin n) Data) :
    (S.trimView R view).rootData = view.rootData := by
  cases R <;> cases view <;> rfl

theorem Mask.trimView_radiusView (S : Mask n) (adj : Fin n → Fin n → Prop)
    (data : Fin n → Option Data) (R : Nat) (a : Fin S.count) :
    S.trimView R (radiusView (List.finRange n) adj data R (S.embed a)) =
      radiusView (List.finRange S.count) (fun b c => adj (S.embed b) (S.embed c))
        (data ∘ S.embed) R a := by
  classical
  induction R generalizing a with
  | zero => rfl
  | succ R ih =>
    cases hd : data (S.embed a) with
    | none =>
      simp only [radiusView, Function.comp_apply, hd, trimView, List.filterMap_nil]
    | some d =>
      simp only [radiusView, Function.comp_apply, hd, trimView, List.filterMap_map]
      apply congrArg (RadiusView.node (some d))
      unfold visibleNeighbours
      rw [List.filterMap_filter]
      let keptBranch (b : Fin S.count) : Option (Fin S.count × RadiusView (Fin S.count) Data) :=
        if adj (S.embed a) (S.embed b) ∧ data (S.embed b) ≠ none then
          some (b, radiusView (List.finRange S.count) (fun b c => adj (S.embed b) (S.embed c)) (data ∘ S.embed) R b)
        else none
      have hx := S.filterMap_project keptBranch
      have hf : (fun z =>
        if decide (adj (S.embed a) z ∧ data z ≠ none) = true then
          (S.project z).map (fun b => (b, S.trimView R (radiusView (List.finRange n) adj data R z)))
        else none) = fun z => (S.project z).bind keptBranch := by
        funext z
        cases hz : S.project z with
        | none => simp
        | some b =>
          have he := S.embed_of_project hz
          subst z
          simp [keptBranch, ih]
      simp only [Function.comp_apply]
      rw [hf, hx]
      rw [← List.filterMap_eq_map', List.filterMap_filter]
      apply congrArg (fun f => (List.finRange S.count).filterMap f)
      funext b
      unfold keptBranch
      by_cases hb : adj (S.embed a) (S.embed b) ∧ data (S.embed b) ≠ none <;>
        simp [hb]

private theorem sumMap_filter_nat (items : List A) (test : A → Bool) (f : A → Nat) :
    ((items.filter test).map f).sum = (items.map (fun a => if test a then f a else 0)).sum := by
  induction items with
  | nil => rfl
  | cons a items ih =>
    cases h : test a <;> simp [h, ih]

private theorem sumMap_mono_nat (items : List A) (f g : A → Nat)
    (h : ∀ a ∈ items, f a ≤ g a) : (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => exact Nat.le_refl 0
  | cons a items ih =>
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- The small-instance capped vertex loads are only smaller when small
marks stay below the corresponding full-instance marks. -/
theorem Mask.vertexMarks_le (S : Mask n) (support : Fin n → List V)
    (marks : Fin n → Nat) (small : Fin S.count → Nat)
    (h : ∀ i, small i ≤ marks (S.embed i)) (v : V) :
    vertexMarks (List.finRange S.count) (support ∘ S.embed) small v ≤
      vertexMarks (List.finRange n) support marks v := by
  classical
  unfold vertexMarks
  apply Nat.le_trans (sumMap_mono_nat _ _ (fun i => if v ∈ support (S.embed i) then marks (S.embed i) else 0) ?_)
  · change ((List.finRange S.count).map ((fun i => if v ∈ support i then marks i else 0) ∘ S.embed)).sum ≤ _
    rw [← List.map_map, S.map_embed_finRange, sumMap_filter_nat]
    apply sumMap_mono_nat
    intro i _
    cases hi : S.test i <;> simp
  · intro a _
    change (if v ∈ support (S.embed a) then small a else 0) ≤
      (if v ∈ support (S.embed a) then marks (S.embed a) else 0)
    by_cases ha : v ∈ support (S.embed a) <;> simp [ha, h]

theorem Mask.vertexMarks_eq (S : Mask n) (support : Fin n → List V)
    (marks : Fin n → Nat) (small : Fin S.count → Nat)
    (h : ∀ i, small i = marks (S.embed i))
    (hZero : ∀ i, S.test i = false → marks i = 0) (v : V) :
    vertexMarks (List.finRange S.count) (support ∘ S.embed) small v =
      vertexMarks (List.finRange n) support marks v := by
  classical
  unfold vertexMarks
  have hfun : (fun i => if v ∈ (support ∘ S.embed) i then small i else 0) =
      (fun i => if v ∈ support i then marks i else 0) ∘ S.embed := by
    funext a
    change (if v ∈ support (S.embed a) then small a else 0) =
      (if v ∈ support (S.embed a) then marks (S.embed a) else 0)
    rw [h]
  rw [hfun, ← List.map_map, S.map_embed_finRange, sumMap_filter_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases ha : S.test a <;> by_cases hv : v ∈ support a <;> simp [ha, hv, hZero]

open Classical in
/-- The small-instance weights still have vertex load at most one. -/
theorem Mask.ratSum_load_le [DecidableEq V] (S : Mask n) (support : Fin n → List V)
    (w : Fin n → Rat) (hw : ∀ i, 0 ≤ w i) (v : V) :
    ratSum (List.finRange S.count) (fun i => if v ∈ (support ∘ S.embed) i then w (S.embed i) else 0) ≤
      ratSum (List.finRange n) (fun i => if v ∈ support i then w i else 0) := by
  have h : (fun i => if v ∈ (support ∘ S.embed) i then w (S.embed i) else 0) =
      (fun i => if v ∈ support i then w i else 0) ∘ S.embed := rfl
  rw [h, ← ratSum_map, S.map_embed_finRange]
  unfold ratSum
  rw [Rational.sum_filter]
  apply Rational.sum_le_sum
  intro a _
  cases ht : S.test a <;> by_cases ha : v ∈ support a <;> simp [ha, hw]

end AlonKim.MaskedProduct
