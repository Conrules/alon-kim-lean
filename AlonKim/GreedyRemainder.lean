import AlonKim.Reduction
import AlonKim.FiniteList

/-! A partial edge colouring can be extended with a fresh palette
of size at most the rank times the maximum uncoloured degree. -/

namespace AlonKim.GreedyRemainder

open AlonKim.MultiHypergraph

variable {A : Type}

private theorem palette_has_unused (used : List (Fin q)) (h : used.length < q) :
    ∃ c : Fin q, c ∉ used := by
  apply Classical.byContradiction
  intro hbad
  have hsub : List.finRange q ⊆ used := by
    intro c _
    apply Classical.byContradiction
    exact fun h => hbad ⟨c, h⟩
  have hc := (List.nodup_finRange q).length_le_of_subset hsub
  simp only [List.length_finRange] at hc
  omega

private theorem greedyOn [DecidableEq A] (adj : A → A → Prop)
    (symm : ∀ ⦃a b⦄, adj a b → adj b a) (xs : List A) (hnd : xs.Nodup)
    (hself : ∀ a ∈ xs, adj a a) (q : Nat)
    (hbound : ∀ a ∈ xs,
      (xs.filter (fun b => @decide (adj a b) (Classical.propDecidable _))).length ≤ q) :
    ∃ color : A → Option (Fin q),
      (∀ a, (color a).isSome ↔ a ∈ xs) ∧
      (∀ ⦃a b⦄, a ∈ xs → b ∈ xs → a ≠ b → adj a b → color a ≠ color b) := by
  classical
  induction xs with
  | nil =>
    refine ⟨fun _ => none, ?_, ?_⟩
    · simp
    · simp
  | cons a xs ih =>
    obtain ⟨haNot, hxs⟩ := List.nodup_cons.mp hnd
    have hTail (b : A) (hb : b ∈ xs) :
        (xs.filter (fun c => @decide (adj b c) (Classical.propDecidable _))).length ≤ q := by
      exact Nat.le_trans ((List.sublist_cons_self a xs).filter _).length_le
        (hbound b (List.mem_cons_of_mem a hb))
    obtain ⟨old, hOldMem, hOldProper⟩ := ih hxs
      (fun b hb => hself b (List.mem_cons_of_mem a hb)) hTail
    let near := xs.filter (fun b => @decide (adj a b) (Classical.propDecidable _))
    have hlt : near.length < q := by
      have ha := hbound a List.mem_cons_self
      rw [List.filter_cons, @decide_eq_true (adj a a) (Classical.propDecidable _)
        (hself a List.mem_cons_self)] at ha
      change near.length + 1 ≤ q at ha
      omega
    let used := near.filterMap old
    have hu : used.length < q := Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hlt
    obtain ⟨c, hc⟩ := palette_has_unused used hu
    let color (b : A) := if b = a then some c else old b
    refine ⟨color, ?_, ?_⟩
    · intro b
      by_cases h : b = a
      · simp [color, h]
      · simp [color, h, hOldMem b]
    · intro b d hb hd hbd had
      by_cases hba : b = a
      · subst b
        have hda : d ≠ a := fun hd => hbd hd.symm
        have hd' : d ∈ xs := (List.mem_cons.mp hd).resolve_left hda
        intro he
        have hcol : old d = some c := by simpa only [color, if_pos rfl, if_neg hda] using he.symm
        exact hc (List.mem_filterMap.mpr ⟨d, List.mem_filter.mpr
          ⟨hd', @decide_eq_true _ (Classical.propDecidable _) had⟩, hcol⟩)
      · by_cases hda : d = a
        · subst d
          have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left hba
          intro he
          have hcol : old b = some c := by simpa [color, hba] using he
          exact hc (List.mem_filterMap.mpr ⟨b, List.mem_filter.mpr
            ⟨hb', @decide_eq_true _ (Classical.propDecidable _) (symm had)⟩, hcol⟩)
        · simpa [color, hda, hba] using
            hOldProper ((List.mem_cons.mp hb).resolve_left hba)
              ((List.mem_cons.mp hd).resolve_left hda) hbd had

variable {n : Nat} {V : Type} [DecidableEq V]

def uncovered {q : Nat} (color : Fin n → Option (Fin q)) : List (Fin n) :=
  (List.finRange n).filter (fun a => (color a).isNone)

def uncoveredDegree (H : MultiHypergraph n V) {q : Nat}
    (color : Fin n → Option (Fin q)) (v : V) : Nat :=
  ((uncovered color).filter (fun e => decide (v ∈ H.vertices e))).length

private theorem sum_nat_le_const (xs : List A) (f : A → Nat) (D : Nat)
    (hf : ∀ v ∈ xs, f v ≤ D) :
    (xs.map f).sum ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have ha := hf a List.mem_cons_self
    omega

private theorem linkLength_le (H : MultiHypergraph n V) {q k d : Nat}
    {col : Fin n → Option (Fin q)} (hk : H.RankLE k)
    (hDegree : ∀ v, uncoveredDegree H col v ≤ d) (e : Fin n) :
    ((uncovered col).filter (fun f => @decide (H.Intersects e f) (Classical.propDecidable _))).length ≤
      k * d := by
  let link := (uncovered col).filter (fun f => @decide (H.Intersects e f) (Classical.propDecidable _))
  let star (v : V) := (uncovered col).filter (fun f => decide (v ∈ H.vertices f))
  have hnd : link.Nodup := (List.nodup_finRange n).filter _ |>.filter _
  have hsub : link ⊆ (H.vertices e).flatMap star := by
    intro f hf
    obtain ⟨hf, hshared⟩ := List.mem_filter.mp hf
    obtain ⟨v, hv, hv'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hshared
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_filter.mpr ⟨hf,decide_eq_true hv'⟩⟩
  apply Nat.le_trans (hnd.length_le_of_subset hsub)
  rw [List.length_flatMap]
  exact Nat.le_trans (sum_nat_le_const (H.vertices e) (fun v => (star v).length) d (fun v _ => hDegree v))
    (Nat.mul_le_mul_right d (hk e))

/-- All edges given the same old colour are disjoint, and the uncoloured
edges have small degree. A disjoint new palette finishes the colouring. -/
theorem finish (H : MultiHypergraph n V) {q k d : Nat} (hk : H.RankLE k)
    (old : Fin n → Option (Fin q))
    (proper : ∀ ⦃e f c⦄, e ≠ f → H.Intersects e f → old e = some c → old f ≠ some c)
    (hDegree : ∀ v, uncoveredDegree H old v ≤ d) :
    H.Colorable (q + k * d) := by
  classical
  let xs := uncovered old
  have hnd : xs.Nodup := (List.nodup_finRange n).filter _
  have hSelf (e : Fin n) (_ : e ∈ xs) : H.Intersects e e :=
    ⟨(H.vertices e).head (H.nonempty e), List.head_mem (H.nonempty e), List.head_mem (H.nonempty e)⟩
  have hSym : ∀ ⦃e f⦄, H.Intersects e f → H.Intersects f e := by
    intro e f h
    obtain ⟨v,hv,hv'⟩ := h
    exact ⟨v,hv',hv⟩
  obtain ⟨new, hnew, hNewProper⟩ := greedyOn H.Intersects hSym xs hnd hSelf (k * d)
    (fun e _ => linkLength_le H hk hDegree e)
  have hmem (e : Fin n) : e ∈ xs ↔ old e = none := by
    simp [xs, uncovered]
  have hExist (e : Fin n) (he : old e = none) : ∃ c, new e = some c := by
    have hp := (hnew e).mpr ((hmem e).mpr he)
    cases hc : new e with
    | none => simp [hc] at hp
    | some c => exact ⟨c,rfl⟩
  have hOldExist (e : Fin n) (he : old e ≠ none) : ∃ c, old e = some c := by
    cases h : old e with
    | none => exact False.elim (he h)
    | some c => exact ⟨c,rfl⟩
  let col (e : Fin n) : Fin (q + k * d) :=
    if h : old e = none then (Classical.choose (hExist e h)).natAdd q
    else (Classical.choose (hOldExist e h)).castAdd (k * d)
  have col_old (e : Fin n) (c : Fin q) (h : old e = some c) : col e = c.castAdd (k * d) := by
    have he : old e ≠ none := by simp [h]
    dsimp only [col]
    rw [dif_neg he]
    exact congrArg (Fin.castAdd (k * d)) (Option.some.inj ((Classical.choose_spec
      (hOldExist e he)).symm.trans h))
  have col_new (e : Fin n) (h : old e = none) :
      col e = (Classical.choose (hExist e h)).natAdd q := by
    exact dif_pos h
  refine ⟨col, ?_⟩
  intro e f hef hmeet hc
  have hval := congrArg Fin.val hc
  cases he : old e with
  | some ce =>
    cases hf : old f with
    | some cf =>
      rw [col_old _ _ he, col_old _ _ hf, Fin.val_castAdd, Fin.val_castAdd] at hval
      have : ce = cf := Fin.ext hval
      exact proper hef hmeet he (this.symm ▸ hf)
    | none =>
      rw [col_old _ _ he, col_new _ hf, Fin.val_castAdd, Fin.val_natAdd] at hval
      have := ce.isLt
      omega
  | none =>
    cases hf : old f with
    | some cf =>
      rw [col_new _ he, col_old _ _ hf, Fin.val_castAdd, Fin.val_natAdd] at hval
      have := cf.isLt
      omega
    | none =>
      rw [col_new _ he, col_new _ hf, Fin.val_natAdd, Fin.val_natAdd] at hval
      have hsame : Classical.choose (hExist e he) = Classical.choose (hExist f hf) :=
        Fin.ext (by omega)
      exact hNewProper ((hmem e).mpr he) ((hmem f).mpr hf) hef hmeet
        ((Classical.choose_spec (hExist e he)).trans
          ((congrArg some hsame).trans (Classical.choose_spec (hExist f hf)).symm))

end AlonKim.GreedyRemainder
