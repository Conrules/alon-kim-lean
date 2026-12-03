import AlonKim.SamplingLocalReads

/-! Recover the retained payloads that a bounded-radius local view exposes. -/

namespace AlonKim.SamplingLocalReads

open LocalSelection
open Scales (Walk)

variable {A Data : Type}

theorem Near.zero_iff {adj : A → A → Prop} {a b : A} : Near adj 0 a b ↔ a = b := by
  constructor
  · rintro ⟨xs, hw, hl⟩
    cases hw with
    | single a => rfl
    | step hadj ht =>
      have hp := ht.length_pos
      simp only [List.length_cons] at hl
      omega
  · rintro rfl
    exact Near.self _ _ _

theorem Near.succ_iff {adj : A → A → Prop} {a b : A} {R : Nat} :
    Near adj (R+1) a b ↔ a = b ∨ ∃ c, adj a c ∧ Near adj R c b := by
  constructor
  · rintro ⟨xs, hw, hl⟩
    cases hw with
    | single a => exact Or.inl rfl
    | step hadj ht =>
      exact Or.inr ⟨_, hadj, _, ht, by simp only [List.length_cons] at hl; omega⟩
  · rintro (rfl | ⟨c, hc, hreach⟩)
    · exact Near.self _ _ _
    · exact hreach.prepend hc

/-- Every step follows a conflict edge between present payloads. A target
has to be in the exact list of labels that the view enumerates. -/
def visibleAdj (items : List A) (adj : A → A → Prop) (data : A → Option Data)
    (a b : A) : Prop :=
  adj a b ∧ b ∈ items ∧ data a ≠ none ∧ data b ≠ none

def viewEntries : Nat → A → RadiusView A Data → List (A × Data)
  | 0, a, .node data _ => data.toList.map (fun payload => (a, payload))
  | R+1, a, .node data branches =>
      data.toList.map (fun payload => (a, payload)) ++
        branches.flatMap (fun child => viewEntries R child.1 child.2)

/-- A computable decoder reconstructs every payload accessible in the
displayed radius. Labels that never occur in the view get `none`. -/
def materialize [BEq A] (R : Nat) (a : A) (view : RadiusView A Data) : A → Option Data :=
  fun b => (viewEntries R a view).lookup b

theorem mem_viewEntries_iff (items : List A) (adj : A → A → Prop) (data : A → Option Data)
    (R : Nat) (a b : A) (payload : Data) :
    (b,payload) ∈ viewEntries R a (radiusView items adj data R a) ↔
      data b = some payload ∧ Near (visibleAdj items adj data) R a b := by
  induction R generalizing a with
  | zero =>
    rw [Near.zero_iff]
    cases ha : data a with
    | none =>
      simp only [radiusView, ha, viewEntries, Option.toList_none, List.map_nil, List.not_mem_nil,
        false_iff]
      rintro ⟨hb, rfl⟩
      rw [ha] at hb
      cases hb
    | some d =>
      constructor
      · intro h
        have h' : (b,payload) = (a,d) := by simpa [radiusView, ha, viewEntries] using h
        cases h'
        exact ⟨ha, rfl⟩
      · rintro ⟨hb, rfl⟩
        rw [hb] at ha
        cases ha
        simp [radiusView, hb, viewEntries]
  | succ R ih =>
    rw [Near.succ_iff]
    cases ha : data a with
    | none =>
      simp only [radiusView, ha, viewEntries, Option.toList_none, List.map_nil, List.flatMap_nil,
        List.nil_append, List.not_mem_nil, false_iff]
      rintro ⟨hd, rfl | ⟨c, hc, _⟩⟩
      · rw [ha] at hd
        cases hd
      · exact hc.2.2.1 ha
    | some d =>
      simp only [radiusView, ha, viewEntries, Option.toList_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (heq | ⟨branch, ⟨c, hc, rfl⟩, h⟩)
        · cases heq
          exact ⟨ha, Or.inl rfl⟩
        · obtain ⟨hmem, hAdj, hData⟩ := mem_visibleNeighbours.mp hc
          have hres := (ih c).mp h
          exact ⟨hres.1, Or.inr ⟨c, ⟨hAdj,hmem,by simp [ha],hData⟩, hres.2⟩⟩
      · rintro ⟨hd, rfl | ⟨c, hc, hPath⟩⟩
        · exact Or.inl (congrArg (Prod.mk a) (Option.some.inj (hd.symm.trans ha)))
        · refine Or.inr ⟨(c, radiusView items adj data R c), ⟨c, ?_, rfl⟩, (ih c).mpr ⟨hd,hPath⟩⟩
          exact mem_visibleNeighbours.mpr ⟨hc.2.1,hc.1,hc.2.2.2⟩

open Classical in
theorem materialize_radiusView [BEq A] [LawfulBEq A]
    (items : List A) (adj : A → A → Prop) (data : A → Option Data) (R : Nat) (a b : A) :
    materialize R a (radiusView items adj data R a) b =
      if Near (visibleAdj items adj data) R a b then data b else none := by
  classical
  let entries := viewEntries R a (radiusView items adj data R a)
  have hsound (d : Data) (h : entries.lookup b = some d) :
      data b = some d ∧ Near (visibleAdj items adj data) R a b := by
    obtain ⟨xs, ys, heq, _⟩ := List.lookup_eq_some_iff.mp h
    apply (mem_viewEntries_iff items adj data R a b d).mp
    change (b,d) ∈ entries
    rw [heq]
    simp
  unfold materialize
  change entries.lookup b = _
  cases h : entries.lookup b with
  | some d =>
    have ⟨hdata, hnear⟩ := hsound d h
    rw [if_pos hnear, hdata]
  | none =>
    by_cases hnear : Near (visibleAdj items adj data) R a b
    · rw [if_pos hnear]
      cases hdata : data b with
      | none => rfl
      | some d =>
        have hmem := (mem_viewEntries_iff items adj data R a b d).mpr ⟨hdata,hnear⟩
        have hbad := List.lookup_eq_none_iff.mp h (b,d) hmem
        simp at hbad
    · rw [if_neg hnear]

theorem materialize_eq_near [BEq A] [LawfulBEq A]
    {items : List A} {adj : A → A → Prop} {data : A → Option Data} {R : Nat} {a b : A}
    (h : Near (visibleAdj items adj data) R a b) :
    materialize R a (radiusView items adj data R a) b = data b := by
  rw [materialize_radiusView, if_pos h]

theorem materialize_eq_none_off_ball [BEq A] [LawfulBEq A]
    {items : List A} {adj : A → A → Prop} {data : A → Option Data} {R : Nat} {a b : A}
    (h : ¬ Near (visibleAdj items adj data) R a b) :
    materialize R a (radiusView items adj data R a) b = none := by
  rw [materialize_radiusView, if_neg h]

theorem radiusView_eq_of_delete_off_visibleBall (items : List A) (adj : A → A → Prop)
    {first second : A → Option Data} (R : Nat) (a : A)
    (hsub : ∀ b, second b = none ∨ second b = first b)
    (hball : ∀ b, Near (visibleAdj items adj first) R a b → second b = first b) :
    radiusView items adj second R a = radiusView items adj first R a := by
  have he := hball a (Near.self _ _ _)
  induction R generalizing a with
  | zero => simp only [radiusView, he]
  | succ R ih =>
    cases hfirst : first a with
    | none =>
      simp only [radiusView, hfirst, he]
    | some d =>
      have hsecond := he.trans hfirst
      simp only [radiusView, hfirst, hsecond]
      have hneigh : visibleNeighbours items adj second a = visibleNeighbours items adj first a := by
        unfold visibleNeighbours
        apply List.filter_congr
        intro b hb
        by_cases hab : adj a b
        · cases hb₀ : first b with
          | none =>
            have hb₁ : second b = none := (hsub b).elim id (fun h => h.trans hb₀)
            simp [hb₁]
          | some value =>
            have hw : visibleAdj items adj first a b := ⟨hab,hb,by simp [hfirst],by simp [hb₀]⟩
            have hbmi := hball b ((Near.prepend hw (Near.self _ 0 _)).mono (by omega))
            rw [hbmi.trans hb₀]
        · simp [hab]
      rw [hneigh]
      apply congrArg (RadiusView.node (some d))
      apply List.map_congr_left
      intro b hb
      obtain ⟨hlist, hadj, hdata⟩ := mem_visibleNeighbours.mp hb
      have hw : visibleAdj items adj first a b := ⟨hadj,hlist,by simp [hfirst],hdata⟩
      have hroot := hball b ((Near.prepend hw (Near.self _ 0 _)).mono (by omega))
      have hs := ih b (fun z hz => hball z (hz.prepend hw)) hroot
      rw [hs]

theorem radiusView_materialize [BEq A] [LawfulBEq A]
    (items : List A) (adj : A → A → Prop) (data : A → Option Data) (R : Nat) (a : A) :
    radiusView items adj (materialize R a (radiusView items adj data R a)) R a =
      radiusView items adj data R a := by
  apply radiusView_eq_of_delete_off_visibleBall
  · intro b
    rw [materialize_radiusView]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro b h
    exact materialize_eq_near h

end AlonKim.SamplingLocalReads
