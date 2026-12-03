import AlonKim.RetentionCriterion
import AlonKim.OriginalDependency

/-! The inputs read by the retained-view decoder and the weighted rows. -/

namespace AlonKim.SamplingLocalReads

open LocalSelection
open RetentionCriterion
open Scales (Walk)

variable {A V Data : Type}

def Near (adj : A → A → Prop) (radius : Nat) (a b : A) : Prop :=
  ∃ path, Walk adj a b path ∧ path.length ≤ radius + 1

theorem Near.self (adj : A → A → Prop) (radius : Nat) (a : A) : Near adj radius a a :=
  ⟨[a], .single a, by simp⟩

theorem Near.mono {adj : A → A → Prop} {a b : A} {R T : Nat}
    (h : Near adj R a b) (hRT : R ≤ T) : Near adj T a b := by
  obtain ⟨path, hw, hl⟩ := h
  exact ⟨path, hw, by omega⟩

theorem Near.prepend {adj : A → A → Prop} {a b c : A} {R : Nat}
    (hab : adj a b) (hbc : Near adj R b c) : Near adj (R + 1) a c := by
  obtain ⟨path, hw, hl⟩ := hbc
  exact ⟨a :: path, .step hab hw, by simp; omega⟩

theorem retPayload_eq_of_agree_one (items : List A) (support : A → List V)
    {mark : A → Nat} {mark' : A → Nat} {raw raw' : A → Data} (M : Nat) (a : A)
    (hm : ∀ b, Near (Meets support) 1 a b → mark b = mark' b)
    (hd : raw a = raw' a) :
    retainedPayload items support mark M raw a =
      retainedPayload items support mark' M raw' a := by
  have ha := hm a (Near.self _ _ a)
  have hload (v : V) (hv : v ∈ support a) :
      vertexMarks items support mark v = vertexMarks items support mark' v := by
    unfold vertexMarks
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases hb : v ∈ support b
    · rw [if_pos hb, if_pos hb]
      exact hm b (Near.prepend ⟨v, hv, hb⟩ (Near.self _ 0 b))
    · rw [if_neg hb, if_neg hb]
  have hs : RetainedMark items support mark M a ↔ RetainedMark items support mark' M a := by
    unfold RetainedMark
    rw [ha]
    exact and_congr_right (fun _ => ⟨fun h v hv => hload v hv ▸ h v hv,
      fun h v hv => (hload v hv).symm ▸ h v hv⟩)
  unfold retainedPayload
  rw [ha, hd]
  by_cases h : RetainedMark items support mark M a
  · rw [if_pos h, if_pos (hs.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (hs.mpr hh))]

theorem radiusView_eq_of_agree (items : List A) (adj : A → A → Prop)
    {first second : A → Option Data} (R : Nat) (a : A)
    (agree : ∀ b, Near adj R a b → first b = second b) :
    radiusView items adj first R a = radiusView items adj second R a := by
  induction R generalizing a with
  | zero =>
    exact congrArg (fun d => RadiusView.node d []) (agree a (Near.self _ _ a))
  | succ R ih =>
    classical
    apply Classical.byContradiction
    intro h
    rcases radiusView_ne_imp_ne_at_previous items adj first second R a h with h | ⟨b, hb, _, h⟩
    · exact h (ih a (fun z hz => agree z (hz.mono (Nat.le_succ _))))
    · exact h (ih b (fun z hz => agree z (hz.prepend hb)))

private theorem walk_append {adj : A → A → Prop} {a b c : A} {xs ys : List A}
    (hx : Walk adj a b xs) (hy : Walk adj b c ys) :
    ∃ zs, Walk adj a c zs ∧ zs.length + 1 = xs.length + ys.length := by
  induction hx with
  | single x =>
    exact ⟨ys, hy, by simp [Nat.add_comm]⟩
  | @step x y z tail hadj htail ih =>
    obtain ⟨zs, hz, hlen⟩ := ih hy
    exact ⟨x :: zs, .step hadj hz, by simp; omega⟩

theorem Near.extend_one {adj : A → A → Prop} {a b : A} {R : Nat}
    (h : Near adj R a b) {c : A} (hbc : Near adj 1 b c) :
    Near adj (R + 1) a c := by
  obtain ⟨xs, hx, hxl⟩ := h
  obtain ⟨ys, hy, hyl⟩ := hbc
  obtain ⟨zs, hz, hzl⟩ := walk_append hx hy
  exact ⟨zs, hz, by omega⟩

theorem Near.concat {adj : A → A → Prop} {a b c : A} {R T : Nat}
    (h : Near adj R a b) (h' : Near adj T b c) : Near adj (R + T) a c := by
  obtain ⟨xs, hx, hxl⟩ := h
  obtain ⟨ys, hy, hyl⟩ := h'
  obtain ⟨zs, hz, hzl⟩ := walk_append hx hy
  exact ⟨zs, hz, by omega⟩

theorem Near.reverse {adj : A → A → Prop} {a b : A} {R : Nat}
    (h : Near adj R a b) (hsymm : ∀ ⦃x y⦄, adj x y → adj y x) : Near adj R b a := by
  obtain ⟨xs, hx, hxl⟩ := h
  have helper : ∀ {x y : A} {xs : List A}, Walk adj x y xs →
      ∃ ys, Walk adj y x ys ∧ ys.length = xs.length := by
    intro x y xs hw
    induction hw with
    | single x => exact ⟨[x], .single x, rfl⟩
    | @step x y z tail hedge htail ih =>
      obtain ⟨ys, hy, hyl⟩ := ih
      obtain ⟨zs, hz, hzl⟩ := walk_append hy (.step (hsymm hedge) (.single x))
      exact ⟨zs, hz, by simp only [List.length_cons, List.length_nil] at *; omega⟩
  obtain ⟨ys, hy, hyl⟩ := helper hx
  exact ⟨ys, hy, hyl ▸ hxl⟩

theorem selected_eq_of_agree {Input : Type} (items : List A) (support : A → List V)
    (mark : Input → Nat) (raw : Input → Data) (M R : Nat)
    (decode : A → RadiusView A (Nat × Data) → Prop) (first second : A → Input × Bool)
    (a : A) (agree : ∀ b, Near (Meets support) (R + 1) a b → first b = second b) :
    Selected support (radiusDecision items support (fun b => mark (first b).1) M
      (fun b => raw (first b).1) R decode) (fun b => (first b).2 = true) a ↔
    Selected support (radiusDecision items support (fun b => mark (second b).1) M
      (fun b => raw (second b).1) R decode) (fun b => (second b).2 = true) a := by
  have hold : radiusDecision items support (fun b => mark (first b).1) M
      (fun b => raw (first b).1) R decode a =
      radiusDecision items support (fun b => mark (second b).1) M
      (fun b => raw (second b).1) R decode a := by
    unfold radiusDecision
    apply congrArg (decode a)
    apply radiusView_eq_of_agree
    intro b hb
    apply retPayload_eq_of_agree_one
    · intro c hc
      rw [agree c (hb.extend_one hc)]
    · rw [agree b (hb.mono (Nat.le_succ _))]
  have hown := agree a (Near.self _ _ _)
  have hp (b : A) (hb : Meets support a b) : (first b).2 = (second b).2 :=
    congrArg Prod.snd (agree b ((Near.prepend hb (Near.self _ 0 _)).mono (by omega)))
  have help {x y : A → Input × Bool} (h : ∀ b, Meets support a b → (x b).2 = (y b).2)
      (b : A) (hb : (y b).2 = true) (hn : (x b).2 = true → ¬ Meets support a b) :
      ¬ Meets support a b :=
    fun hmeet => hn ((h b hmeet).trans hb) hmeet
  refine ⟨?_, ?_⟩
  · rintro (⟨ho, hr⟩ | ⟨ho, hr⟩)
    · exact Or.inl ⟨hold ▸ ho, fun b hb => help hp b hb (hr (b := b))⟩
    · exact Or.inr ⟨(congrArg Prod.snd hown).symm.trans ho,
        fun b hba hb => help hp b hb (hr hba)⟩
  · rintro (⟨ho, hr⟩ | ⟨ho, hr⟩)
    · exact Or.inl ⟨hold.symm ▸ ho,
        fun b hb => help (fun b h => (hp b h).symm) b hb (hr (b := b))⟩
    · exact Or.inr ⟨(congrArg Prod.snd hown).trans ho,
        fun b hba hb => help (fun b h => (hp b h).symm) b hb (hr hba)⟩

section OriginalReads

open OriginalDependency (Adjacent)

variable {n m : Nat} {H : MultiHypergraph n V}

def partLocation (E : EdgeParts H m) (a : Fin m) : V := (E.vertices a).head (E.nonempty a)

theorem partLocation_mem (E : EdgeParts H m) (a : Fin m) :
    partLocation E a ∈ E.vertices a := List.head_mem (E.nonempty a)

private theorem adjacent_or_equal_of_edge {f : Fin n} {x y : V}
    (hx : x ∈ H.vertices f) (hy : y ∈ H.vertices f) :
    Near (Adjacent H) 1 x y := by
  classical
  by_cases h : x = y
  · subst y
    exact Near.self _ _ _
  · exact ⟨[x,y], .step ⟨h,f,hx,hy⟩ (.single y), by simp⟩

theorem near_partLocation (E : EdgeParts H m) {a b : Fin m} {R : Nat}
    (h : Near (Meets E.vertices) R a b) :
    Near (Adjacent H) (2 * R) (partLocation E a) (partLocation E b) := by
  obtain ⟨xs, hw, hl⟩ := h
  have hx : ∀ {x y : Fin m} {path}, Walk (Meets E.vertices) x y path →
      ∃ path', Walk (Adjacent H) (partLocation E x) (partLocation E y) path' ∧
        path'.length + 1 ≤ 2 * path.length := by
    intro x y path hh
    induction hh with
    | single a =>
      exact ⟨[partLocation E a], .single _, by simp⟩
    | @step a b c tail hab hbc ih =>
      obtain ⟨v, hv, hv'⟩ := hab
      obtain ⟨f, hf⟩ := E.used a
      obtain ⟨g, hg⟩ := E.used b
      obtain ⟨ys, hy, hyl⟩ := ih
      have hvb := adjacent_or_equal_of_edge (E.contained hg hv') (E.contained hg (partLocation_mem E b))
      have hav := adjacent_or_equal_of_edge (E.contained hf (partLocation_mem E a)) (E.contained hf hv)
      obtain ⟨vs, hw, hwl⟩ := hvb
      obtain ⟨vs', hvs, hvsl⟩ := walk_append hw hy
      obtain ⟨us, hu, hul⟩ := hav
      obtain ⟨ws, hw, hwl'⟩ := walk_append hu hvs
      exact ⟨ws, hw, by simp; omega⟩
  obtain ⟨ys, hy, hyl⟩ := hx hw
  exact ⟨ys, hy, by omega⟩

/-- A retained edge reads the selected parts of every original edge in one
of its weighted rows, and the inputs for determining those selections. -/
def ReadsPart (E : EdgeParts H m) (radius : Nat) (f : Fin n) (z : Fin m) : Prop :=
  ∃ a ∈ edgeParts E f, ∃ g, a ∈ edgeParts E g ∧
    ∃ b ∈ edgeParts E g, Near (Meets E.vertices) radius b z

theorem local_reads (E : EdgeParts H m) {radius : Nat} {f : Fin n} {z : Fin m}
    (h : ReadsPart E radius f z) :
    ∃ u ∈ H.vertices f, Near (Adjacent H) (2 * radius + 1) u (partLocation E z) := by
  obtain ⟨a, ha, g, hg, b, hb, hz⟩ := h
  have ha' : E.uses f a = true := (List.mem_filter.mp ha).2
  have hag : E.uses g a = true := (List.mem_filter.mp hg).2
  have hbg : E.uses g b = true := (List.mem_filter.mp hb).2
  have hb₀ := near_partLocation E hz
  refine ⟨partLocation E a, E.contained ha' (partLocation_mem E a), ?_⟩
  by_cases h : partLocation E a = partLocation E b
  · exact h.symm ▸ hb₀.mono (Nat.le_succ _)
  · apply Near.prepend _ hb₀
    exact ⟨h,g,E.contained hag (partLocation_mem E a),E.contained hbg (partLocation_mem E b)⟩

theorem retain_congr (E : EdgeParts H m) {Ω : Type} (law : FiniteLaw Ω)
    (eligible : Fin n → Bool) (chosen : Ω → Fin m → Prop) (cap : Rat)
    (f : Fin n) {x y : Ω}
    (hselected : ∀ a ∈ edgeParts E f, ∀ g, a ∈ edgeParts E g →
      ∀ b ∈ edgeParts E g, chosen x b ↔ chosen y b) :
    Retain E law eligible chosen cap f x ↔ Retain E law eligible chosen cap f y := by
  classical
  have hrow (a : Fin m) (ha : a ∈ edgeParts E f) :
      row E law eligible chosen a x = row E law eligible chosen a y := by
    unfold row weightedRemaining
    apply ratSum_congr
    intro g hg
    have hga : a ∈ edgeParts E g := List.mem_filter.mpr ⟨List.mem_finRange _,
      (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2).2⟩
    have heq : (∀ b ∈ edgeParts E g, b ≠ a → chosen x b) =
        (∀ b ∈ edgeParts E g, b ≠ a → chosen y b) := propext ⟨
      fun h b hb hne => (hselected a ha g hga b hb).mp (h b hb hne),
      fun h b hb hne => (hselected a ha g hga b hb).mpr (h b hb hne)⟩
    simp only [heq]
  unfold Retain
  refine and_congr_right (fun _ => and_congr ?_ ?_)
  · exact ⟨fun h a ha => (hselected a ha f ha a ha).mp (h a ha),
      fun h a ha => (hselected a ha f ha a ha).mpr (h a ha)⟩
  · exact ⟨fun h a ha => hrow a ha ▸ h a ha,
      fun h a ha => (hrow a ha).symm ▸ h a ha⟩

end OriginalReads

end AlonKim.SamplingLocalReads
