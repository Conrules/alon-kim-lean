import AlonKimAnalysis.NibbleTransitions
import AlonKim.SamplingLocalReads

/-! The iterated independent-activation matching, its deterministic read
radius, and the law of its last step. -/

open MeasureTheory Set
open scoped unitInterval

namespace AlonKim.Analysis.Nibble

open SamplingLocalReads (Near)

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]

abbrev History (n t : Nat) := Fin t → Fin n → Bool

/-- Only vertices lying in an original edge matter to the matching. -/
def initialVertices (H : MultiHypergraph n V) : Finset V :=
  (CodegreePartition.vertexUniverse H).toFinset

theorem vertices_subset_initial (H : MultiHypergraph n V) (e : Fin n) :
    vertices H e ⊆ initialVertices H := by
  intro v hv
  exact List.mem_toFinset.mpr (CodegreePartition.mem_vertexUniverse H (List.mem_toFinset.mp hv))

/-- The surviving vertex set after the flags in a history have been used. -/
def available (H : MultiHypergraph n V) : (t : Nat) → History n t → Finset V
  | 0, _ => initialVertices H
  | t + 1, w => survive H (available H t (fun i => w i.castSucc)) (w (Fin.last t))

/-- The matching contains the isolated activated edges from every round. -/
def chosen (H : MultiHypergraph n V) : (t : Nat) → History n t → Fin n → Prop
  | 0, _, _ => False
  | t + 1, w, e =>
    chosen H t (fun i => w i.castSucc) e ∨
      accepted H (available H t (fun i => w i.castSucc)) (w (Fin.last t)) e

theorem chosen_disjoint_available (H : MultiHypergraph n V) {t : Nat} (w : History n t)
    {e : Fin n} (he : chosen H t w e) : Disjoint (vertices H e) (available H t w) := by
  induction t with
  | zero => exact False.elim he
  | succ t ih =>
    rcases he with he | he
    · apply (ih (fun i => w i.castSucc) he).mono_right
      intro v hv
      exact ((mem_survive H _ _ v).mp hv).1
    · exact accepted_avoids_future H _ _ he

private theorem no_intersection_of_disjoint_available (H : MultiHypergraph n V) {A : Finset V}
    {e f : Fin n} (he : Disjoint (vertices H e) A) (hf : vertices H f ⊆ A) :
    ¬ H.Intersects e f := by
  rintro ⟨v, hv, hw⟩
  exact Finset.disjoint_left.mp he (List.mem_toFinset.mpr hv) (hf (List.mem_toFinset.mpr hw))

theorem chosen_matching (H : MultiHypergraph n V) {t : Nat} (w : History n t)
    {e f : Fin n} (hne : e ≠ f) (he : chosen H t w e) (hf : chosen H t w f) :
    ¬ H.Intersects e f := by
  induction t with
  | zero => exact False.elim he
  | succ t ih =>
    rcases he with he | he <;> rcases hf with hf | hf
    · exact ih _ he hf
    · exact no_intersection_of_disjoint_available H (chosen_disjoint_available H _ he) hf.1
    · intro hint
      exact no_intersection_of_disjoint_available H (chosen_disjoint_available H _ hf) he.1
        ⟨hint.choose, hint.choose_spec.2, hint.choose_spec.1⟩
    · exact accepted_disjoint H _ _ he hf hne

theorem available_edge_step (H : MultiHypergraph n V) (A : Finset V) (flags : Fin n → Bool)
    (e : Fin n) : vertices H e ⊆ survive H A flags ↔
      vertices H e ⊆ A ∧
        ∀ f, H.Intersects e f → vertices H f ⊆ A → flags f = false := by
  rw [subset_survive_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h f ⟨v, hv, hw⟩ hsub
    exact h f ((mem_touching H _ _ _).mpr ⟨hsub, v, List.mem_toFinset.mpr hv, List.mem_toFinset.mpr hw⟩)
  · intro h f hf
    obtain ⟨hsub, v, hv, hw⟩ := (mem_touching H _ _ _).mp hf
    exact h f ⟨v, List.mem_toFinset.mp hv, List.mem_toFinset.mp hw⟩ hsub

theorem accepted_step (H : MultiHypergraph n V) (A : Finset V) (flags : Fin n → Bool) (e : Fin n) :
    accepted H A flags e ↔ vertices H e ⊆ A ∧ flags e = true ∧
      ∀ f, f ≠ e → H.Intersects e f → vertices H f ⊆ A → flags f = false := by
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_, ?_⟩))
  · intro h f hne ⟨v, hv, hw⟩ hsub
    exact h f (Finset.mem_erase.mpr ⟨hne,
      (mem_touching H _ _ _).mpr ⟨hsub, v, List.mem_toFinset.mpr hv, List.mem_toFinset.mpr hw⟩⟩)
  · intro h f hf
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
    obtain ⟨hsub, v, hv, hw⟩ := (mem_touching H _ _ _).mp hf
    exact h f hne ⟨v, List.mem_toFinset.mp hv, List.mem_toFinset.mp hw⟩ hsub

omit [DecidableEq V] in
private theorem one_near (H : MultiHypergraph n V) {e f : Fin n}
    (h : H.Intersects e f) : Near H.Intersects 1 e f :=
  (Near.self H.Intersects 0 f).prepend h

/-- Current edge availability reads only edge inputs within the number
of rounds already performed. -/
theorem available_edge_local (H : MultiHypergraph n V) (t : Nat) (w w' : History n t) (e : Fin n)
    (h : ∀ f, Near H.Intersects t e f → ∀ i, w i f = w' i f) :
    vertices H e ⊆ available H t w ↔ vertices H e ⊆ available H t w' := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    change vertices H e ⊆ survive H _ _ ↔ vertices H e ⊆ survive H _ _
    rw [available_edge_step, available_edge_step]
    apply and_congr
    · exact ih _ _ e (fun f hf i => h f (hf.mono (Nat.le_succ _)) i.castSucc)
    · constructor <;> intro he f hcontact hf
      · have hm := ih _ _ f (fun g hg i => h g (hg.prepend hcontact) i.castSucc)
        rw [← h f ((one_near H hcontact).mono (by omega)) (Fin.last t)]
        exact he f hcontact (hm.mpr hf)
      · have hm := ih _ _ f (fun g hg i => h g (hg.prepend hcontact) i.castSucc)
        rw [h f ((one_near H hcontact).mono (by omega)) (Fin.last t)]
        exact he f hcontact (hm.mp hf)

/-- The whole matching decision has the same uniformly bounded radius. -/
theorem chosen_local (H : MultiHypergraph n V) (t : Nat) (w w' : History n t) (e : Fin n)
    (h : ∀ f, Near H.Intersects t e f → ∀ i, w i f = w' i f) :
    chosen H t w e ↔ chosen H t w' e := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    let pre := fun i : Fin t => w i.castSucc
    let pre' := fun i : Fin t => w' i.castSucc
    change (chosen H t pre e ∨ accepted H (available H t pre) (w (Fin.last t)) e) ↔
      (chosen H t pre' e ∨ accepted H (available H t pre') (w' (Fin.last t)) e)
    apply or_congr
    · exact ih _ _ e (fun f hf i => h f (hf.mono (Nat.le_succ _)) i.castSucc)
    · rw [accepted_step, accepted_step]
      apply and_congr
      · exact available_edge_local H t pre pre' e
          (fun f hf i => h f (hf.mono (Nat.le_succ _)) i.castSucc)
      · rw [h e (Near.self _ _ _) (Fin.last t)]
        apply and_congr_right
        intro _
        constructor <;> intro he f hne hcontact hf
        · have hm := available_edge_local H t pre pre' f
              (fun g hg i => h g (hg.prepend hcontact) i.castSucc)
          rw [← h f ((one_near H hcontact).mono (by omega)) (Fin.last t)]
          exact he f hne hcontact (hm.mpr hf)
        · have hm := available_edge_local H t pre pre' f
              (fun g hg i => h g (hg.prepend hcontact) i.castSucc)
          rw [h f ((one_near H hcontact).mono (by omega)) (Fin.last t)]
          exact he f hne hcontact (hm.mp hf)

private theorem vertex_walk_of_edge_walk (H : MultiHypergraph n V) {e f : Fin n}
    {path : List (Fin n)} (h : Scales.Walk H.Intersects e f path)
    {v : V} (hv : v ∈ H.vertices f) :
    ∃ u ∈ H.vertices e, ∃ vs : List V,
      Scales.Walk (OriginalDependency.Adjacent H) u v vs ∧ vs.length ≤ path.length := by
  induction h with
  | single e => exact ⟨v, hv, [v], .single v, by simp⟩
  | @step e g f tail heg _ ih =>
    obtain ⟨u, hu, vs, hwalk, hlen⟩ := ih hv
    obtain ⟨x, hx, hxg⟩ := heg
    by_cases heq : x = u
    · exact ⟨x, hx, vs, heq ▸ hwalk, by simp; omega⟩
    · exact ⟨x, hx, x :: vs, .step ⟨heq, g, hxg, hu⟩ hwalk, by simp; omega⟩

theorem vertex_near_of_edge_near (H : MultiHypergraph n V) {e f : Fin n} {t : Nat}
    (h : Near H.Intersects t e f) {v : V} (hv : v ∈ H.vertices f) :
    ∃ u ∈ H.vertices e, Near (OriginalDependency.Adjacent H) t u v := by
  obtain ⟨path, hwalk, hlen⟩ := h
  obtain ⟨u, hu, vs, hvs, hvsLen⟩ := vertex_walk_of_edge_walk H hwalk hv
  exact ⟨u, hu, vs, hvs, hvsLen.trans hlen⟩

/-- The product history law permits a different activation probability at
each round. -/
def historyLaw (n : Nat) (rate : Nat → unitInterval) (t : Nat) : Measure (History n t) :=
  Measure.pi (fun i : Fin t => flagLaw (Fin n) (rate i.val))

instance historyLaw_isProbability (n : Nat) (rate : Nat → unitInterval) (t : Nat) :
    IsProbabilityMeasure (historyLaw n rate t) := by unfold historyLaw; infer_instance

theorem measurePreserving_splitHistory (rate : Nat → unitInterval) (t : Nat) :
    MeasurePreserving (fun w : History n (t + 1) => (Fin.init w, w (Fin.last t)))
      (historyLaw n rate (t + 1)) ((historyLaw n rate t).prod (flagLaw (Fin n) (rate t))) := by
  have h := measurePreserving_piFinSuccAbove (fun i : Fin (t + 1) => flagLaw (Fin n) (rate i.val))
    (Fin.last t)
  have hh := Measure.measurePreserving_swap.comp h
  simpa [historyLaw, Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.succAbove_last] using hh

theorem real_preimage_of_preserving {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {S : Set Y} (hS : MeasurableSet S) : μ.real (f ⁻¹' S) = ν.real S := by
  rw [Measure.real, ← Measure.map_apply hf.measurable hS, hf.map_eq]
  rfl

theorem survival_history_succ (H : MultiHypergraph n V) (rate : Nat → unitInterval)
    (t : Nat) (S : Finset V) :
    survival (historyLaw n rate (t + 1)) (available H (t + 1)) S =
      survival ((historyLaw n rate t).prod (flagLaw (Fin n) (rate t))) (next (available H t) H) S :=
  real_preimage_of_preserving (measurePreserving_splitHistory rate t)
    (MeasurableSet.of_discrete : MeasurableSet {z : History n t × (Fin n → Bool) |
      S ⊆ next (available H t) H z})

/-- The accumulated probability is the previous marginal plus the
probability of taking the edge in the newest round. -/
theorem chosen_history_succ (H : MultiHypergraph n V) (rate : Nat → unitInterval)
    (t : Nat) (e : Fin n) :
    (historyLaw n rate (t + 1)).real {w | chosen H (t + 1) w e} =
      (historyLaw n rate t).real {w | chosen H t w e} +
      ((historyLaw n rate t).prod (flagLaw (Fin n) (rate t))).real
        {z | accepted H (available H t z.1) z.2 e} := by
  let μ := historyLaw n rate t
  let ν := flagLaw (Fin n) (rate t)
  let old : Set (History n t × (Fin n → Bool)) := {z | chosen H t z.1 e}
  let new : Set (History n t × (Fin n → Bool)) := {z | accepted H (available H t z.1) z.2 e}
  have hd : Disjoint old new := by
    apply Set.disjoint_left.mpr
    intro z hz hn
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (H.nonempty e)
    have hdis := chosen_disjoint_available H z.1 hz
    exact Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr hv) (hn.1 (List.mem_toFinset.mpr hv))
  have h := real_preimage_of_preserving (measurePreserving_splitHistory rate t)
    (MeasurableSet.of_discrete : MeasurableSet (old ∪ new))
  change (historyLaw n rate (t + 1)).real {w | chosen H (t + 1) w e} = (μ.prod ν).real (old ∪ new) at h
  rw [h, measureReal_union hd MeasurableSet.of_discrete]
  have hold : old = {w : History n t | chosen H t w e} ×ˢ (Set.univ : Set (Fin n → Bool)) := by
    ext z
    simp [old]
  rw [hold, measureReal_prod_prod, probReal_univ, mul_one]

end

end AlonKim.Analysis.Nibble
