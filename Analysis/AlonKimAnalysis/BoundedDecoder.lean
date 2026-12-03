import AlonKimAnalysis.BoundedProfitInterface
import AlonKimAnalysis.LayerKernel
import AlonKimAnalysis.RationalGrid

/-! The deterministic bounded-radius decoder for the inner rounding
algorithm. The labels and their supports are immutable, and each
retained input supplies only its own weight, rational profit, and seed. -/

noncomputable section

open Set MeasureTheory BigOperators

namespace AlonKimAnalysis.BoundedDecoder

open AlonKim AlonKim.LocalSelection AlonKim.SamplingLocalReads
open AlonKim.Peeling (conflict intersects_iff)
open LayerKernel (iterate pruned near_add)
open RationalGrid (gridRat uniformMeasure)
open GroupThinning (coins chosen chosen_group_before chosen_congr_of_near)
open PeelingKernel (groupIndex pick)

/-- The choices made at the early and late parameter stages. -/
structure Settings where
  L : ℕ
  Q : ℕ
  J : ℕ
  T : ℕ
  grid : ℕ
  Lpos : 0 < L
  Qpos : 0 < Q
  Tpos : 0 < T
  Λ : ℚ
  H : ℚ
  β : ℚ
  τ : ℚ
  μ : ℚ
  cap : ℚ

abbrev Grid (p : Settings) := Fin p.L → Fin (p.grid + 1)
abbrev Labels (p : Settings) := Fin p.L → Fin p.Q
abbrev Draw (p : Settings) := Fin p.L → ℝ
abbrev Seed (p : Settings) := Grid p × (Labels p × Draw p)
abbrev Payload (p : Settings) := ℚ × ℚ × Seed p

def seedLaw (p : Settings) : Measure (Seed p) :=
  (uniformMeasure (Grid p)).prod ((uniformMeasure (Labels p)).prod (coins (Fin p.L)))

instance seedLaw_isProbability (p : Settings) : IsProbabilityMeasure (seedLaw p) := by
  let : NeZero p.Q := ⟨p.Qpos.ne'⟩
  unfold seedLaw
  infer_instance

def blankSeed (p : Settings) : Seed p :=
  ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, p.Qpos⟩, fun _ => 0⟩

def radius (p : Settings) : ℕ := p.J * p.Q + (p.J + 1) + (2 * p.T + 1)

abbrev params (p : Settings) {C : ℚ} (hC : C < p.cap) : BoundedProfitInterface.Params C where
  times := p.T
  times_pos := p.Tpos
  radius := radius p
  capDenom := p.cap
  capDenom_gt := hC
  Seed := Seed p
  space := inferInstance
  law := seedLaw p
  probability := inferInstance
  inactive := blankSeed p

section Data

variable {A V : Type} [DecidableEq A] [DecidableEq V]

def active {p : Settings} (items : List A) (data : A → Option (Payload p)) : List A :=
  items.filter (fun a => (data a).isSome)

omit [DecidableEq A] in
theorem mem_active {p : Settings} {items : List A} {data : A → Option (Payload p)} {a : A} :
    a ∈ active items data ↔ a ∈ items ∧ data a ≠ none := by
  simp [active, Option.isSome_iff_ne_none]

def weight {p : Settings} (data : A → Option (Payload p)) (a : A) : ℚ :=
  ((data a).map Prod.fst).getD 0

def profit {p : Settings} (data : A → Option (Payload p)) (a : A) : ℚ :=
  ((data a).map (fun x => x.2.1)).getD 0

def seed (p : Settings) (data : A → Option (Payload p)) (a : A) : Seed p :=
  ((data a).map (fun x => x.2.2)).getD (blankSeed p)

def perturbed (p : Settings) (data : A → Option (Payload p)) (a : A) (j : Fin p.L) : ℚ :=
  gridRat (profit data a) ((1 + p.μ) * profit data a) ((seed p data a).1 j)

def y (p : Settings) (support : A → List V) (items : List A)
    (data : A → Option (Payload p)) (t : ℕ) (a : A) (j : Fin p.L) : ℚ :=
  let F := active items data
  let w := perturbed p data
  let h := weight data
  pruned support F h w (iterate support F h w p.Λ p.H t) p.Λ p.β p.τ a j

def positive (p : Settings) (support : A → List V) (items : List A)
    (data : A → Option (Payload p)) (t : ℕ) (j : Fin p.L) : List A :=
  (active items data).filter (fun a => decide (0 < y p support items data t a j))

theorem mem_positive {p : Settings} {support : A → List V} {items : List A}
    {data : A → Option (Payload p)} {t : ℕ} {j : Fin p.L} {a : A} :
    a ∈ positive p support items data t j ↔ a ∈ active items data ∧ 0 < y p support items data t a j := by
  simp [positive]

variable [Fintype A]

/-- Execute a specified deterministic time index and output layer. -/
def chooseAt (p : Settings) (support : A → List V) (items : List A)
    (data : A → Option (Payload p)) (t r : ℕ) (j : Fin p.L) (a : A) : Prop :=
  pick support (fun b => y p support items data t b j) r (positive p support items data t j)
    p.J (fun b => (seed p data b).2.1 j) p.cap (fun b => (seed p data b).2.2 j) a

theorem chooseAt_matching (p : Settings) (support : A → List V) (items : List A)
    (data : A → Option (Payload p)) (t r : ℕ) (j : Fin p.L) :
    IsMatching support (chooseAt p support items data t r j) :=
  PeelingKernel.pick_matching .. 

omit [Fintype A] in
theorem groupIndex_mem_active {p : Settings} {support : A → List V} {items : List A}
    {data : A → Option (Payload p)} {t r : ℕ} {j : Fin p.L} {a : A} {g : ℕ}
    (h : groupIndex support (fun b => y p support items data t b j) r
      (positive p support items data t j) p.J (fun b => (seed p data b).2.1 j) a = some g) :
    a ∈ active items data := by
  have ha := (PeelingKernel.groupIndex_eq_some_iff.mp h).1
  obtain ⟨i, hi, _⟩ := PeelingLabels.mem_scheduled.mp ha
  have hmem := (Peeling.removeRounds_sublist i.val).subset (Peeling.mem_current_of_removed_later le_rfl hi)
  exact (mem_positive.mp hmem).1

theorem chooseAt_mem_active {p : Settings} {support : A → List V} {items : List A}
    {data : A → Option (Payload p)} {t r : ℕ} {j : Fin p.L} {a : A}
    (h : chooseAt p support items data t r j a) : a ∈ active items data := by
  obtain ⟨g, _, hg⟩ := chosen_group_before h
  exact groupIndex_mem_active hg

/-- The actual bounded algorithm agrees when the two payload assignments
agree on the required neighborhood in a common retained family. -/
theorem chooseAt_congr_of_near (p : Settings) (support : A → List V) (items : List A)
    (hn : items.Nodup) (present : A → Prop) {data data' : A → Option (Payload p)}
    (hp : ∀ b ∈ active items data, present b) (hp' : ∀ b ∈ active items data', present b)
    (t r : ℕ) (j : Fin p.L) (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y)
        (p.J * p.Q + (p.J + 1) + (t + 1)) a b → data b = data' b) :
    chooseAt p support items data t r j a ↔ chooseAt p support items data' t r j a := by
  let adj (x y : A) := conflict support x y ∧ present y
  let R := p.J * p.Q + (p.J + 1) + (t + 1)
  let F := active items data
  let F' := active items data'
  let G := positive p support items data t j
  let G' := positive p support items data' t j
  have hF : F.Nodup := hn.filter _
  have hF' : F'.Nodup := hn.filter _
  have hG : G.Nodup := hF.filter _
  have hG' : G'.Nodup := hF'.filter _
  have hread (b : A) (hb : Near adj R a b) :
      (b ∈ F ↔ b ∈ F') ∧ weight data b = weight data' b ∧
        perturbed p data b = perturbed p data' b ∧ seed p data b = seed p data' b := by
    have h := agree b hb
    have hw : weight data b = weight data' b := by simp only [weight, h]
    have hs : seed p data b = seed p data' b := by simp only [seed, h]
    have hz : profit data b = profit data' b := by simp only [profit, h]
    refine ⟨by simp only [F, F', mem_active, h], hw, ?_, hs⟩
    funext j
    simp only [perturbed, hs, hz]
  have hY (b : A) (hb : Near adj (p.J * p.Q + (p.J + 1)) a b) :
      (b ∈ G ↔ b ∈ G') ∧ y p support items data t b j = y p support items data' t b j ∧
        (seed p data b).2.1 j = (seed p data' b).2.1 j := by
    have hy' := LayerKernel.pruned_iterate_congr_of_near support present hF hF' hp hp'
      (h := weight data) (h' := weight data') (w := perturbed p data) (w' := perturbed p data')
      p.Λ p.H p.β p.τ t b (fun c hc =>
        let e := hread c (near_add hb hc)
        ⟨e.1, e.2.1, e.2.2.1⟩)
    have hy : y p support items data t b j = y p support items data' t b j := congrFun hy' j
    have hB := hread b (hb.mono (by dsimp only [R]; omega))
    have hAct : b ∈ active items data ↔ b ∈ active items data' := hB.1
    exact ⟨by simp only [G, G', mem_positive, hAct, hy], hy,
      congrArg (fun s : Seed p => s.2.1 j) hB.2.2.2⟩
  apply chosen_congr_of_near (conflict support) present
    (fun b _ hb => hp b (groupIndex_mem_active hb)) (fun b _ hb => hp' b (groupIndex_mem_active hb))
  intro b hb
  have hraw := hread b (hb.mono (by dsimp only [R]; omega))
  have hproc := hY b (hb.mono (Nat.le_add_right _ _))
  refine ⟨?_, ?_, congrArg (fun s : Seed p => s.2.2 j) hraw.2.2.2⟩
  · exact PeelingKernel.groupIndex_congr_of_near support present hG hG'
      (fun c hc => hp c (mem_positive.mp hc).1) (fun c hc => hp' c (mem_positive.mp hc).1)
      r p.J b (fun c hc => hY c (near_add hb hc))
  · change ((y p support items data t b j / p.cap : ℚ) : ℝ) =
      ((y p support items data' t b j / p.cap : ℚ) : ℝ)
    rw [hproc.2.1]

end Data

section Decoder

variable {n : ℕ} {V : Type} [DecidableEq V]

def decode (p : Settings) (support : Fin n → List V) (r : ℕ)
    (d : Fin p.T) (a : Fin n) (view : RadiusView (Fin n) (Payload p)) : Prop :=
  view.rootData ≠ none ∧ chooseAt p support (List.finRange n)
    (materialize (radius p) a view) (p.T + d.val) r ⟨0, p.Lpos⟩ a

private theorem near_visible_of_present {A V : Type} [DecidableEq V]
    (support : A → List V) (items : List A) {p : Settings} (data : A → Option (Payload p))
    {a b : A} {R : ℕ} (ha : a ∈ items ∧ data a ≠ none)
    (h : Near (fun x y => conflict support x y ∧ (y ∈ items ∧ data y ≠ none)) R a b) :
    Near (visibleAdj items (Meets support) data) R a b := by
  obtain ⟨path, hpath, hlen⟩ := h
  refine ⟨path, ?_, hlen⟩
  clear hlen
  induction hpath with
  | single a => exact .single a
  | step hadj _ ih =>
    exact .step ⟨intersects_iff.mp hadj.1, hadj.2.1, ha.2, hadj.2.2⟩ (ih hadj.2)

/-- Simulating on the family described by the supplied view gives the
same decision as simulating on the whole retained family. -/
theorem decode_radiusView (p : Settings) (support : Fin n → List V) (r : ℕ)
    (d : Fin p.T) (a : Fin n) (data : Fin n → Option (Payload p)) :
    decode p support r d a (radiusView (List.finRange n) (Meets support) data (radius p) a) ↔
      chooseAt p support (List.finRange n) data (p.T + d.val) r ⟨0, p.Lpos⟩ a := by
  let items := List.finRange n
  let view := radiusView items (Meets support) data (radius p) a
  let data' := materialize (radius p) a view
  by_cases ha : data a = none
  · have hn : ¬ chooseAt p support items data (p.T + d.val) r ⟨0, p.Lpos⟩ a :=
      fun h => (mem_active.mp (chooseAt_mem_active h)).2 ha
    simp [decode, ha, hn, items]
  · let present (b : Fin n) := b ∈ items ∧ data b ≠ none
    have hsmall : p.J * p.Q + (p.J + 1) + (p.T + d.val + 1) ≤ radius p := by
      have hd := d.isLt
      unfold radius
      omega
    have hp' (b : Fin n) (hb : b ∈ active items data') : present b := by
      obtain ⟨hbi, hb'⟩ := mem_active.mp hb
      refine ⟨hbi, ?_⟩
      intro hn
      exact hb' (by dsimp only [data', view]; rw [materialize_radiusView, hn]; split <;> rfl)
    have hEq := chooseAt_congr_of_near p support items (List.nodup_finRange n) present
      (fun _ h => mem_active.mp h) hp' (p.T + d.val) r ⟨0, p.Lpos⟩ a
      (fun b hb =>
        (materialize_eq_near
          (near_visible_of_present support items data ⟨List.mem_finRange a, ha⟩ (hb.mono hsmall))).symm)
    change (view.rootData ≠ none ∧ chooseAt p support items data' (p.T + d.val) r ⟨0, p.Lpos⟩ a) ↔ _
    rw [show view.rootData = data a by apply radiusView_rootData]
    exact (and_iff_right ha).trans hEq.symm

end Decoder

end AlonKimAnalysis.BoundedDecoder
