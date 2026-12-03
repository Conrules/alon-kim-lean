import AlonKimAnalysis.BoundedMeasure
import AlonKimAnalysis.PeelingKernelTransport

/-! Connect the compact bounded-profit estimates to the immutable-label
decoder, for every retained subfamily of an arbitrary labelled input. -/

noncomputable section

open Set MeasureTheory BigOperators

namespace AlonKimAnalysis.BoundedAssembly

open AlonKim AlonKim.LocalSelection
open BoundedProfitInterface
open BoundedNumeric
open BoundedDecoder (Seed Payload seedLaw)

variable {r M n : ℕ} {Rprofit σ : ℚ} {V : Type} [DecidableEq V]
variable {support : Fin n → List V}

def liveList (x : Input support M Rprofit) : List (Fin n) :=
  (List.finRange n).filter (fun a => decide (a ∈ x.live))

theorem liveList_nodup (x : Input support M Rprofit) : (liveList x).Nodup :=
  (List.nodup_finRange _).filter _

@[simp] theorem mem_liveList (x : Input support M Rprofit) (a : Fin n) :
    a ∈ liveList x ↔ a ∈ x.live := by
  simp [liveList]

abbrev liveCount (x : Input support M Rprofit) := (liveList x).length

def embedLive (x : Input support M Rprofit) : Fin (liveCount x) ↪ Fin n :=
  ⟨fun i => (liveList x)[i.val], FiniteList.getElem_injective (liveList_nodup x)⟩

theorem embedLive_mem (x : Input support M Rprofit) (b : Fin (liveCount x)) :
    embedLive x b ∈ x.live :=
  (mem_liveList x _).mp (List.getElem_mem b.isLt)

theorem embedLive_surj (x : Input support M Rprofit) {a : Fin n} (ha : a ∈ x.live) :
    ∃ b, embedLive x b = a := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((mem_liveList x a).mpr ha)
  exact ⟨⟨i, hi⟩, he⟩

theorem sum_live {S : Type*} [AddCommMonoid S] (x : Input support M Rprofit) (f : Fin n → S) :
    (∑ a ∈ x.live, f a) = ∑ b : Fin (liveCount x), f (embedLive x b) := by
  have he : (Finset.univ : Finset (Fin (liveCount x))).map (embedLive x) = x.live := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ embedLive_mem x b, embedLive_surj x⟩
  rw [← he, Finset.sum_map]

theorem ratSum_finRange_eq_finset {k : ℕ} (f : Fin k → ℚ) :
    ratSum (List.finRange k) f = ∑ b, f b := by
  have h : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by ext; simp
  unfold ratSum
  rw [← List.sum_toFinset f (List.nodup_finRange _), h]

/-- Restrict the input to its actual live family and keep the vertex
labels. Parallel members are preserved by their distinct original IDs. -/
def compact (x : Input support M Rprofit)
    (h₀ : ∀ a, support a ≠ []) (hdup : ∀ a, (support a).Nodup)
    (hr : ∀ a, (support a).length ≤ r) : CompactInput (liveCount x) V r M Rprofit where
  graph := {
    vertices := support ∘ embedLive x
    nodup := fun b => hdup (embedLive x b)
    nonempty := fun b => h₀ (embedLive x b) }
  rank := fun b => hr (embedLive x b)
  h := x.weight ∘ embedLive x
  z := x.profit ∘ embedLive x
  hmin := fun b => x.weight_lower _ (embedLive_mem x b)
  hmax := fun b => x.weight_upper _ (embedLive_mem x b)
  zmin := fun b => x.profit_lower _ (embedLive_mem x b)
  zmax := fun b => x.profit_upper _ (embedLive_mem x b)
  load := by
    intro v
    change (((List.finRange (liveCount x)).filter
      (fun b => decide (v ∈ support (embedLive x b)))).map (x.weight ∘ embedLive x)).sum ≤ 1
    rw [Rational.sum_filter]
    simp only [decide_eq_true_eq, Function.comp_apply]
    change ratSum (List.finRange (liveCount x))
      (fun b => if v ∈ support (embedLive x b) then x.weight (embedLive x b) else 0) ≤ 1
    rw [ratSum_finRange_eq_finset, ← sum_live x (fun a => if v ∈ support a then x.weight a else 0),
      ← Finset.sum_filter]
    exact x.vertex_load v

variable (P : Parameters r M Rprofit σ)

abbrev paperParams : Params (Reduction.coefficient r) :=
  BoundedDecoder.params P.settings (by
    change Reduction.coefficient r < Reduction.coefficient r + P.μ
    linarith [P.μpos])

def drawData (x : Input support M Rprofit) (s : Fin n → Seed P.settings) :
    Fin n → Option (Payload P.settings) :=
  viewData (paperParams P) x s

theorem drawData_active (x : Input support M Rprofit) (s : Fin n → Seed P.settings) :
    BoundedDecoder.active (List.finRange n) (drawData P x s) = liveList x := by
  unfold BoundedDecoder.active liveList
  congr 1
  funext a
  by_cases h : a ∈ x.live <;> simp [drawData, viewData, h, Option.isSome]

theorem drawData_compact (x : Input support M Rprofit)
    (h₀ : ∀ a, support a ≠ []) (hdup : ∀ a, (support a).Nodup)
    (hr : ∀ a, (support a).length ≤ r) (s : Fin n → Seed P.settings) :
    drawData P x s ∘ embedLive x =
      BoundedMeasure.inputData P (compact x h₀ hdup hr) (s ∘ embedLive x) := by
  funext b
  have hm := embedLive_mem x b
  change viewData (paperParams P) x s (embedLive x b) =
    some (x.weight (embedLive x b), x.profit (embedLive x b), s (embedLive x b))
  exact if_pos hm

theorem chooseAt_embedding (p : BoundedDecoder.Settings)
    {B A : Type} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A] (e : B ↪ A)
    (support : A → List V) (items : List A) (items' : List B)
    (data : A → Option (Payload p)) (data' : B → Option (Payload p))
    (hdata : data ∘ e = data')
    (hact : BoundedDecoder.active items data = (BoundedDecoder.active items' data').map e)
    (t : ℕ) (j : Fin p.L) (b : B) :
    BoundedDecoder.chooseAt p support items data t r j (e b) ↔
      BoundedDecoder.chooseAt p (support ∘ e) items' data' t r j b := by
  let F := BoundedDecoder.active items' data'
  have hw : BoundedDecoder.weight data ∘ e = BoundedDecoder.weight data' := by
    funext a
    have h := congrFun hdata a
    change data (e a) = data' a at h
    simp only [Function.comp_apply, BoundedDecoder.weight, h]
  have hseed : BoundedDecoder.seed p data ∘ e = BoundedDecoder.seed p data' := by
    funext a
    have h := congrFun hdata a
    change data (e a) = data' a at h
    simp only [Function.comp_apply, BoundedDecoder.seed, h]
  have hprofit : BoundedDecoder.perturbed p data ∘ e = BoundedDecoder.perturbed p data' := by
    funext a k
    have h := congrFun hdata a
    change data (e a) = data' a at h
    simp [BoundedDecoder.perturbed, BoundedDecoder.profit, BoundedDecoder.seed, h]
  have hy (a : B) : BoundedDecoder.y p support items data t (e a) j =
      BoundedDecoder.y p (support ∘ e) items' data' t a j := by
    unfold BoundedDecoder.y
    rw [hact, LayerKernel.pruned_embedding, LayerKernel.iterate_embedding, hw, hprofit]
  have hpos : BoundedDecoder.positive p support items data t j =
      (BoundedDecoder.positive p (support ∘ e) items' data' t j).map e := by
    unfold BoundedDecoder.positive
    rw [hact, List.filter_map]
    congr 2
    funext a
    exact congrArg (fun q : ℚ => decide (0 < q)) (hy a)
  unfold BoundedDecoder.chooseAt
  rw [hpos, PeelingKernel.pick_map]
  have hweight : (fun a : A => BoundedDecoder.y p support items data t a j) ∘ e =
      fun a : B => BoundedDecoder.y p (support ∘ e) items' data' t a j := funext hy
  have hlab : (fun a : A => (BoundedDecoder.seed p data a).2.1 j) ∘ e =
      fun a : B => (BoundedDecoder.seed p data' a).2.1 j :=
    funext fun a => congrArg (fun s : Seed p => s.2.1 j) (congrFun hseed a)
  have hcoin : GroupThinning.restrictCoins e (fun a : A => (BoundedDecoder.seed p data a).2.2 j) =
      fun a : B => (BoundedDecoder.seed p data' a).2.2 j :=
    funext fun a => congrArg (fun s : Seed p => s.2.2 j) (congrFun hseed a)
  rw [hweight, hlab, hcoin]

section Input

variable (h₀ : ∀ a, support a ≠ []) (hdup : ∀ a, (support a).Nodup)
variable (hrank : ∀ a, (support a).length ≤ r)
variable (x : Input support M Rprofit)

abbrev decoder := BoundedDecoder.decode P.settings support r

theorem chosen_image (d : Fin P.late.T) (s : Fin n → Seed P.settings) (b : Fin (liveCount x)) :
    BoundedProfitInterface.chosen (paperParams P) x (decoder P (support := support)) d s (embedLive x b) ↔
      BoundedDecoder.chooseAt P.settings (compact x h₀ hdup hrank).graph.vertices
        (List.finRange (liveCount x))
        (BoundedMeasure.inputData P (compact x h₀ hdup hrank) (s ∘ embedLive x))
        (P.late.T + d.val) r ⟨0, P.early.Lpos⟩ b := by
  let q := P.settings
  let data := drawData P x s
  let data' := BoundedMeasure.inputData P (compact x h₀ hdup hrank) (s ∘ embedLive x)
  change BoundedDecoder.decode q support r d (embedLive x b)
    (radiusView (List.finRange n) (Meets support) data (BoundedDecoder.radius q) (embedLive x b)) ↔ _
  rw [BoundedDecoder.decode_radiusView]
  have hact : BoundedDecoder.active (List.finRange n) data =
      (BoundedDecoder.active (List.finRange (liveCount x)) data').map (embedLive x) := by
    change BoundedDecoder.active (List.finRange n) (drawData P x s) = _
    rw [drawData_active]
    have hF : BoundedDecoder.active (List.finRange (liveCount x)) data' = List.finRange (liveCount x) := by
      simp [data', BoundedDecoder.active, BoundedMeasure.inputData]
    rw [hF]
    exact (map_finRange_get (liveList x)).symm
  exact chooseAt_embedding q (embedLive x) support _ _ data data'
    (drawData_compact P x h₀ hdup hrank s) hact (P.late.T + d.val) ⟨0, P.early.Lpos⟩ b

include h₀ hdup hrank in
theorem measurable_chosen (d : Fin P.late.T) (a : Fin n) :
    MeasurableSet {s : Fin n → Seed P.settings | BoundedProfitInterface.chosen (paperParams P) x
      (decoder P (support := support)) d s a} := by
  by_cases ha : a ∈ x.live
  · obtain ⟨b, rfl⟩ := embedLive_surj x ha
    let κ (s : Fin n → Seed P.settings) := s ∘ embedLive x
    let E := {s | BoundedDecoder.chooseAt P.settings (compact x h₀ hdup hrank).graph.vertices
      (List.finRange (liveCount x)) (BoundedMeasure.inputData P (compact x h₀ hdup hrank) s)
      (P.late.T + d.val) r ⟨0, P.early.Lpos⟩ b}
    have hE : MeasurableSet E :=
      BoundedMeasure.measurable_data_chosen P (compact x h₀ hdup hrank) _ _ _
    have hκ : Measurable κ := measurable_pi_iff.mpr fun c => measurable_pi_apply (embedLive x c)
    have he : {s : Fin n → Seed P.settings | BoundedProfitInterface.chosen (paperParams P) x
        (decoder P (support := support)) d s (embedLive x b)} = κ ⁻¹' E :=
      Set.ext fun s => chosen_image P h₀ hdup hrank x d s b
    rw [he]
    exact hE.preimage hκ
  · have he : {s : Fin n → Seed P.settings | BoundedProfitInterface.chosen (paperParams P) x
        (decoder P (support := support)) d s a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have hroot := hs.1
      rw [radiusView_rootData] at hroot
      exact hroot (if_neg ha)
    rw [he]
    exact MeasurableSet.empty

theorem probability_chosen_image (hr : 2 ≤ r) (d : Fin P.late.T) (b : Fin (liveCount x)) :
    (Measure.pi (fun _ : Fin n => seedLaw P.settings)).real
        {s | BoundedProfitInterface.chosen (paperParams P) x
          (decoder P (support := support)) d s (embedLive x b)} =
      ((preLaw P (liveCount x)).expectation (fun pre =>
        marginal P (compact x h₀ hdup hrank) pre.1 (P.late.T + d.val) pre.2 (b, ⟨0, P.early.Lpos⟩)) : ℝ) := by
  let κ (s : Fin n → Seed P.settings) := s ∘ embedLive x
  let I := compact x h₀ hdup hrank
  let E := {s | BoundedDecoder.chooseAt P.settings I.graph.vertices
    (List.finRange (liveCount x)) (BoundedMeasure.inputData P I s)
    (P.late.T + d.val) r ⟨0, P.early.Lpos⟩ b}
  have he : {s : Fin n → Seed P.settings | BoundedProfitInterface.chosen (paperParams P) x
      (decoder P (support := support)) d s (embedLive x b)} = κ ⁻¹' E :=
    Set.ext fun s => chosen_image P h₀ hdup hrank x d s b
  have hE : MeasurableSet E := BoundedMeasure.measurable_data_chosen P I _ _ _
  have hκ : Measurable κ := measurable_pi_iff.mpr fun c => measurable_pi_apply (embedLive x c)
  have hmap : (Measure.pi fun _ : Fin n => seedLaw P.settings).map κ =
      Measure.pi (fun _ : Fin (liveCount x) => seedLaw P.settings) :=
    @GroupThinning.pi_map_embedding (Fin n) (Fin (liveCount x)) _ _ (Seed P.settings) _
      (fun _ => seedLaw P.settings) (fun _ => BoundedDecoder.seedLaw_isProbability P.settings) (embedLive x)
  rw [he, measureReal_def, ← Measure.map_apply hκ hE,
    hmap, ← measureReal_def]
  exact BoundedMeasure.data_chosen_probability P I hr _ _ _

end Input

/-- The bounded-profit sampler with all numerical and retained-view
properties, uniformly in the input size and its live subfamily. -/
def boundedKernel (hr : 2 ≤ r) (hM : 0 < M) (hR : 1 ≤ Rprofit)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (h₀ : ∀ a, support a ≠ []) (hdup : ∀ a, (support a).Nodup)
    (hrank : ∀ a, (support a).length ≤ r) :
    Kernel support M Rprofit σ (Reduction.coefficient r) (paperParams P) where
  decode := decoder P (support := support)
  decode_requires_root := fun _ _ _ h => h.1
  matching := by
    intro x d s
    change IsMatching support (fun a => BoundedDecoder.decode P.settings support r d a
      (radiusView (List.finRange n) (Meets support) (drawData P x s) (BoundedDecoder.radius P.settings) a))
    simp_rw [BoundedDecoder.decode_radiusView]
    exact BoundedDecoder.chooseAt_matching P.settings support _ _ _ r _
  events_measurable := measurable_chosen P h₀ hdup hrank
  cap := by
    intro x d a ha
    obtain ⟨b, rfl⟩ := embedLive_surj x ha
    change (Measure.pi (fun _ : Fin n => seedLaw P.settings)).real
      {s | BoundedProfitInterface.chosen (paperParams P) x
        (decoder P (support := support)) d s (embedLive x b)} ≤ _
    rw [probability_chosen_image P h₀ hdup hrank x hr d b]
    have h := preLaw_marginal_le P (compact x h₀ hdup hrank) hr hM (P.late.T + d.val) b
      ⟨0, P.early.Lpos⟩
    change _ ≤ ((compact x h₀ hdup hrank).h b : ℝ) / (P.settings.cap : ℝ)
    exact_mod_cast h
  averaged_profit := by
    intro x
    let I := compact x h₀ hdup hrank
    let prob (a : Fin n) (d : Fin P.late.T) :=
      (Measure.pi (fun _ : Fin n => seedLaw P.settings)).real
        {s | BoundedProfitInterface.chosen (paperParams P) x (decoder P (support := support)) d s a}
    change ((1 - (σ : ℝ)) / (Reduction.coefficient r : ℝ)) *
          (∑ a ∈ x.live, (x.profit a : ℝ) * (x.weight a : ℝ)) ≤
        ∑ a ∈ x.live, (x.profit a : ℝ) * ((∑ d, prob a d) / (P.late.T : ℝ))
    simp only [sum_live x]
    by_cases hn : 0 < liveCount x
    · have h := average_preLaw_profit_le P I hr hM hR hσ hσ1 hn ⟨0, P.early.Lpos⟩
      let E (a : Fin (liveCount x)) (d : Fin P.late.T) :=
        (preLaw P (liveCount x)).expectation (fun s =>
          marginal P I s.1 (P.late.T + d.val) s.2 (a, ⟨0, P.early.Lpos⟩))
      have h' : (1 - σ) * (∑ a : Fin (liveCount x), I.z a * I.h a) /
          Reduction.coefficient r ≤
          ∑ a : Fin (liveCount x), I.z a * ((∑ d, E a d) / (P.late.T : ℚ)) := by
        simpa only [idealProfit, ratSum_finRange_eq_finset, E] using h
      have hb : ((1 - (σ : ℝ)) * (∑ a : Fin (liveCount x), (I.z a : ℝ) * (I.h a : ℝ))) /
          (Reduction.coefficient r : ℝ) ≤
          ∑ a : Fin (liveCount x), (I.z a : ℝ) * ((∑ d, (E a d : ℝ)) / (P.late.T : ℝ)) := by
        exact_mod_cast h'
      have he (a : Fin (liveCount x)) (d : Fin P.late.T) : prob (embedLive x a) d = (E a d : ℝ) :=
        probability_chosen_image P h₀ hdup hrank x hr d a
      simp only [he, div_mul_eq_mul_div]
      exact hb
    · let : IsEmpty (Fin (liveCount x)) := ⟨fun k => hn (Nat.zero_lt_of_lt k.isLt)⟩
      simp

theorem uniformBoundedProfitFor {r : ℕ} (hr : 2 ≤ r) : UniformBoundedProfitFor r := by
  intro M hM Rprofit σ hR hσ hσ1
  obtain ⟨P⟩ := exists_parameters hr hM hR hσ hσ1
  refine ⟨paperParams P, ?_⟩
  intro n V _ support h₀ hdup hrank
  exact ⟨boundedKernel P hr hM hR hσ hσ1 h₀ hdup hrank⟩

end AlonKimAnalysis.BoundedAssembly
