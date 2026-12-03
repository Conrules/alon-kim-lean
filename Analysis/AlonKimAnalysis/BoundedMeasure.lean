import AlonKimAnalysis.BoundedNumeric
import AlonKimAnalysis.UniformSeeds
import AlonKimAnalysis.GroupThinningTransport

/-! The actual distribution of an output from a compact active family.
Condition on the two finite samples, then evaluate the independent
inclusion coins. -/

noncomputable section

open Set MeasureTheory

namespace AlonKimAnalysis.BoundedMeasure

open AlonKim AlonKim.LocalSelection
open AlonKim.LayerMatrix (Column)
open AlonKimAnalysis.BoundedNumeric
open AlonKimAnalysis.GroupThinning (coins coinLaw pi_map_embedding)
open AlonKimAnalysis.BoundedDecoder (Seed Payload seedLaw chooseAt)
open AlonKimAnalysis.RationalGrid (uniformLaw uniformMeasure)

variable {r M n : ℕ} {Rprofit σ : ℚ} {V : Type} [DecidableEq V]
variable (P : Parameters r M Rprofit σ) (x : CompactInput n V r M Rprofit)

abbrev CoinSamples := Column n P.early.L → ℝ
abbrev Samples := PreSamples P n × CoinSamples (n := n) P

def flatten (seeds : Fin n → Seed P.settings) : Samples P (n := n) :=
  ((fun c => (seeds c.1).1 c.2, fun c => (seeds c.1).2.1 c.2),
    fun c => (seeds c.1).2.2 c.2)

def inputData (seeds : Fin n → Seed P.settings) : Fin n → Option (Payload P.settings) :=
  fun a => some (x.h a, x.z a, seeds a)

def sampleChosen (t : ℕ) (j : Fin P.early.L) (a : Fin n) (s : Samples P (n := n)) : Prop :=
  PeelingKernel.pick x.graph.vertices (fun b => y P x s.1.1 t b j) r
    (positives P x s.1.1 t j) P.early.J (fun b => s.1.2 (b, j))
    P.settings.cap (fun b => s.2 (b, j)) a

theorem data_chosen_eq (seeds : Fin n → Seed P.settings) (t : ℕ)
    (j : Fin P.early.L) (a : Fin n) :
    chooseAt P.settings x.graph.vertices (List.finRange n) (inputData P x seeds) t r j a ↔
      sampleChosen P x t j a (flatten P seeds) := by
  have hF : BoundedDecoder.active (List.finRange n) (inputData P x seeds) = List.finRange n := by
    simp [BoundedDecoder.active, inputData]
  have hy : BoundedDecoder.y P.settings x.graph.vertices (List.finRange n) (inputData P x seeds) t =
      y P x (flatten P seeds).1.1 t := by
    funext b k
    simp only [BoundedDecoder.y, hF, y, u]
    rfl
  simp only [chooseAt, BoundedDecoder.positive, hF, hy, sampleChosen, positives]
  rfl

theorem measurable_flatten :
    Measurable (flatten (n := n) P) := by
  unfold flatten
  refine ((measurable_pi_iff.mpr fun c => ?_).prodMk
    (measurable_pi_iff.mpr fun c => ?_)).prodMk (measurable_pi_iff.mpr fun c => ?_)
  · exact (measurable_pi_apply c.2).comp (measurable_fst.comp (measurable_pi_apply c.1))
  · exact (measurable_pi_apply c.2).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply c.1)))
  · exact (measurable_pi_apply c.2).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c.1)))

theorem pushforward_flatten :
    (Measure.pi (fun _ : Fin n => seedLaw P.settings)).map (flatten (n := n) P) =
      ((uniformMeasure (GridSamples P n)).prod (uniformMeasure (LabelSamples P n))).prod
        (coins (Column n P.early.L)) := by
  let : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  let G := uniformMeasure (GridSamples P n)
  let L := uniformMeasure (LabelSamples P n)
  let U := coins (Column n P.early.L)
  have h := UniformSeeds.flattenFiniteSeeds (I := Fin n) (J := Fin P.early.L)
    (X := Fin (P.grid + 1)) (Y := Fin P.early.Q) coinLaw
  have hassoc := (measurePreserving_prodAssoc G L U).symm MeasurableEquiv.prodAssoc
  exact (hassoc.comp h).map_eq

private theorem measurable_coin_slice (t : ℕ) (j : Fin P.early.L) (a : Fin n)
    (pre : PreSamples P n) :
    MeasurableSet {u : CoinSamples P (n := n) | sampleChosen P x t j a (pre, u)} := by
  let g := pre.1
  let lab := pre.2
  let adj := Peeling.conflict x.graph.vertices
  let w := fun b => y P x g t b j
  let group := PeelingKernel.groupIndex x.graph.vertices w r (positives P x g t j)
    P.early.J (fun b => lab (b, j))
  let target (b : Fin n) : ℝ := (w b / P.settings.cap : ℚ)
  let f (u : CoinSamples P (n := n)) (b : Fin n) := u (b, j)
  have h := GroupThinning.measurableSet_chosen adj group target (P.early.J * P.early.Q) a
  exact h.preimage (measurable_pi_iff.mpr fun b => measurable_pi_apply (b, j) :
    Measurable f)

theorem measurable_sampleChosen (t : ℕ) (j : Fin P.early.L) (a : Fin n) :
    MeasurableSet {s | sampleChosen P x t j a s} := by
  let S (pre : PreSamples P n) := {u : CoinSamples P (n := n) | sampleChosen P x t j a (pre, u)}
  have he : {s | sampleChosen P x t j a s} =
      ⋃ pre : PreSamples P n, Prod.fst ⁻¹' {pre} ∩ Prod.snd ⁻¹' S pre := by
    ext s
    rcases s with ⟨p, u⟩
    simp [S]
  rw [he]
  exact MeasurableSet.iUnion (fun pre =>
    ((measurableSet_singleton pre).preimage measurable_fst).inter
      ((measurable_coin_slice P x t j a pre).preimage measurable_snd))

theorem measurable_data_chosen (t : ℕ) (j : Fin P.early.L) (a : Fin n) :
    MeasurableSet {s | chooseAt P.settings x.graph.vertices (List.finRange n) (inputData P x s) t r j a} := by
  have he : {s | chooseAt P.settings x.graph.vertices (List.finRange n) (inputData P x s) t r j a} =
      (flatten P) ⁻¹' {s | sampleChosen P x t j a s} :=
    Set.ext fun s => data_chosen_eq P x s t j a
  rw [he]
  exact (measurable_sampleChosen P x t j a).preimage (measurable_flatten (n := n) P)

theorem coin_slice_probability (hr : 2 ≤ r) (t : ℕ) (j : Fin P.early.L) (a : Fin n)
    (pre : PreSamples P n) :
    (coins (Column n P.early.L)).real {u | sampleChosen P x t j a (pre, u)} =
      (marginal P x pre.1 t pre.2 (a, j) : ℝ) := by
  let g := pre.1
  let lab := pre.2
  let e : Fin n ↪ Column n P.early.L := ⟨fun b => (b, j), fun _ _ h => congrArg Prod.fst h⟩
  let pick := PeelingKernel.pick x.graph.vertices (fun b => y P x g t b j) r
    (positives P x g t j) P.early.J (fun b => lab (b, j)) P.settings.cap
  let E := {u | pick u a}
  have hE : MeasurableSet E := GroupThinning.measurableSet_chosen _ _ _ _ _
  have hmap : (coins (Column n P.early.L)).map (fun u b => u (e b)) = coins (Fin n) :=
    pi_map_embedding (fun _ => coinLaw) e
  change (coins (Column n P.early.L)).real ((fun u b => u (e b)) ⁻¹' E) = _
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_iff.mpr fun b => measurable_pi_apply (e b)) hE,
    hmap, ← measureReal_def]
  have h := PeelingKernel.pick_exact x.graph.vertices (fun b => y P x g t b j) r
    (positives P x g t j) P.early.J (fun b => lab (b, j)) P.settings.cap
    (cap_pos P hr) (cap_ge_coefficient P hr) (positives_nodup P x g t j)
    (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2) (fun b _ => x.graph.nonempty b) a
  rw [h]
  unfold marginal LayerProfit.retainedWeight keep kept
  by_cases ha : a ∈ PeelingLabels.scheduled x.graph.vertices (fun b => y P x g t b j) r
      (positives P x g t j) P.early.J (fun b => lab (b, j))
  · simp [ha, g, lab]
  · simp [ha, g, lab]

/-- Integrating over the real coins and finite preprocessing gives
the rational expected marginal from the numerical proof. -/
theorem data_chosen_probability (hr : 2 ≤ r) (t : ℕ) (j : Fin P.early.L) (a : Fin n) :
    (Measure.pi (fun _ : Fin n => seedLaw P.settings)).real
      {s | chooseAt P.settings x.graph.vertices (List.finRange n) (inputData P x s) t r j a} =
      ((preLaw P n).expectation (fun pre => marginal P x pre.1 t pre.2 (a, j)) : ℝ) := by
  let : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  let E := {s | sampleChosen P x t j a s}
  have hE : MeasurableSet E := measurable_sampleChosen P x t j a
  have hpre : {s | chooseAt P.settings x.graph.vertices (List.finRange n) (inputData P x s) t r j a} =
      (flatten P) ⁻¹' E := Set.ext fun s => data_chosen_eq P x s t j a
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_flatten (n := n) P) hE,
    pushforward_flatten, ← measureReal_def]
  exact UniformSeeds.product_two_uniform_rational_event (coins (Column n P.early.L)) hE
    (fun pre => marginal P x pre.1 t pre.2 (a, j)) (coin_slice_probability P x hr t j a)

end AlonKimAnalysis.BoundedMeasure
