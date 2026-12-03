import AlonKimAnalysis.NibbleProcess
import AlonKimAnalysis.FiniteLawMeasure
import AlonKim.KahnBatch

/-! Group the independent nibble history by edge and transfer the
matching to a finite rational experiment. The read radius is preserved. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal

namespace AlonKim.Analysis.Nibble

open AlonKim.LocalSelection
open AlonKim.ProductLaw (Configuration product value)
open AlonKim.SamplingLocalReads (Near)
open AlonKim.KahnBatch

variable {n : Nat} {V : Type} [DecidableEq V]

def edgeHistoryLaw (rate : Nat → unitInterval) (t : Nat) : Measure (Fin t → Bool) :=
  Measure.pi (fun i : Fin t => bernoulliMeasure true false (rate i.val))

instance edgeHistoryLaw_isProbability (rate : Nat → unitInterval) (t : Nat) :
    IsProbabilityMeasure (edgeHistoryLaw rate t) := by
  unfold edgeHistoryLaw
  infer_instance

def transposeHistory (x : Fin n → Fin t → Bool) : History n t := fun i e => x e i

theorem measurePreserving_transposeHistory (rate : Nat → unitInterval) (n t : Nat) :
    MeasurePreserving (transposeHistory (n := n) (t := t))
      (Measure.pi (fun _ : Fin n => edgeHistoryLaw rate t)) (historyLaw n rate t) := by
  classical
  have hf : Measurable (transposeHistory (n := n) (t := t)) := measurable_of_countable _
  refine ⟨hf, ?_⟩
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  have he : (transposeHistory (n := n) (t := t)) ⁻¹' {w} = {fun e i => w i e} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      funext e i
      exact congrFun (congrFun h i) e
    · intro h
      funext i e
      exact congrFun (congrFun h e) i
  rw [he]
  simp only [Measure.pi_singleton, edgeHistoryLaw, historyLaw, flagLaw]
  exact Finset.prod_comm

private def experimentOfLaw (H : MultiHypergraph n V) (t : Nat)
    (laws : Fin n → FiniteLaw (Fin t → Bool)) : LocalizedMatching H t where
  N := n
  Input := Fin t → Bool
  laws := laws
  chosen := fun o e => Nibble.chosen H t (transposeHistory (value o)) e
  matching := fun o _ _ => chosen_matching H (transposeHistory (value o))
  reads := fun e f => @decide (Near H.Intersects t e f) (Classical.propDecidable _)
  depends := by
    intro e x y h
    apply propext
    apply chosen_local H t
    intro f hf i
    exact congrFun (h f (@decide_eq_true _ (Classical.propDecidable _) hf)) i
  location := fun f => (H.vertices f).head (H.nonempty f)
  local_reads := by
    intro e f hf
    exact vertex_near_of_edge_near H (@of_decide_eq_true _ (Classical.propDecidable _) hf)
      (List.head_mem (H.nonempty f))

/-- A positive margin above the desired rational marginal survives the
finite-product approximation. Locality and matching hold pointwise. -/
theorem exists_localizedMatching_of_margin (H : MultiHypergraph n V)
    (rate : Nat → unitInterval) (t : Nat) (p : ℚ) {gap : ℝ} (hgap : 0 < gap)
    (hprob : ∀ e : Fin n, (p : ℝ) + gap ≤
      (historyLaw n rate t).real {w | chosen H t w e}) :
    ∃ S : LocalizedMatching H t, ∀ e, p ≤ S.marginal e := by
  let laws : Fin n → Measure (Fin t → Bool) := fun _ => edgeHistoryLaw rate t
  let (f : Fin n) : IsProbabilityMeasure (laws f) := edgeHistoryLaw_isProbability _ _
  let event (e : Fin n) : Set (Fin n → Fin t → Bool) :=
    transposeHistory ⁻¹' {w | chosen H t w e}
  have hMeas (e : Fin n) : MeasurableSet (event e) := MeasurableSet.of_discrete
  obtain ⟨L, hL⟩ := exists_finite_product_probability_approx laws event hMeas hgap
  refine ⟨experimentOfLaw H t L, ?_⟩
  intro e
  have he : (Measure.pi laws).real (event e) = (historyLaw n rate t).real {w | chosen H t w e} :=
    real_preimage_of_preserving (measurePreserving_transposeHistory rate n t) MeasurableSet.of_discrete
  have h := (abs_lt.mp (hL e)).1
  rw [he] at h
  have hp := hprob e
  change -(gap) < ((product L).probability (fun o => chosen H t (transposeHistory (value o)) e) : ℝ) - _ at h
  change p ≤ (product L).probability (fun o => chosen H t (transposeHistory (value o)) e)
  have hb : (p : ℝ) ≤
      ((product L).probability (fun o => chosen H t (transposeHistory (value o)) e) : ℝ) := by
    linarith
  exact_mod_cast hb

theorem exists_localizedMatching_of_strict (H : MultiHypergraph n V) (rate : Nat → unitInterval)
    (t : Nat) (p : ℚ)
    (hp : ∀ e : Fin n, (p : ℝ) < (historyLaw n rate t).real {w | chosen H t w e}) :
    ∃ S : LocalizedMatching H t, ∀ e, p ≤ S.marginal e := by
  by_cases h : 0 < n
  · let gap (e : Fin n) := (historyLaw n rate t).real {w | chosen H t w e} - (p : ℝ)
    obtain ⟨e, hm, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) gap
      ⟨⟨0,h⟩, Finset.mem_univ _⟩
    have hg : 0 < gap e := sub_pos.mpr (hp e)
    apply exists_localizedMatching_of_margin H rate t p hg
    intro f
    have hf := hmin f (Finset.mem_univ _)
    dsimp only [gap] at *
    linarith
  · have hzero : n = 0 := by omega
    subst n
    exact exists_localizedMatching_of_margin H rate t p (gap := 1) (by norm_num)
      (fun e => Fin.elim0 e)

end AlonKim.Analysis.Nibble
