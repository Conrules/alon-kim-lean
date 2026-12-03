import AlonKimAnalysis.ProfitPerturbation
import AlonKimAnalysis.SimplexFixedPoint

/-!
# Choosing one deterministic profit vector

The measurable inclusion events for finitely many labelled members and
deterministic indices yield a continuous average after perturbing profits.
Equation (3.12) then implies the marginal bounds claimed in Proposition 3.2.
-/

open MeasureTheory Set
open scoped BigOperators

namespace AlonKimAnalysis.ProfitChoice

open ProfitPerturbation

variable {ι : Type*} [Fintype ι]

/-- Reindexing the projected simplex argument over an arbitrary finite family
of labels, including the empty family. -/
theorem exists_labelled_profit
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (p : (ι → ℝ) → (ι → ℝ))
    (hp : ContinuousOn p (positiveOrthant ι))
    {ζ β B : ℝ} (hζ : 0 < ζ) (hβ : 0 ≤ β)
    (hprofit : ∀ z ∈ positiveOrthant ι, β * (∑ i, z i * x i) ≤ ∑ i, z i * p z i)
    (hcap : ∀ z ∈ positiveOrthant ι, ∀ i, p z i / x i ≤ B) :
    ∃ z ∈ positiveOrthant ι, ∀ i, (β - ζ * B) * x i ≤ p z i := by
  classical
  rcases isEmpty_or_nonempty ι with ⟨hempty⟩ | hne
  · exact ⟨fun _ => 1, fun i => (hempty.false i).elim, fun i => (hempty.false i).elim⟩
  · let n : ℕ+ := ⟨Fintype.card ι, Fintype.card_pos_iff.mpr hne⟩
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let toFin (w : ι → ℝ) (i : Fin n) := w (e.symm i)
    let fromFin (w : Fin n → ℝ) (i : ι) := w (e i)
    have hto : Continuous toFin := continuous_pi fun i => continuous_apply (e.symm i)
    have hfrom : Continuous fromFin := continuous_pi fun i => continuous_apply (e i)
    have hmaps : MapsTo fromFin (positiveOrthant (Fin n)) (positiveOrthant ι) :=
      fun _ hw i => hw (e i)
    have hpFin : ContinuousOn (fun w => toFin (p (fromFin w))) (positiveOrthant (Fin n)) :=
      hto.comp_continuousOn (hp.comp hfrom.continuousOn hmaps)
    have hprofitFin (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
        β * (∑ i, w i * toFin x i) ≤ ∑ i, w i * toFin (p (fromFin w)) i := by
      have h := hprofit (fromFin w) (hmaps hw)
      have hlo : (∑ i : ι, fromFin w i * x i) = ∑ j : Fin n, w j * toFin x j :=
        Fintype.sum_equiv e _ _ (fun i => by simp [fromFin, toFin])
      have hhi : (∑ i : ι, fromFin w i * p (fromFin w) i) =
          ∑ j : Fin n, w j * toFin (p (fromFin w)) j :=
        Fintype.sum_equiv e _ _ (fun i => by simp [fromFin, toFin])
      rwa [hlo, hhi] at h
    have hcapFin (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
        toFin (p (fromFin w)) i / toFin x i ≤ B := hcap _ (hmaps hw) (e.symm i)
    obtain ⟨w, hw, hbound⟩ := SimplexFixedPoint.exists_profit_with_all_marginals n (toFin x)
      (fun i => hx (e.symm i)) _ hpFin hζ hβ hprofitFin hcapFin
    exact ⟨fromFin w, hmaps hw, fun i => by simpa [toFin] using hbound (e i)⟩

/-- The losses caused by multiplicative perturbation, rounding within an
interval, and the two dyadic operations in Section 3.3. -/
noncomputable def profitFactor (δ : ℝ) : ℝ :=
  (1 - δ) ^ (3 : ℕ) * (1 - 3 * δ) / (1 + δ)

theorem profitFactor_lower {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 8) :
    1 - 7 * δ ≤ profitFactor δ := by
  have hi : 0 ≤ 1 - 3 * δ := by linarith
  have hj : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
  have hk : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith only [hj]
  have hm : (1 - 7 * δ) * (1 + δ) ≤ (1 - 3 * δ) * (1 - 3 * δ) := by
    nlinarith only [sq_nonneg δ]
  exact (le_div_iff₀ (by linarith : 0 < 1 + δ)).mpr
    (hm.trans (mul_le_mul_of_nonneg_right hk hi))

section Events

variable {κ : Type*} [Fintype κ] {Ω : Type*} [MeasurableSpace Ω]

/-- Marginal inclusion probability, conditional only on the deterministic
index. All actual random choices are integrated over product measure. -/
noncomputable def indexedMarginal (ν : Measure Ω) (δ : ℝ)
    (event : κ → ι → Set ((ι → ℝ) × Ω)) (z : ι → ℝ) (d : κ) (a : ι) : ℝ :=
  ((perturbedProfitLaw δ z).prod ν).real (event d a)

noncomputable def averageMarginal (ν : Measure Ω) (δ : ℝ)
    (event : κ → ι → Set ((ι → ℝ) × Ω)) (z : ι → ℝ) (a : ι) : ℝ :=
  (∑ d, indexedMarginal ν δ event z d a) / Fintype.card κ

theorem continuousOn_averageMarginal (ν : Measure Ω) [IsProbabilityMeasure ν] (δ : ℝ)
    (hδ : 0 < δ) (event : κ → ι → Set ((ι → ℝ) × Ω))
    (hevent : ∀ d a, MeasurableSet (event d a)) :
    ContinuousOn (averageMarginal ν δ event) (positiveOrthant ι) := by
  apply continuousOn_pi.mpr
  intro a
  exact (continuousOn_finsetSum _ (fun d _ =>
    continuousOn_perturbedEventProbability ν δ hδ (hevent d a))).div_const _

/-- Equations (3.12) and measurability of the actual inclusion events suffice
for the deterministic profit selection at the end of Proposition 3.2. -/
theorem exists_profit_for_uniform_indices [Nonempty κ]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : ι → ℝ) (hx : ∀ a, 0 < x a)
    (event : κ → ι → Set ((ι → ℝ) × Ω)) (hevent : ∀ d a, MeasurableSet (event d a))
    {η C δ : ℝ} (hη : 0 < η) (hC : 0 < C) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1 / 8) (hδη : 14 * δ ≤ η)
    (hprofit : ∀ z ∈ positiveOrthant ι,
      (profitFactor δ / C) * (∑ a, z a * x a) ≤ ∑ a, z a * averageMarginal ν δ event z a)
    (hcap : ∀ z ∈ positiveOrthant ι, ∀ d a, indexedMarginal ν δ event z d a ≤ x a / C) :
    ∃ z ∈ positiveOrthant ι,
      (∀ d a, 0 ≤ indexedMarginal ν δ event z d a ∧
        indexedMarginal ν δ event z d a ≤ x a / C) ∧
      ∀ a, (1 - η) * x a / C ≤ averageMarginal ν δ event z a := by
  have hP : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have havgCap (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) (a : ι) :
      averageMarginal ν δ event z a / x a ≤ 1 / C := by
    apply (div_le_iff₀ (hx a)).mpr
    unfold averageMarginal
    apply (div_le_iff₀ hP).mpr
    have hsum := Finset.sum_le_sum
      (s := (Finset.univ : Finset κ)) (fun d _ => hcap z hz d a)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv,
      one_mul, mul_one, mul_comm, mul_assoc, mul_left_comm] using hsum
  have hfactor := profitFactor_lower hδ.le hδsmall
  have hβ : 0 ≤ profitFactor δ / C := div_nonneg (by linarith) hC.le
  have hmargin : (1 - η) / C ≤ profitFactor δ / C - η / 2 * (1 / C) := by
    calc
      (1 - η) / C ≤ (profitFactor δ - η / 2) / C :=
        (div_le_div_iff_of_pos_right hC).mpr (by linarith)
      _ = _ := by ring
  obtain ⟨z, hz, hbound⟩ := exists_labelled_profit x hx (averageMarginal ν δ event)
    (continuousOn_averageMarginal ν δ hδ event hevent) (half_pos hη) hβ hprofit havgCap
  refine ⟨z, hz, fun d a => ⟨ENNReal.toReal_nonneg, hcap z hz d a⟩, fun a => ?_⟩
  calc
    (1 - η) * x a / C = ((1 - η) / C) * x a := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmargin (hx a).le).trans (hbound a)

end Events

end AlonKimAnalysis.ProfitChoice
