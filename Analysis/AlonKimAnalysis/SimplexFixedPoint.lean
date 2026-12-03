import Gametheory.Brouwer
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Projected profit choice on the probability simplex

Section 3.3 uses a Euclidean nearest-point projection to construct a
continuous self-map. Brouwer's theorem gives one profit choice for which
all averaged marginals have the prescribed lower bound.
-/

open scoped BigOperators InnerProductSpace

namespace AlonKimAnalysis.SimplexFixedPoint

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def projection (K : Set E) (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : E) : K :=
  ⟨(exists_norm_eq_iInf_of_complete_convex hne hc hv x).choose,
    (exists_norm_eq_iInf_of_complete_convex hne hc hv x).choose_spec.1⟩

theorem projection_variational (K : Set E) (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : E) (y : K) :
    ⟪x - (projection K hne hc hv x : E), (y : E) - projection K hne hc hv x⟫_ℝ ≤ 0 := by
  exact (norm_eq_iInf_iff_real_inner_le_zero hv (projection K hne hc hv x).property).mp
    (exists_norm_eq_iInf_of_complete_convex hne hc hv x).choose_spec.2 y y.property

theorem projection_nonexpansive (K : Set E) (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) : LipschitzWith 1 (projection K hne hc hv) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p := projection K hne hc hv x
  let q := projection K hne hc hv y
  let d : E := (p : E) - (q : E)
  have hp : ⟪x - (p : E), (q : E) - (p : E)⟫_ℝ ≤ 0 :=
    projection_variational K hne hc hv x q
  have hq : ⟪y - (q : E), d⟫_ℝ ≤ 0 := projection_variational K hne hc hv y p
  have hp' : 0 ≤ ⟪x - (p : E), d⟫_ℝ := by
    rw [show ((q : E) - (p : E)) = -d by dsimp [d]; abel, inner_neg_right] at hp
    linarith
  have hdecomp : (x - (p : E)) - (y - (q : E)) + d = x - y := by
    dsimp only [d]
    abel
  have hle : ⟪d, d⟫_ℝ ≤ ⟪x - y, d⟫_ℝ := by
    calc
      ⟪d, d⟫_ℝ ≤
          (⟪x - (p : E), d⟫_ℝ - ⟪y - (q : E), d⟫_ℝ) + ⟪d, d⟫_ℝ :=
        le_add_of_nonneg_left (sub_nonneg.mpr (hq.trans hp'))
      _ = ⟪x - y, d⟫_ℝ := by
        rw [← inner_sub_left, ← inner_add_left, hdecomp]
  have hnorm : ‖d‖ * ‖d‖ ≤ ‖x - y‖ * ‖d‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    exact hle.trans (real_inner_le_norm _ _)
  have hdist : ‖d‖ ≤ ‖x - y‖ := by
    by_cases hzero : ‖d‖ = 0
    · simpa only [hzero] using norm_nonneg (x - y)
    · exact le_of_mul_le_mul_right hnorm (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hzero))
  simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist

end Projection

section Simplex

variable (n : ℕ+)

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => stdSimplex ℝ (Fin n)
local notation "coords" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

private def simplexE : Set E := coords ⁻¹' S

private theorem simplexE_nonempty : (simplexE n).Nonempty := by
  have : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  refine ⟨(coords).symm (Pi.single (0 : Fin n) 1), ?_⟩
  change coords ((coords).symm _) ∈ S
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact single_mem_stdSimplex ℝ _

private theorem simplexE_complete : IsComplete (simplexE n) :=
  ((isClosed_stdSimplex ℝ (Fin n)).preimage (coords).continuous).isComplete

private theorem simplexE_convex : Convex ℝ (simplexE n) :=
  (convex_stdSimplex ℝ (Fin n)).linear_preimage (coords).toLinearEquiv.toLinearMap

private noncomputable def euclideanSimplexProjection : E → simplexE n :=
  projection (simplexE n) (simplexE_nonempty n) (simplexE_complete n) (simplexE_convex n)

noncomputable def simplexProjection (x : Fin n → ℝ) : S :=
  ⟨coords (euclideanSimplexProjection n ((coords).symm x)),
    (euclideanSimplexProjection n ((coords).symm x)).property⟩

theorem simplexProjection_continuous : Continuous (simplexProjection n) := by
  have hproj : Continuous (euclideanSimplexProjection n) :=
    (projection_nonexpansive _ (simplexE_nonempty n) (simplexE_complete n)
      (simplexE_convex n)).continuous
  exact ((coords).continuous.comp
    (continuous_subtype_val.comp (hproj.comp (coords).symm.continuous))).subtype_mk _

theorem simplexProjection_fixed_variational {u : S} {v : Fin n → ℝ}
    (hfixed : simplexProjection n (u.val - v) = u) (y : S) :
    ∑ i, v i * (u.val i) ≤ ∑ i, v i * (y.val i) := by
  let x := (coords).symm (u.val - v)
  let p := euclideanSimplexProjection n x
  have hp : (p : E) = (coords).symm u.val := by
    apply (coords).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val hfixed
  let y' : simplexE n := ⟨(coords).symm y.val, by
    change coords ((coords).symm y.val) ∈ S
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using y.property⟩
  have h := projection_variational (simplexE n) (simplexE_nonempty n)
    (simplexE_complete n) (simplexE_convex n) x y'
  change ⟪x - (p : E), (y' : E) - (p : E)⟫_ℝ ≤ 0 at h
  rw [hp] at h
  change ⟪(coords).symm (u.val - v) - (coords).symm u.val,
    (coords).symm y.val - (coords).symm u.val⟫_ℝ ≤ 0 at h
  rw [← map_sub, ← map_sub, sub_sub_cancel_left] at h
  rw [map_neg, inner_neg_left, neg_nonpos] at h
  simp only [PiLp.inner_apply, PiLp.coe_symm_continuousLinearEquiv, Real.inner_apply,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h
  exact sub_nonneg.mp h

/-- Given the continuous averaged marginal map and the profit estimate of
(3.12), choose a single deterministic profit vector for every coordinate. -/
theorem exists_profit_with_all_marginals
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (p : (Fin n → ℝ) → (Fin n → ℝ))
    (hp : ContinuousOn p {z | ∀ i, 0 < z i})
    {ζ β B : ℝ} (hζ : 0 < ζ) (hβ : 0 ≤ β)
    (hprofit : ∀ z, (∀ i, 0 < z i) →
      β * (∑ i, z i * x i) ≤ ∑ i, z i * p z i)
    (hcap : ∀ z, (∀ i, 0 < z i) → ∀ i, p z i / x i ≤ B) :
    ∃ z, (∀ i, 0 < z i) ∧ ∀ i, (β - ζ * B) * x i ≤ p z i := by
  let z (u : S) : Fin n → ℝ := fun i => (u.val i + ζ / (n : ℝ)) / x i
  let v (u : S) : Fin n → ℝ := fun i => p (z u) i / x i
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hz (u : S) (i : Fin n) : 0 < z u i :=
    div_pos (add_pos_of_nonneg_of_pos (u.property.1 i) (div_pos hζ hn)) (hx i)
  have hzContinuous : Continuous z := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _
  have hpz : Continuous (fun u : S => p (z u)) :=
    hp.comp_continuous hzContinuous (fun u => hz u)
  have hvContinuous : Continuous v := continuous_pi fun i =>
    ((continuous_apply i).comp hpz).div_const _
  let F (u : S) := simplexProjection n (u.val - v u)
  have hF : Continuous F :=
    (simplexProjection_continuous n).comp (continuous_subtype_val.sub hvContinuous)
  obtain ⟨u, hu⟩ := _root_.Brouwer F hF
  refine ⟨z u, hz u, fun i => (le_div_iff₀ (hx i)).mp ?_⟩
  have havg : β - ζ * B ≤ ∑ j, v u j * u.val j := by
    have h := hprofit (z u) (hz u)
    have hzsum : (∑ j, z u j * x j) = 1 + ζ := by
      have heq (j : Fin n) : z u j * x j = u.val j + ζ / (n : ℝ) :=
        div_mul_cancel₀ _ (hx j).ne'
      simp_rw [heq, Finset.sum_add_distrib, u.property.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hpsum : (∑ j, z u j * p (z u) j) =
        (∑ j, v u j * u.val j) + (ζ / (n : ℝ)) * ∑ j, v u j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [z, v]
      ring
    rw [hzsum, hpsum] at h
    have hsum : ∑ j, v u j ≤ (n : ℝ) * B := by
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcap (z u) (hz u) j)
    have hnonneg : 0 ≤ ζ / (n : ℝ) := div_nonneg hζ.le hn.le
    have hpert := mul_le_mul_of_nonneg_left hsum hnonneg
    have hfactor : ζ / (n : ℝ) * ((n : ℝ) * B) = ζ * B := by
      rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
    rw [hfactor] at hpert
    have hβζ : 0 ≤ β * ζ := mul_nonneg hβ hζ.le
    linarith
  let y : S := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
  have hvar := simplexProjection_fixed_variational n hu y
  have hy : (∑ j, v u j * y.val j) = v u i := by
    change (∑ j, v u j * Pi.single (M := fun _ => ℝ) i 1 j) = v u i
    classical
    simp [Pi.single_apply, mul_ite]
  rw [hy] at hvar
  exact havg.trans hvar

end Simplex

end AlonKimAnalysis.SimplexFixedPoint
