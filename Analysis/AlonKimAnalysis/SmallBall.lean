import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! The small-ball estimate for the independent profit perturbations in (3.7).

The ambient product carries its coordinate maximum norm. Intrinsic balls
in a subspace scale by its dimension, whereas ambient balls are products
of intervals. The column inequalities are already coordinatewise, so this
choice of norm gives the required estimate directly.
-/

noncomputable section

open Set Metric MeasureTheory BigOperators
open scoped NNReal ENNReal Matrix

namespace AlonKimAnalysis.SmallBall

section Volumetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Open balls of half the separation give a volume bound on the number
of centers of a finite packing in a closed ball. -/
theorem card_separated_le (s : Finset E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hs : (↑s : Set E) ⊆ closedBall 0 R)
    (hsep : (↑s : Set E).Pairwise fun x y => ε ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  let : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  let d := Module.finrank ℝ E
  let U : Set E := ⋃ v ∈ s, ball v (ε / 2)
  have hε' : 0 < ε / 2 := by positivity
  have hpd : (↑s : Set E).PairwiseDisjoint (fun v => ball v (ε / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have hl := hsep hx hy hxy
    linarith
  have hcontain : U ⊆ closedBall 0 (R + ε / 2) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨v, hv⟩
    rcases Set.mem_iUnion.mp hv with ⟨hvs, hvx⟩
    have hbound := hs hvs
    apply mem_closedBall.mpr
    calc
      dist x 0 ≤ dist x v + dist v 0 := dist_triangle _ _ _
      _ ≤ R + ε / 2 := by
        have h₁ := mem_ball.mp hvx
        have h₂ := mem_closedBall.mp hbound
        linarith
  have hball (v : E) : μ.real (ball v (ε / 2)) =
      (ε / 2) ^ d * μ.real (ball 0 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos v hε', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hmeasU : μ.real U = (s.card : ℝ) * (ε / 2) ^ d * μ.real (ball 0 1) := by
    rw [measureReal_biUnion_finset hpd (fun _ _ => measurableSet_ball)
      (fun _ _ => (measure_ball_lt_top (μ := μ)).ne)]
    simp [hball, mul_assoc]
  have hmeas := measureReal_mono (μ := μ) hcontain
    (measure_closedBall_lt_top (μ := μ)).ne
  rw [hmeasU, μ.addHaar_real_closedBall _ (by positivity)] at hmeas
  have hunit : 0 < μ.real (ball 0 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos (μ := μ) (0 : E) zero_lt_one).ne'
      (measure_ball_lt_top (μ := μ)).ne
  have hcancel := le_of_mul_le_mul_right hmeas hunit
  calc
    (s.card : ℝ) ≤ (R + ε / 2) ^ d / (ε / 2) ^ d :=
      (le_div_iff₀ (pow_pos hε' d)).mpr hcancel
    _ = (1 + 2 * R / ε) ^ d := by
      rw [← div_pow]
      congr 1
      field_simp
      ring

/-- A bounded closed ball in a finite-dimensional normed space has
a finite net with the volumetric cardinality bound. -/
theorem exists_closedBall_net {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E ∧
      ∀ x ∈ closedBall (0 : E) R, ∃ y ∈ s, dist x y ≤ ε := by
  let A := closedBall (0 : E) R
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  have he : e ≠ 0 := by
    change (⟨ε, hε.le⟩ : ℝ≥0) ≠ 0
    exact NNReal.coe_ne_zero.mp hε.ne'
  have hediv : e / 2 ≠ 0 := div_ne_zero he (by norm_num)
  have hcompact : IsCompact A := isCompact_closedBall 0 R
  obtain ⟨C, _, hCfin, hCcover⟩ := exists_finite_isCover_of_isCompact hediv hcompact
  have hpacking : packingNumber e A ≠ ⊤ := by
    have hb := (packingNumber_two_mul_le_externalCoveringNumber (e / 2) A).trans
      hCcover.externalCoveringNumber_le_encard
    have heq : 2 * (e / 2) = e := by ring
    rw [heq] at hb
    exact (hb.trans_lt (Set.encard_ne_top_iff.mpr hCfin).lt_top).ne
  let N := maximalSeparatedSet e A
  have hNfin : N.Finite := Set.encard_ne_top_iff.mp (by
    dsimp only [N]
    rw [encard_maximalSeparatedSet hpacking]
    exact hpacking)
  let s := hNfin.toFinset
  have hNs : (↑s : Set E) = N := hNfin.coe_toFinset
  refine ⟨s, card_separated_le s hR hε ?_ ?_, ?_⟩
  · rw [hNs]
    exact maximalSeparatedSet_subset
  · rw [hNs]
    intro x hx y hy hxy
    have ht : (e : ℝ≥0∞) < edist x y :=
      (isSeparated_maximalSeparatedSet (ε := e) (A := A)) hx hy hxy
    rw [edist_nndist] at ht
    exact (show ε < dist x y from ENNReal.coe_lt_coe.mp ht).le
  · intro x hx
    have hc := (isCover_maximalSeparatedSet hpacking) hx
    obtain ⟨y, hy, hxy⟩ := hc
    exact ⟨y, by change y ∈ (↑s : Set E); rwa [hNs],
      by
        change edist x y ≤ (e : ℝ≥0∞) at hxy
        rw [edist_nndist] at hxy
        exact ENNReal.coe_le_coe.mp hxy⟩

end Volumetric

section Tube

variable {ι : Type*} [Fintype ι]

/-- The necessary event for small coordinatewise residuals against a
fixed subspace, with a bound on the size of the perturbed profit vector. -/
def tube (V : Submodule ℝ (ι → ℝ)) (W τ : ℝ) : Set (ι → ℝ) :=
  {x | ‖x‖ ≤ W ∧ ∃ v : V, dist x (v : ι → ℝ) ≤ τ}

theorem isClosed_tube (V : Submodule ℝ (ι → ℝ)) (W τ : ℝ) :
    IsClosed (tube V W τ) := by
  have hV : IsClosed (V : Set (ι → ℝ)) := V.closed_of_finiteDimensional
  have hn : (V : Set (ι → ℝ)).Nonempty := ⟨0, V.zero_mem⟩
  have heq :
      tube V W τ = {x | ‖x‖ ≤ W} ∩ {x | infDist x (V : Set (ι → ℝ)) ≤ τ} := by
    ext x
    constructor
    · rintro ⟨hx, v, hv⟩
      exact ⟨hx, (infDist_le_dist_of_mem v.property).trans hv⟩
    · rintro ⟨hx, hd⟩
      obtain ⟨v, hv, he⟩ := hV.exists_infDist_eq_dist hn x
      exact ⟨hx, ⟨v, hv⟩, he ▸ hd⟩
  rw [heq]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_infDist_pt _) continuous_const)

/-- Combining the intrinsic net bound with any uniform bound on the
mass of the corresponding ambient balls. This also applies to discrete laws. -/
theorem measure_tube_le (V : Submodule ℝ (ι → ℝ)) (law : Measure (ι → ℝ))
    {W τ b : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hmass : ∀ x, law (closedBall x (2 * τ)) ≤ ENNReal.ofReal (b ^ Fintype.card ι)) :
    law (tube V W τ) ≤
      ENNReal.ofReal ((1 + 2 * (W + τ) / τ) ^ Module.finrank ℝ V * b ^ Fintype.card ι) := by
  obtain ⟨s, hsize, hnet⟩ := exists_closedBall_net (E := V) (R := W + τ)
    (by positivity) hτ
  let U := ⋃ v ∈ s, closedBall (v : ι → ℝ) (2 * τ)
  have hcontain : tube V W τ ⊆ U := by
    intro x hx
    obtain ⟨hxW, v, hv⟩ := hx
    have hvW : v ∈ closedBall (0 : V) (W + τ) := by
      apply mem_closedBall.mpr
      change dist (v : ι → ℝ) 0 ≤ W + τ
      calc
        _ ≤ dist (v : ι → ℝ) x + dist x 0 := dist_triangle _ _ _
        _ ≤ W + τ := by rw [dist_comm (v : ι → ℝ) x, dist_zero_right]; linarith
    obtain ⟨y, hy, hclose⟩ := hnet v hvW
    refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, mem_closedBall.mpr ?_⟩⟩
    calc
      dist x (y : ι → ℝ) ≤ dist x (v : ι → ℝ) + dist (v : ι → ℝ) (y : ι → ℝ) :=
        dist_triangle _ _ _
      _ ≤ 2 * τ := by
        change dist (v : ι → ℝ) (y : ι → ℝ) ≤ τ at hclose
        linarith
  calc
    law (tube V W τ) ≤ law U := measure_mono hcontain
    _ ≤ ∑ v ∈ s, law (closedBall (v : ι → ℝ) (2 * τ)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal (b ^ Fintype.card ι) :=
      Finset.sum_le_sum fun v _ => hmass (v : ι → ℝ)
    _ = ENNReal.ofReal ((s.card : ℝ) * b ^ Fintype.card ι) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsize (by positivity))

end Tube

section IndependentUniform

/-- The uniform probability law on a closed interval of positive length.
The defining formula also gives a measure when the interval degenerates. -/
def intervalLaw (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Icc a b)

theorem intervalLaw_univ {a b : ℝ} (hab : a < b) : intervalLaw a b univ = 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  rw [intervalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.ofReal_inv_of_pos hd]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hd) ENNReal.ofReal_ne_top

theorem intervalLaw_Icc {a b : ℝ} (hab : a < b) : intervalLaw a b (Icc a b) = 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  rw [intervalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_self, Real.volume_Icc, ENNReal.ofReal_inv_of_pos hd]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hd) ENNReal.ofReal_ne_top

/-- The mass of any radius-`s` interval under a uniform law of width
at least `μ` is at most `2s/μ`. -/
theorem intervalLaw_closedBall_le {a b μ s : ℝ} (hμ : 0 < μ) (hw : μ ≤ b - a)
    (hs : 0 ≤ s) (c : ℝ) :
    intervalLaw a b (closedBall c s) ≤ ENNReal.ofReal (2 * s / μ) := by
  have hw' : 0 < b - a := hμ.trans_le hw
  rw [intervalLaw, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal ((b - a)⁻¹) * volume (closedBall c s) :=
      mul_le_mul' le_rfl (Measure.restrict_le_self _)
    _ = ENNReal.ofReal (2 * s / (b - a)) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hμ hw)

variable {ι : Type*} [Fintype ι]

/-- Restricting a finite independent family of profits to a prescribed
subfamily gives the product of the corresponding original marginal laws. -/
theorem map_restrict_pi {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (s : Finset ι) :
    (Measure.pi law).map (fun x (i : s) => x i) = Measure.pi (fun i : s => law i) := by
  classical
  have hm : Measurable (fun x : ι → ℝ => fun i : s => x i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι)
  symm
  apply Measure.pi_eq
  intro t ht
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  let t' : ι → Set ℝ := fun i => if hi : i ∈ s then t ⟨i, hi⟩ else univ
  have hpre : (fun x : ι → ℝ => fun i : s => x i) ⁻¹' (univ.pi t) = (↑s : Set ι).pi t' := by
    ext x
    constructor
    · intro hx i hi
      have hi' : i ∈ s := hi
      change x i ∈ t' i
      dsimp only [t']
      rw [dif_pos hi']
      exact hx (i := (⟨i, hi'⟩ : s)) (Set.mem_univ _)
    · intro hx i _
      change x i ∈ t i
      have hh := hx (i := (i : ι)) i.property
      change x i ∈ t' i at hh
      simpa only [t', dif_pos i.property] using hh
  rw [hpre, Measure.pi_pi_finset]
  rw [← Finset.prod_attach, Finset.univ_eq_attach]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [t']
  rw [dif_pos i.property]

theorem pi_intervalLaw_closedBall_le (a b : ι → ℝ)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hw : ∀ i, μ ≤ b i - a i) (c : ι → ℝ) :
    (Measure.pi fun i => intervalLaw (a i) (b i)) (closedBall c (2 * τ)) ≤
      ENNReal.ofReal ((4 * τ / μ) ^ Fintype.card ι) := by
  let (i : ι) : IsProbabilityMeasure (intervalLaw (a i) (b i)) :=
    ⟨intervalLaw_univ (sub_pos.mp (hμ.trans_le (hw i)))⟩
  rw [closedBall_pi _ (by positivity), Measure.pi_pi]
  calc
    _ ≤ ∏ _ : ι, ENNReal.ofReal (4 * τ / μ) := by
      apply Finset.prod_le_prod'
      intro i _
      rw [show 4 * τ = 2 * (2 * τ) by ring]
      exact intervalLaw_closedBall_le hμ (hw i) (by positivity) (c i)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by positivity)]

variable {κ : Type*} [Fintype κ]

/-- The necessary residual event associated with a fixed incidence matrix.
The common row parameter is existential, so it may depend on all profits. -/
def residualEvent (A : Matrix ι κ ℝ) (W τ : ℝ) : Set (ι → ℝ) :=
  {x | ‖x‖ ≤ W ∧ ∃ p : κ → ℝ, ∀ i, |x i - (A *ᵥ p) i| ≤ τ}

theorem residualEvent_eq_tube (A : Matrix ι κ ℝ) {W τ : ℝ} (hτ : 0 ≤ τ) :
    residualEvent A W τ = tube (LinearMap.range A.mulVecLin) W τ := by
  ext x
  constructor
  · rintro ⟨hx, p, hp⟩
    refine ⟨hx, ⟨A.mulVecLin p, ⟨p, rfl⟩⟩, (dist_pi_le_iff hτ).mpr ?_⟩
    intro i
    change dist (x i) ((A *ᵥ p) i) ≤ τ
    rw [Real.dist_eq]
    exact hp i
  · rintro ⟨hx, ⟨v, p, hp⟩, hd⟩
    refine ⟨hx, p, fun i => ?_⟩
    change A.mulVecLin p = v at hp
    change dist x v ≤ τ at hd
    have hi := (dist_pi_le_iff hτ).mp hd i
    rw [← hp, Real.dist_eq] at hi
    exact hi

theorem isClosed_residualEvent (A : Matrix ι κ ℝ) {W τ : ℝ} (hτ : 0 ≤ τ) :
    IsClosed (residualEvent A W τ) := by
  rw [residualEvent_eq_tube A hτ]
  exact isClosed_tube _ _ _

/-- Residuals which are simultaneously small against some row parameters
have small probability when the number of rows is smaller than the number
of columns. -/
theorem measure_matrix_residual_le_of_mass
    (A : Matrix ι κ ℝ) (law : Measure (ι → ℝ)) {W τ b : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hmass : ∀ x, law (closedBall x (2 * τ)) ≤ ENNReal.ofReal (b ^ Fintype.card ι)) :
    law (residualEvent A W τ) ≤
      ENNReal.ofReal ((1 + 2 * (W + τ) / τ) ^ Fintype.card κ *
        b ^ Fintype.card ι) := by
  let f : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := A.mulVecLin
  let V := LinearMap.range f
  have hd : Module.finrank ℝ V ≤ Fintype.card κ := by
    simpa [V] using LinearMap.finrank_range_le f
  rw [residualEvent_eq_tube A hτ.le]
  calc
    _ ≤ ENNReal.ofReal ((1 + 2 * (W + τ) / τ) ^ Module.finrank ℝ V *
        b ^ Fintype.card ι) := measure_tube_le V law hW hτ hb hmass
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by
        have h : 0 ≤ 2 * (W + τ) / τ := by positivity
        linarith) hd) (by positivity))

theorem measure_matrix_residual_le
    (A : Matrix ι κ ℝ) (a b : ι → ℝ) {W τ μ : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hμ : 0 < μ) (hw : ∀ i, μ ≤ b i - a i) :
    (Measure.pi fun i => intervalLaw (a i) (b i)) (residualEvent A W τ) ≤
      ENNReal.ofReal ((1 + 2 * (W + τ) / τ) ^ Fintype.card κ *
        (4 * τ / μ) ^ Fintype.card ι) :=
  measure_matrix_residual_le_of_mass A _ hW hτ (by positivity)
    (pi_intervalLaw_closedBall_le a b hμ hτ hw)

end IndependentUniform

section UniformRate

/-- Fixing a positive proportional codimension allows one tolerance
to make the upper bound geometric with any prescribed positive rate,
independently of the number of columns and rows. -/
theorem exists_geometric_tolerance {W μ ξ η : ℝ}
    (hW : 0 ≤ W) (hμ : 0 < μ) (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ d l : ℕ, (l : ℝ) ≤ (1 - ξ) * (d : ℝ) →
      (1 + 2 * (W + τ) / τ) ^ l * (4 * τ / μ) ^ d ≤ η ^ d := by
  let α : ℝ := 1 + 2 * (W + 1)
  let k : ℝ := α * (4 / μ)
  have hα : 1 ≤ α := by dsimp [α]; linarith
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hk : 0 < k := by dsimp only [k]; positivity
  obtain ⟨q, hq⟩ := exists_nat_ge (1 / ξ)
  have hqmul : 1 ≤ (q : ℝ) * ξ := (div_le_iff₀ hξ).mp hq
  have hq0 : q ≠ 0 := by
    intro heq
    rw [heq] at hqmul
    norm_num at hqmul
  let a : ℝ := min (1 / 2) (η / k)
  have ha : 0 < a := lt_min (by norm_num) (div_pos hη hk)
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let τ := a ^ q
  have hτ : 0 < τ := pow_pos ha _
  have hτ1 : τ < 1 := pow_lt_one₀ ha.le ha1 hq0
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro d l hl
  have hld : l ≤ d := by
    have hξd : 0 ≤ ξ * (d : ℝ) := by positivity
    have hle : (l : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast hle
  have hcount : d ≤ q * (d - l) := by
    have hξd : ξ * (d : ℝ) ≤ ((d-l : ℕ) : ℝ) := by rw [Nat.cast_sub hld]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hqmul (by positivity : 0 ≤ (d : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hξd (by positivity : 0 ≤ (q : ℝ))
    have hc : (d : ℝ) ≤ (q : ℝ) * (((d - l : ℕ)) : ℝ) := by nlinarith
    exact_mod_cast hc
  have hbase : 1 + 2 * (W + τ) / τ ≤ α / τ := by
    apply (le_div_iff₀ hτ).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hτ.ne']
    dsimp [α]
    linarith
  have hpow : τ ^ (d - l) ≤ a ^ d := by
    change (a ^ q) ^ (d - l) ≤ a ^ d
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le ha1.le hcount
  have hfactor : τ ^ d = τ ^ l * τ ^ (d-l) := by rw [← pow_add, Nat.add_sub_of_le hld]
  calc
    _ ≤ (α / τ) ^ l * (4 * τ / μ) ^ d := by
      gcongr
    _ = α ^ l * (4 / μ) ^ d * τ ^ (d-l) := by
      rw [div_pow, show 4 * τ / μ = (4 / μ) * τ by ring, mul_pow, hfactor]
      field_simp
    _ ≤ α ^ d * (4 / μ) ^ d * a ^ d := by
      gcongr
    _ = (k * a) ^ d := by simp [k, mul_pow]
    _ ≤ η ^ d := by
      apply pow_le_pow_left₀ (by positivity)
      have hb : a ≤ η / k := min_le_right _ _
      rw [mul_comm]
      exact (le_div_iff₀ hk).mp hb

end UniformRate

section ColumnSets

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem ae_pi_intervalLaw_mem (a b : ι → ℝ) (h : ∀ i, a i < b i) :
    ∀ᵐ x ∂(Measure.pi fun i => intervalLaw (a i) (b i)), ∀ i, x i ∈ Icc (a i) (b i) := by
  let law := Measure.pi fun i => intervalLaw (a i) (b i)
  let (i : ι) : IsProbabilityMeasure (intervalLaw (a i) (b i)) :=
    ⟨intervalLaw_univ (h i)⟩
  have hm : MeasurableSet (univ.pi (fun i => Icc (a i) (b i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmass : law (univ.pi (fun i => Icc (a i) (b i))) = 1 := by
    rw [Measure.pi_pi]
    simp [intervalLaw_Icc, h]
  have huniv : law univ = 1 := measure_univ
  have hae : ∀ᵐ x ∂law, x ∈ univ.pi (fun i => Icc (a i) (b i)) := by
    apply ae_iff.mpr
    change law (univ.pi (fun i => Icc (a i) (b i)))ᶜ = 0
    rw [measure_compl hm (by rw [hmass]; exact ENNReal.one_ne_top), huniv, hmass, tsub_self]
  filter_upwards [hae] with x hx i
  exact Set.mem_pi.mp hx i (mem_univ i)

/-- The necessary small-residual event for a subfamily (S) of columns
and a prescribed set (T) of rows, lifted to the full profit space. -/
def restrictedResidualEvent (A : Matrix ι κ ℝ) (S : Finset ι) (T : Finset κ) (W τ : ℝ) :
    Set (ι → ℝ) :=
  (fun x (i : S) => x i) ⁻¹' residualEvent (A.submatrix ((↑) : S → ι) ((↑) : T → κ)) W τ

omit [Fintype κ] in
theorem measurableSet_restrictedResidualEvent (A : Matrix ι κ ℝ) (S : Finset ι)
    (T : Finset κ) {W τ : ℝ} (hτ : 0 ≤ τ) :
    MeasurableSet (restrictedResidualEvent A S T W τ) :=
  (isClosed_residualEvent _ hτ).measurableSet.preimage
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι))

omit [Fintype κ] in
theorem measure_restrictedResidualEvent_le_of_marginals
    (A : Matrix ι κ ℝ) (S : Finset ι) (T : Finset κ)
    (law : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    {W τ b : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hmarginal : ∀ i x, law i (closedBall x (2 * τ)) ≤ ENNReal.ofReal b) :
    (Measure.pi law) (restrictedResidualEvent A S T W τ) ≤
      ENNReal.ofReal ((1 + 2 * (W + τ) / τ) ^ T.card * b ^ S.card) := by
  let f (x : ι → ℝ) (i : S) := x i
  let B := A.submatrix ((↑) : S → ι) ((↑) : T → κ)
  let E := residualEvent B W τ
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι)
  have hE : MeasurableSet E := (isClosed_residualEvent _ hτ.le).measurableSet
  change (Measure.pi law) (f ⁻¹' E) ≤ _
  rw [← Measure.map_apply hf hE, map_restrict_pi]
  rw [← Fintype.card_coe S, ← Fintype.card_coe T]
  refine measure_matrix_residual_le_of_mass B _ hW hτ hb (fun x => ?_)
  rw [closedBall_pi _ (by positivity), Measure.pi_pi]
  calc
    _ ≤ ∏ _ : S, ENNReal.ofReal b := Finset.prod_le_prod' fun i _ => hmarginal i (x i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hb]

omit [Fintype ι] in
/-- A residual witnessed by the full row parameter also gives the
necessary event on a column set, when all its nonzero rows lie in (T). -/
theorem mem_restrictedResidualEvent_of_residual (A : Matrix ι κ ℝ)
    (S : Finset ι) (T : Finset κ) {W τ : ℝ} (hW : 0 ≤ W) {x : ι → ℝ} {p : κ → ℝ}
    (hsize : ∀ i ∈ S, |x i| ≤ W) (hzero : ∀ i ∈ S, ∀ j ∉ T, A i j = 0)
    (hnear : ∀ i ∈ S, |x i - (A *ᵥ p) i| ≤ τ) :
    x ∈ restrictedResidualEvent A S T W τ := by
  classical
  refine ⟨(pi_norm_le_iff_of_nonneg hW).mpr (fun i => ?_), (fun j => p j), ?_⟩
  · simpa only [Real.norm_eq_abs] using hsize _ i.property
  · intro i
    have heq :
        (A.submatrix ((↑) : S → ι) ((↑) : T → κ) *ᵥ (fun j : T => p j)) i =
        (A *ᵥ p) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [Finset.univ_eq_attach, Finset.sum_attach T (fun j => A i j * p j)]
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ hj
      rw [hzero _ i.property _ hj, zero_mul]
    change |x i - (A.submatrix ((↑) : S → ι) ((↑) : T → κ) *ᵥ (fun j : T => p j)) i| ≤ τ
    rw [heq]
    exact hnear _ i.property

omit [Fintype κ] in
/-- One tolerance gives a geometric bound for every deficient column set
of every fixed matrix with independent interval perturbations. -/
theorem exists_restrictedResidualEvent_bound {W μ ξ η : ℝ}
    (hW : 0 ≤ W) (hμ : 0 < μ) (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ (A : Matrix ι κ ℝ) (a b : ι → ℝ), (∀ i, μ ≤ b i - a i) →
        ∀ (S : Finset ι) (T : Finset κ), (T.card : ℝ) ≤ (1 - ξ) * (S.card : ℝ) →
          (Measure.pi fun i => intervalLaw (a i) (b i)) (restrictedResidualEvent A S T W τ) ≤
            ENNReal.ofReal (η ^ S.card) := by
  obtain ⟨τ, hτ, hτ1, hbound⟩ := exists_geometric_tolerance hW hμ hξ hη
  refine ⟨τ, hτ, hτ1, fun A a b hab S T hcard => ?_⟩
  let law (i : ι) : Measure ℝ := intervalLaw (a i) (b i)
  let (i : ι) : IsProbabilityMeasure (law i) :=
    ⟨intervalLaw_univ (sub_pos.mp (hμ.trans_le (hab i)))⟩
  let f (x : ι → ℝ) (i : S) := x i
  let E := residualEvent (A.submatrix ((↑) : S → ι) ((↑) : T → κ)) W τ
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι)
  have hE : MeasurableSet E := (isClosed_residualEvent _ hτ.le).measurableSet
  change (Measure.pi law) (f ⁻¹' E) ≤ _
  rw [← Measure.map_apply hf hE, map_restrict_pi]
  refine (measure_matrix_residual_le _ (fun i : S => a i) (fun i : S => b i)
    hW hτ hμ (fun i => hab i)).trans ?_
  simpa only [Fintype.card_coe] using ENNReal.ofReal_le_ofReal (hbound S.card T.card hcard)

end ColumnSets

end AlonKimAnalysis.SmallBall
