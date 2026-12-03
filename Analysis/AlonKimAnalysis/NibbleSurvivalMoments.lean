import AlonKimAnalysis.NibbleStep
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Moments for a random surviving vertex set. Joint survival
probabilities of sets of size at most twice the rank minus one control
the deviation of the residual degree. -/

open MeasureTheory Set

namespace AlonKim.Analysis.Nibble

noncomputable section

variable {n k : Nat} {V : Type} [DecidableEq V]

/-- All edges of the original hypergraph incident to a vertex. -/
def allIncident (H : MultiHypergraph n V) (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun e => v ∈ vertices H e)

@[simp]
theorem mem_allIncident (H : MultiHypergraph n V) (v : V) (e : Fin n) :
    e ∈ allIncident H v ↔ v ∈ vertices H e := by simp [allIncident]

theorem allIncident_card (H : MultiHypergraph n V) (v : V) :
    (allIncident H v).card = H.degree v := by
  have heq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  have h := (List.nodup_finRange n).card_eq_countP (P := fun e => v ∈ H.vertices e)
  rw [heq] at h
  simpa [allIncident, vertices, MultiHypergraph.degree] using h

theorem allIncident_inter_card (H : MultiHypergraph n V) (v w : V) :
    ((allIncident H v) ∩ (allIncident H w)).card = H.codegree v w := by
  have heq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  have h := (List.nodup_finRange n).card_eq_countP
    (P := fun e => v ∈ H.vertices e ∧ w ∈ H.vertices e)
  rw [heq] at h
  have hset : (allIncident H v) ∩ (allIncident H w) =
      Finset.univ.filter (fun e => v ∈ H.vertices e ∧ w ∈ H.vertices e) := by
    ext i
    simp [vertices]
  rwa [hset]

theorem vertices_card (H : MultiHypergraph n V) (hk : H.Uniform k) (e : Fin n) :
    (vertices H e).card = k :=
  (List.toFinset_card_of_nodup (H.nodup e)).trans (hk e)

private theorem incident_eq_filter (H : MultiHypergraph n V) (A : Finset V) (v : V) :
    incident H A v = (allIncident H v).filter (fun e => vertices H e ⊆ A) := by
  ext e
  simp [and_comm]

/-- At most kC edges through v share any other vertex with a specified
edge, if the maximum codegree is at most C. -/
theorem count_overlapping_edges (H : MultiHypergraph n V) (hk : H.Uniform k)
    {C : Nat} (hC : H.CodegreeLE C) (v : V) (e : Fin n) :
    ((allIncident H v).filter (fun f =>
      ∃ w ∈ (vertices H e).erase v, w ∈ vertices H f)).card ≤ k * C := by
  classical
  let W := (vertices H e).erase v
  let bad := (allIncident H v).filter (fun f => ∃ w ∈ W, w ∈ vertices H f)
  have hsub : bad ⊆ W.biUnion (fun w => (allIncident H v) ∩ allIncident H w) := by
    intro f hf
    obtain ⟨hv, w, hw, hfw⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_inter.mpr ⟨hv, (mem_allIncident _ _ _).mpr hfw⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ W, C := Finset.sum_le_sum fun w hw => by
      rw [allIncident_inter_card]
      exact hC (Ne.symm (Finset.mem_erase.mp hw).1)
    _ = W.card * C := by simp
    _ ≤ k * C := Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans_eq (vertices_card H hk e))

theorem card_union_if_only_common_vertex (H : MultiHypergraph n V) (hk : H.Uniform k)
    {v : V} {e f : Fin n} (he : e ∈ allIncident H v) (hf : f ∈ allIncident H v)
    (h : ¬ ∃ w ∈ (vertices H e).erase v, w ∈ vertices H f) :
    (vertices H e ∪ vertices H f).card = 2 * k - 1 := by
  have hset : vertices H e ∩ vertices H f = {v} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwe, hwf⟩
      by_contra hn
      exact h ⟨w, Finset.mem_erase.mpr ⟨hn, hwe⟩, hwf⟩
    · rintro rfl
      exact ⟨(mem_allIncident _ _ _).mp he, (mem_allIncident _ _ _).mp hf⟩
  have hc := Finset.card_union_add_card_inter (vertices H e) (vertices H f)
  rw [hset, Finset.card_singleton, vertices_card H hk e, vertices_card H hk f] at hc
  omega

section Probability

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Finset V)

/-- The probability that the specified vertex set is present. -/
def survival (S : Finset V) : ℝ := μ.real {ω | S ⊆ A ω}

def survivalIndicator (S : Finset V) (ω : Ω) : ℝ :=
  open Classical in if S ⊆ A ω then 1 else 0

theorem integrable_survivalIndicator (S : Finset V) :
    Integrable (survivalIndicator A S) μ := by
  classical
  apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with ω
  by_cases h : S ⊆ A ω <;> simp [survivalIndicator, h]

omit [IsProbabilityMeasure μ] in
theorem integral_survivalIndicator (S : Finset V) :
    (∫ ω, survivalIndicator A S ω ∂μ) = survival μ A S := by
  classical
  have h : survivalIndicator A S = ({ω : Ω | S ⊆ A ω} : Set Ω).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases hω : S ⊆ A ω <;> simp [survivalIndicator, hω]
  rw [h]
  exact integral_indicator_one (μ := μ) (s := {ω : Ω | S ⊆ A ω}) MeasurableSet.of_discrete

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] in
private theorem survivalIndicator_mul (S T : Finset V) (ω : Ω) :
    survivalIndicator A S ω * survivalIndicator A T ω = survivalIndicator A (S ∪ T) ω := by
  classical
  by_cases hS : S ⊆ A ω <;> by_cases hT : T ⊆ A ω <;>
    simp [survivalIndicator, Finset.union_subset_iff, hS, hT]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] in
/-- Each remaining incident edge contributes an indicator of survival of
its whole vertex set. -/
theorem incident_card_cast_eq_sum (H : MultiHypergraph n V) (v : V) (ω : Ω) :
    ((incident H (A ω) v).card : ℝ) =
      ∑ e ∈ allIncident H v, survivalIndicator A (vertices H e) ω := by
  classical
  rw [incident_eq_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp [survivalIndicator]

/-- Exact first moment. -/
theorem integral_degree (H : MultiHypergraph n V) (v : V) :
    (∫ ω, ((incident H (A ω) v).card : ℝ) ∂μ) =
      ∑ e ∈ allIncident H v, survival μ A (vertices H e) := by
  simp_rw [incident_card_cast_eq_sum]
  rw [integral_finsetSum _ (fun _ _ => integrable_survivalIndicator μ A _)]
  simp only [integral_survivalIndicator]

/-- Exact second moment determined by survival of pairs of incident edges. -/
theorem integral_degree_sq (H : MultiHypergraph n V) (v : V) :
    (∫ ω, ((incident H (A ω) v).card : ℝ) ^ 2 ∂μ) =
      ∑ e ∈ allIncident H v, ∑ f ∈ allIncident H v,
        survival μ A (vertices H e ∪ vertices H f) := by
  simp_rw [incident_card_cast_eq_sum, pow_two, Finset.sum_mul, Finset.mul_sum, survivalIndicator_mul]
  have hI (e : Fin n) : Integrable (fun ω => ∑ f ∈ allIncident H v,
      survivalIndicator A (vertices H e ∪ vertices H f) ω) μ :=
    integrable_finsetSum _ (fun _ _ => integrable_survivalIndicator μ A _)
  rw [integral_finsetSum _ (fun e _ => hI e)]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_survivalIndicator μ A _),
    integral_survivalIndicator]

/-- Ideal small-set survival probabilities for independent deletion. -/
def NearSurvival (s : Nat) (q err : ℝ) : Prop :=
  ∀ S : Finset V, S.card ≤ s → |survival μ A S - q ^ S.card| ≤ err

theorem integral_degree_lower (H : MultiHypergraph n V) (hk : H.Uniform k) (hk₁ : 1 ≤ k)
    {q err : ℝ} (h : NearSurvival μ A (2 * k - 1) q err) (v : V) :
    (H.degree v : ℝ) * (q ^ k - err) ≤ ∫ ω, ((incident H (A ω) v).card : ℝ) ∂μ := by
  rw [integral_degree]
  have hterm (e : Fin n) : q ^ k - err ≤ survival μ A (vertices H e) := by
    have hb := h (vertices H e) (by rw [vertices_card H hk]; omega)
    rw [vertices_card H hk] at hb
    have hd := (abs_le.mp hb).1
    linarith
  have hSum := Finset.sum_le_sum (s := allIncident H v) (fun e _ => hterm e)
  simpa only [Finset.sum_const, nsmul_eq_mul, allIncident_card] using hSum

theorem integral_degree_sq_upper (H : MultiHypergraph n V) (hk : H.Uniform k)
    {C : Nat} (hC : H.CodegreeLE C) {q err : ℝ} (hq : 0 ≤ q) (he : 0 ≤ err)
    (h : NearSurvival μ A (2 * k - 1) q err) (v : V) :
    (∫ ω, ((incident H (A ω) v).card : ℝ) ^ 2 ∂μ) ≤
      (H.degree v : ℝ) ^ 2 * (q ^ (2 * k - 1) + err) + (H.degree v : ℝ) * ((k * C : Nat) : ℝ) := by
  classical
  rw [integral_degree_sq]
  let c := q ^ (2 * k - 1) + err
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hrow (e : Fin n) (he : e ∈ allIncident H v) :
      (∑ f ∈ allIncident H v, survival μ A (vertices H e ∪ vertices H f)) ≤
        (H.degree v : ℝ) * c + ((k * C : Nat) : ℝ) := by
    let bad (f : Fin n) := ∃ w ∈ (vertices H e).erase v, w ∈ vertices H f
    let A_v := allIncident H v
    have hterm (f : Fin n) (hf : f ∈ A_v) :
        survival μ A (vertices H e ∪ vertices H f) ≤ c + (if bad f then 1 else 0) := by
      by_cases hb : bad f
      · have hp : survival μ A (vertices H e ∪ vertices H f) ≤ 1 := measureReal_le_one
        simp only [hb, if_true]
        linarith
      · have hu := card_union_if_only_common_vertex H hk he hf hb
        have hh := (abs_le.mp (h (vertices H e ∪ vertices H f) hu.le)).2
        rw [hu] at hh
        simp only [hb, if_false, add_zero, c]
        linarith
    refine (Finset.sum_le_sum (s := A_v) hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    have hcount : ((A_v.filter bad).card : ℝ) ≤ ((k * C : Nat) : ℝ) := by
      exact_mod_cast count_overlapping_edges H hk hC v e
    rw [show A_v.card = H.degree v from allIncident_card H v]
    exact add_le_add le_rfl hcount
  apply (Finset.sum_le_sum (s := allIncident H v) hrow).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul, allIncident_card]
  dsimp [c]
  ring

private theorem integrable_degree (H : MultiHypergraph n V) (v : V) :
    Integrable (fun ω => ((incident H (A ω) v).card : ℝ)) μ := by
  apply (integrable_const (H.degree v : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast incident_card_le H (A ω) v

private theorem integrable_degree_sq (H : MultiHypergraph n V) (v : V) :
    Integrable (fun ω => ((incident H (A ω) v).card : ℝ) ^ 2) μ := by
  apply (integrable_const ((H.degree v : ℝ) ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast incident_card_le H (A ω) v) _

/-- Restricted to vertices that are still present, the next expected
degree is almost deterministic. The comparison is scaled by the
original degree parameter. -/
theorem normalized_degree_square_error (H : MultiHypergraph n V) (hk : H.Uniform k)
    (hk₁ : 1 ≤ k) {C : Nat} (hC : H.CodegreeLE C)
    {D q err β : ℝ} (hD : 0 < D) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (he : 0 ≤ err)
    (h : NearSurvival μ A (2 * k - 1) q err) (v : V)
    (hβ : |(H.degree v : ℝ) / D - 1| ≤ β) (hdeg : (H.degree v : ℝ) / D ≤ 2) :
    (∫ ω, (((incident H (A ω) v).card : ℝ) / D -
      q ^ (k - 1) * survivalIndicator A {v} ω) ^ 2 ∂μ) ≤
        β ^ 2 + 9 * err + 2 * (k : ℝ) * (C : ℝ) / D := by
  classical
  let g := (H.degree v : ℝ) / D
  let a := q ^ (k - 1)
  let X (ω : Ω) := ((incident H (A ω) v).card : ℝ) / D
  let B := survivalIndicator A ({v} : Finset V)
  change g ≤ 2 at hdeg
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := pow_le_one₀ hq hq₁
  have hqpow : q ^ (2 * k - 1) = a * q ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hqpow' : q ^ (2 * k - 1) = a ^ 2 * q := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hFirst : g * (q ^ k - err) ≤ ∫ ω, X ω ∂μ := by
    simp only [X, integral_div]
    apply (le_div_iff₀ hD).mpr
    calc
      _ = (H.degree v : ℝ) * (q ^ k - err) := by dsimp [g]; field_simp
      _ ≤ _ := integral_degree_lower μ A H hk hk₁ h v
  have hSecond : (∫ ω, (X ω) ^ 2 ∂μ) ≤
      g ^ 2 * (q ^ (2 * k - 1) + err) + g * ((k * C : Nat) : ℝ) / D := by
    simp only [X, div_pow, integral_div]
    apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
    apply (integral_degree_sq_upper μ A H hk hC hq he h v).trans_eq
    dsimp [g]
    field_simp
  have hAlive : (∫ ω, B ω ∂μ) ≤ q + err := by
    rw [integral_survivalIndicator]
    have hb := (abs_le.mp (h {v} (by simp; omega))).2
    simp only [Finset.card_singleton, pow_one] at hb
    linarith
  have hIntegrX : Integrable X μ := (integrable_degree μ A H v).div_const _
  have hIntegrX2 : Integrable (fun ω => (X ω) ^ 2) μ := by
    simp only [X, div_pow]
    exact (integrable_degree_sq μ A H v).div_const _
  have hIntegrB : Integrable B μ := integrable_survivalIndicator μ A _
  have hExpand :
      (fun ω => (X ω - a * B ω) ^ 2) =
        fun ω => (X ω) ^ 2 - (2 * a) * X ω + a ^ 2 * B ω := by
    funext ω
    by_cases hv : v ∈ A ω
    · have hB : B ω = 1 := by simp [B, survivalIndicator, hv]
      rw [hB]
      ring
    · have hB : B ω = 0 := by simp [B, survivalIndicator, hv]
      have hX : X ω = 0 := by simp [X, incident_empty_of_notMem H hv]
      simp [hB, hX]
  change (∫ ω, (X ω - a * B ω) ^ 2 ∂μ) ≤ _
  have hIntAdd :
      (∫ ω, X ω ^ 2 - (2 * a) * X ω + a ^ 2 * B ω ∂μ) =
        (∫ ω, X ω ^ 2 - (2 * a) * X ω ∂μ) + (∫ ω, a ^ 2 * B ω ∂μ) :=
    integral_add (hIntegrX2.sub (hIntegrX.const_mul (2 * a))) (hIntegrB.const_mul (a ^ 2))
  have hIntSub :
      (∫ ω, X ω ^ 2 - (2 * a) * X ω ∂μ) =
        (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, (2 * a) * X ω ∂μ) :=
    integral_sub hIntegrX2 (hIntegrX.const_mul (2 * a))
  rw [hExpand, hIntAdd, hIntSub]
  simp only [integral_const_mul]
  have hCross := mul_le_mul_of_nonneg_left hFirst (by positivity : 0 ≤ 2 * a)
  have hBTerm := mul_le_mul_of_nonneg_left hAlive (sq_nonneg a)
  have hBound :
      (∫ ω, (X ω) ^ 2 ∂μ) - (2 * a) * (∫ ω, X ω ∂μ) + a ^ 2 * (∫ ω, B ω ∂μ) ≤
        (g - 1) ^ 2 * q ^ (2 * k - 1) + (g + a) ^ 2 * err + g * ((k * C : Nat) : ℝ) / D := by
    calc
      _ ≤ (g ^ 2 * (q ^ (2 * k - 1) + err) + g * ((k * C : Nat) : ℝ) / D) -
            (2 * a) * (g * (q ^ k - err)) + a ^ 2 * (q + err) :=
        add_le_add (sub_le_sub hSecond hCross) hBTerm
      _ = _ := by linear_combination (-2 * g) * hqpow.symm + hqpow'.symm
  apply hBound.trans
  have hBias : (g - 1) ^ 2 ≤ β ^ 2 := sq_le_sq.mpr (by
    have hβ₀ : 0 ≤ β := (abs_nonneg _).trans hβ
    simpa [abs_of_nonneg hβ₀] using hβ)
  have hBias' : (g - 1) ^ 2 * q ^ (2 * k - 1) ≤ β ^ 2 := calc
    _ ≤ (g - 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq₁) (sq_nonneg _)
    _ ≤ _ := by simpa using hBias
  have hErr : (g + a) ^ 2 * err ≤ 9 * err := by
    apply mul_le_mul_of_nonneg_right _ he
    have hga : g + a ≤ 3 := by linarith
    have hga₀ : 0 ≤ g + a := by positivity
    calc
      _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ hga₀ hga 2
      _ = _ := by norm_num
  have hCo : g * ((k * C : Nat) : ℝ) / D ≤ 2 * (k : ℝ) * (C : ℝ) / D := by
    push_cast
    apply div_le_div_of_nonneg_right _ hD.le
    rw [mul_assoc (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hdeg (by positivity)
  exact add_le_add (add_le_add hBias' hErr) hCo

end Probability

end

end AlonKim.Analysis.Nibble
