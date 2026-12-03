import AlonKim.LocalSelection
import AlonKim.PartWeights
import AlonKim.ParameterChoice

/-! The weighted-row retention test at the end of Section 5. -/

namespace AlonKim.RetentionCriterion

open LocalSelection

variable {n m : Nat} {V Ω : Type} {H : MultiHypergraph n V}

def edgeParts (P : EdgeParts H m) (f : Fin n) : List (Fin m) :=
  (List.finRange m).filter (P.uses f)

theorem edgeParts_length_le (P : EdgeParts H m) (f : Fin n) :
    ((edgeParts P f).length) ≤ (H.vertices f).length := by
  let head (a : Fin m) := (P.vertices a).head (P.nonempty a)
  have hn : ((edgeParts P f).map head).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange m).filter (P.uses f) |>.imp_of_mem
    intro a b ha hb hne heq
    have hu : head a ∈ P.vertices b := heq ▸ List.head_mem (P.nonempty b)
    exact hne (P.unique_part (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
      (List.head_mem (P.nonempty a)) hu)
  have hsubset : (edgeParts P f).map head ⊆ H.vertices f := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact P.contained (List.mem_filter.mp ha).2 (List.head_mem (P.nonempty a))
  simpa only [List.length_map] using hn.length_le_of_subset hsubset

def incidentEligible (P : EdgeParts H m) (eligible : Fin n → Bool) (a : Fin m) : List (Fin n) :=
  (List.finRange n).filter (fun f => eligible f && P.uses f a)

theorem incidentEligible_length_le (P : EdgeParts H m) (eligible : Fin n → Bool) (a : Fin m) :
    (incidentEligible P eligible a).length ≤ P.multiplicity a := by
  unfold incidentEligible EdgeParts.multiplicity
  rw [List.countP_eq_length_filter, ← List.filter_filter]
  exact List.filter_sublist.length_le

noncomputable def joint (P : EdgeParts H m) (law : FiniteLaw Ω)
    (selected : Ω → Fin m → Prop) (f : Fin n) : Rat :=
  jointSelectionProbability law selected (edgeParts P) f

noncomputable def row (P : EdgeParts H m) (law : FiniteLaw Ω)
    (eligible : Fin n → Bool) (selected : Ω → Fin m → Prop) (a : Fin m) (o : Ω) : Rat :=
  weightedRemaining (incidentEligible P eligible a) (edgeParts P) a
    (fun f => 1 / joint P law selected f) (selected o)

def Retain (P : EdgeParts H m) (law : FiniteLaw Ω)
    (eligible : Fin n → Bool) (selected : Ω → Fin m → Prop) (cap : Rat)
    (f : Fin n) (o : Ω) : Prop :=
  eligible f = true ∧ (∀ a ∈ edgeParts P f, selected o a) ∧
    ∀ a ∈ edgeParts P f, row P law eligible selected a o ≤ cap

theorem conditional_row_le (P : EdgeParts H m) (law : FiniteLaw Ω)
    (eligible : Fin n → Bool) (selected : Ω → Fin m → Prop) (a : Fin m)
    (hq : ∀ f, 0 < joint P law selected f)
    (hm : 0 < law.probability (fun o => selected o a)) {cap : Rat}
    (hcap : (P.multiplicity a : Rat) / law.probability (fun o => selected o a) ≤ cap) :
    law.conditionalExpectation (row P law eligible selected a) (fun o => selected o a) ≤ cap := by
  have hr := conditionalExpectation_weightedRemaining law selected
    (incidentEligible P eligible a) (edgeParts P) a
    (fun f hf => List.mem_filter.mpr
      ⟨List.mem_finRange _, (Bool.and_eq_true_iff.mp (List.mem_filter.mp hf).2).2⟩)
    (fun f _ => Rat.ne_of_gt (hq f))
  have heq : row P law eligible selected a =
      (fun o => weightedRemaining (incidentEligible P eligible a) (edgeParts P) a
        (fun f => (jointSelectionProbability law selected (edgeParts P) f)⁻¹) (selected o)) := by
    funext o
    simp only [row, joint, Rat.div_def, Rat.one_mul]
  rw [heq, hr]
  exact Rat.le_trans
    (Rational.div_mono (Rat.natCast_le_natCast.mpr (incidentEligible_length_le P eligible a)) hm) hcap

/-- The hypotheses here are the two variance budgets in (5.7),
after substituting (m_{a,d}) and (q_{f,d}). The conclusion is
the original-edge retention bound following (5.5). -/
theorem retention_probability_ge (P : EdgeParts H m) (law : FiniteLaw Ω)
    (eligible : Fin n → Bool) (selected : Ω → Fin m → Prop)
    {k D : Nat} (hk : 0 < k) (hD : 0 < D) (hRank : H.RankLE k)
    {A θ : Rat} (hθ : 0 < θ) (hq : ∀ f, 0 < joint P law selected f)
    (f : Fin n) (hf : eligible f = true)
    (hm : ∀ a ∈ edgeParts P f, 0 < law.probability (fun o => selected o a))
    (hRatio : ∀ a ∈ edgeParts P f,
      (P.multiplicity a : Rat) / law.probability (fun o => selected o a) ≤ A * (D : Rat))
    (hVarA : ∀ a ∈ edgeParts P f,
      law.variance (row P law eligible selected a) ≤
        (θ * (D : Rat)) * (θ * (D : Rat)) * law.probability (fun o => selected o a))
    (hVarF : ∀ a ∈ edgeParts P f,
      law.variance (row P law eligible selected a) ≤
        (θ * joint P law selected f / (k : Rat)) * ((θ * (D : Rat)) * (θ * (D : Rat)))) :
    (1 - θ) * joint P law selected f ≤
      law.probability (Retain P law eligible selected ((A + 2 * θ) * (D : Rat)) f) := by
  let u := θ * (D : Rat)
  let cap := (A + 2 * θ) * (D : Rat)
  let allSelected : Ω → Prop := fun o => ∀ a ∈ edgeParts P f, selected o a
  have hu : 0 < u := Rat.mul_pos hθ (Rat.natCast_pos.mpr hD)
  have hMean (a : Fin m) (ha : a ∈ edgeParts P f) :
      law.expectation (row P law eligible selected a) + u ≤ cap := by
    have hmean := law.expectation_le_of_conditional_mean_bound (row P law eligible selected a)
      (fun o => selected o a) (hm a ha) (Rat.le_of_lt hu)
      (conditional_row_le P law eligible selected a hq (hm a ha) (hRatio a ha)) (hVarA a ha)
    have h := (Rat.add_le_add_right (c := u)).mpr hmean
    have heq : A * (D : Rat) + u + u = cap := by
      dsimp only [u, cap]
      grind
    rwa [heq] at h
  have hsafe := law.probability_all_safe_ge_of_variance (edgeParts P f) allSelected
    (row P law eligible selected) hk (Nat.le_trans (edgeParts_length_le P f) (hRank f))
    (Rat.le_of_lt hθ) hu hMean hVarF
  have hre : Retain P law eligible selected cap f =
      (fun o => allSelected o ∧ ∀ a ∈ edgeParts P f, row P law eligible selected a o ≤ cap) := by
    funext o
    simp [Retain, hf, allSelected]
  change (1 - θ) * joint P law selected f ≤ law.probability (Retain P law eligible selected cap f)
  rw [hre]
  exact hsafe

/-- The numerical threshold requirements supply the two variance budgets
used in the retention test. -/
theorem variance_budgets_of_threshold {k D θ q mstar K δ m Q variance : Rat}
    (hk : 0 < k) (hθ : 0 ≤ θ) (hm : mstar ≤ m) (hQ : q ≤ Q)
    (hscale : K * δ / (q * q) ≤
      min (θ * θ * mstar) (θ * θ * θ * q / k))
    (hvar : variance ≤ K * δ * D * D / (q * q)) :
    variance ≤ (θ * D) * (θ * D) * m ∧
      variance ≤ (θ * Q / k) * ((θ * D) * (θ * D)) := by
  have hv : variance ≤ (K * δ / (q * q)) * (D * D) := by
    have heq : K * δ * D * D / (q * q) = (K * δ / (q * q)) * (D * D) := by
      simp only [Rat.div_def]
      grind
    rwa [heq] at hvar
  have hscale₁ : K * δ / (q * q) ≤ θ * θ * mstar := by grind
  have hscale₂ : K * δ / (q * q) ≤ θ * θ * θ * q / k := by grind
  have ht2 := Rat.mul_nonneg hθ hθ
  have hD2 := Rational.square_nonneg D
  constructor
  · have hb := Rat.le_trans hscale₁ (Rat.mul_le_mul_of_nonneg_left hm ht2)
    have hr := Rat.le_trans hv (Rat.mul_le_mul_of_nonneg_right hb hD2)
    have heq : θ * θ * m * (D * D) = (θ * D) * (θ * D) * m := by grind
    rwa [heq] at hr
  · have hθ3 := Rat.mul_nonneg ht2 hθ
    have hb := Rat.le_trans hscale₂
      (Rational.div_mono (Rat.mul_le_mul_of_nonneg_left hQ hθ3) hk)
    have hr := Rat.le_trans hv (Rat.mul_le_mul_of_nonneg_right hb hD2)
    have heq : θ * θ * θ * Q / k * (D * D) =
      (θ * Q / k) * ((θ * D) * (θ * D)) := by
      simp only [Rat.div_def]
      grind
    rwa [heq] at hr

/-- The small-part marginal in Section 5 implies the required multiplicity
to probability ratio. -/
theorem small_part_ratio_le {k : Nat} {θ C D d v m : Rat}
    (hθ : 0 ≤ θ) (hC : 0 < C) (hD : 0 < D) (hm : 0 < m)
    (hden : 0 < (1 - (k : Rat) * θ) * (1 - θ))
    (hweight : (d / D) / (1 + θ) ≤ v)
    (hmarginal : (1 - (k : Rat) * θ) * (1 - θ) * v / C ≤ m) :
    d / m ≤ Reduction.selectionCoefficient k C θ * D := by
  let den := (1 - (k : Rat) * θ) * (1 - θ)
  have hθp := Rational.one_add_pos hθ
  have hd := (Rational.div_le_iff hD).mp ((Rational.div_le_iff hθp).mp hweight)
  have hv : v ≤ m * C / den := by
    have h := (Rational.div_le_iff hC).mp hmarginal
    apply (Rational.le_div_iff hden).mpr
    rw [Rat.mul_comm v]
    exact h
  have hv' := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt hθp)) (Rat.le_of_lt hD)
  have h := Rat.le_trans hd hv'
  apply (Rational.div_le_iff hm).mpr
  have heq : m * C / den * (1 + θ) * D =
      Reduction.selectionCoefficient k C θ * D * m := by
    change m * C / den * (1 + θ) * D = (C * (1 + θ) / den) * D * m
    simp only [Rat.div_def]
    grind
  rwa [heq] at h

end AlonKim.RetentionCriterion
