import AlonKim.SectionSix
import AlonKim.OriginalDependency

/-! The first simultaneous concentration argument, using bounded
neighbourhoods in the original hypergraph to count dependencies. -/

namespace AlonKim.SectionSix

open LocalSelection (FiniteLaw ratSum ratSum_congr ratSum_mono)
open ProductLaw (Configuration DependsOn DependsOnValue product sharesInput)
open MomentBounds (IndependentSummands)
open OriginalDependency

variable {V A I : Type} [DecidableEq V] [DecidableEq I]

private theorem sharedInput_count {n k D R N : Nat}
    (H : MultiHypergraph n V) (hk : H.Uniform k) (hk0 : 0 < k)
    (hD0 : 0 < D) (hdeg : H.DegreeLE D) (loc : Fin N → V)
    (reads : Fin n → Fin N → Bool)
    (hlocal : ∀ f j, reads f j = true →
      ∃ u ∈ H.vertices f, ∃ path, Scales.Walk (Adjacent H) u (loc j) path ∧ path.length ≤ R + 1)
    (f : Fin n) :
    ((List.finRange n).filter (sharesInput reads f)).length ≤
      k ^ (2 * R + 1) * D ^ (2 * R + 1) := by
  have hn : ((List.finRange n).filter (sharesInput reads f)).Nodup :=
    (List.nodup_finRange n).filter (sharesInput reads f)
  have hsubset : ((List.finRange n).filter (sharesInput reads f)) ⊆ nearbyEdges H (2 * R) f := by
    intro g hg
    have hs := (List.mem_filter.mp hg).2
    obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hs
    obtain ⟨hf', hg'⟩ := Bool.and_eq_true_iff.mp hz
    exact mem_nearbyEdges.mpr (nearEdges_of_common_input H (hlocal f z hf') (hlocal g z hg'))
  exact Nat.le_trans (hn.length_le_of_subset hsubset)
    (nearbyEdges_length_le_polynomial H hk hk0 hD0 hdeg (2 * R) f)

/-- First use of the local lemma in Section 6. It suffices to verify
the finite-product mean and the location of each random input;
the dependency degree is inferred from the original hypergraph. -/
theorem simultaneous_lower_of_original_radius (k R : Nat) (hk0 : 0 < k)
    (β δ : Rat) (hβ : β ≤ 1) (hδ : 0 < δ) :
    ∃ D₀ : Nat, ∀ {V A I : Type} [DecidableEq V] [DecidableEq I]
      {D n N : Nat} (H : MultiHypergraph n V) (laws : Fin N → FiniteLaw A)
      (samples : List I) (_hs : samples.Nodup) (weights : Fin n → IndependentSummands A I N)
      (loc : Fin N → V),
      D₀ ≤ D → H.Uniform k → H.DegreeLE D → 0 < samples.length →
      (D.sqrt : Rat) ≤ 2 * (samples.length : Rat) →
      (∀ f j, normalizerInputs samples (weights f) j = true →
        ∃ u ∈ H.vertices f, ∃ path, Scales.Walk (Adjacent H) u (loc j) path ∧ path.length ≤ R + 1) →
      (∀ f, ∀ j ∈ samples, ∀ o ∈ (product laws).outcomes,
        0 ≤ (weights f).get j o ∧ (weights f).get j o ≤ 1) →
      (∀ f, β * (samples.length : Rat) ≤
        ratSum samples (fun j => (product laws).expectation ((weights f).get j))) →
      ∃ o ∈ (product laws).outcomes, ∀ f,
        (β - δ) * (samples.length : Rat) ≤ ratSum samples (fun j => (weights f).get j o) := by
  let p := 2 * R + 1
  let C : Rat := (k ^ p : Nat)
  obtain ⟨threshold, hThreshold⟩ :=
    simultaneous_lower_of_means β δ C p hβ hδ Rat.natCast_nonneg
  refine ⟨max 1 threshold, ?_⟩
  intro V A I instV instI D n N H laws samples hs weights loc hD hk hdeg hspos hscale hlocal hbounds hmeans
  let reads (f : Fin n) := normalizerInputs samples (weights f)
  let dep := k ^ p * D ^ p
  have hD0 : 0 < D := Nat.le_trans (Nat.le_max_left _ _) hD
  have hD₀ : threshold ≤ D := Nat.le_trans (Nat.le_max_right _ _) hD
  have hdep : (dep : Rat) ≤ C * (D : Rat) ^ p := by
    unfold dep C
    rw [Rational.natCast_mul]
    apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
    have heq (j : Nat) : (↑(D ^ j) : Rat) = (D : Rat) ^ j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.pow_succ, Rational.natCast_mul, ih, Rat.pow_succ]
    rw [heq]
    exact Rat.le_refl
  have hdepends (f : Fin n) : DependsOn (reads f) (fun o =>
      ratSum samples (fun j => (weights f).get j o) < (β - δ) * (samples.length : Rat)) := by
    intro x y hxy
    exact congrArg (fun z : Rat => z < (β - δ) * (samples.length : Rat))
      (sum_dependsOn samples (weights f) x y hxy)
  have hinc (f : Fin n) (_hf : f ∈ List.finRange n) :
      ((List.finRange n).filter (sharesInput reads f)).length ≤ dep :=
    sharedInput_count H hk hk0 hD0 hdeg loc reads hlocal f
  obtain ⟨o, ho, hgood⟩ := hThreshold laws samples hs (List.finRange n)
    (List.nodup_finRange n) weights reads hD₀ hspos hscale hdep hinc hdepends
    (fun f _ j hj => hbounds f j hj) (fun f _ => hmeans f)
  exact ⟨o, ho, fun f => hgood f (List.mem_finRange f)⟩

def normalizerTerm {Ω : Type} (scale q : Rat) (retained : Ω → Bool) (o : Ω) : Rat :=
  if retained o then scale / q else 0

omit [DecidableEq I] in
theorem expectedNormalizer_ge {Ω : Type} (law : FiniteLaw Ω) (samples : List I)
    (joint : I → Rat) (retained : I → Ω → Bool) (eligible : I → Bool)
    {scale θ fraction : Rat} (hscale : 0 < scale) (hθ : θ ≤ 1)
    (hjoint : ∀ j ∈ samples, scale ≤ joint j)
    (hcount : fraction * (samples.length : Rat) ≤ (samples.countP eligible : Rat))
    (hretain : ∀ j ∈ samples, eligible j = true →
      (1 - θ) * joint j ≤ law.probability (fun o => retained j o = true)) :
    (scale * fraction * (1 - θ)) * (samples.length : Rat) ≤
      ratSum samples (fun j => law.expectation (normalizerTerm scale (joint j) (retained j))) := by
  have hθ' : 0 ≤ 1 - θ := (Rat.le_iff_sub_nonneg _ _).mp hθ
  have hζ : 0 ≤ scale * (1 - θ) := Rat.mul_nonneg (Rat.le_of_lt hscale) hθ'
  have hm : ratSum samples (fun j => if eligible j then scale * (1 - θ) else 0) ≤
      ratSum samples (fun j => law.expectation (normalizerTerm scale (joint j) (retained j))) := by
    apply ratSum_mono
    intro j hj
    have hq := Rational.lt_of_lt_of_le hscale (hjoint j hj)
    have hratio := Rational.div_nonneg (Rat.le_of_lt hscale) hq
    have hex :
        law.expectation (normalizerTerm scale (joint j) (retained j)) =
          (scale / joint j) * law.probability (fun o => retained j o = true) := by
      have heq : normalizerTerm scale (joint j) (retained j) =
          (fun o => @ite Rat (retained j o = true) (Classical.propDecidable _) (scale / joint j) 0) := by
        funext o
        by_cases ho : retained j o = true <;> simp [normalizerTerm, ho]
      rw [heq]
      exact law.expectation_indicator (fun o => retained j o = true) (scale / joint j)
    rw [hex]
    by_cases he : eligible j = true
    · rw [if_pos he]
      have h := Rat.mul_le_mul_of_nonneg_left (hretain j hj he) hratio
      have hc := Rat.div_mul_cancel (a := scale) (Rat.ne_of_gt hq)
      have heq : scale / joint j * ((1 - θ) * joint j) = scale * (1 - θ) := by grind
      rwa [heq] at h
    · rw [if_neg he]
      exact Rat.mul_nonneg hratio (law.probability_nonneg _)
  unfold ratSum at hm
  rw [← Rational.sum_filter, Rational.sum_const, ← List.countP_eq_length_filter] at hm
  have h := Rat.mul_le_mul_of_nonneg_right hcount hζ
  have heq : fraction * (samples.length : Rat) * (scale * (1 - θ)) =
      scale * fraction * (1 - θ) * (samples.length : Rat) := by grind
  rw [heq] at h
  exact Rat.le_trans h hm

/-- The first simultaneous choice with the manuscript's normalization.
The retention estimate and the location of the sampler's input reads
are the probabilistic inputs from Section 5. -/
theorem exists_raw_normalizers (k R : Nat) (hk0 : 0 < k)
    {θ scale : Rat} (hθ : 0 < θ) (hsmall : θ < 1 / (10 * ((k : Rat) + 1)))
    (hscale0 : 0 < scale) (hscale1 : scale ≤ 1) :
    ∃ D₀ : Nat, ∀ {V A I : Type} [DecidableEq V] [DecidableEq I]
      {D n N : Nat} (H : MultiHypergraph n V) (laws : Fin N → FiniteLaw A)
      (samples : List I) (_hs : samples.Nodup) (loc : Fin N → V)
      (joint : Fin n → I → Rat) (retained : Fin n → I → Configuration A N → Bool)
      (eligible : Fin n → I → Bool) (reads : Fin n → I → Fin N → Bool),
      D₀ ≤ D → H.Uniform k → H.DegreeLE D → 0 < samples.length →
      (D.sqrt : Rat) ≤ 2 * (samples.length : Rat) →
      (∀ f j, DependsOnValue (reads f j) (retained f j)) →
      (∀ f ⦃i j⦄, i ≠ j → ∀ z, reads f i z = true → reads f j z = false) →
      (∀ f, ∀ j ∈ samples, ∀ z, reads f j z = true →
        ∃ u ∈ H.vertices f, ∃ path, Scales.Walk (Adjacent H) u (loc z) path ∧ path.length ≤ R + 1) →
      (∀ f, ∀ j ∈ samples, scale ≤ joint f j) →
      (∀ f, (1 - (k : Rat) * θ) * (samples.length : Rat) ≤
        (samples.countP (eligible f) : Rat)) →
      (∀ f, ∀ j ∈ samples, eligible f j = true →
        (1 - θ) * joint f j ≤ (product laws).probability (fun o => retained f j o = true)) →
      ∃ o ∈ (product laws).outcomes, ∀ f,
        Scales.retentionCoefficient k θ * (samples.length : Rat) ≤
          AssignmentWeights.normalizer samples (fun j => retained f j o) (joint f) := by
  let fraction := 1 - (k : Rat) * θ
  let β := scale * fraction * (1 - θ)
  let δ := scale * θ
  obtain ⟨hθ1, hkθ, _⟩ := Scales.smallTheta_bounds k hθ hsmall
  have hf0 : 0 ≤ fraction := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hkθ)
  have hθp : 0 ≤ 1 - θ := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hθ1)
  have hf1 : fraction ≤ 1 := by
    have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt hθ)
    dsimp only [fraction]
    grind
  have hprod := Rat.mul_le_mul_of_nonneg_right hscale1 hf0
  have hz : scale * fraction ≤ 1 := Rat.le_trans (by simpa only [Rat.one_mul] using hprod) hf1
  have hβ : β ≤ 1 := Rat.le_trans
    (by simpa only [β, Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hz hθp) (by grind)
  obtain ⟨threshold, hThreshold⟩ := simultaneous_lower_of_original_radius
    k R hk0 β δ hβ (Rat.mul_pos hscale0 hθ)
  refine ⟨threshold, ?_⟩
  intro V A I instV instI D n N H laws samples hs loc joint retained eligible reads hD hk hdeg hspos hDscale
    hDepends hDisjoint hLoc hJoint hcount hretain
  let weights (f : Fin n) : IndependentSummands A I N :=
    { get := fun j => normalizerTerm scale (joint f j) (retained f j)
      reads := reads f
      depends := fun j x y h => by unfold normalizerTerm; rw [hDepends f j x y h]
      disjoint := fun {_ _} hij => hDisjoint f hij }
  have hlocal (f : Fin n) (z : Fin N) (hz : normalizerInputs samples (weights f) z = true) :
      ∃ u ∈ H.vertices f, ∃ path, Scales.Walk (Adjacent H) u (loc z) path ∧ path.length ≤ R + 1 := by
    obtain ⟨j, hj, hz⟩ := List.any_eq_true.mp hz
    exact hLoc f j hj z hz
  have hBounds (f : Fin n) (j : I) (hj : j ∈ samples) (o : Configuration A N)
      (_ho : o ∈ (product laws).outcomes) :
      0 ≤ (weights f).get j o ∧ (weights f).get j o ≤ 1 := by
    change 0 ≤ normalizerTerm scale (joint f j) (retained f j) o ∧
      normalizerTerm scale (joint f j) (retained f j) o ≤ 1
    have hq := Rational.lt_of_lt_of_le hscale0 (hJoint f j hj)
    unfold normalizerTerm
    split
    · exact ⟨Rational.div_nonneg (Rat.le_of_lt hscale0) hq,
        (Rational.div_le_iff hq).mpr (by simpa only [Rat.one_mul] using hJoint f j hj)⟩
    · exact ⟨Rat.le_refl, by decide⟩
  obtain ⟨o, ho, hg⟩ := hThreshold H laws samples hs weights loc hD hk hdeg hspos hDscale
    hlocal hBounds (fun f => expectedNormalizer_ge (product laws) samples (joint f)
      (retained f) (eligible f) hscale0 (Rat.le_of_lt hθ1) (hJoint f) (hcount f) (hretain f))
  refine ⟨o, ho, ?_⟩
  intro f
  have heq :
      ratSum samples (fun j => (weights f).get j o) =
        AssignmentWeights.normalizer samples (fun j => retained f j o) (joint f) * scale := by
    unfold AssignmentWeights.normalizer ratSum
    rw [← Rational.sum_mul, Rational.sum_filter]
    congr 1
    apply List.map_congr_left
    intro j _
    change normalizerTerm scale (joint f j) (retained f j) o =
      (if retained f j o then (1 / joint f j) * scale else 0)
    unfold normalizerTerm
    split <;> simp [Rat.div_def, Rat.mul_comm]
  have h := hg f
  rw [heq] at h
  have hmargin : (β - δ) * (samples.length : Rat) =
      (Scales.retentionCoefficient k θ * (samples.length : Rat)) * scale := by
    dsimp only [β, δ, fraction, Scales.retentionCoefficient]
    grind
  rw [hmargin] at h
  exact Rat.le_of_mul_le_mul_right h hscale0

end AlonKim.SectionSix
