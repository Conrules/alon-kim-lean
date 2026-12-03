import AlonKim.SampleNormalizer
import AlonKim.Occupancy
import AlonKim.ParameterChoice

/-! Compose both local-lemma stages and the deterministic colour transfer.
The sampler claims from Sections 3 and 5 are listed as data and hypotheses. -/

namespace AlonKim.Reduction

open LocalSelection (FiniteLaw weightedRemaining)
open ProductLaw (Configuration DependsOnValue product)
open CodegreePartition
open OriginalDependency (Adjacent)

variable {n m s : Nat} {V : Type} {H : MultiHypergraph n V}

/-- The finite sampling data consumed by Section 6. `row_bound` applies
when retention has required the corresponding weighted row to be small. -/
structure RetentionExperiment (P : EdgeParts H m) (s k radius : Nat)
    (θ cap scale : Rat) (qFloor : Fin m → Rat) where
  N : Nat
  Input : Type
  laws : Fin N → FiniteLaw Input
  location : Fin N → V
  q : Fin n → Fin s → Rat
  eligible : Fin n → Fin s → Bool
  selected : Fin s → Configuration Input N → Fin m → Prop
  retained : Fin n → Fin s → Configuration Input N → Bool
  reads : Fin n → Fin s → Fin N → Bool
  depends : ∀ f j, DependsOnValue (reads f j) (retained f j)
  independent_samples : ∀ f ⦃j l⦄, j ≠ l → ∀ z, reads f j z = true → reads f l z = false
  local_reads : ∀ f j z, reads f j z = true →
    ∃ u ∈ H.vertices f, ∃ path, Scales.Walk (Adjacent H) u (location z) path ∧
      path.length ≤ radius + 1
  joint_lower : ∀ f j, scale ≤ q f j
  part_joint_lower : ∀ f a j, P.uses f a = true → qFloor a ≤ q f j
  good_count : ∀ f, (1 - (k : Rat) * θ) * (s : Rat) ≤
    ((List.finRange s).countP (eligible f) : Rat)
  retention_lower : ∀ f j, eligible f j = true →
    (1 - θ) * q f j ≤ (product laws).probability (fun o => retained f j o = true)
  matching : ∀ j o ⦃a b⦄, a ≠ b → selected j o a → selected j o b →
    ¬ AlonKim.intersects (fun c v => v ∈ P.vertices c) a b
  parts_selected : ∀ f j o, retained f j o = true → ∀ a, P.uses f a = true → selected j o a
  retained_eligible : ∀ f j o, retained f j o = true → eligible f j = true
  row_bound : ∀ f j o a, retained f j o = true → P.uses f a = true →
    weightedRemaining ((List.finRange n).filter (fun g => eligible g j && P.uses g a))
      (fun g => (List.finRange m).filter (P.uses g)) a (fun g => 1 / q g j)
      (selected j o) ≤ cap

private theorem sqrt_le_double_of_sq {D s : Nat} (h : D ≤ (2 * s) * (2 * s)) :
    (D.sqrt : Rat) ≤ 2 * (s : Rat) := by
  have hnat : D.sqrt ≤ 2 * s := by
    by_cases hx : D.sqrt ≤ 2 * s
    · exact hx
    · have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hx)
        (show 0 < D.sqrt by omega)
      have he := Nat.mul_le_mul_right (2 * s) (Nat.le_of_lt (Nat.lt_of_not_ge hx))
      have hh' := Nat.lt_of_le_of_lt he hh
      have hle := Nat.le_trans (Nat.sqrt_le D) h
      omega
  have hcast := Rat.natCast_le_natCast.mpr hnat
  rw [Rational.natCast_mul] at hcast
  exact hcast

/-- With a uniform finite retention experiment as input, construct the
auxiliary family with the constants of (B1) and the intersection property (B2).
The cutoff depends only on the fixed parameters appearing before the input. -/
theorem exists_auxiliary_of_finite_retention (k r R : Nat) (hk : 0 < k) (hr : 2 ≤ r)
    {θ ρ ξ scale : Rat} (hθ : 0 < θ) (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hsmall : θ < 1 / (10 * ((k : Rat) + 1)))
    (hslack : sampledDegreeCoefficient k (coefficient r) θ < coefficient r + ρ / 2)
    (hscale0 : 0 < scale) (hscale1 : scale ≤ 1) :
    ∃ D₀ : Nat, ∀ {n m s : Nat} {V : Type} [DecidableEq V] {H : MultiHypergraph n V}
      (D : Nat) (P : EdgeParts H m) (qFloor cross : Fin m → Rat),
      D₀ ≤ D → 0 < s → s * s ≤ D → D ≤ (2 * s) * (2 * s) →
      H.Uniform k → H.DegreeLE D →
      (∀ a, 0 < qFloor a) →
      (∀ a b, a ≠ b → (P.jointMultiplicity a b : Rat) ≤ cross a * (D : Rat)) →
      (∀ a, cross a / (Scales.retentionCoefficient k θ * qFloor a) ≤ ξ / 4) →
      RetentionExperiment P s k R θ ((selectionCoefficient k (coefficient r) θ + 2 * θ) * (D : Rat))
        scale qFloor →
      ∃ A : AuxiliaryFamily H k s,
        ∀ j, (@DegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
          ((coefficient r + ρ) * (D : Rat) / (s : Rat))) ∧
          @CodegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
          (ξ * (D : Rat) / (s : Rat)) := by
  let C := coefficient r
  let B := Scales.retentionCoefficient k θ
  let W := selectionCoefficient k C θ + 2 * θ
  let gap := min θ (ξ / 2)
  obtain ⟨hθ1, hkθ, hB⟩ := Scales.smallTheta_bounds k hθ hsmall
  have hC : 0 ≤ C := Rat.le_trans (by decide) (coefficient_ge_one hr)
  have hDen : 0 < (1 - (k : Rat) * θ) * (1 - θ) :=
    Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hkθ) ((Rat.lt_iff_sub_pos _ _).mp hθ1)
  have hW : 0 ≤ W := by
    unfold W selectionCoefficient
    exact Rat.add_nonneg (Rational.div_nonneg
      (Rat.mul_nonneg hC (Rat.le_of_lt (Rational.one_add_pos (Rat.le_of_lt hθ)))) hDen)
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt hθ))
  have hξ2 : 0 < ξ / 2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by simpa only [Rat.zero_mul] using hξ)
  have hξ4 : 0 < ξ / 4 := (Rat.lt_div_iff (by decide : (0 : Rat) < 4)).mpr
    (by simpa only [Rat.zero_mul] using hξ)
  have hgap : 0 < gap := by dsimp only [gap]; grind
  have hDegMargin : W / B + gap ≤ C + ρ := by
    have hsmallGap : gap ≤ θ := by dsimp only [gap]; grind
    have hdeg : W / B + θ < C + ρ / 2 := hslack
    have hhalf : ρ / 2 * 2 = ρ := Rat.div_mul_cancel (by decide)
    grind
  have hCoMargin : ξ / 4 + gap ≤ ξ := by
    have hsmallGap : gap ≤ ξ / 2 := by dsimp only [gap]; grind
    have h₂ : ξ / 2 * 2 = ξ := Rat.div_mul_cancel (by decide)
    have h₄ : ξ / 4 * 4 = ξ := Rat.div_mul_cancel (by decide)
    grind
  obtain ⟨D₁, hD₁⟩ := SectionSix.exists_raw_normalizers k R hk hθ hsmall hscale0 hscale1
  obtain ⟨D₂, hD₂⟩ := Occupancy.exists_auxiliary_of_expectedUses k (W / B) (ξ / 4) gap
    (Rational.div_nonneg hW hB) (Rat.le_of_lt hξ4) hgap
  refine ⟨max D₁ D₂, ?_⟩
  intro n m s V inst H D P qFloor cross hD hs hsq h2sq hUniform hDegree hQpos hCross hRatio X
  have hsR := Rat.natCast_pos.mpr hs
  have hBS := Rat.mul_pos hB hsR
  have hD₁' := Nat.le_trans (Nat.le_max_left D₁ D₂) hD
  have hD₂' := Nat.le_trans (Nat.le_max_right D₁ D₂) hD
  obtain ⟨o, _, hZ⟩ := hD₁ H X.laws (List.finRange s) (List.nodup_finRange s)
    X.location X.q X.retained X.eligible X.reads hD₁' hUniform hDegree
    (by simpa only [List.length_finRange] using hs)
    (by simpa only [List.length_finRange] using sqrt_le_double_of_sq h2sq)
    X.depends X.independent_samples (fun f j _ z => X.local_reads f j z)
    (fun f j _ => X.joint_lower f j)
    (fun f => by simpa only [List.length_finRange] using X.good_count f)
    (fun f j _ => X.retention_lower f j)
  have hZ' (f : Fin n) : B * (s : Rat) ≤ AssignmentWeights.normalizer (List.finRange s)
      (fun j => X.retained f j o) (X.q f) := by
    simpa only [List.length_finRange] using hZ f
  let S : Occupancy.FixedSamples P s :=
    { selected := fun j => X.selected j o
      retained := fun f j => X.retained f j o
      joint := X.q
      disjoint := fun j => X.matching j o
      retains_parts := fun f j h => X.parts_selected f j o h
      joint_pos := fun f j _ => Rational.lt_of_lt_of_le hscale0 (X.joint_lower f j)
      normalizer_pos := fun f => Rational.lt_of_lt_of_le hBS (hZ' f) }
  have hRows := Occupancy.inverseSum_le_of_row_cap P S X.eligible (W * (D : Rat))
    (Rat.mul_nonneg hW Rat.natCast_nonneg) (fun f j => X.retained_eligible f j o)
    (fun f j => Rational.lt_of_lt_of_le hscale0 (X.joint_lower f j))
    (fun f j a hr hf => X.row_bound f j o a hr hf)
  have hMeans := Occupancy.expectedUses_le_of_retention_bounds P S hB hs qFloor cross
    hQpos hZ' (fun f a j h _ => X.part_joint_lower f a j h) hRows hCross hRatio
  obtain ⟨A, hA⟩ := hD₂ P S D hD₂' hs hsq hUniform.rankLE hDegree hMeans
  refine ⟨A, fun j => ⟨?_, ?_⟩⟩
  · intro v
    have h := Rat.mul_le_mul_of_nonneg_right hDegMargin
      (Rational.div_nonneg (Rat.natCast_nonneg (a := D)) hsR)
    have hcast := Rat.le_trans ((hA j).1 v) h
    simpa only [Rat.div_def, Rat.mul_assoc] using hcast
  · intro u v huv
    have h := Rat.mul_le_mul_of_nonneg_right hCoMargin
      (Rational.div_nonneg (Rat.natCast_nonneg (a := D)) hsR)
    have hcast := Rat.le_trans ((hA j).2 huv) h
    simpa only [Rat.div_def, Rat.mul_assoc] using hcast

def jointFloorAt (k : Nat) (θ : Rat) (T : Scales.Thresholds (LevelCount k))
    (i : Fin (LevelCount k)) : Rat :=
  Scales.jointProbabilityFloor k θ (Scales.levelIncrement k θ (T.δ i.castSucc))

/-- The successive threshold requirements following the resampling estimate. -/
def ValidThresholds (k : Nat) (θ C ξ K : Rat)
    (T : Scales.Thresholds (LevelCount k)) : Prop :=
  T.δ 0 = 1 ∧ (∀ j, 0 < T.δ j) ∧
    ∀ i : Fin (LevelCount k),
      let next := T.δ i.succ
      let ν := Scales.levelIncrement k θ (T.δ i.castSucc)
      let q := jointFloorAt k θ T i
      let mstar := Scales.marginalProbabilityFloor k θ C ν
      next < T.δ i.castSucc / 2 ∧
        K * next / q ^ (2 : Nat) ≤ min (θ ^ (2 : Nat) * mstar)
          (θ ^ (3 : Nat) * q / (k : Rat)) ∧
        next / (Scales.retentionCoefficient k θ * q) ≤ ξ / 4

/-- The remaining sampling statement needed to instantiate the finite
Section 6 construction uniformly. The constants (P,R,K) are fixed
before the thresholds, and the common positive probability floor after them. -/
def FiniteSamplingFor (k r : Nat) : Prop :=
  ∀ θ ξ : Rat, 0 < θ → θ < 1 / (10 * ((k : Rat) + 1)) → 0 < ξ →
    ∃ P R : Nat, 0 < P ∧ ∃ K : Rat, 0 < K ∧
      ∀ T : Scales.Thresholds (LevelCount k), ValidThresholds k θ (coefficient r) ξ K T →
        ∃ scale : Rat, 0 < scale ∧ scale ≤ 1 ∧ ∃ D₀ : Nat,
          ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
            D₀ ≤ D → 0 < D → ∀ hu : H.Uniform k, H.Simple r → H.DegreeLE D →
            Nonempty (RetentionExperiment (parts H hu D T) (Transfer.sampleCount D P) k R θ
              ((selectionCoefficient k (coefficient r) θ + 2 * θ) * (D : Rat)) scale
              (fun a => jointFloorAt k θ T (labelledPart H hu D T a).level))

/-- The full finite-rational reduction to Lemma 1.2, with the uniform
local sampler as its explicit input. -/
theorem auxiliaryReduction_of_finiteSampling {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k)
    (sampler : FiniteSamplingFor k r) : AuxiliaryReductionFor k r := by
  intro ρ ξ hρ hξ
  have hk : 0 < k := by omega
  have hC : 1 ≤ coefficient r := coefficient_ge_one hr
  have hc : 0 < coefficient r := Rational.lt_of_lt_of_le (by decide) hC
  obtain ⟨θ, hθ, hsmall, hslack⟩ := exists_small_theta k (Rat.le_of_lt hc) hρ
  obtain ⟨P, R, hP, K, hK, hSampler⟩ := sampler θ ξ hθ hsmall hξ
  obtain ⟨T, ht1, htp, htc⟩ := Scales.exists_partition_thresholds k hk hK hθ hc hξ hsmall
  have hT : ValidThresholds k θ (coefficient r) ξ K T := ⟨ht1, htp, htc⟩
  obtain ⟨scale, hscale0, hscale1, D₁, produce⟩ := hSampler T hT
  obtain ⟨D₂, finish⟩ := exists_auxiliary_of_finite_retention k r R hk hr
    hθ hρ hξ hsmall hslack hscale0 hscale1
  refine ⟨max 1 (max (P * P) (max D₁ D₂)), ?_⟩
  intro n V inst H D hD hUniform hSimple hDegree
  have hD0 : 0 < D := Nat.le_trans (Nat.le_max_left _ _) hD
  have hcut : max (P * P) (max D₁ D₂) ≤ D := Nat.le_trans (Nat.le_max_right _ _) hD
  have hP2 : P * P ≤ D := Nat.le_trans (Nat.le_max_left _ _) hcut
  have h12 : max D₁ D₂ ≤ D := Nat.le_trans (Nat.le_max_right _ _) hcut
  have hD₁ := Nat.le_trans (Nat.le_max_left _ _) h12
  have hD₂ := Nat.le_trans (Nat.le_max_right _ _) h12
  let s := Transfer.sampleCount D P
  have hsUpper : s * s ≤ D := Transfer.sampleCount_sq_le D P
  have hsLower : D ≤ (2 * s) * (2 * s) := Transfer.le_double_sampleCount_sq D P hP hP2
  have hsPos : 0 < s := by
    by_cases h : s = 0
    · simp [h] at hsLower
      omega
    · exact Nat.pos_of_ne_zero h
  let parts' := parts H hUniform D T
  let qFloor (a : Fin (partList H hUniform D T).length) :=
    jointFloorAt k θ T (labelledPart H hUniform D T a).level
  let cross (a : Fin (partList H hUniform D T).length) :=
    T.δ (labelledPart H hUniform D T a).level.succ
  obtain ⟨hθ1, hkθ, _⟩ := Scales.smallTheta_bounds k hθ hsmall
  have hQ (a : Fin (partList H hUniform D T).length) : 0 < qFloor a := by
    let i := (labelledPart H hUniform D T a).level
    exact (Scales.probability_floors_pos k hθ hc
      (Scales.levelIncrement_spec k hθ (T.δ i.castSucc)).1 hθ1 hkθ).1
  have hCross (a b : Fin (partList H hUniform D T).length) (hab : a ≠ b) :
      (parts'.jointMultiplicity a b : Rat) ≤ cross a * (D : Rat) :=
    Occupancy.cross_bound_of_codegreePartition H hUniform D hD0 T (fun i => Rat.le_of_lt (htp i)) a b hab
  have hRatio (a : Fin (partList H hUniform D T).length) :
      cross a / (Scales.retentionCoefficient k θ * qFloor a) ≤ ξ / 4 :=
    (hT.2.2 (labelledPart H hUniform D T a).level).2.2
  obtain ⟨X⟩ := produce H D hD₁ hD0 hUniform hSimple hDegree
  have hAux := finish D parts' qFloor cross hD₂ hsPos hsUpper hsLower
    hUniform hDegree hQ hCross hRatio X
  exact ⟨s, hsPos, hsUpper, hsLower, hAux⟩

/-- Main theorem deduction with the remaining sampler and the literature
statement of Kahn's theorem as the two explicit inputs. -/
theorem theoremOneOne_of_finiteSampling
    (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k) (hK : SimpleUniformKahn (k + 1))
    (hSampler : 2 ≤ t → FiniteSamplingFor k t) : MainFor k t :=
  theoremOneOne_of_inputs k t ht htk hK
    (fun h => auxiliaryReduction_of_finiteSampling h htk (hSampler h))

end AlonKim.Reduction
