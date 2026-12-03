import AlonKim.WalkCounting
import AlonKimAnalysis.SmallBall
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! The continuous marked-column bound following (3.7). The witnesses and
their walk counts are those in the finite combinatorial part of the project. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace AlonKimAnalysis.MarkedColumns

open AlonKim.HallDeficiency AlonKim.WalkCounting
open AlonKimAnalysis.SmallBall

variable {C R : Type} [DecidableEq C] [DecidableEq R]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event that a column lies in a connected deficient family whose
columns all pass the stationarity test. -/
def markingEvent (rows : C → List R) (columns : List C) (near : C → Set Ω)
    (ξ : ℚ) (center : C) : Set Ω :=
  {x | Marked rows columns (fun c => x ∈ near c) ξ center}

private def validWitness (rows : C → List R) (columns : List C) (ξ : ℚ)
    (center : C) (d : ℕ) (P : C → Prop) : Prop :=
  ∃ S : List C, S.Nodup ∧ S ⊆ columns ∧ center ∈ S ∧ ConnectedColumns rows S ∧
    S.length = d ∧ ((neighbors rows S).length : ℚ) < (1 - ξ) * (S.length : ℚ) ∧
      (fun c => c ∈ S) = P

omit [DecidableEq C] in
theorem measurableSet_markingEvent [Countable C] (rows : C → List R) (columns : List C)
    (near : C → Set Ω) (ξ : ℚ) (center : C) (hm : ∀ c, MeasurableSet (near c)) :
    MeasurableSet (markingEvent rows columns near ξ center) := by
  let good (S : List C) := S.Nodup ∧ S ⊆ columns ∧ center ∈ S ∧
    ConnectedColumns rows S ∧ ((neighbors rows S).length : ℚ) < (1 - ξ) * (S.length : ℚ)
  have heq : markingEvent rows columns near ξ center =
      ⋃ (S : List C) (_ : good S), ⋂ (c : C) (_ : c ∈ S), near c := by
    ext x
    simp only [markingEvent, Marked, mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨S, hn, hsub, hc, hconn, hnear, hdef⟩
      exact ⟨S, ⟨hn, hsub, hc, hconn, hdef⟩, hnear⟩
    · rintro ⟨S, ⟨hn, hsub, hc, hconn, hdef⟩, hnear⟩
      exact ⟨S, hn, hsub, hc, hconn, hnear, hdef⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => hm c

/-- A connected deficient witness can be encoded by the support of one of
the walks counted in the paper. Sum the geometric weights over all sizes. -/
theorem measure_markingEvent_le (law : Measure Ω) (rows : C → List R)
    (columns : List C) (near : C → Set Ω) (ξ : ℚ) (center : C)
    (B : ℕ) (hB : ∀ c, (columnNeighbors rows columns c).length ≤ B)
    (η : ℝ≥0∞)
    (hsmall : ∀ S : List C, S.Nodup → S ⊆ columns → ConnectedColumns rows S →
      ((neighbors rows S).length : ℚ) < (1 - ξ) * (S.length : ℚ) →
      law {x | ∀ c ∈ S, x ∈ near c} ≤ η ^ S.length) :
    let β := ((1 + B : ℕ) : ℝ≥0∞) ^ (2 : ℕ) * η
    law (markingEvent rows columns near ξ center) ≤ β * (1 - β)⁻¹ := by
  classical
  let β : ℝ≥0∞ := ((1 + B : ℕ) : ℝ≥0∞) ^ (2 : ℕ) * η
  let candidates (d : ℕ) := (supportCandidates rows columns center d).toFinset
  let event (d : ℕ) (P : C → Prop) :=
    {x | validWitness rows columns ξ center d P ∧ ∀ c, P c → x ∈ near c}
  let eventSize (d : ℕ) := ⋃ P ∈ candidates d, event d P
  have hall : markingEvent rows columns near ξ center ⊆ ⋃ n : ℕ, eventSize (n + 1) := by
    intro x hx
    obtain ⟨S, hn, hsub, hc, hconn, hnear, hdef⟩ := hx
    have hpos := List.length_pos_of_mem hc
    have heq : (S.length - 1) + 1 = S.length := by omega
    apply Set.mem_iUnion.mpr
    refine ⟨S.length - 1, ?_⟩
    rw [heq]
    refine Set.mem_iUnion.mpr ⟨fun c => c ∈ S, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr (connected_in_supportCandidates rows columns S hn hsub hconn hc)
    · exact ⟨⟨S, hn, hsub, hc, hconn, rfl, hdef, rfl⟩, hnear⟩
  have hsingle (d : ℕ) (P : C → Prop) : law (event d P) ≤ η ^ d := by
    by_cases hvalid : validWitness rows columns ξ center d P
    · obtain ⟨S, hn, hsub, _, hconn, hlen, hdef, hP⟩ := hvalid
      rw [← hlen]
      refine (measure_mono (t := {x | ∀ c ∈ S, x ∈ near c}) ?_).trans (hsmall S hn hsub hconn hdef)
      intro x hx c hc
      exact hx.2 c (hP ▸ hc)
    · have heq : event d P = ∅ := by ext x; simp [event, hvalid]
      rw [heq, measure_empty]
      exact bot_le
  have hsize (d : ℕ) : law (eventSize d) ≤ β ^ d := by
    have hcard : (candidates d).card ≤ (1 + B) ^ (2 * d) :=
      (List.toFinset_card_le (l := supportCandidates rows columns center d)).trans
        (length_supportCandidates_le rows columns center d B hB)
    calc
      _ ≤ ∑ P ∈ candidates d, law (event d P) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ candidates d, η ^ d := Finset.sum_le_sum fun P _ => hsingle d P
      _ ≤ ((1 + B : ℕ) : ℝ≥0∞) ^ (2 * d) * η ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = β ^ d := by
        rw [pow_mul, ← mul_pow]
  calc
    _ ≤ law (⋃ n : ℕ, eventSize (n + 1)) := measure_mono hall
    _ ≤ ∑' n : ℕ, law (eventSize (n + 1)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, β ^ (n + 1) := ENNReal.tsum_le_tsum fun n => hsize (n + 1)
    _ = β * (1 - β)⁻¹ := ENNReal.tsum_geometric_add_one β

/-- Linearity of expectation transfers the per-column mark probability
to the expected number of marks. -/
theorem lintegral_markedColumns_le [Countable C]
    (law : Measure Ω) (rows : C → List R) (columns : List C) (hcols : columns.Nodup)
    (near : C → Set Ω) (ξ : ℚ) (hm : ∀ c, MeasurableSet (near c))
    (ω : ℝ≥0∞) (hprob : ∀ c ∈ columns, law (markingEvent rows columns near ξ c) ≤ ω) :
    (∫⁻ x, ((markedColumns rows columns (fun c => x ∈ near c) ξ).length : ℝ≥0∞) ∂law) ≤
      (columns.length : ℝ≥0∞) * ω := by
  classical
  let F (c : C) := (markingEvent rows columns near ξ c).indicator (1 : Ω → ℝ≥0∞)
  have hF (c : C) : Measurable (F c) :=
    measurable_const.indicator (measurableSet_markingEvent rows columns near ξ c hm)
  have hcount (x : Ω) :
      ((markedColumns rows columns (fun c => x ∈ near c) ξ).length : ℝ≥0∞) =
        ∑ c ∈ columns.toFinset, F c x := by
    rw [show (markedColumns rows columns (fun c => x ∈ near c) ξ).length =
        (columns.toFinset.filter (fun c => x ∈ markingEvent rows columns near ξ c)).card by
      have hn : (markedColumns rows columns (fun c => x ∈ near c) ξ).Nodup := by
        unfold markedColumns
        exact hcols.filter _
      rw [← List.toFinset_card_of_nodup hn]
      congr 1
      ext c
      rw [List.mem_toFinset, Finset.mem_filter, List.mem_toFinset, mem_markedColumns]
      rfl]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    by_cases hx : x ∈ markingEvent rows columns near ξ c <;> simp [F, hx]
  simp_rw [hcount]
  rw [lintegral_finsetSum _ (fun c _ => hF c)]
  calc
    _ = ∑ c ∈ columns.toFinset, law (markingEvent rows columns near ξ c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact lintegral_indicator_one (measurableSet_markingEvent rows columns near ξ c hm)
    _ ≤ ∑ _ ∈ columns.toFinset, ω := Finset.sum_le_sum fun c hc => hprob c (List.mem_toFinset.mp hc)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hcols]

private theorem exists_marking_rate (B : ℕ) {ω : ℝ} (hω : 0 < ω) :
    ∃ η : ℝ, 0 < η ∧
      let β := ((1 + B : ℕ) : ℝ≥0∞) ^ (2 : ℕ) * ENNReal.ofReal η
      β * (1 - β)⁻¹ ≤ ENNReal.ofReal ω := by
  let β : ℝ := ω / (1 + ω)
  let k : ℝ := ((1 + B : ℕ) : ℝ) ^ (2 : ℕ)
  let η := β / k
  have hden : 0 < 1 + ω := by positivity
  have hβ : 0 < β := div_pos hω hden
  have hβ1 : β < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hη : 0 < η := div_pos hβ hk
  have hmul : k * η = β := by
    dsimp only [η]
    rw [mul_comm, div_mul_cancel₀ _ hk.ne']
  have hk' : ENNReal.ofReal k = ((1 + B : ℕ) : ℝ≥0∞) ^ (2 : ℕ) := by
    dsimp only [k]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  have hab : ((1 + B : ℕ) : ℝ≥0∞) ^ (2 : ℕ) * ENNReal.ofReal η = ENNReal.ofReal β := by
    rw [← hk', ← ENNReal.ofReal_mul hk.le, hmul]
  refine ⟨η, hη, ?_⟩
  dsimp only
  rw [hab, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hβ.le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hβ1), ← ENNReal.ofReal_mul hβ.le, ← div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  have heq : 1 - β = 1 / (1 + ω) := by
    dsimp only [β]
    field_simp
    ring
  rw [heq]
  dsimp only [β]
  field_simp
  exact le_rfl

section Profit

variable [Fintype C] [Fintype R]

/-- The stationarity test of one column with its actual row parameter. -/
def stationarityEvent (A : Matrix C R ℝ) (p : (C → ℝ) → (R → ℝ)) (τ : ℝ) (c : C) :
    Set (C → ℝ) :=
  {x | |x c - (A *ᵥ p x) c| ≤ τ}

omit [DecidableEq C] [DecidableEq R] in
theorem measurableSet_stationarityEvent (A : Matrix C R ℝ)
    (p : (C → ℝ) → (R → ℝ)) (hp : Measurable p) (τ : ℝ) (c : C) :
    MeasurableSet (stationarityEvent A p τ c) := by
  have hf : Measurable (fun x => A.mulVecLin (p x)) :=
    A.mulVecLin.continuous_of_finiteDimensional.measurable.comp hp
  have hc : Measurable (fun x => (A *ᵥ p x) c) :=
    (measurable_pi_apply c).comp hf
  exact measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply c).sub hc))
    measurable_const

/-- For every target marked proportion there is one tolerance that works
for all finite incidence matrices, all allowed profit intervals, and any
measurable row parameter, including the parameter at a gradient step. -/
theorem exists_lintegral_markedColumns_le {W μ ω : ℝ} {ξ : ℚ}
    (hW : 0 ≤ W) (hμ : 0 < μ) (hξ : 0 < ξ) (hω : 0 < ω) (B : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ (rows : C → List R) (columns : List C), columns.Nodup →
        (∀ c, (columnNeighbors rows columns c).length ≤ B) →
        ∀ (A : Matrix C R ℝ), (∀ c r, r ∉ rows c → A c r = 0) →
        ∀ a b : C → ℝ, (∀ c, μ ≤ b c - a c) → (∀ c, -W ≤ a c ∧ b c ≤ W) →
        ∀ p : (C → ℝ) → (R → ℝ), Measurable p →
          (∫⁻ x, ((markedColumns rows columns
            (fun c => x ∈ stationarityEvent A p τ c) ξ).length : ℝ≥0∞)
            ∂(Measure.pi fun i => intervalLaw (a i) (b i))) ≤
          (columns.length : ℝ≥0∞) * ENNReal.ofReal ω := by
  obtain ⟨η, hη, hrate⟩ := exists_marking_rate B hω
  have hξ' : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  obtain ⟨τ, hτ, hτ1, hsmallBall⟩ :=
    exists_restrictedResidualEvent_bound (ι := C) (κ := R) hW hμ hξ' hη
  refine ⟨τ, hτ, hτ1, fun rows columns hcols hB A hA a b hw hs p hp => ?_⟩
  let law := Measure.pi fun i => intervalLaw (a i) (b i)
  let near := stationarityEvent A p τ
  have hae : ∀ᵐ x ∂law, ∀ i, |x i| ≤ W := by
    filter_upwards [ae_pi_intervalLaw_mem a b (fun i => sub_pos.mp (hμ.trans_le (hw i)))] with x hx i
    exact abs_le.mpr ⟨(hs i).1.trans (hx i).1, (hx i).2.trans (hs i).2⟩
  have hsmall (S : List C) (hn : S.Nodup)
      (hdef : ((neighbors rows S).length : ℚ) < (1 - ξ) * (S.length : ℚ)) :
      law {x | ∀ c ∈ S, x ∈ near c} ≤ (ENNReal.ofReal η) ^ S.length := by
    let T := (neighbors rows S).toFinset
    have hcardS : S.toFinset.card = S.length := List.toFinset_card_of_nodup hn
    have hdef' : ((neighbors rows S).length : ℝ) < (1 - (ξ : ℝ)) * (S.length : ℝ) := by
      exact_mod_cast hdef
    have hcardT : (T.card : ℝ) ≤ (1 - (ξ : ℝ)) * (S.toFinset.card : ℝ) := by
      rw [hcardS]
      exact (Nat.cast_le.mpr (List.toFinset_card_le (l := neighbors rows S))).trans hdef'.le
    have hzero : ∀ c ∈ S.toFinset, ∀ r ∉ T, A c r = 0 := by
      intro c hc r hr
      apply hA c r
      intro hr'
      exact hr (List.mem_toFinset.mpr (mem_neighbors.mpr ⟨c, List.mem_toFinset.mp hc, hr'⟩))
    have hev :
        {x | ∀ c ∈ S, x ∈ near c} ≤ᵐ[law] restrictedResidualEvent A S.toFinset T W τ := by
      filter_upwards [hae] with x hx hnear
      exact mem_restrictedResidualEvent_of_residual A S.toFinset T hW (p := p x)
        (fun c _ => hx c) hzero (fun c hc => hnear c (List.mem_toFinset.mp hc))
    calc
      _ ≤ law (restrictedResidualEvent A S.toFinset T W τ) := measure_mono_ae hev
      _ ≤ ENNReal.ofReal (η ^ S.toFinset.card) := hsmallBall A a b hw S.toFinset T hcardT
      _ = _ := by rw [hcardS, ENNReal.ofReal_pow hη.le]
  apply lintegral_markedColumns_le law rows columns hcols near ξ
    (measurableSet_stationarityEvent A p hp τ) (ENNReal.ofReal ω)
  intro c _
  exact (measure_markingEvent_le law rows columns near ξ c B hB (ENNReal.ofReal η)
    (fun S hn _ _ hdef => hsmall S hn hdef)).trans hrate

end Profit

end AlonKimAnalysis.MarkedColumns
