import AlonKimAnalysis.SmallBall
import AlonKim.WalkCounting
import Mathlib.MeasureTheory.Measure.Count

/-! Rational inner profit perturbations for Section 3.1. A sufficiently fine
uniform grid has the same geometric small-ball bound needed in Section 3.2.
Consequently the exact rational finite probability model can use the projected
gradient calculation without an additional approximation of its iterates. -/

noncomputable section

open Set Metric MeasureTheory BigOperators
open scoped ENNReal Matrix

namespace AlonKimAnalysis.RationalGrid

open AlonKim.LocalSelection
open AlonKimAnalysis.SmallBall

/-- The uniform law on a nonempty finite type, in the project’s rational
probability model. -/
def uniformLaw (X : Type) [Fintype X] [Nonempty X] : FiniteLaw X where
  outcomes := (Finset.univ : Finset X).toList
  mass _ := (Fintype.card X : ℚ)⁻¹
  mass_nonneg _ _ := by positivity
  total_mass := by
    rw [ratSum_const, Finset.length_toList, Finset.card_univ]
    exact mul_inv_cancel₀ (by positivity)

/-- The uniform probability measure corresponding to the finite law. -/
def uniformMeasure (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  ((Fintype.card X : ℝ≥0∞)⁻¹) • Measure.count

instance uniformMeasure_isProbability (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] : IsProbabilityMeasure (uniformMeasure X) := by
  refine ⟨?_⟩
  rw [uniformMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by positivity : (Fintype.card X : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)

theorem uniformMeasure_setOf (X : Type*) [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : X → Prop) [DecidablePred P] :
    uniformMeasure X {x | P x} =
      (Fintype.card X : ℝ≥0∞)⁻¹ * ((Finset.univ.filter P).card : ℝ≥0∞) := by
  have heq : {x | P x} = ((Finset.univ.filter P : Finset X) : Set X) := by
    ext x
    simp
  rw [heq, uniformMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset]

theorem ofReal_uniformLaw_probability (X : Type) [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : X → Prop) :
    ENNReal.ofReal ((uniformLaw X).probability P : ℝ) = uniformMeasure X {x | P x} := by
  classical
  have heq : ((uniformLaw X).probability P) =
      ((Finset.univ.filter P).card : ℚ) * (Fintype.card X : ℚ)⁻¹ := by
    change ratSum (Finset.univ : Finset X).toList
      (fun o => if P o then (Fintype.card X : ℚ)⁻¹ else 0) = _
    rw [ratSum_indicator]
    congr 2
    change ((Finset.univ : Finset X).toList.filter (fun x => decide (P x))).length = _
    rw [← List.toFinset_card_of_nodup ((Finset.univ : Finset X).nodup_toList.filter _)]
    congr 1
    ext x
    simp
  rw [heq, uniformMeasure_setOf]
  push_cast
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm]

theorem uniformMeasure_pi {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    uniformMeasure (ι → X) = Measure.pi (fun _ : ι => uniformMeasure X) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton, uniformMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, Fintype.card_fun, Nat.cast_pow]
  simp [uniformMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.inv_pow]

/-- The left endpoints of the equal subdivisions of an interval. -/
def gridValue (a b : ℝ) {G : ℕ} (j : Fin G) : ℝ :=
  a + (b - a) * (j.val : ℝ) / (G : ℝ)

theorem gridValue_mem_Icc {a b : ℝ} (hab : a ≤ b) {G : ℕ} (j : Fin G) :
    gridValue a b j ∈ Icc a b := by
  have hG : 0 < (G : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val : ℝ) ≤ G := by exact_mod_cast j.isLt.le
  constructor
  · unfold gridValue
    have h : 0 ≤ (b - a) * (j.val : ℝ) / (G : ℝ) := by positivity
    linarith
  · unfold gridValue
    have h : (b - a) * (j.val : ℝ) / (G : ℝ) ≤ b - a := by
      exact (div_le_iff₀ hG).mpr (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hab))
    linarith

/-- Independent coordinates sampled from finite, equally spaced grids. -/
def gridMeasure (a b : ℝ) (G : ℕ) : Measure ℝ :=
  (uniformMeasure (Fin G)).map (gridValue a b)

instance gridMeasure_isProbability (a b : ℝ) (G : ℕ) [NeZero G] :
    IsProbabilityMeasure (gridMeasure a b G) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- Counting the indices between the first and last hit gives the
one-dimensional grid concentration bound, including a single grid atom
as the end-effect correction. -/
theorem gridMeasure_closedBall_le {a b s : ℝ} {G : ℕ} (hG : 0 < G)
    (hab : a < b) (c : ℝ) :
    gridMeasure a b G (closedBall c s) ≤
      ENNReal.ofReal (2 * s / (b - a) + 1 / (G : ℝ)) := by
  classical
  let P (j : Fin G) := gridValue a b j ∈ closedBall c s
  let D := Finset.univ.filter P
  have hG' : 0 < (G : ℝ) := by exact_mod_cast hG
  have hab' : 0 < b - a := sub_pos.mpr hab
  rw [gridMeasure, Measure.map_apply (measurable_of_countable _) measurableSet_closedBall]
  change uniformMeasure (Fin G) {j | P j} ≤ _
  rw [uniformMeasure_setOf, Fintype.card_fin]
  by_cases hD : D.Nonempty
  · let lo := D.min' hD
    let hi := D.max' hD
    have hlo : lo ∈ D := Finset.min'_mem _ _
    have hhi : hi ∈ D := Finset.max'_mem _ _
    have hlo' : lo.val ≤ hi.val := Finset.min'_le _ _ hhi
    have hcard : D.card ≤ hi.val - lo.val + 1 := by
      rw [← Finset.card_range (hi.val - lo.val + 1)]
      apply Finset.card_le_card_of_injOn (fun j : Fin G => j.val - lo.val)
      · intro j hj
        have hle : j.val ≤ hi.val := Finset.le_max' _ _ hj
        change j.val - lo.val ∈ Finset.range (hi.val - lo.val + 1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj k hk he
        have hj' : lo.val ≤ j.val := Finset.min'_le _ _ hj
        have hk' : lo.val ≤ k.val := Finset.min'_le _ _ hk
        change j.val - lo.val = k.val - lo.val at he
        apply Fin.ext
        omega
    have hloBall := mem_closedBall.mp ((Finset.mem_filter.mp hlo).2)
    have hhiBall := mem_closedBall.mp ((Finset.mem_filter.mp hhi).2)
    rw [Real.dist_eq] at hloBall hhiBall
    have hspan : gridValue a b hi - gridValue a b lo ≤ 2 * s := by
      have h₁ := (abs_le.mp hloBall).1
      have h₂ := (abs_le.mp hhiBall).2
      linarith
    have hdiv : ((hi.val : ℝ) - (lo.val : ℝ)) / (G : ℝ) ≤ 2 * s / (b - a) := by
      apply (le_div_iff₀ hab').mpr
      calc
        _ = gridValue a b hi - gridValue a b lo := by simp only [gridValue]; ring
        _ ≤ _ := hspan
    have hreal : (D.card : ℝ) / (G : ℝ) ≤ 2 * s / (b - a) + 1 / (G : ℝ) := by
      have hcard' : (D.card : ℝ) ≤ (hi.val : ℝ) - (lo.val : ℝ) + 1 := by
        have h : (D.card : ℝ) ≤ ((hi.val - lo.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hlo'] using h
      calc
        _ ≤ ((hi.val : ℝ) - (lo.val : ℝ) + 1) / (G : ℝ) :=
          div_le_div_of_nonneg_right hcard' hG'.le
        _ ≤ _ := by rw [add_div]; exact add_le_add_left hdiv _
    change ((G : ℝ≥0∞)⁻¹) * (D.card : ℝ≥0∞) ≤ _
    rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast D.card,
      ← ENNReal.ofReal_natCast G, ← ENNReal.ofReal_div_of_pos hG']
    exact ENNReal.ofReal_le_ofReal hreal
  · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    change ((G : ℝ≥0∞)⁻¹) * (D.card : ℝ≥0∞) ≤ _
    simp [hempty]

/-- The same equally spaced grid, with exact rational values. -/
def gridRat (a b : ℚ) {G : ℕ} (j : Fin G) : ℚ :=
  a + (b - a) * (j.val : ℚ) / (G : ℚ)

@[simp]
theorem cast_gridRat (a b : ℚ) {G : ℕ} (j : Fin G) :
    (gridRat a b j : ℝ) = gridValue a b j := by
  simp [gridRat, gridValue]

theorem gridRat_mem_Icc {a b : ℚ} (hab : a ≤ b) {G : ℕ} (j : Fin G) :
    gridRat a b j ∈ Icc a b := by
  have h := gridValue_mem_Icc (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hab) j
  rw [← cast_gridRat] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

open AlonKim.HallDeficiency AlonKim.WalkCounting

/-- The finite row lists can use any label type. In the small-ball
argument only the rows that meet the chosen column set are used. -/
def MarkingBound (W μ ξ ω τ : ℚ) (B g : ℕ) : Prop :=
  ∀ (C R : Type) [Fintype C] [DecidableEq C] [DecidableEq R],
      ∀ (rows : C → List R) (columns : List C), (∀ c, (rows c).Nodup) →
        (∀ c, (columnNeighbors rows columns c).length ≤ B) →
        ∀ (A : C → R → ℚ) (a b : C → ℚ), (∀ c, μ ≤ b c - a c) →
          (∀ c, -W ≤ a c ∧ b c ≤ W) → ∀ p : (C → Fin (g + 1)) → (R → ℚ),
          (uniformLaw (C → Fin (g + 1))).expectation (fun j =>
            ((markedColumns rows columns (fun c =>
              |gridRat (a c) (b c) (j c) - ratSum (rows c) (fun i => A c i * p j i)| ≤ τ)
              ξ).length : ℚ)) ≤ (columns.length : ℚ) * ω

private theorem sum_list_toFinset {R : Type} [DecidableEq R] (l : List R)
    (h : l.Nodup) (f : R → ℚ) :
    (∑ k ∈ l.toFinset, f k) = ratSum l f := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, h⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), ratSum_cons, ih h]

/-- One fine uniform rational grid and one positive rational tolerance
give the expected marked-column bound for every finite instance.
The row-parameter vector may be any function of the complete grid sample. -/
theorem exists_rationalGrid_marking_bound {W μ ξ ω : ℚ}
    (hW : 0 ≤ W) (hμ : 0 < μ) (hξ : 0 < ξ) (hω : 0 < ω) (B : ℕ) :
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 ∧ ∃ g : ℕ, MarkingBound W μ ξ ω τ B g := by
  obtain ⟨η, hη, hβ, hfrac⟩ := exists_rate_for_expected_marked B hω
  have hW' : 0 ≤ (W : ℝ) := by exact_mod_cast hW
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have hξ' : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨τ₀, hτ₀, hτ₀1, hgeom⟩ :=
    exists_geometric_tolerance hW' (by positivity : 0 < (μ : ℝ) / 2) hξ' hη'
  obtain ⟨τ, hτ, hττ₀⟩ := exists_rat_btwn hτ₀
  obtain ⟨g, hg⟩ := exists_nat_gt ((μ : ℝ) / (4 * τ₀))
  refine ⟨τ, by exact_mod_cast hτ, by exact_mod_cast hττ₀.trans hτ₀1, g, ?_⟩
  intro C R _ _ _ rows columns hrows hdeg A a b hw hs p
  classical
  let G := g + 1
  have hG : 0 < G := Nat.succ_pos _
  let law (c : C) := gridMeasure (a c) (b c) G
  let : NeZero G := ⟨hG.ne'⟩
  let (c : C) : IsProbabilityMeasure (law c) := gridMeasure_isProbability _ _ _
  let f (j : C → Fin G) (c : C) := gridValue (a c) (b c) (j c)
  have hmap : (uniformMeasure (C → Fin G)).map f = Measure.pi law := by
    rw [uniformMeasure_pi]
    exact Measure.pi_map_pi (fun c => (measurable_of_countable
      (gridValue (a c : ℝ) (b c : ℝ) : Fin G → ℝ)).aemeasurable)
  have hmesh : 1 / (G : ℝ) ≤ 4 * τ₀ / (μ : ℝ) := by
    have hg' : (μ : ℝ) / (4 * τ₀) ≤ (G : ℝ) := hg.le.trans (by
      exact_mod_cast Nat.le_succ g)
    apply (div_le_div_iff₀ (by positivity) hμ').mpr
    simpa only [one_mul, mul_comm (G : ℝ) (4 * τ₀)] using
      (div_le_iff₀ (by positivity : 0 < 4 * τ₀)).mp hg'
  have hmass (c : C) (x : ℝ) : law c (closedBall x (2 * τ₀)) ≤
      ENNReal.ofReal (4 * τ₀ / ((μ : ℝ) / 2)) := by
    have hw' : (μ : ℝ) ≤ ((b c : ℚ) : ℝ) - ((a c : ℚ) : ℝ) := by exact_mod_cast hw c
    have hgap := sub_pos.mp (hμ'.trans_le hw')
    refine (gridMeasure_closedBall_le hG hgap x).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (4 * τ₀ / (μ : ℝ)) + (4 * τ₀ / (μ : ℝ)) := by
        rw [show 2 * (2 * τ₀) = 4 * τ₀ by ring]
        exact add_le_add (div_le_div_of_nonneg_left (by positivity) hμ' hw') hmesh
      _ = _ := by ring
  let near (j : C → Fin G) (c : C) :=
    |gridRat (a c) (b c) (j c) - ratSum (rows c) (fun i => A c i * p j i)| ≤ τ
  have hsmall (S : List C) (hn : S.Nodup)
      (hdef : ((neighbors rows S).length : ℚ) < (1 - ξ) * (S.length : ℚ)) :
      (uniformLaw (C → Fin G)).probability (fun j => ∀ c ∈ S, near j c) ≤ η ^ S.length := by
    let U := (neighbors rows S).toFinset
    let T : Finset U := Finset.univ
    let A₀ : Matrix C U ℚ := fun c r => if (r : R) ∈ rows c then A c r else 0
    let A' : Matrix C U ℝ := A₀.map (fun q => (q : ℝ))
    let E := restrictedResidualEvent A' S.toFinset T (W : ℝ) τ₀
    have hcardS : S.toFinset.card = S.length := List.toFinset_card_of_nodup hn
    have hdef' : ((neighbors rows S).length : ℝ) < (1 - (ξ : ℝ)) * (S.length : ℝ) := by
      exact_mod_cast hdef
    have hcardT : (T.card : ℝ) ≤ (1 - (ξ : ℝ)) * (S.toFinset.card : ℝ) := by
      rw [show T.card = U.card by simp [T], hcardS]
      exact (Nat.cast_le.mpr (List.toFinset_card_le (l := neighbors rows S))).trans hdef'.le
    have hzero : ∀ c ∈ S.toFinset, ∀ r ∉ T, A' c r = 0 :=
      fun _ _ r hr => (hr (Finset.mem_univ r)).elim
    have hsub : {j | ∀ c ∈ S, near j c} ⊆ f ⁻¹' E := by
      intro j hj
      have hx c : |f j c| ≤ (W : ℝ) := by
        have hc := cast_gridRat (a c) (b c) (j c)
        have hh := gridRat_mem_Icc (sub_pos.mp (hμ.trans_le (hw c))).le (j c)
        have h₁ : -W ≤ gridRat (a c) (b c) (j c) := (hs c).1.trans hh.1
        have h₂ : gridRat (a c) (b c) (j c) ≤ W := hh.2.trans (hs c).2
        apply abs_le.mpr
        change -(W : ℝ) ≤ gridValue (a c) (b c) (j c) ∧
          gridValue (a c) (b c) (j c) ≤ (W : ℝ)
        rw [← hc]
        exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      have hr c (hc : c ∈ S.toFinset) :
          |f j c - (A' *ᵥ (fun r : U => (p j r : ℝ))) c| ≤ τ₀ := by
        have hb := hj c (List.mem_toFinset.mp hc)
        have hh : |(gridRat (a c) (b c) (j c) : ℝ) -
            ((ratSum (rows c) (fun i => A c i * p j i) : ℚ) : ℝ)| ≤ (τ : ℝ) := by
          exact_mod_cast hb
        have ht : U.filter (fun i => i ∈ rows c) = (rows c).toFinset := by
          ext i
          simp only [Finset.mem_filter, List.mem_toFinset]
          exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mpr
            (mem_neighbors.mpr ⟨c, List.mem_toFinset.mp hc, hi⟩), hi⟩⟩
        have hrat : (A₀ *ᵥ (fun r : U => p j r)) c = ratSum (rows c) (fun i => A c i * p j i) := by
          simp only [Matrix.mulVec, dotProduct, A₀, Finset.univ_eq_attach]
          rw [Finset.sum_attach U (fun i => (if i ∈ rows c then A c i else 0) * p j i)]
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter, ht, sum_list_toFinset _ (hrows c)]
        have heq : (A' *ᵥ (fun r : U => (p j r : ℝ))) c =
            ((ratSum (rows c) (fun i => A c i * p j i) : ℚ) : ℝ) := by
          rw [← hrat]
          simp [A', Matrix.mulVec, dotProduct, Rat.cast_sum]
        change |gridValue (a c) (b c) (j c) - _| ≤ τ₀
        rw [heq, ← cast_gridRat]
        exact hh.trans hττ₀.le
      exact mem_restrictedResidualEvent_of_residual A' S.toFinset T hW'
        (fun c _ => hx c) hzero hr
    have hE : MeasurableSet E := measurableSet_restrictedResidualEvent _ _ _ hτ₀.le
    have hreal : ENNReal.ofReal ((uniformLaw (C → Fin G)).probability
        (fun j => ∀ c ∈ S, near j c) : ℝ) ≤ ENNReal.ofReal ((η ^ S.length : ℚ) : ℝ) := calc
      _ = uniformMeasure (C → Fin G) {j | ∀ c ∈ S, near j c} :=
        ofReal_uniformLaw_probability _ _
      _ ≤ uniformMeasure (C → Fin G) (f ⁻¹' E) := measure_mono hsub
      _ = (Measure.pi law) E := by
        rw [← Measure.map_apply (measurable_of_countable f) hE, hmap]
      _ ≤ _ := by
        refine (measure_restrictedResidualEvent_le_of_marginals A' S.toFinset T law
          hW' hτ₀ (by positivity) hmass).trans ?_
        apply ENNReal.ofReal_le_ofReal
        simpa only [Rat.cast_pow, hcardS] using hgeom S.toFinset.card T.card hcardT
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ((η ^ S.length : ℚ) : ℝ))).mp hreal
    exact_mod_cast hle
  refine (expected_marked_le_geometric (uniformLaw (C → Fin G)) rows columns near ξ B
    hdeg η hη.le hβ (fun S hn _ _ hf => hsmall S hn hf)).trans ?_
  exact mul_le_mul_of_nonneg_left hfrac (by positivity)

end AlonKimAnalysis.RationalGrid
