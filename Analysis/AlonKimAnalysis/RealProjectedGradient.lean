import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Real projected gradient rounding on an incidence matrix

Finite sums give the tangent bounds for the positive-part penalty without
having to reason about derivatives at active constraints. The real iterates
and their coordinatewise clipping are continuous in the profits.
-/

open scoped BigOperators

namespace AlonKimAnalysis.RealProjectedGradient

noncomputable section

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

abbrev Incidence (ρ ι : Type*) := ρ → ι → Bool

def rowSupport (A : Incidence ρ ι) (i : ρ) : Finset ι :=
  Finset.univ.filter (fun j => A i j)

def columnSupport (A : Incidence ρ ι) (j : ι) : Finset ρ :=
  Finset.univ.filter (fun i => A i j)

def dot (x y : ι → ℝ) : ℝ := ∑ j, x j * y j

def sqNorm (u : ι → ℝ) : ℝ := ∑ j, u j ^ 2

theorem sqNorm_nonneg (u : ι → ℝ) : 0 ≤ sqNorm u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def applyMatrix (A : Incidence ρ ι) (u : ι → ℝ) (i : ρ) : ℝ :=
  ∑ j ∈ rowSupport A i, u j

def transposeApply (A : Incidence ρ ι) (p : ρ → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ columnSupport A j, p i

omit [Fintype ρ] in
theorem applyMatrix_sub (A : Incidence ρ ι) (u v : ι → ℝ) :
    applyMatrix A (u - v) = applyMatrix A u - applyMatrix A v := by
  funext i
  simp only [applyMatrix, Pi.sub_apply, Finset.sum_sub_distrib]

theorem dot_sub_right (x u v : ι → ℝ) : dot x (u - v) = dot x u - dot x v := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem transpose_dot (A : Incidence ρ ι) (p : ρ → ℝ) (u : ι → ℝ) :
    dot (transposeApply A p) u = dot p (applyMatrix A u) := by
  simp only [dot, transposeApply, applyMatrix, Finset.sum_mul, Finset.mul_sum]
  simp only [rowSupport, columnSupport, Finset.sum_filter]
  rw [Finset.sum_comm]

private theorem sum_rowSupport (A : Incidence ρ ι) (u : ι → ℝ) :
    ∑ i, ∑ j ∈ rowSupport A i, u j = ∑ j, (columnSupport A j).card * u j := by
  conv_lhs => simp only [rowSupport, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The product of the largest row support and the largest column support
bounds the squared Euclidean operator norm. -/
theorem sqNorm_applyMatrix_le (A : Incidence ρ ι) (u : ι → ℝ) {dr dc : ℕ}
    (hr : ∀ i, (rowSupport A i).card ≤ dr)
    (hc : ∀ j, (columnSupport A j).card ≤ dc) :
    sqNorm (applyMatrix A u) ≤ (dr : ℝ) * dc * sqNorm u := by
  have hrow (i : ρ) : (applyMatrix A u i) ^ 2 ≤ (dr : ℝ) *
      ∑ j ∈ rowSupport A i, u j ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (rowSupport A i) (fun _ => (1 : ℝ)) u
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr i)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  calc
    sqNorm (applyMatrix A u) ≤ ∑ i, (dr : ℝ) * ∑ j ∈ rowSupport A i, u j ^ 2 :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = (dr : ℝ) * ∑ j, (columnSupport A j).card * u j ^ 2 := by
      rw [← Finset.mul_sum, sum_rowSupport]
    _ ≤ (dr : ℝ) * ((dc : ℝ) * sqNorm u) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [sqNorm, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc j) (sq_nonneg _))
    _ = _ := by ring

def excess (A : Incidence ρ ι) (b : ρ → ℝ) (u : ι → ℝ) (i : ρ) : ℝ :=
  max 0 (applyMatrix A u i - b i)

def objective (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ) (Λ : ℝ) (u : ι → ℝ) : ℝ :=
  dot w u - (Λ / 2) * sqNorm (excess A b u)

def gradient (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ) (Λ : ℝ) (u : ι → ℝ)
    (j : ι) : ℝ :=
  w j - Λ * transposeApply A (excess A b u) j

private theorem positivePart_tangent (x y : ℝ) :
    2 * max 0 x * (y - x) ≤ (max 0 y) ^ 2 - (max 0 x) ^ 2 ∧
    (max 0 y) ^ 2 - (max 0 x) ^ 2 ≤ 2 * max 0 x * (y - x) + (y - x) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    constructor <;> nlinarith only [sq_nonneg (y - x)]
  · rw [max_eq_right hx, max_eq_left hy]
    constructor <;> nlinarith only [sq_nonneg x, sq_nonneg y, mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx, max_eq_right hy]
    constructor <;> nlinarith only [sq_nonneg x, sq_nonneg y, mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx, max_eq_left hy]
    constructor <;> nlinarith only [sq_nonneg (y - x)]

private theorem penalty_tangent (A : Incidence ρ ι) (b : ρ → ℝ) (u v : ι → ℝ) :
    let t := 2 * dot (excess A b u) (applyMatrix A (v - u))
    let gap := sqNorm (excess A b v) - sqNorm (excess A b u)
    t ≤ gap ∧ gap ≤ t + sqNorm (applyMatrix A (v - u)) := by
  have hrow (i : ρ) :
      2 * (excess A b u i * applyMatrix A (v - u) i) ≤
        (excess A b v i) ^ 2 - (excess A b u i) ^ 2 ∧
      (excess A b v i) ^ 2 - (excess A b u i) ^ 2 ≤
        2 * (excess A b u i * applyMatrix A (v - u) i) + (applyMatrix A (v - u) i) ^ 2 := by
    rw [applyMatrix_sub]
    simpa only [excess, Pi.sub_apply, sub_sub_sub_cancel_right, mul_assoc] using
      positivePart_tangent (applyMatrix A u i - b i) (applyMatrix A v i - b i)
  constructor
  · simpa only [dot, sqNorm, Finset.mul_sum, Finset.sum_sub_distrib] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hrow i).1))
  · simpa only [dot, sqNorm, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hrow i).2))

theorem gradient_dot (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ) (Λ : ℝ) (u v : ι → ℝ) :
    dot (gradient A b w Λ u) v =
      dot w v - Λ * dot (excess A b u) (applyMatrix A v) := by
  rw [← transpose_dot]
  simp only [dot, gradient, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem objective_upper_tangent (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (u v : ι → ℝ) :
    objective A b w Λ v ≤ objective A b w Λ u + dot (gradient A b w Λ u) (v - u) := by
  have ht := (penalty_tangent A b u v).1
  have h := mul_le_mul_of_nonneg_left ht (div_nonneg hΛ (by norm_num : (0 : ℝ) ≤ 2))
  rw [gradient_dot, dot_sub_right]
  unfold objective
  linarith only [calc
    Λ * dot (excess A b u) (applyMatrix A (v - u)) =
        Λ / 2 * (2 * dot (excess A b u) (applyMatrix A (v - u))) := by ring
    _ ≤ Λ / 2 * (sqNorm (excess A b v) - sqNorm (excess A b u)) := h
    _ = Λ / 2 * sqNorm (excess A b v) - Λ / 2 * sqNorm (excess A b u) := mul_sub ..]

def smoothness (Λ : ℝ) (dr dc : ℕ) : ℝ := Λ * (dr * dc)

theorem objective_lower_tangent (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {dr dc : ℕ}
    (hr : ∀ i, (rowSupport A i).card ≤ dr)
    (hc : ∀ j, (columnSupport A j).card ≤ dc) (u v : ι → ℝ) :
    objective A b w Λ u + dot (gradient A b w Λ u) (v - u) -
      (smoothness Λ dr dc / 2) * sqNorm (v - u) ≤ objective A b w Λ v := by
  have ht := (penalty_tangent A b u v).2
  have hm := sqNorm_applyMatrix_le A (v - u) hr hc
  rw [gradient_dot, dot_sub_right]
  unfold objective
  have h : Λ / 2 * sqNorm (excess A b v) - Λ / 2 * sqNorm (excess A b u) ≤
      Λ * dot (excess A b u) (applyMatrix A (v - u)) +
        (smoothness Λ dr dc / 2) * sqNorm (v - u) := by
    calc
      _ = Λ / 2 * (sqNorm (excess A b v) - sqNorm (excess A b u)) := (mul_sub ..).symm
      _ ≤ Λ / 2 * (2 * dot (excess A b u) (applyMatrix A (v - u)) +
          ((dr : ℝ) * dc * sqNorm (v - u))) :=
        mul_le_mul_of_nonneg_left (ht.trans (add_le_add_right hm _))
          (div_nonneg hΛ (by norm_num))
      _ = _ := by unfold smoothness; ring
  linarith only [h]

def cube (u : ι → ℝ) : Prop := ∀ j, u j ∈ Set.Icc (0 : ℝ) 2

def clamp (x : ℝ) : ℝ := min 2 (max 0 x)

theorem clamp_mem_Icc (x : ℝ) : clamp x ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clamp_variational (x v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 2) :
    (x - clamp x) * (v - clamp x) ≤ 0 := by
  rcases le_total x 0 with hx | hx
  · have h : clamp x = 0 := by simp [clamp, max_eq_left hx]
    simp only [h, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hx hv.1
  · rcases le_total x 2 with hx' | hx'
    · simp [clamp, max_eq_right hx, min_eq_right hx']
    · rw [clamp, max_eq_right hx, min_eq_left hx']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx') (sub_nonpos.mpr hv.2)

def step (g u : ι → ℝ) (H : ℝ) (j : ι) : ℝ := clamp (u j + g j / H)

omit [Fintype ι] in
theorem step_in_cube (g u : ι → ℝ) (H : ℝ) : cube (step g u H) :=
  fun j => clamp_mem_Icc (u j + g j / H)

private theorem projection_inequality (g u v : ι → ℝ) {H : ℝ} (hH : 0 < H)
    (hv : cube v) :
    dot g (v - step g u H) ≤ H * dot (step g u H - u) (v - step g u H) := by
  let q := step g u H
  have h (j : ι) : g j * (v j - q j) ≤ H * ((q j - u j) * (v j - q j)) := by
    have hproj := clamp_variational (u j + g j / H) (v j) (hv j)
    change (u j + g j / H - q j) * (v j - q j) ≤ 0 at hproj
    have hscaled : (H * u j + g j - H * q j) * (v j - q j) ≤ 0 := by
      calc
        _ = H * ((u j + g j / H - q j) * (v j - q j)) := by
          rw [← mul_assoc, mul_sub H (u j + g j / H), mul_add H,
            show H * (g j / H) = g j by field_simp]
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le hproj
    nlinarith only [hscaled]
  simpa only [dot, Pi.sub_apply, Finset.mul_sum] using
    (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j))

private theorem dot_reverse (g u v : ι → ℝ) : dot g (u - v) = -dot g (v - u) := by
  rw [dot_sub_right, dot_sub_right, neg_sub]

private theorem dot_opposite (u q : ι → ℝ) : dot (q - u) (u - q) = -sqNorm (q - u) := by
  rw [dot, sqNorm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.sub_apply]; ring)

private theorem dot_displacement (u q v : ι → ℝ) :
    dot (q - u) (v - q) =
      (sqNorm (v - u) - sqNorm (v - q) - sqNorm (q - u)) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [dot, sqNorm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.sub_apply]; ring)

/-- Both inequalities in (3.2), for the actual real projected ascent step. -/
theorem projected_step_estimates (A : Incidence ρ ι) (b : ρ → ℝ) (w u : ι → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {dr dc : ℕ}
    (hr : ∀ i, (rowSupport A i).card ≤ dr) (hc : ∀ j, (columnSupport A j).card ≤ dc)
    (hH : 0 < smoothness Λ dr dc) (hu : cube u) :
    let H := smoothness Λ dr dc
    let F := objective A b w Λ
    let q := step (gradient A b w Λ u) u H
    H / 2 * sqNorm (q - u) ≤ F q - F u ∧
      ∀ v, cube v → F v - F q ≤ H / 2 * (sqNorm (v - u) - sqNorm (v - q)) := by
  let H := smoothness Λ dr dc
  let F := objective A b w Λ
  let g := gradient A b w Λ u
  let q := step g u H
  have hlo : F u + dot g (q - u) - H / 2 * sqNorm (q - u) ≤ F q :=
    objective_lower_tangent A b w hΛ hr hc u q
  constructor
  · have hproj := projection_inequality g u u hH hu
    change dot g (u - q) ≤ H * dot (q - u) (u - q) at hproj
    rw [dot_reverse, dot_opposite, mul_neg] at hproj
    linarith only [hlo, hproj]
  · intro v hv
    have hup : F v ≤ F u + dot g (v - u) := objective_upper_tangent A b w hΛ u v
    have hs : dot g (v - u) - dot g (q - u) = dot g (v - q) := by
      simp only [dot_sub_right]
      ring
    have hproj := projection_inequality g u v hH hv
    change dot g (v - q) ≤ H * dot (q - u) (v - q) at hproj
    rw [dot_displacement] at hproj
    linarith only [hlo, hup, hs, hproj]

def iterate (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ) (Λ H : ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => step (gradient A b w Λ (iterate A b w Λ H t)) (iterate A b w Λ H t) H

theorem iterate_in_cube (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ) (Λ H : ℝ)
    (s : ℕ) : cube (iterate A b w Λ H s) := by
  cases s with
  | zero => exact fun _ => ⟨le_rfl, by change (0 : ℝ) ≤ 2; norm_num⟩
  | succ s => exact step_in_cube _ _ _

/-- Fixed-time projected iterates depend continuously on the profit input. -/
theorem continuous_iterate (A : Incidence ρ ι) (b : ρ → ℝ) (Λ H : ℝ) (s : ℕ) :
    Continuous (fun w : ι → ℝ => iterate A b w Λ H s) := by
  induction s with
  | zero => exact continuous_const
  | succ t ht =>
    apply continuous_pi
    intro j
    have hg (i : ρ) : Continuous (fun w : ι → ℝ => excess A b (iterate A b w Λ H t) i) := by
      unfold excess applyMatrix
      exact continuous_const.max
        ((continuous_finsetSum _ (fun a _ => (continuous_apply a).comp ht)).sub continuous_const)
    have hp : Continuous (fun w : ι → ℝ => gradient A b w Λ (iterate A b w Λ H t) j) := by
      unfold gradient transposeApply
      exact (continuous_apply j).sub (continuous_const.mul (continuous_finsetSum _ (fun i _ => hg i)))
    exact continuous_const.min
      (continuous_const.max (((continuous_apply j).comp ht).add (hp.div_const H)))

theorem objective_eq_of_feasible (A : Incidence ρ ι) (b : ρ → ℝ) (w : ι → ℝ)
    (Λ : ℝ) (u : ι → ℝ) (hFeasible : ∀ i, applyMatrix A u i ≤ b i) :
    objective A b w Λ u = dot w u := by
  have hzero : excess A b u = 0 :=
    funext fun i => max_eq_left (sub_nonpos.mpr (hFeasible i))
  simp [objective, hzero, sqNorm]

theorem dot_le_profit_cap (w u : ι → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W) (hu : cube u) :
    dot w u ≤ 2 * W * (Fintype.card ι : ℝ) := by
  have hTerm (j : ι) : w j * u j ≤ W * 2 :=
    (mul_le_mul_of_nonneg_right (hw j) (hu j).1).trans
      (mul_le_mul_of_nonneg_left (hu j).2 hW)
  calc
    dot w u ≤ ∑ _j : ι, W * 2 := Finset.sum_le_sum (fun j _ => hTerm j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem objective_le_profit_cap (A : Incidence ρ ι) (b : ρ → ℝ) (w u : ι → ℝ)
    {Λ W : ℝ} (hΛ : 0 ≤ Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W) (hu : cube u) :
    objective A b w Λ u ≤ 2 * W * (Fintype.card ι : ℝ) :=
  (sub_le_self _ (mul_nonneg (div_nonneg hΛ (by norm_num)) (sqNorm_nonneg _))).trans
    (dot_le_profit_cap w u hW hw hu)

/-- Telescoping (3.2) gives all three real bounds in (3.3). The indices
T+j with j < T are exactly the deterministic times in the paper. -/
theorem projected_iterate_estimates
    (A : Incidence ρ ι) (b : ρ → ℝ) (w x₀ : ι → ℝ)
    {Λ W : ℝ} (hΛ : 0 ≤ Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    {dr dc : ℕ} (hr : ∀ i, (rowSupport A i).card ≤ dr)
    (hc : ∀ j, (columnSupport A j).card ≤ dc) (hH : 0 < smoothness Λ dr dc)
    (hb : ∀ i, 0 ≤ b i) (hFeasible : ∀ i, applyMatrix A x₀ i ≤ b i)
    (hx : ∀ j, x₀ j ∈ Set.Icc (0 : ℝ) 1)
    {T s : ℕ} (hT : 0 < T) (hTs : T ≤ s) :
    let H := smoothness Λ dr dc
    let F := objective A b w Λ
    let u := iterate A b w Λ H
    dot w x₀ - H * (Fintype.card ι : ℝ) / (2 * (T : ℝ)) ≤ F (u s) ∧
    0 ≤ F (u s) ∧
    (∑ j ∈ Finset.range T, sqNorm (u (T + j + 1) - u (T + j))) / (T : ℝ) ≤
      4 * W * (Fintype.card ι : ℝ) / (H * (T : ℝ)) := by
  let H := smoothness Λ dr dc
  let F := objective A b w Λ
  let u := iterate A b w Λ H
  let N : ℝ := Fintype.card ι
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hhalf : 0 ≤ H / 2 := div_nonneg hH.le (by norm_num)
  have hCube (j : ℕ) : cube (u j) := iterate_in_cube A b w Λ H j
  have hprogress (j : ℕ) : H / 2 * sqNorm (u (j + 1) - u j) ≤ F (u (j + 1)) - F (u j) :=
    (projected_step_estimates A b w (u j) hΛ hr hc hH (hCube j)).1
  have hmono : Monotone (fun j => F (u j)) := monotone_nat_of_le_succ fun j =>
    sub_nonneg.mp ((mul_nonneg hhalf (sqNorm_nonneg _)).trans (hprogress j))
  have hx₀ : cube x₀ := fun j => ⟨(hx j).1, (hx j).2.trans (by norm_num)⟩
  have hStepComp (j : ℕ) : F x₀ - F (u (j + 1)) ≤
      H / 2 * (sqNorm (x₀ - u j) - sqNorm (x₀ - u (j + 1))) :=
    (projected_step_estimates A b w (u j) hΛ hr hc hH (hCube j)).2 x₀ hx₀
  have hNorm₀ : sqNorm (x₀ - u 0) ≤ N := by
    calc
      _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
        change (x₀ j - 0) ^ 2 ≤ 1
        have hmul := mul_le_mul_of_nonneg_right (hx j).2 (hx j).1
        nlinarith only [hmul, (hx j).2])
      _ = _ := by simp [N]
  have hZero : F (u 0) = 0 := by
    change objective A b w Λ 0 = 0
    rw [objective_eq_of_feasible A b w Λ 0 (fun i => by simpa [applyMatrix] using hb i)]
    simp [dot]
  have hNonneg (j : ℕ) : 0 ≤ F (u j) := by rw [← hZero]; exact hmono (Nat.zero_le j)
  have hUpper (j : ℕ) : F (u j) ≤ 2 * W * N := objective_le_profit_cap A b w _ hΛ hW hw (hCube j)
  have hGapSum : (T : ℝ) * (F x₀ - F (u s)) ≤ (H / 2) * N := by
    calc
      _ = ∑ _j ∈ Finset.range T, (F x₀ - F (u s)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range T, H / 2 *
          (sqNorm (x₀ - u j) - sqNorm (x₀ - u (j + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjT := Finset.mem_range.mp hj
        exact (sub_le_sub_left (hmono (by omega : j + 1 ≤ s)) _).trans (hStepComp j)
      _ = H / 2 * (sqNorm (x₀ - u 0) - sqNorm (x₀ - u T)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (sqNorm_nonneg _)).trans hNorm₀) hhalf
  have hGap : F x₀ - F (u s) ≤ (H / 2) * N / (T : ℝ) :=
    (le_div_iff₀ hTR).mpr (by simpa only [mul_comm] using hGapSum)
  have hTarget : dot w x₀ - H * N / (2 * (T : ℝ)) ≤ F (u s) := by
    change objective A b w Λ x₀ - F (u s) ≤ _ at hGap
    rw [objective_eq_of_feasible A b w Λ x₀ hFeasible] at hGap
    rw [show H * N / (2 * (T : ℝ)) = (H / 2) * N / (T : ℝ) by ring]
    linarith only [hGap]
  let E := ∑ j ∈ Finset.range T, sqNorm (u (T + j + 1) - u (T + j))
  have hEnergy : (H / 2) * E ≤ 2 * W * N := by
    calc
      _ = ∑ j ∈ Finset.range T, (H / 2) * sqNorm (u (T + j + 1) - u (T + j)) :=
        Finset.mul_sum ..
      _ ≤ ∑ j ∈ Finset.range T, (F (u (T + j + 1)) - F (u (T + j))) :=
        Finset.sum_le_sum (fun j _ => hprogress (T + j))
      _ = F (u (T + T)) - F (u T) := by
        simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub (fun j => F (u (T + j))) T
      _ ≤ _ := (sub_le_self _ (hNonneg T)).trans (hUpper (T + T))
  have hStepTotal : E ≤ 4 * W * N / H := by
    apply (le_div_iff₀ hH).mpr
    linarith only [hEnergy]
  refine ⟨hTarget, hNonneg s, ?_⟩
  change E / (T : ℝ) ≤ 4 * W * N / (H * (T : ℝ))
  rw [← div_div]
  exact div_le_div_of_nonneg_right hStepTotal hTR.le

/-- Squared and first-moment bounds on the row excess in (3.4).
The row-count multiplier J is r+1 in the manuscript. -/
theorem excess_bounds
    (A : Incidence ρ ι) (b : ρ → ℝ) (w u : ι → ℝ)
    {Λ W : ℝ} (hΛ : 0 < Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hu : cube u) (hObjective : 0 ≤ objective A b w Λ u)
    {J : ℕ} (hRows : Fintype.card ρ ≤ J * Fintype.card ι) :
    sqNorm (excess A b u) ≤ 4 * W * (Fintype.card ι : ℝ) / Λ ∧
    (∑ i, excess A b u i) ≤
      (Fintype.card ι : ℝ) * Real.sqrt (4 * W * (J : ℝ) / Λ) := by
  let N : ℝ := Fintype.card ι
  let e := excess A b u
  let K := 4 * W * (J : ℝ) / Λ
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDot := dot_le_profit_cap w u hW hw hu
  have h₂ : sqNorm e ≤ 4 * W * N / Λ := by
    change 0 ≤ dot w u - Λ / 2 * sqNorm e at hObjective
    apply (le_div_iff₀ hΛ).mpr
    change sqNorm e * Λ ≤ 4 * W * (Fintype.card ι : ℝ)
    linarith only [hObjective, hDot]
  refine ⟨h₂, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ρ => (1 : ℝ)) e
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hRowsR : (Fintype.card ρ : ℝ) ≤ (J : ℝ) * N := by
    dsimp only [N]
    exact_mod_cast hRows
  have hsum : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  have hS : (∑ i, e i) ^ 2 ≤ (N * Real.sqrt K) ^ 2 := by
    calc
      (∑ i, e i) ^ 2 ≤ (Fintype.card ρ : ℝ) * sqNorm e := hcs
      _ ≤ ((J : ℝ) * N) * (4 * W * N / Λ) :=
        mul_le_mul hRowsR h₂ (sqNorm_nonneg e) (mul_nonneg (Nat.cast_nonneg _) hN)
      _ = N ^ 2 * K := by dsimp only [K]; ring
      _ = _ := by rw [mul_pow, Real.sq_sqrt hK]
  exact (sq_le_sq₀ hsum (mul_nonneg hN (Real.sqrt_nonneg K))).mp hS

end

end AlonKimAnalysis.RealProjectedGradient
