import AlonKim.GradientEstimates

/-! The incidence matrix and the squared positive-part penalty of Section 3.1. -/

namespace AlonKim.IncidenceMatrix

open GradientEstimates

abbrev Matrix (m n : Nat) := Fin m → Fin n → Bool

variable {m n : Nat}

def nonzeroColumns (A : Matrix m n) (i : Fin m) : List (Fin n) :=
  (List.finRange n).filter (A i)

def nonzeroRows (A : Matrix m n) (j : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun i => A i j)

def apply (A : Matrix m n) (x : Vec n) : Vec m :=
  fun i => ((nonzeroColumns A i).map x).sum

def transposeApply (A : Matrix m n) (u : Vec m) : Vec n :=
  fun j => ((nonzeroRows A j).map u).sum

theorem apply_sub (A : Matrix m n) (u v : Vec n) :
    apply A (sub v u) = sub (apply A v) (apply A u) := by
  funext i
  exact Rational.sum_sub _ _ _

theorem dot_transpose (A : Matrix m n) (u : Vec m) (x : Vec n) :
    dot (transposeApply A u) x = dot u (apply A x) := by
  unfold dot transposeApply apply
  have hcol :
      (List.finRange n).map (fun j => ((nonzeroRows A j).map u).sum * x j) =
        (List.finRange n).map (fun j =>
          ((List.finRange m).map (fun i => if A i j then u i * x j else 0)).sum) := by
    apply List.map_congr_left
    intro j _
    rw [← Rational.sum_mul, nonzeroRows, Rational.sum_filter]
  have hrow :
      (List.finRange m).map (fun i => u i * ((nonzeroColumns A i).map x).sum) =
        (List.finRange m).map (fun i =>
          ((List.finRange n).map (fun j => if A i j then u i * x j else 0)).sum) := by
    apply List.map_congr_left
    intro i _
    rw [Rat.mul_comm, ← Rational.sum_mul, nonzeroColumns, Rational.sum_filter]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Rat.mul_comm (x j)]
  rw [hcol, hrow]
  exact Rational.sum_swap _ _ _

private theorem sum_column_sq (A : Matrix m n) (x : Vec n) :
    ((List.finRange m).map
      (fun i => ((nonzeroColumns A i).map (fun j => x j * x j)).sum)).sum =
    ((List.finRange n).map (fun j => ((nonzeroRows A j).length : Rat) * (x j * x j))).sum := by
  have hrow :
      (List.finRange m).map (fun i => ((nonzeroColumns A i).map (fun j => x j * x j)).sum) =
        (List.finRange m).map (fun i =>
          ((List.finRange n).map (fun j => if A i j then x j * x j else 0)).sum) := by
    apply List.map_congr_left
    intro i _
    exact Rational.sum_filter _ _ _
  rw [hrow, Rational.sum_swap]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [← Rational.sum_filter, ← nonzeroRows, Rational.sum_const]

/-- A matrix with at most (d_r) ones in each row and (d_c) ones in
each column satisfies `‖A x‖² ≤ dᵣ d꜀ ‖x‖²`. -/
theorem sqNorm_apply_le (A : Matrix m n) (x : Vec n) {dr dc : Nat}
    (hr : ∀ i, (nonzeroColumns A i).length ≤ dr)
    (hc : ∀ j, (nonzeroRows A j).length ≤ dc) :
    sqNorm (apply A x) ≤ (dr : Rat) * (dc : Rat) * sqNorm x := by
  let rowSquares (i : Fin m) := ((nonzeroColumns A i).map (fun j => x j * x j)).sum
  have perRow (i : Fin m) : apply A x i * apply A x i ≤ rowSquares i * (dr : Rat) := by
    have h1 := Rational.sum_sq_le_length_mul (nonzeroColumns A i) x
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hr i))
      (Rational.sum_nonneg (xs := nonzeroColumns A i) (fun j _ => Rational.square_nonneg (x j)))
    exact Rat.le_trans h1 (by simpa only [Rat.mul_comm (dr : Rat)] using h2)
  have rows := Rational.sum_le_sum (xs := List.finRange m) (fun i _ => perRow i)
  rw [Rational.sum_mul] at rows
  have hcount :
      ((List.finRange m).map rowSquares).sum ≤ sqNorm x * (dc : Rat) := by
    unfold rowSquares
    rw [sum_column_sq, sqNorm, dot, ← Rational.sum_mul]
    apply Rational.sum_le_sum
    intro j _
    have h := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (hc j)) (Rational.square_nonneg (x j))
    simpa only [Rat.mul_comm (dc : Rat)] using h
  have hprod := Rat.mul_le_mul_of_nonneg_right hcount (Rat.natCast_nonneg (a := dr))
  exact Rat.le_trans rows (by
    rw [show sqNorm x * (dc : Rat) * (dr : Rat) =
      (dr : Rat) * (dc : Rat) * sqNorm x by grind] at hprod
    exact hprod)

def pos (z : Rat) : Rat := if 0 ≤ z then z else 0

/-- The error term for the scalar quadratic penalty lies between zero and
the squared displacement. -/
theorem positivePart_tangent (x y : Rat) :
    2 * pos x * (y - x) ≤ pos y * pos y - pos x * pos x ∧
      pos y * pos y - pos x * pos x ≤ 2 * pos x * (y - x) + (y - x) * (y - x) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp only [pos, if_pos hx, if_pos hy]
      have h := Rational.square_nonneg (y - x)
      grind
    · simp only [pos, if_pos hx, if_neg hy, Rat.zero_mul]
      have hxy : x * y ≤ 0 :=
        Rat.mul_zero x ▸ Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp hy)) hx
      have xx := Rational.square_nonneg x
      have yy := Rational.square_nonneg y
      grind
  · by_cases hy : 0 ≤ y
    · simp only [pos, if_neg hx, if_pos hy, Rat.mul_zero, Rat.zero_mul,
        Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
      have hxy : x * y ≤ 0 :=
        Rat.zero_mul y ▸ Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.mp hx)) hy
      have xx := Rational.square_nonneg x
      have yy := Rational.square_nonneg y
      grind
    · simp only [pos, if_neg hx, if_neg hy, Rat.mul_zero, Rat.zero_mul, Rat.sub_self,
        Rat.zero_add]
      exact ⟨Rat.le_refl, Rational.square_nonneg (y - x)⟩

def excess (A : Matrix m n) (b : Vec m) (u : Vec n) : Vec m :=
  fun i => pos (apply A u i - b i)

def objective (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ : Rat) (u : Vec n) : Rat :=
  dot w u - (Λ / 2) * sqNorm (excess A b u)

def gradient (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ : Rat) (u : Vec n) : Vec n :=
  fun j => w j - Λ * transposeApply A (excess A b u) j

theorem penalty_tangent (A : Matrix m n) (b : Vec m) (u v : Vec n) :
    let tangent := dot (excess A b u) (apply A (sub v u)) * 2
    let gap := sqNorm (excess A b v) - sqNorm (excess A b u)
    tangent ≤ gap ∧ gap ≤ tangent + sqNorm (apply A (sub v u)) := by
  let d := apply A (sub v u)
  let E := excess A b u
  let E' := excess A b v
  have hrow (i : Fin m) :
      E i * d i * 2 ≤ E' i * E' i - E i * E i ∧
        E' i * E' i - E i * E i ≤ E i * d i * 2 + d i * d i := by
    have hd : d i = (apply A v i - b i) - (apply A u i - b i) := by
      change apply A (sub v u) i = _
      rw [apply_sub]
      simp only [sub]
      grind
    have h := positivePart_tangent (apply A u i - b i) (apply A v i - b i)
    change 2 * E i * ((apply A v i - b i) - (apply A u i - b i)) ≤
      E' i * E' i - E i * E i ∧ E' i * E' i - E i * E i ≤
        2 * E i * ((apply A v i - b i) - (apply A u i - b i)) +
          ((apply A v i - b i) - (apply A u i - b i)) *
            ((apply A v i - b i) - (apply A u i - b i)) at h
    rw [← hd] at h
    have hreorder : 2 * E i * d i = E i * d i * 2 := by grind
    rw [hreorder] at h
    exact h
  have hleft := Rational.sum_le_sum (xs := List.finRange m) (fun i _ => (hrow i).1)
  have hright := Rational.sum_le_sum (xs := List.finRange m) (fun i _ => (hrow i).2)
  rw [Rational.sum_mul, Rational.sum_sub] at hleft
  rw [Rational.sum_sub, Rational.sum_add, Rational.sum_mul] at hright
  exact ⟨hleft, hright⟩

theorem gradient_dot (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ : Rat) (u z : Vec n) :
    dot (gradient A b w Λ u) z =
      dot w z - dot (excess A b u) (apply A z) * Λ := by
  rw [← dot_transpose]
  unfold dot gradient
  rw [← Rational.sum_mul, ← Rational.sum_sub]
  congr 1
  apply List.map_congr_left
  intro j _
  grind

theorem dot_sub (w v u : Vec n) : dot w (sub v u) = dot w v - dot w u := by
  unfold dot
  rw [← Rational.sum_sub]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [sub]
  grind

theorem objective_upper_tangent (A : Matrix m n) (b : Vec m) (w : Vec n)
    {Λ : Rat} (hΛ : 0 ≤ Λ) (u v : Vec n) :
    objective A b w Λ v ≤ objective A b w Λ u + dot (gradient A b w Λ u) (sub v u) := by
  rw [gradient_dot, dot_sub]
  unfold objective
  have h := (penalty_tangent A b u v).1
  have hs := Rat.mul_le_mul_of_nonneg_left h
    (Rational.div_nonneg hΛ (by decide : (0 : Rat) < 2))
  have hhalf := Rat.div_mul_cancel (a := Λ) (b := (2 : Rat)) (by decide)
  have heq : Λ / 2 * (dot (excess A b u) (apply A (sub v u)) * 2) =
    dot (excess A b u) (apply A (sub v u)) * Λ := by grind
  rw [heq, Rat.sub_eq_add_neg, Rat.mul_add] at hs
  grind

def smoothness (Λ : Rat) (rowBound columnBound : Nat) : Rat :=
  Λ * ((rowBound : Rat) * (columnBound : Rat))

theorem objective_lower_tangent (A : Matrix m n) (b : Vec m) (w : Vec n)
    {Λ : Rat} (hΛ : 0 ≤ Λ) {dr dc : Nat}
    (hr : ∀ i, (nonzeroColumns A i).length ≤ dr)
    (hc : ∀ j, (nonzeroRows A j).length ≤ dc) (u v : Vec n) :
    objective A b w Λ u + dot (gradient A b w Λ u) (sub v u) -
      (smoothness Λ dr dc / 2) * sqNorm (sub v u) ≤ objective A b w Λ v := by
  rw [gradient_dot, dot_sub]
  unfold objective
  have ht := (penalty_tangent A b u v).2
  have hm := sqNorm_apply_le A (sub v u) hr hc
  have hmono := (Rat.add_le_add_left
    (c := dot (excess A b u) (apply A (sub v u)) * 2)).mpr hm
  have hs := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ht hmono)
    (Rational.div_nonneg hΛ (by decide : (0 : Rat) < 2))
  have hhalf := Rat.div_mul_cancel (a := Λ) (b := (2 : Rat)) (by decide)
  have hlin : Λ / 2 * (dot (excess A b u) (apply A (sub v u)) * 2) =
    dot (excess A b u) (apply A (sub v u)) * Λ := by grind
  have herr : Λ / 2 * ((dr : Rat) * (dc : Rat) * sqNorm (sub v u)) =
      (smoothness Λ dr dc / 2) * sqNorm (sub v u) := by
    unfold smoothness
    grind
  rw [Rat.mul_add, hlin, herr, Rat.sub_eq_add_neg, Rat.mul_add] at hs
  grind

/-- Coordinatewise projection onto the cube ([0,2]^n). -/
def clamp (x : Rat) : Rat := if x < 0 then 0 else if 2 < x then 2 else x

def Cube (u : Vec n) : Prop := ∀ j, 0 ≤ u j ∧ u j ≤ 2

theorem clamp_in_cube (x : Rat) : 0 ≤ clamp x ∧ clamp x ≤ 2 := by
  unfold clamp
  by_cases hx : x < 0 <;> by_cases hy : 2 < x <;> simp only [hx, hy, if_true, if_false] <;> grind

theorem clamp_variational (x v : Rat) (hlo : 0 ≤ v) (hhi : v ≤ 2) :
    (x - clamp x) * (v - clamp x) ≤ 0 := by
  by_cases hx : x < 0
  · simp only [clamp, if_pos hx, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    simpa only [Rat.zero_mul] using Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hx) hlo
  · by_cases hy : 2 < x
    · simp only [clamp, if_neg hx, if_pos hy]
      have hs : 0 ≤ x - 2 := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hy)
      have hle : v - 2 ≤ 0 := by grind
      simpa only [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left hle hs
    · simp [clamp, hx, hy, Rat.sub_self]

def step (g u : Vec n) (H : Rat) : Vec n :=
  fun j => clamp (u j + g j / H)

theorem step_in_cube (g u : Vec n) (H : Rat) : Cube (step g u H) :=
  fun _ => clamp_in_cube _

theorem step_projection (g u v : Vec n) {H : Rat} (hH : 0 < H) (hv : Cube v) :
    dot g (sub v (step g u H)) ≤ H * dot (sub (step g u H) u) (sub v (step g u H)) := by
  let next := step g u H
  have hpoint (j : Fin n) :
      g j * (v j - next j) ≤ ((next j - u j) * (v j - next j)) * H := by
    let raw := u j + g j / H
    have hvj := hv j
    have hclamp := clamp_variational raw (v j) hvj.1 hvj.2
    change (raw - next j) * (v j - next j) ≤ 0 at hclamp
    have hs := Rat.mul_le_mul_of_nonneg_left hclamp (Rat.le_of_lt hH)
    have hcancel := Rat.div_mul_cancel (a := g j) (Rat.ne_of_gt hH)
    have hdist : H * (raw - next j) = g j - H * (next j - u j) := by
      dsimp only [raw]
      grind
    rw [← Rat.mul_assoc, hdist, Rat.mul_zero] at hs
    grind
  unfold dot
  rw [Rat.mul_comm H, ← Rational.sum_mul]
  exact Rational.sum_le_sum (fun j _ => hpoint j)

/-- Equation (3.2) for the actual penalty and projected step. -/
theorem incidence_step_estimates (A : Matrix m n) (b : Vec m) (w u : Vec n)
    {Λ : Rat} (hΛ : 0 ≤ Λ) {dr dc : Nat} (hH : 0 < smoothness Λ dr dc)
    (hr : ∀ i, (nonzeroColumns A i).length ≤ dr)
    (hc : ∀ j, (nonzeroRows A j).length ≤ dc) (hu : Cube u) :
    let F := objective A b w Λ
    let H := smoothness Λ dr dc
    let next := step (gradient A b w Λ u) u H
    (H / 2) * sqNorm (sub next u) ≤ F next - F u ∧
      ∀ v, Cube v → F v - F next ≤
        (H / 2) * (sqNorm (sub v u) - sqNorm (sub v next)) := by
  dsimp only
  apply projected_step_estimates (domain := Cube) (objective A b w Λ)
    (gradient A b w Λ u) u _ (smoothness Λ dr dc) hu
  · intro v hv
    exact step_projection _ _ v hH hv
  · exact objective_lower_tangent A b w hΛ hr hc _ _
  · intro v _
    exact objective_upper_tangent A b w hΛ _ v

def iterate (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ H : Rat) : Nat → Vec n
  | 0 => fun _ => 0
  | s + 1 =>
      let u := iterate A b w Λ H s
      step (gradient A b w Λ u) u H

theorem iterate_in_cube (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ H : Rat)
    (s : Nat) : Cube (iterate A b w Λ H s) := by
  cases s with
  | zero =>
    intro _
    change (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 2
    exact ⟨by decide, by decide⟩
  | succ _ => exact step_in_cube _ _ _

theorem objective_eq_of_feasible (A : Matrix m n) (b : Vec m) (w u : Vec n) (Λ : Rat)
    (hf : ∀ i, apply A u i ≤ b i) : objective A b w Λ u = dot w u := by
  have hex : ∀ i, excess A b u i = 0 := by
    intro i
    by_cases h : 0 ≤ apply A u i - b i
    · have h' := hf i
      unfold excess pos
      rw [if_pos h]
      grind
    · simp [excess, pos, h]
  unfold objective sqNorm dot
  simp only [hex, Rational.sum_const, Rat.mul_zero, Rat.sub_eq_add_neg,
    Rat.neg_zero, Rat.add_zero]

theorem objective_zero (A : Matrix m n) (b : Vec m) (w : Vec n) (Λ : Rat)
    (hb : ∀ i, 0 ≤ b i) : objective A b w Λ (fun _ => 0) = 0 := by
  rw [objective_eq_of_feasible]
  · simp [dot, Rational.sum_const]
  · intro i
    simpa [apply, Rational.sum_const] using hb i

theorem dot_le_profit_cap (w u : Vec n)
    {W : Rat} (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hu : Cube u) : dot w u ≤ 2 * W * (n : Rat) := by
  have hprod (j : Fin n) : w j * u j ≤ 2 * W := by
    have Hj := hu j
    calc
      w j * u j ≤ W * u j := Rat.mul_le_mul_of_nonneg_right (hw j) Hj.1
      _ ≤ W * 2 := Rat.mul_le_mul_of_nonneg_left Hj.2 hW
      _ = 2 * W := Rat.mul_comm _ _
  have h := Rational.sum_le_sum (xs := List.finRange n) (fun j _ => hprod j)
  rw [Rational.sum_const, List.length_finRange, Rat.mul_comm] at h
  exact h

theorem objective_le_profit_cap (A : Matrix m n) (b : Vec m) (w u : Vec n)
    {Λ W : Rat} (hΛ : 0 ≤ Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hu : Cube u) : objective A b w Λ u ≤ 2 * W * (n : Rat) := by
  have h := dot_le_profit_cap w u hW hw hu
  have hpen := Rat.mul_nonneg
    (Rational.div_nonneg hΛ (by decide : (0 : Rat) < 2)) (sqNorm_nonneg (excess A b u))
  unfold objective
  grind

set_option maxHeartbeats 1600000 in
/-- The three bounds of (3.3) for the manuscript's iterates and feasible
reference vector. The final statement averages over times (T,ldots,2T-1). -/
theorem incidence_iterate_estimates (A : Matrix m n) (b : Vec m) (w x₀ : Vec n)
    {Λ W : Rat} (hΛ : 0 ≤ Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    {dr dc : Nat} (hH : 0 < smoothness Λ dr dc)
    (hr : ∀ i, (nonzeroColumns A i).length ≤ dr)
    (hc : ∀ j, (nonzeroRows A j).length ≤ dc)
    (hb : ∀ i, 0 ≤ b i) (hfeasible : ∀ i, apply A x₀ i ≤ b i)
    (hx : ∀ j, 0 ≤ x₀ j ∧ x₀ j ≤ 1)
    {T s : Nat} (hT : 0 < T) (hTs : T ≤ s) :
    let H := smoothness Λ dr dc
    let F := objective A b w Λ
    let u := iterate A b w Λ H
    dot w x₀ - H * (n : Rat) / (2 * (T : Rat)) ≤ F (u s) ∧
      0 ≤ F (u s) ∧
      (((List.range' T T).map (fun j => sqNorm (sub (u (j + 1)) (u j)))).sum / (T : Rat))
        ≤ 4 * W * (n : Rat) / (H * (T : Rat)) := by
  let H := smoothness Λ dr dc
  let F := objective A b w Λ
  let u := iterate A b w Λ H
  let normOfStep (j : Nat) := sqNorm (sub (u (j + 1)) (u j))
  let param := H / 2
  have hparam : 0 < param := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by
    simpa using hH)
  have hparam2 : param * 2 = H := Rat.div_mul_cancel (by decide)
  have hTx : (0 : Rat) < (T : Rat) := Rat.natCast_pos.mpr hT
  have hCube (j : Nat) : Cube (u j) := iterate_in_cube A b w Λ H j
  have hx₀ : Cube x₀ :=
    fun j => ⟨(hx j).1, Rat.le_trans (hx j).2 (by decide)⟩
  have hstep (j : Nat) : param * normOfStep j ≤ F (u (j + 1)) - F (u j) :=
    (incidence_step_estimates A b w (u j) hΛ hH hr hc (hCube j)).1
  have hpos (j : Nat) : 0 ≤ param * normOfStep j :=
    Rat.mul_nonneg (Rat.le_of_lt hparam) (sqNorm_nonneg _)
  have hmono {j l : Nat} (hjl : j ≤ l) : F (u j) ≤ F (u l) :=
    monotone_of_progress (F := fun j => F (u j)) hstep hpos hjl
  have hoff (j : Nat) : F x₀ - F (u (j + 1)) ≤
      param * (sqNorm (sub x₀ (u j)) - sqNorm (sub x₀ (u (j + 1)))) :=
    (incidence_step_estimates A b w (u j) hΛ hH hr hc (hCube j)).2 x₀ hx₀
  have href := objective_gap_of_telescoping (F := fun j => F (u j))
    (fun _ => hmono (Nat.le_succ _)) hoff (Rat.le_of_lt hparam)
    (fun _ => sqNorm_nonneg _) hT hTs
  have hxNorm : sqNorm (sub x₀ (u 0)) ≤ (n : Rat) := by
    have hterms : (((List.finRange n).map (fun j => sub x₀ (u 0) j * sub x₀ (u 0) j)).sum) ≤
        (((List.finRange n).map (fun _ => (1 : Rat))).sum) := by
      apply Rational.sum_le_sum
      intro j _
      have hj := hx j
      change (x₀ j - 0) * (x₀ j - 0) ≤ 1
      have hm := Rat.mul_le_mul_of_nonneg_right hj.2 hj.1
      grind
    simpa only [sqNorm, dot, Rational.sum_const, List.length_finRange, Rat.mul_one] using hterms
  have hbigger := Rational.div_mono (Rat.mul_le_mul_of_nonneg_left hxNorm (Rat.le_of_lt hparam)) hTx
  have hpenalty : param * (n : Rat) / (T : Rat) = H * (n : Rat) / (2 * (T : Rat)) := by
    have h2T := Rat.mul_pos (by decide : (0 : Rat) < 2) hTx
    let z := param * (n : Rat) / (T : Rat)
    have hl : z * (2 * (T : Rat)) = H * (n : Rat) := by
      calc
        _ = (z * (T : Rat)) * 2 := by grind
        _ = (param * (n : Rat)) * 2 := by
          dsimp only [z]
          rw [Rat.div_mul_cancel (Rat.ne_of_gt hTx)]
        _ = (param * 2) * (n : Rat) := by grind
        _ = _ := by rw [hparam2]
    have hr : H * (n : Rat) / (2 * (T : Rat)) * (2 * (T : Rat)) = H * (n : Rat) :=
      Rat.div_mul_cancel (Rat.ne_of_gt h2T)
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h2T <;>
      rw [hl, hr] <;> exact Rat.le_refl
  have hcontrast : F x₀ = dot w x₀ := objective_eq_of_feasible A b w x₀ Λ hfeasible
  have hzero : F (u 0) = 0 := objective_zero A b w Λ hb
  have hnonneg (j : Nat) : 0 ≤ F (u j) := hzero ▸ hmono (Nat.zero_le j)
  have hupper (j : Nat) : F (u j) ≤ 2 * W * (n : Rat) :=
    objective_le_profit_cap A b w (u j) hΛ hW hw (hCube j)
  have henergy : (((List.range' T T).map (fun j => normOfStep j * param)).sum) ≤
      F (u (T + T)) - F (u T) := by
    simpa only [Rat.mul_comm (b := param)] using
      telescoped_progress (F := fun j => F (u j)) hstep T T
  rw [Rational.sum_mul] at henergy
  have hlim : ((List.range' T T).map normOfStep).sum * param ≤ 2 * W * (n : Rat) := by
    apply Rat.le_trans henergy
    have hn := hnonneg T
    have hu := hupper (T + T)
    grind
  have hcap : ((List.range' T T).map normOfStep).sum * H ≤ 4 * W * (n : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hlim (by decide : (0 : Rat) ≤ 2)
    grind
  refine ⟨?_, hnonneg s, ?_⟩
  · rw [hpenalty] at hbigger
    rw [hcontrast] at href
    grind
  · apply (Rational.le_div_iff (Rat.mul_pos hH hTx)).mpr
    rw [Rat.mul_comm H (T : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hTx)]
    exact hcap

end AlonKim.IncidenceMatrix
