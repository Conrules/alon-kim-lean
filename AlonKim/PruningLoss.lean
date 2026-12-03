import AlonKim.Pruning
import AlonKim.LocalSelection.Sums

/-!
The pruning step and its loss estimate in Section 3.1. A rational
upper bound for the square root is sufficient for Equation (3.5).
-/

namespace AlonKim.PruningLoss

open GradientEstimates IncidenceMatrix

variable {m n : Nat}

/-- The scaled vector with the three classes of bad coordinates deleted. -/
def pruned (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat) : Vec n :=
  fun j => if u j < β ∨ 3 / 2 < u j ∨ g j < -τ ∨ τ < g j then 0
    else FeasibleScaling.scaled A b u j

def highColumns (u : Vec n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (3 / 2 < u j))

def interiorLargeGradient (u g : Vec n) (β τ : Rat) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j)))

theorem pruned_nonneg (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat)
    (hu : ∀ j, 0 ≤ u j) (j : Fin n) : 0 ≤ pruned A b u g β τ j := by
  unfold pruned
  split
  · exact Rat.le_refl
  · exact FeasibleScaling.scaled_nonneg A b u hu j

theorem pruned_le_scaled (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat)
    (hu : ∀ j, 0 ≤ u j) (j : Fin n) :
    pruned A b u g β τ j ≤ FeasibleScaling.scaled A b u j := by
  unfold pruned
  split
  · exact FeasibleScaling.scaled_nonneg A b u hu j
  · exact Rat.le_refl

/-- Deleting a scaled coordinate preserves every incidence constraint. -/
theorem pruned_feasible (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat)
    (hb : ∀ i, 0 < b i) (hu : ∀ j, 0 ≤ u j) (i : Fin m) :
    apply A (pruned A b u g β τ) i ≤ b i :=
  Rat.le_trans (Rational.sum_le_sum (fun j _ => pruned_le_scaled A b u g β τ hu j))
    (FeasibleScaling.scaled_feasible A b u hb hu i)

/-- The gradient test on retained coordinates, Equation (3.6). -/
theorem retained_gradient_bounds {A : Matrix m n} {b : Vec m} {u g : Vec n} {β τ : Rat}
    {j : Fin n} (h : 0 < pruned A b u g β τ j) : -τ ≤ g j ∧ g j ≤ τ := by
  unfold pruned at h
  split at h
  · exact (Rat.lt_irrefl h).elim
  · rename_i hd
    exact ⟨Rat.not_lt.mp (fun hneg => hd (Or.inr (Or.inr (Or.inl hneg)))),
      Rat.not_lt.mp (fun hpos => hd (Or.inr (Or.inr (Or.inr hpos))))⟩

/-- Assign every high coordinate to one of its vertex rows. The row
capacity is one, and at most M coordinates use a vertex row. -/
theorem highColumn_count_le (A : Matrix m n) (b : Vec m) (u : Vec n)
    (row : Fin n → Fin m) {M : Nat}
    (hrow : ∀ j, A (row j) j = true ∧ b (row j) = 1 ∧
      (nonzeroColumns A (row j)).length ≤ M)
    (hu : ∀ j, 0 ≤ u j) :
    ((highColumns u).length : Rat) ≤
      2 * (M : Rat) * ((List.finRange m).map (excess A b u)).sum := by
  let cols := highColumns u
  let cnt (i : Fin m) := cols.countP (fun j => decide (row j = i))
  have hgroup : (cols.length : Rat) = ((List.finRange m).map (fun i => (cnt i : Rat))).sum := by
    simpa only [cnt, Rational.sum_const, Rat.mul_one] using
      (Rational.sum_group cols (List.nodup_finRange m) row (fun j _ => List.mem_finRange (row j))
        (fun _ => (1 : Rat)))
  have hcap (i : Fin m) : (cnt i : Rat) ≤ 2 * (M : Rat) * excess A b u i := by
    by_cases hcount : 0 < cnt i
    · obtain ⟨j, hj, hji⟩ := List.countP_pos_iff.mp hcount
      have hjhigh : 3 / 2 < u j := of_decide_eq_true (List.mem_filter.mp hj).2
      have hlabel : row j = i := of_decide_eq_true hji
      obtain ⟨hA, hb, hM⟩ := hrow j
      rw [hlabel] at hA hb hM
      have hmember : j ∈ nonzeroColumns A i :=
        List.mem_filter.mpr ⟨List.mem_finRange j, hA⟩
      have hload : u j ≤ apply A u i :=
        LocalSelection.ratSum_ge_term hmember (fun c _ => hu c)
      have hhalf : (1 : Rat) / 2 < apply A u i - b i := by
        rw [hb]
        have heq : (1 : Rat) / 2 + 1 = 3 / 2 := by
          have h1 := Rat.div_mul_cancel (a := (1 : Rat)) (b := (2 : Rat)) (by decide)
          have h3 := Rat.div_mul_cancel (a := (3 : Rat)) (b := (2 : Rat)) (by decide)
          grind
        grind
      have hpos : 0 ≤ apply A u i - b i :=
        Rat.le_trans (Rational.div_nonneg (by decide) (by decide)) (Rat.le_of_lt hhalf)
      have hexcess : excess A b u i = apply A u i - b i := by
        simp only [excess, pos, if_pos hpos]
      have hsub : cols.filter (fun c => decide (row c = i)) ⊆ nonzeroColumns A i := by
        intro c hc
        have hc' : row c = i := of_decide_eq_true (List.mem_filter.mp hc).2
        exact List.mem_filter.mpr ⟨List.mem_finRange c, hc' ▸ (hrow c).1⟩
      have hlength : cnt i ≤ M := by
        unfold cnt
        rw [List.countP_eq_length_filter]
        have hnd : (cols.filter (fun c => decide (row c = i))).Nodup := List.filter_sublist.nodup
          (List.filter_sublist.nodup (List.nodup_finRange n) : cols.Nodup)
        exact Nat.le_trans (hnd.length_le_of_subset hsub) hM
      have hone : 1 ≤ 2 * excess A b u i := by
        rw [hexcess]
        have hh := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hhalf) (by decide : (0 : Rat) ≤ 2)
        have hc := Rat.div_mul_cancel (a := (1 : Rat)) (b := (2 : Rat)) (by decide)
        grind
      refine Rat.le_trans (Rat.natCast_le_natCast.mpr hlength) ?_
      have h := Rat.mul_le_mul_of_nonneg_left hone (Rat.natCast_nonneg (a := M))
      grind
    · have hz : cnt i = 0 := by omega
      rw [hz, Rat.natCast_ofNat]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (Pruning.excess_nonneg A b u i)
  rw [show highColumns u = cols from rfl, hgroup]
  refine Rat.le_trans (Rational.sum_le_sum (fun i _ => hcap i)) ?_
  have heq := Rational.sum_mul (List.finRange m) (excess A b u) (2 * (M : Rat))
  simp only [Rat.mul_comm (2 * (M : Rat))] at *
  rw [heq]
  exact Rat.le_refl

private theorem pruning_pointwise (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat)
    (hu : Cube u) (hβ : 0 ≤ β) (j : Fin n) :
    FeasibleScaling.scaled A b u j - pruned A b u g β τ j ≤
      β + (if 3 / 2 < u j then 2 else 0) +
        (if β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j) then 2 else 0) := by
  let large : Prop := g j < -τ ∨ τ < g j
  have hY := pruned_nonneg A b u g β τ (fun j => (hu j).1) j
  have hscaled := FeasibleScaling.scaled_le A b u (fun j => (hu j).1) j
  have hmax := (hu j).2
  have hp : 0 ≤ (if 3 / 2 < u j then (2 : Rat) else 0) := by split <;> decide
  have hq : 0 ≤ (if β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j) then (2 : Rat) else 0) :=
    by split <;> decide
  by_cases hlo : u j < β
  · grind
  · by_cases hhi : 3 / 2 < u j
    · simp only [if_pos hhi]
      grind
    · by_cases hg : large
      · have hm : β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j) :=
          ⟨Rat.not_lt.mp hlo, Rat.not_lt.mp hhi, hg⟩
        simp only [if_neg hhi, if_pos hm, Rat.add_zero]
        grind
      · have hnone : ¬ (u j < β ∨ 3 / 2 < u j ∨ g j < -τ ∨ τ < g j) := by
          rintro (h | h | h | h)
          · exact hlo h
          · exact hhi h
          · exact hg (Or.inl h)
          · exact hg (Or.inr h)
        have hInt : ¬ (β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j)) :=
          fun hd => hg hd.2.2
        simp only [pruned, if_neg hnone, if_neg hhi, if_neg hInt, Rat.sub_self, Rat.add_zero]
        exact hβ

private theorem sum_two_indicator {T : Type} (items : List T) (p : T → Prop) [DecidablePred p] :
    (items.map (fun j => if p j then (2 : Rat) else 0)).sum =
      2 * ((items.filter (fun j => decide (p j))).length : Rat) := by
  have h := Rational.sum_filter items (fun j => decide (p j)) (fun _ => (2 : Rat))
  simpa only [Rational.sum_const, Rat.mul_comm (2 : Rat), decide_eq_true_eq] using h.symm

/-- The total change at one iteration, before applying the count
bounds to the high and large-gradient coordinates. -/
theorem pruning_loss_le_counts (A : Matrix m n) (b : Vec m) (u g : Vec n) (β τ : Rat)
    (hb : ∀ i, 0 < b i) (hu : Cube u) (hβ : 0 ≤ β) :
    ((List.finRange n).map (fun j => u j - pruned A b u g β τ j)).sum ≤
      ((List.finRange m).map (excess A b u)).sum + (n : Rat) * β +
        2 * ((highColumns u).length : Rat) + 2 * ((interiorLargeGradient u g β τ).length : Rat) := by
  let scaleLoss (j : Fin n) := u j - FeasibleScaling.scaled A b u j
  let high (j : Fin n) : Rat := if 3 / 2 < u j then 2 else 0
  let grad (j : Fin n) : Rat :=
    if β ≤ u j ∧ u j ≤ 3 / 2 ∧ (g j < -τ ∨ τ < g j) then 2 else 0
  have hterm (j : Fin n) : u j - pruned A b u g β τ j ≤
      ((scaleLoss j + β) + high j) + grad j := by
    have h := pruning_pointwise A b u g β τ hu hβ j
    dsimp only [scaleLoss, high, grad]
    grind
  have h := Rational.sum_le_sum (xs := List.finRange n) (fun j _ => hterm j)
  have hhigh : ((List.finRange n).map high).sum = 2 * ((highColumns u).length : Rat) :=
    sum_two_indicator _ _
  have hgrad : ((List.finRange n).map grad).sum = 2 * ((interiorLargeGradient u g β τ).length : Rat) :=
    sum_two_indicator _ _
  rw [Rational.sum_add, Rational.sum_add, Rational.sum_add, Rational.sum_const,
    List.length_finRange, hhigh, hgrad] at h
  have hs := FeasibleScaling.sum_scaling_loss_le A b u hb (fun j => (hu j).1)
  exact Rat.le_trans h (Rational.add_le_add (Rational.add_le_add
    (Rational.add_le_add hs Rat.le_refl) Rat.le_refl) Rat.le_refl)

/-- The loss at an iterate is bounded by row excess, the low cutoff,
and the squared displacement from that iterate to the next one. -/
theorem pruning_loss_le_motion (A : Matrix m n) (b : Vec m) (u g : Vec n)
    (row : Fin n → Fin m) {M : Nat}
    (hrow : ∀ j, A (row j) j = true ∧ b (row j) = 1 ∧
      (nonzeroColumns A (row j)).length ≤ M)
    (hb : ∀ i, 0 < b i) (hu : Cube u) {H β τ γ : Rat}
    (hH : 0 < H) (hγ : 0 < γ) (hβ : γ ≤ β) (hhalf : γ ≤ 1 / 2) (htau : γ ≤ τ / H) :
    ((List.finRange n).map (fun j => u j - pruned A b u g β τ j)).sum ≤
      (1 + 4 * (M : Rat)) * ((List.finRange m).map (excess A b u)).sum +
        (n : Rat) * β + 2 * (sqNorm (sub (step g u H) u) / (γ * γ)) := by
  have hLoss := pruning_loss_le_counts A b u g β τ hb hu (Rat.le_trans (Rat.le_of_lt hγ) hβ)
  have hHeight := highColumn_count_le A b u row hrow (fun j => (hu j).1)
  have hGrad : ((interiorLargeGradient u g β τ).length : Rat) ≤
      sqNorm (sub (step g u H) u) / (γ * γ) :=
    Pruning.count_large_gradient_le u g hH hγ hβ hhalf htau
  have h2 := Rat.mul_le_mul_of_nonneg_left hHeight (by decide : (0 : Rat) ≤ 2)
  have h3 := Rat.mul_le_mul_of_nonneg_left hGrad (by decide : (0 : Rat) ≤ 2)
  exact Rat.le_trans hLoss (by grind)

private theorem le_of_sq_le_of_target_nonneg {x y : Rat} (hy : 0 ≤ y)
    (h : x * x ≤ y * y) : x ≤ y := by
  apply Rat.not_lt.mp
  intro hlt
  have hx := Rational.lt_of_le_of_lt hy hlt
  have h₀ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hy
  have h₁ := Rat.mul_lt_mul_of_pos_right hlt hx
  exact (Rat.not_lt.mpr h) (Rational.lt_of_le_of_lt h₀ h₁)

/-- An arbitrarily small positive rational majorant can be achieved
by increasing the penalty, with no extra requirement on the matrix. -/
theorem exists_penalty_for_excess_majorant (W χ : Rat) (dc : Nat)
    (hW : 0 ≤ W) (hχ : 0 < χ) :
    ∃ Λ : Rat, 1 ≤ Λ ∧ 4 * W * (dc : Rat) / Λ ≤ χ * χ := by
  let a := 4 * W * (dc : Rat)
  let q := χ * χ
  let Λ := 1 + a / q
  have hq : 0 < q := Rat.mul_pos hχ hχ
  have ha : 0 ≤ a := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hW) Rat.natCast_nonneg
  have hΛ : 0 < Λ := Rational.one_add_pos (Rational.div_nonneg ha hq)
  refine ⟨Λ, ?_, (Rational.div_le_iff hΛ).mpr ?_⟩
  · have h := Rational.div_nonneg ha hq
    dsimp only [Λ]
    grind
  · have hcancel : a / q * q = a := Rat.div_mul_cancel (Rat.ne_of_gt hq)
    change a ≤ q * (1 + a / q)
    have hpos := Rat.le_of_lt hq
    grind

set_option maxHeartbeats 1000000 in
/-- Equation (3.5) with a nonnegative rational majorant chi for the
square root. The parameters dr and dc are the row and column
incidence bounds, respectively. Each column is assigned to one
vertex row of capacity one, whose width is separately bounded by M.
The matrix has n columns, denoted N in the manuscript. -/
theorem average_pruning_loss_le (A : Matrix m n) (b : Vec m) (w x₀ : Vec n)
    (row : Fin n → Fin m) {M dr dc : Nat}
    (hrow : ∀ j, A (row j) j = true ∧ b (row j) = 1 ∧
      (nonzeroColumns A (row j)).length ≤ M)
    (hr : ∀ i, (nonzeroColumns A i).length ≤ dr)
    (hc : ∀ j, (nonzeroRows A j).length ≤ dc)
    (hrows : m ≤ dc * n)
    (hb : ∀ i, 0 < b i) (hx : ∀ j, 0 ≤ x₀ j ∧ x₀ j ≤ 1)
    (hfeasible : ∀ i, apply A x₀ i ≤ b i)
    {Λ W χ β τ γ : Rat} (hΛ : 0 < Λ) (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W)
    (hχ : 0 ≤ χ) (hχsq : 4 * W * (dc : Rat) / Λ ≤ χ * χ)
    (hH : 0 < smoothness Λ dr dc)
    (hγ : 0 < γ) (hβ : γ ≤ β) (hhalf : γ ≤ 1 / 2)
    (htau : γ ≤ τ / smoothness Λ dr dc)
    {T : Nat} (hT : 0 < T) :
    let H := smoothness Λ dr dc
    let u := iterate A b w Λ H
    let y := fun s => pruned A b (u s) (gradient A b w Λ (u s)) β τ
    ((List.range' T T).map (fun s => ((List.finRange n).map (fun j => u s j - y s j)).sum)).sum / (T : Rat)
      ≤ (n : Rat) * ((1 + 4 * (M : Rat)) * χ + β + 8 * W / (H * (T : Rat) * (γ * γ))) := by
  let H := smoothness Λ dr dc
  let u := iterate A b w Λ H
  let g := fun s => gradient A b w Λ (u s)
  let y := fun s => pruned A b (u s) (g s) β τ
  let loss := fun s => ((List.finRange n).map (fun j => u s j - y s j)).sum
  let motion := fun s => sqNorm (sub (u (s + 1)) (u s))
  let E := fun s => ((List.finRange m).map (excess A b (u s))).sum
  let c := (1 + 4 * (M : Rat)) * ((n : Rat) * χ) + (n : Rat) * β
  let d := 2 / (γ * γ)
  let times := List.range' T T
  have hTpos : (0 : Rat) < (T : Rat) := Rat.natCast_pos.mpr hT
  have hiter (s : Nat) (hs : T ≤ s) :=
    incidence_iterate_estimates A b w x₀ (Rat.le_of_lt hΛ) hW hw hH hr hc
      (fun i => Rat.le_of_lt (hb i)) hfeasible hx hT hs
  have hMotion : (times.map motion).sum / (T : Rat) ≤ 4 * W * (n : Rat) / (H * (T : Rat)) :=
    (hiter T (Nat.le_refl T)).2.2
  have hExcess (s : Nat) (hs : T ≤ s) : E s ≤ (n : Rat) * χ := by
    have hu : Cube (u s) := iterate_in_cube A b w Λ H s
    have hSq : E s * E s ≤ ((n : Rat) * (n : Rat)) * (4 * W * (dc : Rat) / Λ) :=
      Pruning.excess_total_square_le A b w (u s) hΛ hW hw hu (hiter s hs).2.1 hrows
    have hBound := Rat.mul_le_mul_of_nonneg_left hχsq (Rational.square_nonneg (n : Rat))
    apply le_of_sq_le_of_target_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hχ)
    exact Rat.le_trans hSq (Rat.le_trans hBound (by grind))
  have hEach (s : Nat) (hs : s ∈ times) : loss s ≤ c + motion s * d := by
    have hstart : T ≤ s := (List.mem_range'_1.mp hs).1
    have hu : Cube (u s) := iterate_in_cube A b w Λ H s
    have hloss : loss s ≤ (1 + 4 * (M : Rat)) * E s + (n : Rat) * β +
        2 * (motion s / (γ * γ)) :=
      pruning_loss_le_motion A b (u s) (g s) row hrow hb hu hH hγ hβ hhalf htau
    have hmono : (1 + 4 * (M : Rat)) * E s ≤
        (1 + 4 * (M : Rat)) * ((n : Rat) * χ) :=
      Rat.mul_le_mul_of_nonneg_left (hExcess s hstart)
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
    apply Rat.le_trans hloss
    have hmul : 2 * (motion s / (γ * γ)) = motion s * d := by
      dsimp only [d]
      simp only [Rat.div_def]
      grind
    rw [hmul]
    dsimp only [c]
    grind
  have hSum := Rational.sum_le_sum hEach
  have hLen : times.length = T := List.length_range'
  rw [Rational.sum_add, Rational.sum_const, Rational.sum_mul, hLen] at hSum
  have hAvg := Rational.div_mono hSum hTpos
  have hRewrite : ((T : Rat) * c + (times.map motion).sum * d) / (T : Rat) =
      c + ((times.map motion).sum / (T : Rat)) * d := by
    have hCancel := Rat.mul_inv_cancel (T : Rat) (Rat.ne_of_gt hTpos)
    simp only [Rat.div_def]
    grind
  rw [hRewrite] at hAvg
  have hd : 0 ≤ d := Rational.div_nonneg (by decide) (Rat.mul_pos hγ hγ)
  refine Rat.le_trans hAvg (Rat.le_trans
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right hMotion hd)) ?_)
  change c + (4 * W * (n : Rat) / (H * (T : Rat))) * d ≤
    (n : Rat) * ((1 + 4 * (M : Rat)) * χ + β + 8 * W / (H * (T : Rat) * (γ * γ)))
  dsimp only [c, d]
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind

end AlonKim.PruningLoss
