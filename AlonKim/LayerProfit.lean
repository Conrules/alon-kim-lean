import AlonKim.LayerMatrix
import AlonKim.LocalSelection.FiniteProbability

namespace AlonKim.LayerProfit

/-! Layer averaging and the bounded-profit estimate at the end of Section 3.2. -/

open LayerMatrix (Column columns)
open LocalSelection

def weightedProfit {n L : Nat} (profit mass : Column n L → Rat) : Rat :=
  ratSum (columns n L) (fun c => profit c * mass c)

def profitInLayer {n L : Nat} (profit : Fin n → Rat)
    (mass : Column n L → Rat) (layer : Fin L) : Rat :=
  ratSum (List.finRange n) (fun a => profit a * mass (a, layer))

def retainedWeight {n L : Nat} (y : Column n L → Rat) (keep : Column n L → Bool)
    (c : Column n L) : Rat :=
  if keep c then y c else 0

def pruningLoss {n L : Nat} (u y : Column n L → Rat) : Rat :=
  ratSum (columns n L) (fun c => u c - y c)

noncomputable def discardCount {n L : Nat} (y : Column n L → Rat) (keep : Column n L → Bool) : Nat :=
  countWhere (columns n L) (fun c => 0 < y c ∧ keep c = false)

/-- The weighted profit lost through pruning and then discarding positive columns. -/
theorem weightedProfit_le_retained_add_losses {n L : Nat} {W : Rat}
    (w u y : Column n L → Rat) (keep : Column n L → Bool)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ W)
    (hy : ∀ c, 0 ≤ y c ∧ y c ≤ 1 ∧ y c ≤ u c) :
    weightedProfit w u ≤ weightedProfit w (retainedWeight y keep) +
      W * (pruningLoss u y + (discardCount y keep : Rat)) := by
  classical
  let discarded (c : Column n L) := 0 < y c ∧ keep c = false
  let indicator (c : Column n L) : Rat := @ite Rat (discarded c) (Classical.propDecidable _) 1 0
  have hterm (c : Column n L) :
      w c * u c ≤ w c * retainedWeight y keep c + W * ((u c - y c) + indicator c) := by
    obtain ⟨hw₀, hwW⟩ := hw c
    obtain ⟨hy₀, hy₁, hyu⟩ := hy c
    have hscale := Rat.mul_le_mul_of_nonneg_right hwW (show 0 ≤ u c - y c by grind)
    have hcut : w c * y c ≤ w c * retainedWeight y keep c + W * indicator c := by
      cases hk : keep c with
      | true => simp [retainedWeight, hk, indicator, discarded, Rat.mul_zero, Rat.add_zero]
      | false =>
        by_cases hpos : 0 < y c
        · have hbound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy₁ hw₀)
            (show w c * 1 ≤ W by simpa only [Rat.mul_one] using hwW)
          simpa [retainedWeight, hk, indicator, discarded, hpos, Rat.mul_zero,
            Rat.zero_add, Rat.mul_one] using hbound
        · have hzero : y c = 0 := by grind
          simp [retainedWeight, hk, indicator, discarded, hzero, Rat.mul_zero, Rat.zero_add]
    grind
  have hs : weightedProfit w u ≤
      ratSum (columns n L) (fun c =>
        w c * retainedWeight y keep c + W * ((u c - y c) + indicator c)) :=
    ratSum_mono (fun c _ => hterm c)
  rw [ratSum_add, ratSum_mul_left, ratSum_add] at hs
  have hCount : ratSum (columns n L) indicator = (discardCount y keep : Rat) := by
    unfold indicator
    rw [ratSum_indicator, Rat.mul_one]
    rfl
  rw [hCount] at hs
  exact hs

/-- A surviving coordinate has marginal `y/C'`; undo the multiplicative
profit perturbation when expressing its contribution in the original profits. -/
theorem perturbedProfit_le_marginalProfit {n L : Nat} {C' μ : Rat}
    (hC' : 0 < C') (z : Fin n → Rat) (w y marg : Column n L → Rat)
    (keep : Column n L → Bool)
    (hy : ∀ c, 0 ≤ y c) (hw : ∀ c, w c ≤ (1 + μ) * z c.1)
    (hmarg : ∀ c, marg c = retainedWeight y keep c / C') :
    weightedProfit w (retainedWeight y keep) ≤
      C' * (1 + μ) * weightedProfit (fun c => z c.1) marg := by
  unfold weightedProfit
  rw [← ratSum_mul_left]
  apply ratSum_mono
  intro c _
  have hret : 0 ≤ retainedWeight y keep c := by
    unfold retainedWeight
    split <;> simp [hy c]
  have h := Rat.mul_le_mul_of_nonneg_right (hw c) hret
  have heq : marg c * C' = retainedWeight y keep c := by
    rw [hmarg c, Rat.div_mul_cancel (Rat.ne_of_gt hC')]
  calc
    _ ≤ (1 + μ) * z c.1 * retainedWeight y keep c := h
    _ = _ := by
      rw [← heq]
      let A := 1 + μ
      let Z := z c.1
      let M := marg c
      change (A * Z) * (M * C') = (C' * A) * (Z * M)
      calc
        _ = ((A * Z) * M) * C' := (Rat.mul_assoc _ _ _).symm
        _ = C' * ((A * Z) * M) := Rat.mul_comm _ _
        _ = _ := by rw [Rat.mul_assoc A Z M, ← Rat.mul_assoc C' A (Z * M)]

theorem weightedProfit_by_layers {n L : Nat}
    (z : Fin n → Rat) (mass : Column n L → Rat) :
    weightedProfit (fun c => z c.1) mass =
      ratSum (List.finRange L) (fun j => profitInLayer z mass j) := by
  unfold weightedProfit columns profitInLayer
  rw [ratSum_flatMap]
  simp only [ratSum_map]
  exact ratSum_swap _ _ _

/-- A change of outcome labels preserving all masses and their multiplicities. -/
structure PreservesLaw {Ω : Type} (law : FiniteLaw Ω) (swap : Ω → Ω) : Prop where
  permutation : (law.outcomes.map swap).Perm law.outcomes
  mass : ∀ o ∈ law.outcomes, law.mass (swap o) = law.mass o

theorem expectation_eq_of_preservesLaw {Ω : Type} (law : FiniteLaw Ω)
    {swap : Ω → Ω} (h : PreservesLaw law swap) (f : Ω → Rat) :
    law.expectation (fun o => f (swap o)) = law.expectation f := by
  unfold FiniteLaw.expectation
  calc
    _ = ratSum law.outcomes (fun o => law.mass (swap o) * f (swap o)) := by
      apply ratSum_congr
      intro o ho
      rw [h.mass o ho]
    _ = ratSum (law.outcomes.map swap) (fun o => law.mass o * f o) := by
      rw [ratSum_map]
      rfl
    _ = _ := Rational.sum_perm h.permutation _

def LayerExchangeable {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    (marg : Ω → Column n L → Rat) : Prop :=
  ∀ a : Fin n, ∀ j k : Fin L,
    law.expectation (fun o => marg o (a, j)) = law.expectation (fun o => marg o (a, k))

theorem layerExchangeable_of_permutations {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    (marg : Ω → Column n L → Rat)
    (h : ∀ j k : Fin L, ∃ swap : Ω → Ω, PreservesLaw law swap ∧
      ∀ o ∈ law.outcomes, ∀ a : Fin n, marg (swap o) (a, k) = marg o (a, j)) :
    LayerExchangeable law marg := by
  intro a j k
  obtain ⟨swap, hs, hm⟩ := h j k
  calc
    _ = law.expectation (fun o => marg (swap o) (a, k)) := by
      unfold FiniteLaw.expectation
      apply ratSum_congr
      intro o ho
      change law.mass o * marg o (a, j) = law.mass o * marg (swap o) (a, k)
      rw [hm o ho a]
    _ = _ := expectation_eq_of_preservesLaw law hs (fun o => marg o (a, k))

theorem expectation_profitInLayer {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    (z : Fin n → Rat) (marg : Ω → Column n L → Rat) (j : Fin L) :
    law.expectation (fun o => profitInLayer z (marg o) j) =
      ratSum (List.finRange n) (fun a => z a * law.expectation (fun o => marg o (a, j))) := by
  unfold profitInLayer
  rw [law.expectation_sum]
  apply ratSum_congr
  intro a _
  exact law.expectation_const_mul _ _

/-- Under exchangeability the expected profit in any fixed layer equals
the expected total profit divided by the number of layers. -/
theorem expected_layerProfit_eq_average {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    (z : Fin n → Rat) (marg : Ω → Column n L → Rat)
    (hSym : LayerExchangeable law marg) (j : Fin L) :
    law.expectation (fun o => profitInLayer z (marg o) j) =
      law.expectation (fun o => weightedProfit (fun c => z c.1) (marg o)) / (L : Rat) := by
  have hsum : law.expectation (fun o => weightedProfit (fun c => z c.1) (marg o)) =
      ratSum (List.finRange L) (fun k => law.expectation (fun o => profitInLayer z (marg o) k)) := by
    rw [show (fun o => weightedProfit (fun c => z c.1) (marg o)) =
      (fun o => ratSum (List.finRange L) (fun k => profitInLayer z (marg o) k))
        from funext (fun o => weightedProfit_by_layers z (marg o)), law.expectation_sum]
  rw [hsum]
  have heq : ratSum (List.finRange L) (fun k => law.expectation (fun o => profitInLayer z (marg o) k)) =
      ratSum (List.finRange L) (fun _ => law.expectation (fun o => profitInLayer z (marg o) j)) := by
    apply ratSum_congr
    intro k _
    rw [expectation_profitInLayer, expectation_profitInLayer]
    apply ratSum_congr
    intro a _
    rw [hSym a k j]
  have hL : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hL' : 0 < (L : Rat) := by exact_mod_cast hL
  rw [heq, ratSum_const, List.length_finRange, Rat.mul_comm (L : Rat),
    Rat.mul_div_cancel (Rat.ne_of_gt hL')]

/-- The member-row inequality and exchangeability give the marginal bound
for every fixed output layer. -/
theorem expected_marginal_in_layer_le {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    {C' : Rat} (hC' : 0 < C') (y marg : Ω → Column n L → Rat)
    (keep : Ω → Column n L → Bool) (h : Fin n → Rat) (hSym : LayerExchangeable law marg)
    (hy : ∀ o ∈ law.outcomes, ∀ c, 0 ≤ y o c)
    (hrow : ∀ o ∈ law.outcomes, ∀ a, ratSum (List.finRange L) (fun j => y o (a, j)) ≤
      (L : Rat) * h a)
    (hmarg : ∀ o ∈ law.outcomes, ∀ c, marg o c = retainedWeight (y o) (keep o) c / C')
    (a : Fin n) (j : Fin L) :
    law.expectation (fun o => marg o (a, j)) ≤ h a / C' := by
  have hL : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hL' : 0 < (L : Rat) := by exact_mod_cast hL
  have hbound (o : Ω) (ho : o ∈ law.outcomes) :
      ratSum (List.finRange L) (fun k => marg o (a, k)) ≤ (L : Rat) * (h a / C') := by
    have hterm : ∀ k ∈ List.finRange L, marg o (a, k) ≤ y o (a, k) / C' := by
      intro k _
      rw [hmarg o ho]
      apply Rational.div_mono _ hC'
      unfold retainedWeight
      split <;> simp [hy o ho]
    have hsum := ratSum_mono hterm
    unfold ratSum at hsum
    rw [Rational.sum_div] at hsum
    apply Rat.le_trans hsum
    have hm := Rational.div_mono (hrow o ho a) hC'
    unfold ratSum at hm
    simpa only [Rat.div_def, Rat.mul_assoc] using hm
  have hexp := law.expectation_mono hbound
  rw [law.expectation_sum, law.expectation_const] at hexp
  have hconst : ratSum (List.finRange L) (fun k => law.expectation (fun o => marg o (a, k))) =
      ratSum (List.finRange L) (fun _ => law.expectation (fun o => marg o (a, j))) :=
    ratSum_congr (fun k _ => hSym a k j)
  rw [hconst, ratSum_const, List.length_finRange] at hexp
  exact Rat.le_of_mul_le_mul_left hexp hL'

/-- Apply the two expected loss bounds to the expected total matching profit. -/
theorem expected_totalProfit_lower {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    {C' μ W : Rat} (hC' : 0 < C') (hμ : 0 ≤ μ) (hW : 0 ≤ W)
    (z : Fin n → Rat) (w u y marg : Ω → Column n L → Rat)
    (keep : Ω → Column n L → Bool)
    (hw : ∀ o ∈ law.outcomes, ∀ c, 0 ≤ w o c ∧ w o c ≤ W ∧ w o c ≤ (1 + μ) * z c.1)
    (hy : ∀ o ∈ law.outcomes, ∀ c, 0 ≤ y o c ∧ y o c ≤ 1 ∧ y o c ≤ u o c)
    (hmarg : ∀ o ∈ law.outcomes, ∀ c, marg o c = retainedWeight (y o) (keep o) c / C')
    (S_h gradLoss E₁ E₂ : Rat)
    (hgrad : (L : Rat) * S_h - gradLoss * ((L : Rat) * (n : Rat)) ≤
      law.expectation (fun o => weightedProfit (w o) (u o)))
    (hE₁ : law.expectation (fun o => pruningLoss (u o) (y o)) ≤
      ((L : Rat) * (n : Rat)) * E₁)
    (hE₂ : law.expectation (fun o => (discardCount (y o) (keep o) : Rat)) ≤
      ((L : Rat) * (n : Rat)) * E₂) :
    ((L : Rat) * S_h - ((L : Rat) * (n : Rat)) * (gradLoss + W * (E₁ + E₂))) /
      (C' * (1 + μ)) ≤ law.expectation (fun o => weightedProfit (fun c => z c.1) (marg o)) := by
  let N : Rat := (L : Rat) * (n : Rat)
  let D : Rat := C' * (1 + μ)
  let output (o : Ω) := weightedProfit (fun c => z c.1) (marg o)
  let retained (o : Ω) := weightedProfit (w o) (retainedWeight (y o) (keep o))
  have hD : 0 < D := Rat.mul_pos hC' (Rational.one_add_pos hμ)
  have hPruned (o : Ω) (ho : o ∈ law.outcomes) :
      weightedProfit (w o) (u o) ≤ retained o +
        W * (pruningLoss (u o) (y o) + (discardCount (y o) (keep o) : Rat)) :=
    weightedProfit_le_retained_add_losses (w o) (u o) (y o) (keep o)
      (fun c => ⟨(hw o ho c).1, (hw o ho c).2.1⟩) (hy o ho)
  have hconvert (o : Ω) (ho : o ∈ law.outcomes) : retained o ≤ D * output o :=
    perturbedProfit_le_marginalProfit hC' z (w o) (y o) (marg o) (keep o)
      (fun c => (hy o ho c).1) (fun c => (hw o ho c).2.2) (hmarg o ho)
  have hP := law.expectation_mono hPruned
  rw [law.expectation_add, law.expectation_const_mul, law.expectation_add] at hP
  have hR := law.expectation_mono hconvert
  rw [law.expectation_const_mul] at hR
  have hbound := Rat.mul_le_mul_of_nonneg_left (Rational.add_le_add hE₁ hE₂) hW
  have h1 := Rat.le_trans hgrad (Rat.le_trans hP (Rational.add_le_add hR hbound))
  change (L : Rat) * S_h - gradLoss * N ≤
    D * law.expectation output + W * (N * E₁ + N * E₂) at h1
  apply (Rational.div_le_iff hD).mpr
  change (L : Rat) * S_h - N * (gradLoss + W * (E₁ + E₂)) ≤ law.expectation output * D
  have heq : (L : Rat) * S_h - N * (gradLoss + W * (E₁ + E₂)) =
      ((L : Rat) * S_h - gradLoss * N) - W * (N * E₁ + N * E₂) := by grind
  rw [heq, Rat.mul_comm (law.expectation output) D]
  exact Rat.le_add_iff_sub_le.mp h1

/-- Equation (3.10) for a fixed layer, using the expected pruning and
discard bounds from the preceding steps of the proof. -/
theorem expected_layerProfit_lower {Ω : Type} {n L : Nat} (law : FiniteLaw Ω)
    {C' μ W : Rat} (hC' : 0 < C') (hμ : 0 ≤ μ) (hW : 0 ≤ W)
    (z : Fin n → Rat) (w u y marg : Ω → Column n L → Rat)
    (keep : Ω → Column n L → Bool)
    (hw : ∀ o ∈ law.outcomes, ∀ c, 0 ≤ w o c ∧ w o c ≤ W ∧ w o c ≤ (1 + μ) * z c.1)
    (hy : ∀ o ∈ law.outcomes, ∀ c, 0 ≤ y o c ∧ y o c ≤ 1 ∧ y o c ≤ u o c)
    (hmarg : ∀ o ∈ law.outcomes, ∀ c, marg o c = retainedWeight (y o) (keep o) c / C')
    (hSym : LayerExchangeable law marg) (j : Fin L)
    (S_h H : Rat) (T : Nat) (E₁ E₂ : Rat)
    (hgrad : (L : Rat) * S_h - (H / (2 * (T : Rat))) * ((L : Rat) * (n : Rat)) ≤
      law.expectation (fun o => weightedProfit (w o) (u o)))
    (hE₁ : law.expectation (fun o => pruningLoss (u o) (y o)) ≤ ((L : Rat) * (n : Rat)) * E₁)
    (hE₂ : law.expectation (fun o => (discardCount (y o) (keep o) : Rat)) ≤ ((L : Rat) * (n : Rat)) * E₂) :
    (S_h - (n : Rat) * (H / (2 * (T : Rat)) + W * (E₁ + E₂))) / (C' * (1 + μ)) ≤
      law.expectation (fun o => profitInLayer z (marg o) j) := by
  rw [expected_layerProfit_eq_average law z marg hSym j]
  have hLp : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hL' : 0 < (L : Rat) := by exact_mod_cast hLp
  apply (Rational.le_div_iff hL').mpr
  let G : Rat := H / (2 * (T : Rat)) + W * (E₁ + E₂)
  let D : Rat := C' * (1 + μ)
  change (S_h - (n : Rat) * G) / D * (L : Rat) ≤ _
  have heq : (S_h - (n : Rat) * G) / D * (L : Rat) =
      ((L : Rat) * S_h - ((L : Rat) * (n : Rat)) * G) / D := by
    simp only [Rat.div_def]
    grind
  rw [heq]
  exact expected_totalProfit_lower law hC' hμ hW z w u y marg keep hw hy hmarg
    S_h (H / (2 * (T : Rat))) E₁ E₂ hgrad hE₁ hE₂

/-- A positive perturbation width with the multiplicative slack needed at
the end of the bounded-profit argument. -/
theorem exists_small_perturbation {C σ : Rat} (hC : 1 ≤ C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ μ : Rat, 0 < μ ∧ 1 - σ / 3 < C / ((C + μ) * (1 + μ)) := by
  let μ := σ / 12
  have hC0 : 0 < C := by grind
  have hμ : 0 < μ := (Rat.lt_div_iff (by decide : (0 : Rat) < 12)).mpr (by
    simpa only [Rat.zero_mul] using hσ)
  have hμ₁ : μ ≤ 1 := (Rational.div_le_iff (by decide : (0 : Rat) < 12)).mpr (by grind)
  have hμEq : μ * 12 = σ := Rat.div_mul_cancel (by decide)
  have hAdd : 0 < 1 + μ := Rational.one_add_pos (Rat.le_of_lt hμ)
  have hD : 0 < (C + μ) * (1 + μ) := Rat.mul_pos (by grind) hAdd
  have hCμ : C + μ ≤ C * (1 + μ) := by
    have h := Rat.mul_le_mul_of_nonneg_right hC (Rat.le_of_lt hμ)
    rw [Rat.one_mul] at h
    grind
  have hμSq : μ * μ ≤ μ := by
    have h := Rat.mul_le_mul_of_nonneg_right hμ₁ (Rat.le_of_lt hμ)
    exact Rat.le_trans h (by rw [Rat.one_mul]; exact Rat.le_refl)
  have hSq : (1 + μ) * (1 + μ) ≤ 1 + σ / 4 := by grind
  have hDle : (C + μ) * (1 + μ) ≤ C * (1 + σ / 4) := by
    calc
      _ ≤ (C * (1 + μ)) * (1 + μ) := Rat.mul_le_mul_of_nonneg_right hCμ (Rat.le_of_lt hAdd)
      _ = C * ((1 + μ) * (1 + μ)) := Rat.mul_assoc _ _ _
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left hSq (Rat.le_of_lt hC0)
  let β := 1 - σ / 3
  have hβ : 0 ≤ β := by grind
  have hProduct : β * (1 + σ / 4) < 1 := by
    have hσSq := Rat.mul_nonneg (Rat.le_of_lt hσ) (Rat.le_of_lt hσ)
    have hEq : β * (1 + σ / 4) = 1 - σ / 12 - (σ * σ) / 12 := by grind
    have hterm : 0 ≤ (σ * σ) / 12 :=
      Rational.div_nonneg hσSq (by decide)
    rw [hEq]
    grind
  refine ⟨μ, hμ, (Rat.lt_div_iff hD).mpr ?_⟩
  change β * ((C + μ) * (1 + μ)) < C
  have hle := Rat.mul_le_mul_of_nonneg_left hDle hβ
  have hlt := Rat.mul_lt_mul_of_pos_left hProduct hC0
  rw [Rat.mul_one] at hlt
  have heq : β * (C * (1 + σ / 4)) = C * (β * (1 + σ / 4)) := by grind
  rw [heq] at hle
  exact Rational.lt_of_le_of_lt hle hlt

/-- The loss budget and the coefficient slack imply the stated
`(1−σ) S_h/C` lower bound. -/
theorem profit_lower_of_loss_budget {C D σ S_h n M loss : Rat}
    (hC : 0 < C) (hD : 0 < D) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hS : 0 ≤ S_h) (hn : 0 ≤ n) (hM : 0 < M)
    (hsize : n ≤ M * S_h) (hbudget : loss ≤ (2 * σ / 3) / M)
    (hslack : 1 - σ / 3 ≤ C / D) :
    (1 - σ) * S_h / C ≤ (S_h - n * loss) / D := by
  let δ := 2 * σ / 3
  let κ := 1 - δ
  let β := 1 - σ / 3
  have hδ : 0 ≤ δ := by grind
  have hκ : 0 ≤ κ := by grind
  have hβ : β * D ≤ C := (Rational.le_div_iff hD).mp hslack
  have hRatio : (δ / M) * M = δ := Rat.div_mul_cancel (Rat.ne_of_gt hM)
  have hLoss : n * loss ≤ δ * S_h := by
    calc
      _ ≤ n * (δ / M) := Rat.mul_le_mul_of_nonneg_left hbudget hn
      _ ≤ (M * S_h) * (δ / M) :=
        Rat.mul_le_mul_of_nonneg_right hsize (Rational.div_nonneg hδ hM)
      _ = δ * S_h := by
        rw [Rat.mul_comm (M * S_h), ← Rat.mul_assoc, hRatio]
  have hRemain : κ * S_h ≤ S_h - n * loss := by grind
  have hCoeff : 1 - σ ≤ κ * β := by
    have hsq : 0 ≤ σ * σ := Rat.mul_nonneg hσ hσ
    have hnonneg : 0 ≤ (2 : Rat) / 9 * (σ * σ) :=
      Rat.mul_nonneg (Rational.div_nonneg (by decide) (by decide)) hsq
    have heq : κ * β = (1 - σ) + (2 / 9 : Rat) * (σ * σ) := by grind
    rw [heq]
    grind
  have h1 : (1 - σ) * S_h * D ≤ κ * β * S_h * D :=
    Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right hCoeff hS) (Rat.le_of_lt hD)
  have h2 : κ * β * S_h * D ≤ κ * S_h * C := by
    have h := Rat.mul_le_mul_of_nonneg_left hβ (Rat.mul_nonneg hκ hS)
    have heq : κ * β * S_h * D = (κ * S_h) * (β * D) := by grind
    rw [heq]
    exact h
  have h3 : κ * S_h * C ≤ (S_h - n * loss) * C :=
    Rat.mul_le_mul_of_nonneg_right hRemain (Rat.le_of_lt hC)
  apply (Rational.le_div_iff hD).mpr
  apply Rat.le_of_mul_le_mul_right _ hC
  rw [Rat.mul_assoc ((1 - σ) * S_h / C), Rat.mul_comm D C,
    ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hC)]
  exact Rat.le_trans h1 (Rat.le_trans h2 h3)

end AlonKim.LayerProfit
