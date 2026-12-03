import AlonKimAnalysis.NibbleProcess

/-! Uniform survival estimates through any fixed number of nibble rounds. -/

open MeasureTheory Set
open scoped unitInterval Nat

namespace AlonKim.Analysis.Nibble

noncomputable section

def decay (θ : ℝ) : ℝ := Real.exp (-θ)

def idealSurvival (θ : ℝ) (t : Nat) : ℝ := decay θ ^ t

def loadFactor (k : Nat) (θ : ℝ) (t : Nat) : ℝ := idealSurvival θ t ^ (k - 1)

def scaledRate (k : Nat) (θ : ℝ) (t : Nat) : ℝ := θ / loadFactor k θ t

/-- Truncate the formula to the unit interval for small input degrees.
For the degree threshold used below the truncation is inactive. -/
def stageRate (k : Nat) (θ : ℝ) (D t : Nat) : unitInterval :=
  ⟨max 0 (min 1 (scaledRate k θ t / (D : ℝ))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem idealSurvival_pos (θ : ℝ) (t : Nat) : 0 < idealSurvival θ t :=
  pow_pos (Real.exp_pos _) _

theorem idealSurvival_le_one {θ : ℝ} (hθ : 0 ≤ θ) (t : Nat) : idealSurvival θ t ≤ 1 :=
  pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))

theorem loadFactor_pos (k : Nat) (θ : ℝ) (t : Nat) : 0 < loadFactor k θ t :=
  pow_pos (idealSurvival_pos θ t) _

theorem scaledRate_pos (k : Nat) {θ : ℝ} (hθ : 0 < θ) (t : Nat) :
    0 < scaledRate k θ t := div_pos hθ (loadFactor_pos k θ t)

theorem scaledRate_mul_factor (k : Nat) (θ : ℝ) (t : Nat) :
    scaledRate k θ t * loadFactor k θ t = θ :=
  div_mul_cancel₀ _ (loadFactor_pos k θ t).ne'

theorem scaledRate_mono (k : Nat) {θ : ℝ} (hθ : 0 ≤ θ) :
    Monotone (scaledRate k θ) := by
  intro i j hij
  apply div_le_div_of_nonneg_left hθ (loadFactor_pos k θ j)
  unfold loadFactor idealSurvival
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_of_le_one (Real.exp_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)) hij) _

theorem stageRate_value (k : Nat) {θ : ℝ} (hθ : 0 < θ) {D t : Nat}
    (hD : 0 < (D : ℝ)) (h : scaledRate k θ t ≤ D) :
    (stageRate k θ D t : ℝ) = scaledRate k θ t / (D : ℝ) := by
  change max 0 (min 1 _) = _
  rw [min_eq_right ((div_le_one hD).mpr h),
    max_eq_right (div_nonneg (scaledRate_pos k hθ t).le hD.le)]

theorem stageRate_scaled (k : Nat) {θ : ℝ} (hθ : 0 < θ) {D t : Nat}
    (hD : 0 < (D : ℝ)) (h : scaledRate k θ t ≤ D) :
    (stageRate k θ D t : ℝ) * (D : ℝ) = scaledRate k θ t := by
  rw [stageRate_value k hθ hD h, div_mul_cancel₀ _ hD.ne']

private theorem initialVertices_eq_all {n : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) {D : Nat} (hD : 0 < D) (hReg : ∀ v, H.degree v = D) (v : V) :
    v ∈ initialVertices H := by
  have hc : 0 < (allIncident H v).card := by rwa [allIncident_card, hReg]
  obtain ⟨e, he⟩ := Finset.card_pos.mp hc
  exact vertices_subset_initial H e ((mem_allIncident _ _ _).mp he)

private theorem budget_mul_div {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) :
    b * (ε / (1 + b)) ≤ ε := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < 1 + b)).mpr
  nlinarith

/-- For every fixed number of rounds, every bounded-size set of vertices
has probability of survival uniformly close to the independent ideal. -/
theorem exists_uniform_survival (k : Nat) (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (T : Nat) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ D₀ : Nat, 0 < D₀ ∧
      ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
        D₀ ≤ D → H.Uniform k → (∀ v, H.degree v = D) →
        CodegreeLE H (ξ * (D : ℝ)) → ∀ t ≤ T,
        NearSurvival (historyLaw n (stageRate k θ D) t) (available H t) (2 * k - 1)
          (idealSurvival θ t) ε := by
  induction T generalizing ε with
  | zero =>
    refine ⟨1, one_pos, 1, Nat.one_pos, ?_⟩
    intro n V inst H D hD hUni hReg hCo t ht
    have ht' : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    intro S _
    have hAll : {w : History n 0 | S ⊆ available H 0 w} = Set.univ := by
      ext w
      refine ⟨fun _ => Set.mem_univ w, ?_⟩
      intro _ v _
      exact initialVertices_eq_all H hD hReg v
    unfold survival
    rw [hAll, probReal_univ]
    simpa [idealSurvival] using hε.le
  | succ T ih =>
    let s := 2 * k - 1
    let b := scaledRate k θ T
    let τ := (ε / 8) / (1 + b * (s : ℝ))
    let δ := min (ε / 4) (τ ^ 2 / 18)
    let η := min (τ ^ 2 / (4 * (k : ℝ))) ((ε / 4) / (1 + b * (s : ℝ) ^ 2))
    have hb : 0 < b := scaledRate_pos k hθ T
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hτ : 0 < τ := by unfold τ; positivity
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨ξ₁, hξ₁, D₁, hD₁, hPrev⟩ := ih hδ
    let ξ := min ξ₁ η
    have hξ : 0 < ξ := lt_min hξ₁ hη
    let needed := max b (8 * (s : ℝ) * b ^ 2 / ε)
    let D₀ := max D₁ ⌈needed⌉₊
    refine ⟨ξ, hξ, D₀, hD₁.trans_le (le_max_left _ _), ?_⟩
    intro n V inst H D hD hUni hReg hCo t ht
    have hPrevD : D₁ ≤ D := (le_max_left _ _).trans hD
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD₁.trans_le hPrevD
    have hCoPrev : CodegreeLE H (ξ₁ * (D : ℝ)) :=
      fun _ _ h => (hCo h).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hDpos.le)
    have hPast := hPrev H D hPrevD hUni hReg hCoPrev
    have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
    have hgrowth (j : Nat) (hj : j ≤ T) :
        NearSurvival (historyLaw n (stageRate k θ D) j) (available H j) s (idealSurvival θ j) ε :=
      fun S hS => (hPast j hj S hS).trans (by linarith)
    by_cases htT : t ≤ T
    · exact hgrowth t htT
    have htT' : t = T + 1 := by omega
    subst t
    have hNeed : needed ≤ (D : ℝ) :=
      (Nat.le_ceil needed).trans (by exact_mod_cast (le_max_right D₁ ⌈needed⌉₊).trans hD)
    have hbD : b ≤ (D : ℝ) := (le_max_left _ _).trans hNeed
    let p := stageRate k θ D T
    let q := idealSurvival θ T
    let a := loadFactor k θ T
    let μ := historyLaw n (stageRate k θ D) T
    let A := available H T
    let C := ⌊ξ * (D : ℝ)⌋₊
    have hC : H.CodegreeLE C := by
      intro u v huv
      exact (Nat.le_floor_iff (mul_nonneg hξ.le hDpos.le)).mpr (hCo huv)
    have hCdiv : (C : ℝ) / (D : ℝ) ≤ ξ :=
      (div_le_iff₀ hDpos).mpr (Nat.floor_le (mul_nonneg hξ.le hDpos.le))
    have hCbudget : 2 * (k : ℝ) * (C : ℝ) / (D : ℝ) ≤ τ ^ 2 / 2 := by
      have hC₁ : (C : ℝ) / (D : ℝ) ≤ τ ^ 2 / (4 * (k : ℝ)) :=
        hCdiv.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hBound := (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mp hC₁
      rw [mul_div_assoc]
      nlinarith
    have hδbudget : 9 * δ ≤ τ ^ 2 / 2 := by
      have hd : δ ≤ τ ^ 2 / 18 := min_le_right _ _
      linarith
    have hα (v : V) : (H.degree v : ℝ) / (D : ℝ) = 1 := by
      rw [hReg v, div_self hDpos.ne']
    have hdeg (v : V) : (H.degree v : ℝ) / (D : ℝ) ≤ 2 := by rw [hα]; norm_num
    have hpast : NearSurvival μ A s q δ := hPast T (le_refl _)
    have hAbs (v : V) : (∫ ω, |deviation A H (D : ℝ) a v ω| ∂μ) ≤ 2 * τ := by
      have h := normalized_degree_square_error μ A H hUni (by omega) hC
        hDpos (idealSurvival_pos θ T).le (idealSurvival_le_one hθ.le T) hδ.le hpast v
        (β := 0) (by rw [hα]; simp) (hdeg v)
      have hsq : (∫ ω, (deviation A H (D : ℝ) a v ω) ^ 2 ∂μ) ≤ τ ^ 2 := by
        apply h.trans
        nlinarith
      have h' := integral_abs_deviation μ A H hτ v hsq
      have heq : τ + τ ^ 2 / τ = 2 * τ := by field_simp; ring
      exact h'.trans_eq heq
    have hP := stageRate_scaled k hθ hDpos hbD
    have hpr := stageRate_value k hθ hDpos hbD
    have haP : (p : ℝ) * (D : ℝ) * a = θ := by
      rw [show (p : ℝ) * (D : ℝ) = b from hP]
      exact scaledRate_mul_factor k θ T
    have hQ : q * Real.exp (-(p : ℝ) * (D : ℝ) * a) = idealSurvival θ (T + 1) := by
      rw [neg_mul, neg_mul, haP]
      simp only [q, idealSurvival, pow_succ, decay]
    have hStep := nearSurvival_next μ A H p hDpos (loadFactor_pos k θ T).le
      (show 0 ≤ 2 * τ by positivity) hdeg hC hpast hAbs
    rw [hQ] at hStep
    have hBern : 2 * (D : ℝ) * (s : ℝ) * (p : ℝ) ^ 2 ≤ ε / 4 := by
      rw [show (p : ℝ) = b / (D : ℝ) from hpr]
      have heq : 2 * (D : ℝ) * (s : ℝ) * (b / (D : ℝ)) ^ 2 =
          2 * (s : ℝ) * b ^ 2 / (D : ℝ) := by field_simp
      rw [heq]
      apply (div_le_iff₀ hDpos).mpr
      have hDreq := (le_max_right b (8 * (s : ℝ) * b ^ 2 / ε)).trans hNeed
      have hh := (div_le_iff₀ hε).mp hDreq
      nlinarith
    have hBias : b * ((C : ℝ) * (s : ℝ) ^ 2 / (D : ℝ)) ≤ ε / 4 := by
      have hsmall : (C : ℝ) / (D : ℝ) ≤ (ε / 4) / (1 + b * (s : ℝ) ^ 2) :=
        hCdiv.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ b * (s : ℝ) ^ 2)
      have hh := budget_mul_div (by positivity : 0 ≤ b * (s : ℝ) ^ 2) (by positivity : 0 ≤ ε / 4)
      calc
        _ = (b * (s : ℝ) ^ 2) * ((C : ℝ) / (D : ℝ)) := by ring
        _ ≤ _ := h.trans hh
    have hDev : b * ((s : ℝ) * (2 * τ)) ≤ ε / 4 := by
      have h := budget_mul_div (by positivity : 0 ≤ b * (s : ℝ)) (by positivity : 0 ≤ ε / 8)
      change b * (s : ℝ) * τ ≤ ε / 8 at h
      nlinarith
    intro S hS
    rw [survival_history_succ]
    apply (hStep S hS).trans
    rw [show (p : ℝ) * (D : ℝ) = b from hP, mul_add]
    linarith

end

end AlonKim.Analysis.Nibble
