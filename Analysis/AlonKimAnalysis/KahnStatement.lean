import AlonKimAnalysis.RealMain
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The ordinary rank-bounded colouring statement with the real
parameters used in the manuscript. -/

namespace AlonKim.Analysis

/-- The ordinary edge-colouring form of Theorem 2.1. -/
def KahnFor (k : Nat) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ξ : ℝ, 0 < ξ ∧ ∃ d₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (d : ℝ),
      (d₀ : ℝ) ≤ d → H.RankLE k → DegreeLE H d → CodegreeLE H (ξ * d) →
      ∃ q : Nat, (q : ℝ) ≤ (1 + α) * d ∧ H.Colorable q

theorem kahnFor_of_rat {k : Nat} (h : Reduction.Kahn k) : KahnFor k := by
  intro α hα
  obtain ⟨a, h₀, h₁⟩ := exists_rat_btwn hα
  have ha : 0 < a := Rat.cast_pos.mp h₀
  obtain ⟨ξ, hξ, d₀, colour⟩ := h a ha
  have hξR : (0 : ℝ) < (ξ : ℝ) := Rat.cast_pos.mpr hξ
  let cutoff := max 2 d₀
  refine ⟨(ξ : ℝ) / 2, by positivity, cutoff, ?_⟩
  intro n V inst H d hd hu hdeg hco
  have hdnonneg : 0 ≤ d := (Nat.cast_nonneg cutoff).trans hd
  let D := ⌊d⌋₊
  have hD : cutoff ≤ D := (Nat.le_floor_iff hdnonneg).mpr hd
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hD₀ : d₀ ≤ D := (le_max_right _ _).trans hD
  have hDFloor : (D : ℝ) ≤ d := Nat.floor_le hdnonneg
  have hDCeil : d < (D : ℝ) + 1 := Nat.lt_floor_add_one d
  have hhalf : d / 2 ≤ (D : ℝ) := by
    have h₂ : (2 : ℝ) ≤ D := by exact_mod_cast hD₂
    linarith
  have hdegD : Reduction.DegreeRatLE H (D : Rat) := fun v =>
    Rat.natCast_le_natCast.mpr ((Nat.le_floor_iff hdnonneg).mpr (hdeg v))
  have hcoD : Reduction.CodegreeRatLE H (ξ * (D : Rat)) := by
    intro u v huv
    have huAdd : (H.codegree u v : ℝ) ≤ (ξ : ℝ) * (D : ℝ) := by
      apply (hco huv).trans
      convert mul_le_mul_of_nonneg_left hhalf hξR.le using 1
      ring
    exact_mod_cast huAdd
  obtain ⟨q, hq, hc⟩ := colour H (D : Rat) (Rat.natCast_le_natCast.mpr hD₀) hu hdegD hcoD
  have hqR : (q : ℝ) ≤ (1 + (a : ℝ)) * (D : ℝ) := by exact_mod_cast hq
  refine ⟨q, hqR.trans ?_, hc⟩
  exact mul_le_mul (by linarith) hDFloor (Nat.cast_nonneg _) (by linarith)

end AlonKim.Analysis
