import AlonKim.FiniteAuxiliaryReduction
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The integer-degree and rational-error reduction in the proof of
Theorem 1.1, and the conversion of the real literature input for Kahn. -/

namespace AlonKim.Analysis

open AlonKim

noncomputable section

def coefficient (t : Nat) : ℝ := (t : ℝ) - 1 + 1 / (t : ℝ)

theorem cast_coefficient {t : Nat} (ht : 1 ≤ t) :
    (Reduction.coefficient t : ℝ) = coefficient t := by
  simp [Reduction.coefficient, coefficient, Nat.cast_sub ht]

def DegreeLE {n : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) (D : ℝ) : Prop :=
  ∀ v, (H.degree v : ℝ) ≤ D

def CodegreeLE {n : Nat} {V : Type} [DecidableEq V]
    (H : MultiHypergraph n V) (D : ℝ) : Prop :=
  ∀ ⦃u v⦄, u ≠ v → (H.codegree u v : ℝ) ≤ D

/-- The quantifiers of Theorem 1.1, with real degree and error parameters. -/
def MainFor (k t : Nat) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : ℝ),
      (D₀ : ℝ) ≤ D → H.Uniform k → H.Simple t → DegreeLE H D →
      ∃ q : Nat, (q : ℝ) ≤ (coefficient t + ε) * D ∧ H.Colorable q

/-- The rational theorem implies the real one by density and flooring. -/
theorem mainFor_of_rat {k t : Nat} (ht : 1 ≤ t) (hRat : Reduction.MainFor k t) :
    MainFor k t := by
  intro ε hε
  obtain ⟨δ, hδ₀, hδε⟩ := exists_rat_btwn hε
  have hδ : 0 < δ := by exact_mod_cast hδ₀
  obtain ⟨D₀, hRat⟩ := hRat δ hδ
  refine ⟨D₀, ?_⟩
  intro n V inst H D hD hu hs hdeg
  have hD_nonneg : 0 ≤ D := le_trans (Nat.cast_nonneg D₀) hD
  have hD₀ : D₀ ≤ ⌊D⌋₊ := (Nat.le_floor_iff hD_nonneg).mpr hD
  have hdegree : H.DegreeLE ⌊D⌋₊ := fun v => (Nat.le_floor_iff hD_nonneg).mpr (hdeg v)
  obtain ⟨q, hq, hcolor⟩ := hRat H ⌊D⌋₊ hD₀ hu hs hdegree
  have hreal : (q : ℝ) ≤ ((Reduction.coefficient t + δ : Rat) : ℝ) * (⌊D⌋₊ : ℝ) := by
    exact_mod_cast hq
  rw [Rat.cast_add, cast_coefficient ht] at hreal
  refine ⟨q, hreal.trans ?_, hcolor⟩
  have hcoeff : 0 ≤ coefficient t := by
    have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact add_nonneg (sub_nonneg.mpr ht') (div_nonneg zero_le_one (Nat.cast_nonneg t))
  exact mul_le_mul (add_le_add_right hδε.le _) (Nat.floor_le hD_nonneg)
    (Nat.cast_nonneg _) (add_nonneg hcoeff hε.le)

/-- The simple uniform literature form of Kahn's theorem, using real parameters. -/
def SimpleUniformKahnReal (k : Nat) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ξ : ℝ, 0 < ξ ∧ ∃ d₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (d : ℝ),
      (d₀ : ℝ) ≤ d → H.Uniform k → H.NoParallel →
      DegreeLE H d → CodegreeLE H (ξ * d) →
      ∃ q : Nat, (q : ℝ) ≤ (1 + α) * d ∧ H.Colorable q

/-- Restrict Kahn's theorem to rational inputs and shrink its codegree
constant to a positive rational. The threshold is unchanged. -/
theorem simpleUniformKahn_of_real {k : Nat} (h : SimpleUniformKahnReal k) :
    Reduction.SimpleUniformKahn k := by
  intro α hα
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨ξ, hξ, d₀, hk⟩ := h α hα'
  obtain ⟨ξ', hξ'₀, hξ'ξ⟩ := exists_rat_btwn hξ
  have hξ' : (0 : Rat) < ξ' := by exact_mod_cast hξ'₀
  refine ⟨ξ', hξ', d₀, ?_⟩
  intro n V inst H d hd hu hs hdeg hco
  have hd' : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  have hd_nonneg : (0 : ℝ) ≤ d := le_trans (Nat.cast_nonneg d₀) hd'
  have hdeg' : DegreeLE H (d : ℝ) := by
    intro v
    exact_mod_cast hdeg v
  have hco' : CodegreeLE H (ξ * (d : ℝ)) := by
    intro u v huv
    have h_uv : (H.codegree u v : ℝ) ≤ (ξ' : ℝ) * (d : ℝ) := by exact_mod_cast hco huv
    exact h_uv.trans (mul_le_mul_of_nonneg_right hξ'ξ.le hd_nonneg)
  obtain ⟨q, hq, hcolor⟩ := hk H d hd' hu hs hdeg' hco'
  exact ⟨q, by exact_mod_cast hq, hcolor⟩

/-- Theorem 1.1 over the reals with exactly the two remaining literature
and finite-sampling inputs, stated as hypotheses. -/
theorem theoremOneOne_of_finiteSampling
    (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k)
    (hK : SimpleUniformKahnReal (k + 1))
    (hSampler : 2 ≤ t → Reduction.FiniteSamplingFor k t) : MainFor k t :=
  mainFor_of_rat ht
    (Reduction.theoremOneOne_of_finiteSampling k t ht htk (simpleUniformKahn_of_real hK) hSampler)

end

end AlonKim.Analysis
