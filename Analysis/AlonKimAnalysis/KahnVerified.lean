import AlonKimAnalysis.KahnRegularMatching
import AlonKimAnalysis.NibbleMarginals
import AlonKimAnalysis.NibbleFiniteExperiment

/-! Ordinary asymptotic edge colouring, from the regular nibble through
finite batches. This is the ordinary colouring consequence of Kahn's
Theorem 2.1 needed by the manuscript. -/

namespace AlonKim.Analysis

open MeasureTheory

theorem regularMatchingFor {k : Nat} (hk : 2 ≤ k) : RegularMatchingFor k := by
  intro ε hε hε₁
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hεR₁ : (ε : ℝ) ≤ 1 := by exact_mod_cast hε₁.le
  obtain ⟨θ, _, T, _, ξR, hξR, D₀, _, marginals⟩ :=
    Nibble.exists_uniform_matching_marginals k hk hεR hεR₁
  obtain ⟨ξ, hξ₀, hξRle⟩ := exists_rat_btwn hξR
  have hξ : (0 : ℚ) < ξ := by exact_mod_cast hξ₀
  refine ⟨T, ξ, hξ, D₀, ?_⟩
  intro n V inst H D hD₀ hD hu _ hReg hCode
  have hCo : CodegreeLE H (ξR * (D : ℝ)) := by
    intro u v huv
    have h : (H.codegree u v : ℝ) ≤ (ξ : ℝ) * (D : ℝ) := by
      exact_mod_cast (hCode huv)
    exact h.trans (mul_le_mul_of_nonneg_right hξRle.le (Nat.cast_nonneg D))
  apply Nibble.exists_localizedMatching_of_strict H (Nibble.stageRate k θ D) T
    ((1 - ε) / (D : ℚ))
  intro e
  push_cast
  apply (div_lt_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)).mpr
  rw [mul_comm]
  exact marginals H D hD₀ hu hReg hCo e

/-- The ordinary asymptotic bound for simple uniform hypergraphs. -/
theorem simpleUniformKahn {k : Nat} (hk : 2 ≤ k) : Reduction.SimpleUniformKahn k :=
  simpleUniformKahn_of_regularMatching hk (regularMatchingFor hk)

/-- The rank-bounded ordinary edge-colouring statement used as Theorem
2.1 in the manuscript. -/
theorem kahn {k : Nat} (hk : 0 < k) : Reduction.Kahn k :=
  Reduction.kahn_of_simpleUniform (simpleUniformKahn (k := k + 1) (by omega))

end AlonKim.Analysis
