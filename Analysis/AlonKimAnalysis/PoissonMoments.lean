import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The Poisson shift identity and moments used in Section 3.3. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace AlonKim.Analysis.Poisson

noncomputable section

private def mass (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

private theorem mass_succ_mul (r : ℝ≥0) (n : ℕ) :
    mass r (n + 1) * (n + 1 : ℕ) = (r : ℝ) * mass r n := by
  simp only [mass, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp

/-- Integrability of the shifted test implies integrability of the
size-biased test. -/
theorem integrable_size_bias (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : Integrable (fun n => f (n + 1)) (poissonMeasure r)) :
    Integrable (fun n : ℕ => (n : ℝ) * f n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff] at hf ⊢
  apply (summable_nat_add_iff 1).mp
  have h := hf.mul_left (r : ℝ)
  refine h.congr ?_
  intro n
  symm
  change mass r (n + 1) * ‖((n + 1 : ℕ) : ℝ) * f (n + 1)‖ =
    (r : ℝ) * (mass r n * ‖f (n + 1)‖)
  rw [norm_mul, Real.norm_natCast, ← mul_assoc, mass_succ_mul, mul_assoc]

/-- The Poisson size-bias identity, by reindexing the absolutely
convergent sum and using the adjacent-mass recurrence. -/
theorem integral_size_bias (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : Integrable (fun n => f (n + 1)) (poissonMeasure r)) :
    (∫ n : ℕ, (n : ℝ) * f n ∂poissonMeasure r) =
      (r : ℝ) * ∫ n, f (n + 1) ∂poissonMeasure r := by
  have h := (hasSum_integral_poissonMeasure (integrable_size_bias r f hf)).summable
  rw [integral_poissonMeasure' (integrable_size_bias r f hf), integral_poissonMeasure' hf]
  rw [h.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, smul_eq_mul, mul_zero, zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change mass r (n + 1) * (((n + 1 : ℕ) : ℝ) * f (n + 1)) =
    (r : ℝ) * (mass r n * f (n + 1))
  rw [← mul_assoc, mass_succ_mul, mul_assoc]

theorem integrable_mark (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  simpa only [mul_one] using integrable_size_bias r (fun _ => (1 : ℝ)) (integrable_const 1)

theorem integral_mark (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  simpa using integral_size_bias r (fun _ => (1 : ℝ)) (integrable_const 1)

private theorem integrable_succ_mark (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (poissonMeasure r) := by
  simp only [Nat.cast_add, Nat.cast_one]
  exact (integrable_mark r).add (integrable_const 1)

theorem integrable_mark_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
  simpa only [pow_two] using integrable_size_bias r (fun n => (n : ℝ)) (integrable_succ_mark r)

theorem integral_mark_sq (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r) = (r : ℝ) ^ 2 + r := by
  have h := integral_size_bias r (fun n => (n : ℝ)) (integrable_succ_mark r)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [integral_add (integrable_mark r) (integrable_const 1), integral_mark] at h
  simpa only [pow_two, integral_const, probReal_univ, one_smul, mul_add, mul_one] using h

theorem memLp_mark (r : ℝ≥0) : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
  (memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).mpr
    (integrable_mark_sq r)

theorem variance_mark (r : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = r := by
  rw [variance_eq_sub (memLp_mark r)]
  simp only [Pi.pow_apply]
  rw [integral_mark_sq, integral_mark]
  ring

end

end AlonKim.Analysis.Poisson
