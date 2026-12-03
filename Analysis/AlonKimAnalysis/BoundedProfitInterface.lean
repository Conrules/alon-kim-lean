import AlonKim.Reduction
import AlonKim.LocalSelection.Locality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Local bounded-profit rounding interface

The same decoder is used across the randomly determined active subfamilies.
The underlying labels and vertex supports are immutable, and the decoder
sees each active member's rational weight and profit only through the view.
-/

open MeasureTheory
open scoped BigOperators

namespace AlonKimAnalysis.BoundedProfitInterface

open AlonKim LocalSelection

noncomputable section

/-- Parameters and independent auxiliary randomness fixed before the
finite labelled input is specified. -/
structure Params (C : Rat) where
  times : Nat
  times_pos : 0 < times
  radius : Nat
  capDenom : Rat
  capDenom_gt : C < capDenom
  Seed : Type
  space : MeasurableSpace Seed
  law : @Measure Seed space
  probability : IsProbabilityMeasure law
  inactive : Seed

variable {n : Nat} {V : Type} [DecidableEq V]

structure Input (support : Fin n → List V) (M : Nat) (Rprofit : Rat) where
  live : Finset (Fin n)
  weight : Fin n → Rat
  profit : Fin n → Rat
  weight_lower : ∀ a ∈ live, (1 : Rat) / M ≤ weight a
  weight_upper : ∀ a ∈ live, weight a ≤ 1
  profit_lower : ∀ a ∈ live, 1 ≤ profit a
  profit_upper : ∀ a ∈ live, profit a ≤ Rprofit
  vertex_load : ∀ v, (∑ a ∈ live with v ∈ support a, weight a) ≤ 1

abbrev Payload (C : Rat) (p : Params C) := Rat × Rat × p.Seed

def viewData {support : Fin n → List V} {M : Nat} {Rprofit C : Rat}
    (p : Params C) (x : Input support M Rprofit) (seed : Fin n → p.Seed) (a : Fin n) :
    Option (Payload C p) :=
  if a ∈ x.live then some (x.weight a, x.profit a, seed a) else none

def chosen {support : Fin n → List V} {M : Nat} {Rprofit C : Rat}
    (p : Params C) (x : Input support M Rprofit)
    (decode : Fin p.times → Fin n → RadiusView (Fin n) (Payload C p) → Prop)
    (d : Fin p.times) (seed : Fin n → p.Seed) (a : Fin n) : Prop :=
  decode d a (radiusView (List.finRange n) (Meets support) (viewData p x seed) p.radius a)

/-- The bounded-profit decoder works for all active subfamilies and all
admissible rational weights and profits of this input. -/
structure Kernel (support : Fin n → List V) (M : Nat) (Rprofit σ C : Rat)
    (p : Params C) where
  decode : Fin p.times → Fin n → RadiusView (Fin n) (Payload C p) → Prop
  decode_requires_root : ∀ d a view, decode d a view → view.rootData ≠ none
  matching : ∀ x : Input support M Rprofit, ∀ d seed,
    IsMatching support (chosen p x decode d seed)
  events_measurable : letI : MeasurableSpace p.Seed := p.space
    ∀ (x : Input support M Rprofit) d a, MeasurableSet {seed | chosen p x decode d seed a}
  cap : letI : MeasurableSpace p.Seed := p.space
    ∀ (x : Input support M Rprofit) d a, a ∈ x.live →
      (Measure.pi fun _ : Fin n => p.law).real {seed | chosen p x decode d seed a} ≤
        (x.weight a : ℝ) / (p.capDenom : ℝ)
  averaged_profit : letI : MeasurableSpace p.Seed := p.space
    ∀ x : Input support M Rprofit,
      ((1 - (σ : ℝ)) / (C : ℝ)) * (∑ a ∈ x.live, (x.profit a : ℝ) * (x.weight a : ℝ)) ≤
        ∑ a ∈ x.live, (x.profit a : ℝ) *
          ((∑ d, (Measure.pi fun _ : Fin n => p.law).real {seed | chosen p x decode d seed a}) /
            (p.times : ℝ))

theorem chosen_mem_live {support : Fin n → List V} {M : Nat} {Rprofit σ C : Rat}
    {p : Params C} (k : Kernel support M Rprofit σ C p) (x : Input support M Rprofit)
    {d : Fin p.times} {seed : Fin n → p.Seed} {a : Fin n}
    (h : chosen p x k.decode d seed a) : a ∈ x.live := by
  have hs := k.decode_requires_root _ _ _ h
  rw [radiusView_rootData] at hs
  by_contra hNot
  exact hs (if_neg hNot)

/-- Uniform bounded-profit rounding over the rank, mark cap, and profit range. -/
def UniformBoundedProfitFor (r : Nat) : Prop :=
  ∀ (M : Nat), 0 < M →
    ∀ (Rprofit σ : Rat), 1 ≤ Rprofit → 0 < σ → σ ≤ 1 →
      ∃ p : Params (Reduction.coefficient r),
        ∀ {n : Nat} {V : Type} [DecidableEq V] (support : Fin n → List V),
          (∀ a, support a ≠ []) → (∀ a, (support a).Nodup) →
          (∀ a, (support a).length ≤ r) →
          Nonempty (Kernel support M Rprofit σ (Reduction.coefficient r) p)

end

end AlonKimAnalysis.BoundedProfitInterface
