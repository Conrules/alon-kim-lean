import AlonKimAnalysis.GroupThinningTransport
import AlonKimAnalysis.RationalGrid
import AlonKim.PeelingLabels

/-! Restrict a finite array of independent uniform labels to one layer. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AlonKimAnalysis.UniformLabelLayers

open AlonKim.LocalSelection
open AlonKim.PeelingLabels
open AlonKim.ProductLaw (value Configuration product)
open AlonKimAnalysis.RationalGrid
open AlonKimAnalysis.GroupThinning (pi_map_embedding)

private theorem expectation_eq_sum_over_values {Ω B : Type} [Fintype B]
    (law : FiniteLaw Ω) (read : Ω → B) (f : B → ℚ) :
    law.expectation (fun o => f (read o)) =
      ratSum (Finset.univ : Finset B).toList (fun b => f b * law.probability (fun o => b = read o)) := by
  classical
  let X := (Finset.univ : Finset B).toList
  have he : (fun o => f (read o)) = (fun o => ratSum X (fun b => if b = read o then f b else 0)) := by
    funext o
    apply Eq.symm
    refine (ratSum_congr (fun b _ => ?_)).trans (AlonKim.Rational.sum_single
      (Finset.nodup_toList _) (a := read o) (by simp) f)
    by_cases h : b = read o
    · simp [h]
    · simp [h, Ne.symm h]
  rw [he, law.expectation_sum]
  apply ratSum_congr
  intro b _
  have h := law.expectation_indicator (fun o => b = read o) (f b)
  exact h

private theorem uniformLaw_point {B : Type} [Fintype B] [Nonempty B] (b : B) :
    (uniformLaw B).probability (fun x => b = x) = (Fintype.card B : ℚ)⁻¹ := by
  classical
  change ratSum (Finset.univ : Finset B).toList (fun a => if b = a then (Fintype.card B : ℚ)⁻¹ else 0) = _
  exact AlonKim.Rational.sum_single (Finset.nodup_toList _) (by simp) _

private theorem probability_uniformLabels_point {n Q : ℕ} (hQ : 0 < Q) (b : Fin n → Fin Q) :
    (uniformLabels n hQ).probability (fun o => b = value o) = ((Q : ℚ)⁻¹) ^ n := by
  classical
  let laws (i : Fin n) := uniformFin hQ
  let event (i : Fin n) (a : Fin Q) := b i = a
  let E (i : Fin n) (o : Configuration (Fin Q) n) := event i (value o i)
  have hind := AlonKim.ProductLaw.independentFamily_coordinate laws event
  have he : (fun o => b = value o) = fun o => ∀ i ∈ List.finRange n, E i o := by
    funext o
    exact propext ⟨fun h i _ => congrFun h i, fun h => funext (fun i => h i (List.mem_finRange _))⟩
  rw [he]
  change (product laws).probability _ = _
  rw [hind _ (List.nodup_finRange n)]
  have hp (i : Fin n) : (product laws).probability (E i) = (Q : ℚ)⁻¹ := by
    have h' : (product laws).probability (E i) = (uniformFin hQ).probability (event i) := by
      let w (a : Fin Q) := @ite ℚ (event i a) (Classical.propDecidable _) 1 0
      calc
        _ = (product laws).expectation (fun o => w (value o i)) :=
          (((product laws).expectation_indicator (E i) 1).trans (one_mul _)).symm
        _ = (uniformFin hQ).expectation w := AlonKim.ProductLaw.expectation_value laws i w
        _ = _ := ((uniformFin hQ).expectation_indicator (event i) 1).trans (one_mul _)
    rw [h']
    exact (uniformFin_probability hQ (b i)).trans (one_div _)
  rw [funext hp]
  have aux (xs : List (Fin n)) :
      walkActivityWeight (fun _ => (Q : ℚ)⁻¹) xs = ((Q : ℚ)⁻¹) ^ xs.length := by
    induction xs with
    | nil => simp [walkActivityWeight]
    | cons a xs ih => rw [walkActivityWeight, ih, List.length_cons, pow_succ, mul_comm]
  rw [aux, List.length_finRange]

private theorem uniformLaw_restrict_probability {A B X : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : B ↪ A) (P : (B → X) → Prop) :
    (uniformLaw (A → X)).probability (fun x => P (fun b => x (e b))) =
      (uniformLaw (B → X)).probability P := by
  classical
  let π (x : A → X) (b : B) := x (e b)
  have hπ : Measurable π := measurable_pi_iff.mpr fun b => measurable_pi_apply (e b)
  have hmap : (uniformMeasure (A → X)).map π = uniformMeasure (B → X) := by
    rw [uniformMeasure_pi, uniformMeasure_pi]
    exact pi_map_embedding (fun _ : A => uniformMeasure X) e
  have hP : MeasurableSet {b | P b} := (Set.toFinite _).measurableSet
  have h : ENNReal.ofReal ((uniformLaw (A → X)).probability (fun x => P (π x)) : ℝ) =
      ENNReal.ofReal ((uniformLaw (B → X)).probability P : ℝ) := by
    rw [ofReal_uniformLaw_probability, ofReal_uniformLaw_probability]
    change uniformMeasure (A → X) (π ⁻¹' {b | P b}) = _
    rw [← Measure.map_apply hπ hP, hmap]
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by exact_mod_cast (uniformLaw (A → X)).probability_nonneg _),
    ENNReal.toReal_ofReal (by exact_mod_cast (uniformLaw (B → X)).probability_nonneg _)] at h'
  exact_mod_cast h'

/-- The expectation under the label array in any fixed layer agrees
with the finite product used by the single-layer collision bound. -/
theorem expectation_layer {n L Q : ℕ} (j : Fin L) (hQ : 0 < Q) (f : (Fin n → Fin Q) → ℚ) :
    letI : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
    (uniformLaw (Fin n × Fin L → Fin Q)).expectation (fun x => f (fun a => x (a,j))) =
      (uniformLabels n hQ).expectation (fun x => f (value x)) := by
  let : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
  let e : Fin n ↪ Fin n × Fin L := ⟨fun a => (a,j), fun _ _ h => congrArg Prod.fst h⟩
  have hleft := expectation_eq_sum_over_values (uniformLaw (Fin n × Fin L → Fin Q))
    (fun x a => x (a,j)) f
  have hright := expectation_eq_sum_over_values (uniformLabels n hQ) (fun o => value o) f
  refine hleft.trans (Eq.trans ?_ hright.symm)
  apply ratSum_congr
  intro b _
  congr 1
  have h := uniformLaw_restrict_probability e (fun x : Fin n → Fin Q => b = x)
  change (uniformLaw (Fin n × Fin L → Fin Q)).probability (fun x => b = fun a => x (a,j)) = _ at h
  rw [h, uniformLaw_point, probability_uniformLabels_point hQ b, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, inv_pow]

end AlonKimAnalysis.UniformLabelLayers
