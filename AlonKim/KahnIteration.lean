import AlonKim.KahnBatch
import AlonKim.KahnPadding

/-! Iterate partial colourings with a uniformly small loss in colours per
unit of degree decrease, and finish with a fresh greedy palette. -/

namespace AlonKim.KahnBatch

open Reduction

section Residual

variable {n s : Nat} {V : Type} [DecidableEq V]

open GreedyRemainder (uncovered uncoveredDegree)

/-- The residual edges retain their original vertex sets. -/
def remainder (H : MultiHypergraph n V) (old : Fin n → Option (Fin s)) :
    MultiHypergraph (uncovered old).length V where
  vertices e := H.vertices ((uncovered old).get e)
  nodup e := H.nodup ((uncovered old).get e)
  nonempty e := H.nonempty ((uncovered old).get e)

omit [DecidableEq V] in
theorem remainder_uniform (H : MultiHypergraph n V) (old : Fin n → Option (Fin s))
    {k : Nat} (hu : H.Uniform k) : (remainder H old).Uniform k :=
  fun e => hu ((uncovered old).get e)

private theorem nodup_uncovered (old : Fin n → Option (Fin s)) : (uncovered old).Nodup :=
  (List.nodup_finRange n).filter _

private theorem uncovered_get_injective (old : Fin n → Option (Fin s)) :
    Function.Injective (uncovered old).get :=
  FiniteList.getElem_injective (nodup_uncovered old)

omit [DecidableEq V] in
theorem remainder_noParallel (H : MultiHypergraph n V) (old : Fin n → Option (Fin s))
    (hp : H.NoParallel) : (remainder H old).NoParallel := by
  intro e f he
  exact uncovered_get_injective old (hp he)

private theorem map_get_finRange {A : Type} (l : List A) :
    (List.finRange l.length).map l.get = l := by
  simp only [List.finRange, List.map_ofFn, Function.comp_def]
  exact List.ofFn_getElem

theorem remainder_degree (H : MultiHypergraph n V) (old : Fin n → Option (Fin s))
    (v : V) : (remainder H old).degree v = uncoveredDegree H old v := by
  unfold MultiHypergraph.degree uncoveredDegree
  rw [← List.countP_eq_length_filter]
  conv => rhs; rw [← map_get_finRange (uncovered old), List.countP_map]
  rfl

theorem remainder_codegree_le (H : MultiHypergraph n V) (old : Fin n → Option (Fin s)) (u v : V) :
    (remainder H old).codegree u v ≤ H.codegree u v := by
  unfold MultiHypergraph.codegree
  have hcount :
      (List.finRange (uncovered old).length).countP
        (fun j => decide (u ∈ (remainder H old).vertices j ∧ v ∈ (remainder H old).vertices j)) =
      (uncovered old).countP (fun j => decide (u ∈ H.vertices j ∧ v ∈ H.vertices j)) := by
    conv => rhs; rw [← map_get_finRange (uncovered old), List.countP_map]
    rfl
  rw [hcount, List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact (List.filter_sublist.filter _).length_le

omit [DecidableEq V] in
/-- Merge old and residual colourings using disjoint palettes. -/
theorem combine_colours (H : MultiHypergraph n V)
    (old : Fin n → Option (Fin s))
    (proper : ∀ ⦃e f c⦄, e ≠ f → H.Intersects e f → old e = some c → old f ≠ some c)
    {t : Nat} (hResidual : (remainder H old).Colorable t) : H.Colorable (s + t) := by
  classical
  obtain ⟨new, hNew⟩ := hResidual
  let U := uncovered old
  have hIndex (a : Fin n) (h : old a = none) : ∃ index : Fin U.length, U.get index = a :=
    List.mem_iff_get.mp (by simp [U, uncovered, h])
  let index (a : Fin n) (h : old a = none) := Classical.choose (hIndex a h)
  have hIndex_spec (a : Fin n) (h : old a = none) : U.get (index a h) = a :=
    Classical.choose_spec (hIndex a h)
  have hOld (a : Fin n) (h : old a ≠ none) : ∃ c, old a = some c := by
    cases he : old a with
    | none => exact False.elim (h he)
    | some c => exact ⟨c,rfl⟩
  let colour (a : Fin n) : Fin (s + t) :=
    if h : old a = none then (new (index a h)).natAdd s
    else (Classical.choose (hOld a h)).castAdd t
  have first (a : Fin n) (c : Fin s) (h : old a = some c) : colour a = c.castAdd t := by
    have hn : old a ≠ none := by simp [h]
    dsimp only [colour]
    rw [dif_neg hn]
    exact congrArg (Fin.castAdd t) (Option.some.inj ((Classical.choose_spec (hOld a hn)).symm.trans h))
  have second (a : Fin n) (h : old a = none) : colour a = (new (index a h)).natAdd s := dif_pos h
  refine ⟨colour, ?_⟩
  intro e f hne hm heq
  have h := congrArg Fin.val heq
  cases he : old e with
  | some a =>
    cases hf : old f with
    | some b =>
      rw [first _ _ he, first _ _ hf, Fin.val_castAdd, Fin.val_castAdd] at h
      exact proper hne hm he ((Fin.ext h).symm ▸ hf)
    | none =>
      rw [first _ _ he, second _ hf, Fin.val_castAdd, Fin.val_natAdd] at h
      have := a.isLt
      omega
  | none =>
    cases hf : old f with
    | some b =>
      rw [second _ he, first _ _ hf, Fin.val_natAdd, Fin.val_castAdd] at h
      have := b.isLt
      omega
    | none =>
      rw [second _ he, second _ hf, Fin.val_natAdd, Fin.val_natAdd] at h
      have hne' : index e he ≠ index f hf := by
        intro hi
        exact hne ((hIndex_spec e he).symm.trans ((congrArg U.get hi).trans (hIndex_spec f hf)))
      have hm' : (remainder H old).Intersects (index e he) (index f hf) := by
        change H.Intersects (U.get (index e he)) (U.get (index f hf))
        rw [hIndex_spec e he, hIndex_spec f hf]
        exact hm
      exact hNew hne' hm' (Fin.ext (by omega))

theorem colourable_greedy (H : MultiHypergraph n V) {k D : Nat}
    (hk : H.RankLE k) (hD : H.DegreeLE D) : H.Colorable (k * D) := by
  have hp : ∀ ⦃e f : Fin n⦄ ⦃c : Fin 0⦄, e ≠ f → H.Intersects e f →
      (none : Option (Fin 0)) = some c → (none : Option (Fin 0)) ≠ some c :=
    fun {_ _ c} _ _ => Fin.elim0 c
  simpa only [Nat.zero_add] using GreedyRemainder.finish H hk (fun _ => none) hp (fun v => by
    have hEq : uncoveredDegree H (fun _ => (none : Option (Fin 0))) v = H.degree v := by
      simp [uncoveredDegree, uncovered, MultiHypergraph.degree, List.countP_eq_length_filter]
    rw [hEq]
    exact hD v)

end Residual

/-- A uniform batch carries a number of colours within a fixed factor
of the degree drop. A new batch may use a new completed hypergraph. -/
def EfficientBatchFor (k : Nat) : Prop :=
  ∀ a : Rat, 0 < a → ∃ ξ : Rat, 0 < ξ ∧ ∃ d₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
      d₀ ≤ D → 0 < D → H.Uniform k → H.NoParallel → H.DegreeLE D →
      CodegreeRatLE H (ξ * (D : Rat)) →
      ∃ s d : Nat, d < D ∧ (s : Rat) ≤ (1 + a) * ((D : Rat) - (d : Rat)) ∧
        ∃ old : Fin n → Option (Fin s),
          (∀ ⦃e f c⦄, e ≠ f → H.Intersects e f → old e = some c → old f ≠ some c) ∧
          ∀ v, GreedyRemainder.uncoveredDegree H old v ≤ d

private theorem floor_toNat_cast {x : Rat} (hx : 0 ≤ x) :
    (x.floor.toNat : Rat) = (x.floor : Rat) := by
  have hi : 0 ≤ x.floor := (Rat.le_floor_iff (x := 0)).mpr hx
  change (((x.floor.toNat : Nat) : Int) : Rat) = (x.floor : Rat)
  rw [Int.toNat_of_nonneg hi]

theorem nat_floor_le {x : Rat} (hx : 0 ≤ x) : (x.floor.toNat : Rat) ≤ x := by
  rw [floor_toNat_cast hx]
  exact Rat.floor_le _

theorem nat_le_floor {N : Nat} {x : Rat} (h : (N : Rat) ≤ x) : N ≤ x.floor.toNat := by
  have hi : (N : Int) ≤ x.floor := Rat.le_floor_iff.mpr h
  omega

private theorem exists_nat_cast_ge (x : Rat) : ∃ D : Nat, x ≤ (D : Rat) := by
  let D := x.ceil.toNat
  have hi : x.ceil ≤ (D : Int) := by dsimp only [D]; omega
  exact ⟨D, Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr hi)⟩

set_option maxHeartbeats 900000 in
theorem simpleUniformKahn_of_efficientBatch (k : Nat) (batches : EfficientBatchFor k) :
    SimpleUniformKahn k := by
  intro α hα
  let a := α / 2
  have ha : 0 < a := by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    simpa only [Rat.zero_mul] using hα
  let σ := min (1 / 2) (a / ((k : Rat) + 1))
  have hk : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  have hσ : 0 < σ := by
    have hm : 0 < a / ((k : Rat) + 1) := by
      apply (Rat.lt_div_iff (by grind)).mpr
      simpa only [Rat.zero_mul] using ha
    have hhalf : (0 : Rat) < 1 / 2 := by decide +kernel
    dsimp only [σ]
    grind
  have hσk : (k : Rat) * σ ≤ a := by
    have hle : σ ≤ a / ((k : Rat) + 1) := by dsimp only [σ]; grind
    have hp := (Rational.le_div_iff (by grind : 0 < (k : Rat) + 1)).mp hle
    have hs := Rat.le_of_lt hσ
    grind
  obtain ⟨ξ, hξ, d₀, batch⟩ := batches a ha
  obtain ⟨D₀, hD₀⟩ := exists_nat_cast_ge ((d₀ : Rat) / σ)
  let cutoff := max 1 D₀
  let ξ₀ := ξ * σ / 2
  have hξ₀ : 0 < ξ₀ := by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    simpa only [Rat.zero_mul] using Rat.mul_pos hξ hσ
  refine ⟨ξ₀, hξ₀, cutoff, ?_⟩
  intro n V inst H d hd hu hNoPar hD hCo
  have hdPos : 0 ≤ d := Rat.le_trans Rat.natCast_nonneg hd
  let D := d.floor.toNat
  have hDfloor : (D : Rat) ≤ d := nat_floor_le hdPos
  have hcut : cutoff ≤ D := nat_le_floor hd
  have hDpos : 0 < D := Nat.le_trans (Nat.le_max_left _ _) hcut
  have hd2 : d ≤ 2 * (D : Rat) := by
    have ht := Rat.lt_floor_add_one d
    rw [Rat.intCast_add, ← floor_toNat_cast hdPos] at ht
    have hOne : (1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hDpos
    grind
  have hSmall : (d₀ : Rat) ≤ σ * (D : Rat) := by
    have h := Rat.le_trans hD₀
      (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hcut))
    rw [Rat.mul_comm]
    exact (Rational.div_le_iff hσ).mp h
  have hCode : CodegreeRatLE H (ξ * σ * (D : Rat)) := by
    intro u v huv
    apply Rat.le_trans (hCo huv)
    have hscaled := Rat.mul_le_mul_of_nonneg_left hd2 (Rat.le_of_lt hξ₀)
    have heq : ξ₀ * (2 * (D : Rat)) = ξ * σ * (D : Rat) := by
      rw [← Rat.mul_assoc, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
    rwa [heq] at hscaled
  let P (m : Nat) : Prop :=
    ∀ {n : Nat} (H : MultiHypergraph n V), H.Uniform k → H.NoParallel → H.DegreeLE m →
      CodegreeRatLE H (ξ * σ * (D : Rat)) →
      ∃ q : Nat, (q : Rat) ≤ (1 + a) * (m : Rat) + a * (D : Rat) ∧ H.Colorable q
  have iteration (m : Nat) : P m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro n G hU hNoP hDeg hCG
      by_cases hm : (m : Rat) ≤ σ * (D : Rat)
      · refine ⟨k * m, ?_, colourable_greedy G hU.rankLE hDeg⟩
        rw [Rational.natCast_mul]
        have h₁ := Rat.mul_le_mul_of_nonneg_left hm hk
        have h₂ := Rat.mul_le_mul_of_nonneg_right hσk (Rat.natCast_nonneg (a := D))
        rw [Rat.mul_assoc] at h₂
        exact Rat.le_trans h₁ (Rat.le_trans h₂ (by
          have hc := Rat.mul_nonneg (Rat.le_of_lt (Rational.one_add_pos (Rat.le_of_lt ha)))
            (Rat.natCast_nonneg (a := m))
          grind))
      · have hl := (Rat.not_le).mp hm
        have hpos : 0 < m := Rat.natCast_pos.mp
          (Rational.lt_of_le_of_lt (Rat.mul_nonneg (Rat.le_of_lt hσ) Rat.natCast_nonneg) hl)
        have hmCut : d₀ ≤ m := Rat.natCast_le_natCast.mp
          (Rat.le_trans hSmall (Rat.le_of_lt hl))
        have hCG' : CodegreeRatLE G (ξ * (m : Rat)) := by
          intro u v huv
          exact Rat.le_trans (hCG huv) (by
            rw [Rat.mul_assoc]
            exact Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hl) (Rat.le_of_lt hξ))
        obtain ⟨s, rem, hrem, hBudget, old, hProper, hRemDeg⟩ :=
          batch G m hmCut hpos hU hNoP hDeg hCG'
        have hRemCode : CodegreeRatLE (remainder G old) (ξ * σ * (D : Rat)) := by
          intro u v huv
          exact Rat.le_trans (Rat.natCast_le_natCast.mpr (remainder_codegree_le G old u v)) (hCG huv)
        have hRemDeg' : (remainder G old).DegreeLE rem := by
          intro v
          rw [remainder_degree]
          exact hRemDeg v
        obtain ⟨q, hq, hColour⟩ := ih rem hrem (remainder G old) (remainder_uniform G old hU)
          (remainder_noParallel G old hNoP) hRemDeg' hRemCode
        refine ⟨s + q, ?_, combine_colours G old hProper hColour⟩
        rw [Rational.natCast_add]
        have hc := Rational.add_le_add hBudget hq
        grind
  have hDN : H.DegreeLE D := fun v => nat_le_floor (hD v)
  obtain ⟨q, hq, hCol⟩ := iteration D H hu hNoPar hDN hCode
  refine ⟨q, Rat.le_trans hq ?_, hCol⟩
  have hEq : (1 + a) * (D : Rat) + a * (D : Rat) = (1 + α) * (D : Rat) := by
    have hHalf : a * 2 = α := Rat.div_mul_cancel (by decide)
    grind
  rw [hEq]
  exact Rat.mul_le_mul_of_nonneg_left hDfloor (by grind)

end AlonKim.KahnBatch
