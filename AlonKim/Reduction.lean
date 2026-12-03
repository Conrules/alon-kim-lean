import AlonKim.Hypergraph
import AlonKim.Rational
import AlonKim.Transfer

/-! The deduction of the main bound from Kahn's theorem and Lemma 1.2.
The statements here use rational approximation parameters and a natural degree bound. -/

namespace AlonKim.Reduction

/-- The coefficient `r - 1 + 1/r` for `r ≥ 1`. -/
def coefficient (r : Nat) : Rat := ((r - 1 : Nat) : Rat) + 1 / (r : Rat)

def DegreeRatLE {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V)
    (d : Rat) : Prop :=
  ∀ v, (H.degree v : Rat) ≤ d

def CodegreeRatLE {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V)
    (d : Rat) : Prop :=
  ∀ ⦃u v⦄, u ≠ v → (H.codegree u v : Rat) ≤ d

/-- The rank-at-most-`k` colouring input used in Theorem 2.1. -/
def Kahn (k : Nat) : Prop :=
  ∀ α : Rat, 0 < α → ∃ ξ : Rat, 0 < ξ ∧ ∃ d₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (d : Rat),
      (d₀ : Rat) ≤ d → H.RankLE k → DegreeRatLE H d → CodegreeRatLE H (ξ * d) →
      ∃ q : Nat, (q : Rat) ≤ (1 + α) * d ∧ H.Colorable q

/-- The conclusion of Theorem 1.1 for fixed `k,r`, with rational error. -/
def MainFor (k r : Nat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ D₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
      D₀ ≤ D → H.Uniform k → H.Simple r → H.DegreeLE D →
      ∃ q : Nat, (q : Rat) ≤ (coefficient r + ε) * (D : Rat) ∧ H.Colorable q

/-- The partition into fibres and the label-preserving bijections of Lemma 1.2.
    `edge`, `injective`, and `surjective` represent its bijections. -/
structure AuxiliaryFamily {n : Nat} {V : Type} (H : MultiHypergraph n V) (k s : Nat) where
  group : Fin n → Fin s
  Vertex : Fin s → Type
  decEq : ∀ j, DecidableEq (Vertex j)
  count : Fin s → Nat
  graph : ∀ j, MultiHypergraph (count j) (Vertex j)
  rankLE : ∀ j, (graph j).RankLE k
  edge : ∀ j, {e : Fin n // group e = j} → Fin (count j)
  injective : ∀ j (e f : {e : Fin n // group e = j}), edge j e = edge j f → e = f
  surjective : ∀ j a, ∃ e, edge j e = a
  preserves : ∀ j (e f : {e : Fin n // group e = j}), e ≠ f → H.Intersects e.val f.val →
    (graph j).Intersects (edge j e) (edge j f)

/-- Lemma 1.2 as an input. Its square-root bounds are expressed as exact
    inequalities between squares of natural numbers. -/
def AuxiliaryReductionFor (k r : Nat) : Prop :=
  ∀ (ρ ξ : Rat), 0 < ρ → 0 < ξ → ∃ D₀ : Nat,
    ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
      D₀ ≤ D → H.Uniform k → H.Simple r → H.DegreeLE D →
      ∃ s : Nat, 0 < s ∧ s * s ≤ D ∧ D ≤ (2 * s) * (2 * s) ∧
      ∃ A : AuxiliaryFamily H k s,
        ∀ j, (@DegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
            ((coefficient r + ρ) * (D : Rat) / (s : Rat))) ∧
          @CodegreeRatLE (A.count j) (A.Vertex j) (A.decEq j) (A.graph j)
            (ξ * (D : Rat) / (s : Rat))

theorem coefficient_ge_one {r : Nat} (hr : 2 ≤ r) : 1 ≤ coefficient r := by
  unfold coefficient
  have hone : (1 : Rat) ≤ ((r - 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega : 1 ≤ r - 1)
  have hnonneg : 0 ≤ (1 : Rat) / (r : Rat) :=
    Rational.div_nonneg (by decide) (Rat.natCast_pos.mpr (by omega))
  have h := Rational.add_le_add hone hnonneg
  simpa only [Rat.add_zero] using h

/-- Choose the two slacks in the proof of Theorem 1.1. -/
theorem positive_slacks {C ε : Rat} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ α ρ : Rat, 0 < α ∧ 0 < ρ ∧ (1 + α) * (C + ρ) < C + ε := by
  let ρ : Rat := ε / 2
  have htwo : (0 : Rat) < 2 := by decide
  have hρ : 0 < ρ := (Rat.lt_div_iff htwo).mpr (by simpa using hε)
  have hsum : 0 < C + ρ := by
    have h := (Rat.add_lt_add_left (c := C)).mpr hρ
    have hmono : 0 ≤ C + 0 := by simpa only [Rat.add_zero] using hC
    exact Rat.not_le.mp (fun hre => (Rat.not_le.mpr h) (Rat.le_trans hre hmono))
  let α : Rat := (ρ / 2) / (C + ρ)
  have hhalf : 0 < ρ / 2 := (Rat.lt_div_iff htwo).mpr (by simpa using hρ)
  have hα : 0 < α := (Rat.lt_div_iff hsum).mpr (by simpa using hhalf)
  refine ⟨α, ρ, hα, hρ, ?_⟩
  have hdbl (x : Rat) : x + x = x * 2 := by
    have htwoEq : (2 : Rat) = 1 + 1 := Rational.natCast_add 1 1
    rw [htwoEq, Rat.mul_add, Rat.mul_one]
  have hdouble : ρ + ρ = ε := by
    rw [hdbl]
    exact Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)
  have hstrict : ρ / 2 < ρ := (Rat.div_lt_iff htwo).mpr (by
    rw [← hdbl]
    simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := ρ)).mpr hρ)
  have hfinal : ρ + ρ / 2 < ε :=
    hdouble ▸ (Rat.add_lt_add_left (c := ρ)).mpr hstrict
  have hidentity : (1 + α) * (C + ρ) = C + (ρ + ρ / 2) := by
    rw [Rat.add_mul, Rat.one_mul]
    change C + ρ + ((ρ / 2) / (C + ρ)) * (C + ρ) = _
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hsum), Rat.add_assoc]
  rw [hidentity]
  exact (Rat.add_lt_add_left (c := C)).mpr hfinal

private theorem mul_le_of_squares_le {D s d₀ : Nat} (hs : s * s ≤ D)
    (hd₀ : d₀ * d₀ ≤ D) : d₀ * s ≤ D := by
  cases Nat.le_total d₀ s with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right s h) hs
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left d₀ h) hd₀

/-- The ratio `D/s` exceeds every fixed natural bound when `s ≤ √D`. -/
theorem ratio_ge_of_squares_le {D s d₀ : Nat} (hs : 0 < s) (hsD : s * s ≤ D)
    (hd₀ : d₀ * d₀ ≤ D) : (d₀ : Rat) ≤ (D : Rat) / (s : Rat) := by
  apply (Rational.le_div_iff (Rat.natCast_pos.mpr hs)).mpr
  rw [← Rational.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (mul_le_of_squares_le hsD hd₀)

private theorem ceil_toNat_cast {a : Rat} (ha : 0 ≤ a) : (a.ceil.toNat : Rat) = (a.ceil : Rat) := by
  have hi : 0 ≤ a.ceil := Rat.intCast_le_intCast.mp (Rat.le_trans ha Rat.le_ceil)
  change (((a.ceil.toNat : Nat) : Int) : Rat) = (a.ceil : Rat)
  rw [Int.toNat_of_nonneg hi]

/-- Section 6: a positive slack between the two coefficients absorbs the
    ceiling as soon as the degree bound is sufficiently large. -/
theorem ceiling_le_scaled_of_margin {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ∃ D₀ : Nat, ∀ {D s : Nat}, D₀ ≤ D → 0 < s → s * s ≤ D →
      (((a * (D : Rat) / (s : Rat)).ceil.toNat : Nat) : Rat) ≤ b * (D : Rat) / (s : Rat) := by
  let x := b - a
  have hx : 0 < x := (Rat.lt_iff_sub_pos a b).mp hab
  let N := (1 / x).ceil.toNat
  refine ⟨N * N, ?_⟩
  intro D s hDN hs hsD
  let scale := (D : Rat) / (s : Rat)
  have hscale : 0 ≤ scale := Rational.div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr hs)
  have hN : 1 / x ≤ (N : Rat) := by
    change 1 / x ≤ ((1 / x).ceil.toNat : Rat)
    rw [ceil_toNat_cast (Rational.div_nonneg (by decide) hx)]
    exact Rat.le_ceil
  have hp : 1 / x ≤ scale := Rat.le_trans hN (ratio_ge_of_squares_le hs hsD hDN)
  have hmargin : 1 ≤ scale * x := (Rational.div_le_iff hx).mp hp
  have hslack : a * scale + 1 ≤ b * scale := by
    rw [Rat.add_comm]
    apply (Rat.le_sub_iff).mp
    simpa only [x, Rat.mul_comm scale, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul] using hmargin
  have hnonneg : 0 ≤ a * scale := Rat.mul_nonneg ha hscale
  have hcast (c : Rat) : c * (D : Rat) / (s : Rat) = c * scale := by
    simp only [scale, Rat.div_def, Rat.mul_assoc]
  rw [hcast a, hcast b, ceil_toNat_cast hnonneg]
  exact Rat.le_trans (Rat.le_of_lt Rat.ceil_lt) hslack

/-- The complete rational deduction of the `r ≥ 2` case of Theorem 1.1.
    The colouring inputs are explicit theorem hypotheses. -/
theorem mainFor_of_kahn_auxiliary {k r : Nat} (hr : 2 ≤ r) (_hrk : r ≤ k)
    (kahn : Kahn k) (auxiliary : AuxiliaryReductionFor k r) : MainFor k r := by
  intro ε hε
  let C := coefficient r
  have hC : 1 ≤ C := coefficient_ge_one hr
  obtain ⟨α, ρ, hα, hρ, hmargin⟩ := positive_slacks
    (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hC) hε
  obtain ⟨ξ, hξ, d₀, hkahn⟩ := kahn α hα
  obtain ⟨D₁, haux⟩ := auxiliary ρ ξ hρ hξ
  refine ⟨max 1 (max D₁ (d₀ * d₀)), ?_⟩
  intro n V inst H D hD hUniform hSimple hDegree
  have hDpos : 0 < D := Nat.le_trans (Nat.le_max_left _ _) hD
  have hD₁ : D₁ ≤ D := Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) hD)
  have hd₀ : d₀ * d₀ ≤ D := Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _) hD)
  obtain ⟨s, hs, hsD, _, A, hA⟩ := haux H D hD₁ hUniform hSimple hDegree
  let d := (C + ρ) * (D : Rat) / (s : Rat)
  have hsRat : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
  have hfrac : (D : Rat) / (s : Rat) ≤ d := by
    have hCρ : 1 ≤ C + ρ := by
      simpa only [Rat.add_zero] using Rational.add_le_add hC (Rat.le_of_lt hρ)
    apply Rational.div_mono _ hsRat
    simpa using Rat.mul_le_mul_of_nonneg_right hCρ (Rat.natCast_nonneg (a := D))
  have hd : (d₀ : Rat) ≤ d := Rat.le_trans (ratio_ge_of_squares_le hs hsD hd₀) hfrac
  have localColourable : ∀ j, ∃ q : Nat, (q : Rat) ≤ (1 + α) * d ∧ (A.graph j).Colorable q := by
    intro j
    letI := A.decEq j
    have hcode : CodegreeRatLE (A.graph j) (ξ * d) := by
      intro u v huv
      have hb := (hA j).2 huv
      apply Rat.le_trans hb
      have hs' := Rat.mul_le_mul_of_nonneg_left hfrac (Rat.le_of_lt hξ)
      simpa only [Rat.div_def, Rat.mul_assoc] using hs'
    exact hkahn (A.graph j) d hd (A.rankLE j) (hA j).1 hcode
  let q (j : Fin s) := Classical.choose (localColourable j)
  have hcolour (j : Fin s) : (A.graph j).Colorable (q j) :=
    (Classical.choose_spec (localColourable j)).2
  let colour (j : Fin s) (e : {e : Fin n // A.group e = j}) : Fin (q j) :=
    Classical.choose (hcolour j) (A.edge j e)
  refine ⟨Transfer.colorCount q, Rat.le_of_lt
    (Transfer.colorCount_lt_finalBudget q D C ρ α ε hs hDpos hmargin
      (fun j => (Classical.choose_spec (localColourable j)).1)),
    Transfer.mergedColor A.group q colour, ?_⟩
  apply Transfer.mergedColor_proper A.group q colour (fun e v => v ∈ H.vertices e)
    (fun j e v => v ∈ (A.graph j).vertices (A.edge j e))
  · exact A.preserves
  · intro j e f he hmeet
    exact (Classical.choose_spec (hcolour j)) (fun h => he (A.injective j e f h)) hmeet

end AlonKim.Reduction
