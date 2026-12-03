import AlonKim.IncidenceMatrix

/-! The algebraic and variational steps at the end of Section 3.3. -/

namespace AlonKim.SimplexMarginals

open GradientEstimates

variable {n : Nat}

def sum (u : Vec n) : Rat := ((List.finRange n).map u).sum

def Simplex (u : Vec n) : Prop :=
  (∀ a, 0 ≤ u a) ∧ sum u = 1

def basis (a : Fin n) : Vec n := fun b => if a = b then 1 else 0

theorem basis_simplex (a : Fin n) : Simplex (basis a) := by
  constructor
  · intro b
    by_cases h : a = b
    · simp only [basis, if_pos h]
      decide
    · simp [basis, h]
  · exact Rational.sum_single (List.nodup_finRange n) (List.mem_finRange a) (fun _ => 1)

theorem dot_basis (v : Vec n) (a : Fin n) : dot v (basis a) = v a := by
  unfold dot basis
  have hmap :
      (List.finRange n).map (fun b => v b * (if a = b then 1 else 0)) =
        (List.finRange n).map (fun b => if a = b then v b else 0) := by
    apply List.map_congr_left
    intro b _
    by_cases h : a = b <;> simp [h]
  rw [hmap, Rational.sum_single (List.nodup_finRange n) (List.mem_finRange a)]

/-- Testing the projection inequality at each simplex vertex turns an
average lower bound into a coordinatewise lower bound. -/
theorem coordinate_lower_of_variational {u v : Vec n} {lower : Rat}
    (havg : lower ≤ dot v u)
    (hproj : ∀ y, Simplex y → 0 ≤ dot v (sub y u)) (a : Fin n) :
    lower ≤ v a := by
  have h := hproj (basis a) (basis_simplex a)
  rw [IncidenceMatrix.dot_sub, dot_basis] at h
  exact Rat.le_trans havg ((Rat.le_iff_sub_nonneg _ _).mpr h)

def profit (u x : Vec n) (ζ : Rat) : Vec n :=
  fun a => (u a + ζ / (n : Rat)) / x a

def ratio (p x : Vec n) : Vec n := fun a => p a / x a

theorem profit_pos {u x : Vec n} (hu : Simplex u) {ζ : Rat} (hζ : 0 < ζ)
    (hx : ∀ a, 0 < x a) (a : Fin n) : 0 < profit u x ζ a := by
  have hn : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr (by have := a.isLt; omega)
  have hperturb : 0 < ζ / (n : Rat) := by
    apply (Rat.lt_div_iff hn).mpr
    simpa using hζ
  have hu' := hu.1 a
  unfold profit
  apply (Rat.lt_div_iff (hx a)).mpr
  rw [Rat.zero_mul]
  grind

theorem input_profit_sum {u x : Vec n} (hu : Simplex u) (hn : 0 < n)
    (hx : ∀ a, 0 < x a) (ζ : Rat) : dot (profit u x ζ) x = 1 + ζ := by
  unfold dot profit
  have hcancel (a : Fin n) :
      (u a + ζ / (n : Rat)) / x a * x a = u a + ζ / (n : Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (hx a))
  simp only [hcancel]
  rw [Rational.sum_add, Rational.sum_const, List.length_finRange]
  rw [Rat.mul_comm (n : Rat), Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hn))]
  exact congrArg (· + ζ) hu.2

theorem output_profit_sum (u p x : Vec n) (ζ : Rat) :
    dot (profit u x ζ) p =
      dot (ratio p x) u + sum (ratio p x) * (ζ / (n : Rat)) := by
  unfold dot profit ratio sum
  rw [← Rational.sum_mul, ← Rational.sum_add]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Rat.div_def]
  grind

/-- Given the profit lower bound and the projection certificate at the
fixed point, derive the required inequality for each marginal ratio. -/
theorem ratio_lower_of_profit_and_variational {u p x : Vec n}
    (hu : Simplex u) (hn : 0 < n) (hx : ∀ a, 0 < x a)
    {ζ β B : Rat} (hζ : 0 ≤ ζ) (hβ : 0 ≤ β)
    (hprofit : β * dot (profit u x ζ) x ≤ dot (profit u x ζ) p)
    (hcap : ∀ a, ratio p x a ≤ B)
    (hproj : ∀ y, Simplex y → 0 ≤ dot (ratio p x) (sub y u)) (a : Fin n) :
    β - ζ * B ≤ ratio p x a := by
  apply coordinate_lower_of_variational _ hproj a
  rw [input_profit_sum hu hn hx, output_profit_sum u p x ζ] at hprofit
  have hterms : sum (ratio p x) ≤ (n : Rat) * B := by
    unfold sum
    have h := Rational.sum_le_sum (xs := List.finRange n) (fun j _ => hcap j)
    rwa [Rational.sum_const, List.length_finRange] at h
  have hn' := Rat.natCast_pos.mpr hn
  have hs := Rat.mul_le_mul_of_nonneg_right hterms (Rational.div_nonneg hζ hn')
  have hcancel := Rat.div_mul_cancel (a := ζ) (Rat.ne_of_gt hn')
  have hreorder : (n : Rat) * B * (ζ / (n : Rat)) = ζ * B := by grind
  rw [hreorder] at hs
  have hpert := Rat.mul_nonneg hβ hζ
  grind

/-- A distance minimizer for the projection of `u - v` onto the simplex
has the variational certificate used in Section 3.3. -/
theorem variational_of_projection {u v : Vec n} (hu : Simplex u)
    (hproj : ∀ y, Simplex y → sqNorm (sub u (sub u v)) ≤ sqNorm (sub y (sub u v))) :
    ∀ y, Simplex y → 0 ≤ dot v (sub y u) := by
  intro y hy
  apply Rational.le_of_not_lt
  intro hg
  let d := sub y u
  let Q := sqNorm d
  let g := dot v d
  have hQ : 0 ≤ Q := sqNorm_nonneg _
  have hQ1 : 0 < Q + 1 := by
    rw [Rat.add_comm]
    exact Rational.one_add_pos hQ
  have hneg : 0 < -g := by
    change g < 0 at hg
    exact (Rat.lt_neg_iff).mpr (by simpa only [Rat.neg_zero] using hg)
  let t := min 1 (-g / (Q + 1))
  have htpos : 0 < t := by
    have hpos : 0 < -g / (Q + 1) := (Rat.lt_div_iff hQ1).mpr
      (by simpa only [Rat.zero_mul] using hneg)
    dsimp only [t]
    grind
  have ht1 : t ≤ 1 := by dsimp only [t]; grind
  have htQ : t * Q ≤ -g := by
    have hfrac : t ≤ -g / (Q + 1) := by dsimp only [t]; grind
    have h1 := (Rational.le_div_iff hQ1).mp hfrac
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (show Q ≤ Q + 1 by grind) (Rat.le_of_lt htpos)
    exact Rat.le_trans h2 h1
  let z : Vec n := fun i => (1 - t) * u i + t * y i
  have hz : Simplex z := by
    have ht0 := Rat.le_of_lt htpos
    have h1 : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg _ _).mp ht1
    refine ⟨fun i => Rat.add_nonneg (Rat.mul_nonneg h1 (hu.1 i)) (Rat.mul_nonneg ht0 (hy.1 i)), ?_⟩
    unfold sum z
    have hzmap : (List.finRange n).map (fun i => (1 - t) * u i + t * y i) =
        (List.finRange n).map (fun i => u i * (1 - t) + y i * t) := by
      apply List.map_congr_left
      intro i _
      rw [Rat.mul_comm (1 - t), Rat.mul_comm t]
    rw [hzmap, Rational.sum_add, Rational.sum_mul, Rational.sum_mul]
    change sum u * (1 - t) + sum y * t = 1
    rw [hu.2, hy.2, Rat.one_mul, Rat.one_mul, Rat.sub_add_cancel]
  have hbase : sub u (sub u v) = v := by
    funext i
    simp only [sub]
    grind
  have hnorm : sqNorm (sub z (sub u v)) = sqNorm v + g * (2 * t) + Q * (t * t) := by
    dsimp only [g, Q, sqNorm, dot]
    rw [← Rational.sum_mul, ← Rational.sum_add, ← Rational.sum_mul, ← Rational.sum_add]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [sub, z, d]
    grind
  have hm := hproj z hz
  rw [hbase, hnorm] at hm
  have hpositive := Rat.mul_pos htpos hneg
  have hscaled := Rat.mul_le_mul_of_nonneg_left htQ (Rat.le_of_lt htpos)
  grind

def profitFactor (δ : Rat) : Rat := (1 - δ) ^ (3 : Nat) * (1 - 3 * δ) / (1 + δ)

theorem profitFactor_lower {δ : Rat} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 8) :
    1 - 7 * δ ≤ profitFactor δ := by
  have h1 : 0 ≤ 1 - 3 * δ := by
    have hE := Rat.div_mul_cancel (a := (1 : Rat)) (b := (8 : Rat)) (by decide)
    grind
  have hδ2 := Rational.square_nonneg δ
  have h3 : 0 ≤ 3 - δ := by
    have hE := Rat.div_mul_cancel (a := (1 : Rat)) (b := (8 : Rat)) (by decide)
    grind
  have hprod := Rat.mul_nonneg hδ2 h3
  have hP : 1 - 3 * δ ≤ (1 - δ) ^ (3 : Nat) := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind
  have hP' := Rat.mul_le_mul_of_nonneg_right hP h1
  have hsq := Rational.square_nonneg (3 * δ)
  unfold profitFactor
  apply (Rational.le_div_iff (Rational.one_add_pos hδ)).mpr
  have hbound : (1 - 7 * δ) * (1 + δ) ≤ (1 - 3 * δ) * (1 - 3 * δ) := by grind
  exact Rat.le_trans hbound hP'

/-- Explicit margins for the last parameter choice in Proposition 3.2. -/
theorem exists_profit_margins {η C : Rat} (hη : 0 < η) (hηsmall : η < 1 / 4)
    (hC : 0 < C) :
    ∃ δ ζ : Rat, 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < ζ ∧
      (1 - η) / C ≤ profitFactor δ / C - ζ / C := by
  let δ := η / 14
  let ζ := η / 2
  have hδ : 0 < δ := (Rat.lt_div_iff (by decide : (0 : Rat) < 14)).mpr
    (by simpa only [Rat.zero_mul] using hη)
  have hζ : 0 < ζ := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by simpa only [Rat.zero_mul] using hη)
  have δ14 : δ * 14 = η := Rat.div_mul_cancel (by decide)
  have ζ2 : ζ * 2 = η := Rat.div_mul_cancel (by decide)
  have hSmall : δ ≤ 1 / 8 := by
    have h4 := Rat.div_mul_cancel (a := (1 : Rat)) (b := (4 : Rat)) (by decide)
    have h8 := Rat.div_mul_cancel (a := (1 : Rat)) (b := (8 : Rat)) (by decide)
    grind
  have hfactor := profitFactor_lower (Rat.le_of_lt hδ) hSmall
  have hlim : 1 - η + ζ ≤ profitFactor δ := by grind
  refine ⟨δ, ζ, hδ, hSmall, hζ, ?_⟩
  apply (Rat.le_sub_iff).mpr
  have h := Rational.div_mono hlim hC
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def] at h
  exact h

end AlonKim.SimplexMarginals
