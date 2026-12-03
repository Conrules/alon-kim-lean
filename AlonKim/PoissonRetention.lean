import AlonKim.Thinning

/-! The moment and cutoff calculation behind (3.11) in Section 3.3.
The size-bias identity and probabilistic inputs are explicit hypotheses. -/

namespace AlonKim.PoissonRetention

open LocalSelection

variable {Ω V : Type}

def Good (vertices : List V) (load : V → Ω → Rat) (cutoff : Rat) (o : Ω) : Prop :=
  ∀ v ∈ vertices, load v o ≤ cutoff

/-- At a bounded retention cap, one only needs the adjacent-mass
recurrence below the cap to justify the Poisson shift. Mass at the cap
has no shifted contribution if the test is zero above that cap. -/
theorem prefix_size_bias (limit : Nat) (mass test : Nat → Rat) (intensity : Rat)
    (hzero : test (limit + 1) = 0)
    (hrel : ∀ j < limit, mass (j + 1) * ((j + 1 : Nat) : Rat) = intensity * mass j) :
    ratSum (List.range (limit + 1)) (fun j => mass j * (j : Rat) * test j) =
      intensity * ratSum (List.range (limit + 1)) (fun j => mass j * test (j + 1)) := by
  unfold ratSum
  have htail :
      ((List.range (limit + 1)).map (fun j => mass j * test (j + 1))).sum =
        ((List.range limit).map (fun j => mass j * test (j + 1))).sum := by
    rw [List.range_succ, List.map_append, Rational.sum_append]
    simp [hzero, Rat.add_zero]
  rw [htail, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Rat.natCast_ofNat, Rat.mul_zero, Rat.zero_mul, Rat.zero_add,
    Function.comp_def, Nat.succ_eq_add_one]
  rw [Rat.mul_comm intensity, ← Rational.sum_mul]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [hrel j (List.mem_range.mp hj)]
  grind

/-- Chebyshev's inequality is sufficient for the union-bound step in
the manuscript's lower bound. -/
theorem good_probability_ge (law : FiniteLaw Ω) (vertices : List V)
    (load : V → Ω → Rat) {m u δ cutoff : Rat}
    (hu : 0 < u) (hcut : m + u ≤ cutoff)
    (hmean : ∀ v ∈ vertices, law.expectation (load v) ≤ m)
    (hvar : ∀ v ∈ vertices, law.variance (load v) ≤ m)
    (hbudget : (vertices.length : Rat) * m ≤ δ * (u * u)) :
    1 - δ ≤ law.probability (Good vertices load cutoff) := by
  let bad (v : V) (o : Ω) : Prop := cutoff < load v o
  let failure (o : Ω) : Prop := ∃ v ∈ vertices, bad v o
  have hu2 := Rat.mul_pos hu hu
  have perVertex (v : V) (hv : v ∈ vertices) :
      law.probability (bad v) ≤ m / (u * u) := by
    apply (Rational.le_div_iff hu2).mpr
    apply Rat.le_trans _ (hvar v hv)
    apply law.probability_tail_mul_le_variance (load v) (Rat.le_of_lt hu)
    intro o _ ho
    have hμ := hmean v hv
    change cutoff < load v o at ho
    grind
  have hfail := law.probability_exists_mem_le vertices bad
  have hsum : ratSum vertices (law.probability ∘ bad) ≤
      (vertices.length : Rat) * m / (u * u) := by
    have h := Rational.sum_le_sum (xs := vertices) (fun v hv => perVertex v hv)
    rw [Rational.sum_const] at h
    change ratSum vertices (law.probability ∘ bad) ≤ _ at h
    have heq :
        (vertices.length : Rat) * (m / (u * u)) =
          (vertices.length : Rat) * m / (u * u) := by
      simp only [Rat.div_def, Rat.mul_assoc]
    rwa [heq] at h
  have hsmall : law.probability failure ≤ δ :=
    Rat.le_trans hfail (Rat.le_trans hsum ((Rational.div_le_iff hu2).mpr hbudget))
  have heq : Good vertices load cutoff = (fun o => ¬ failure o) := by
    funext o
    apply propext
    constructor
    · rintro h ⟨v, hv, hlo⟩
      exact (Rat.not_lt.mpr (h v hv)) hlo
    · intro no v hv
      exact Rat.not_lt.mp (fun hlo => no ⟨v, hv, hlo⟩)
  rw [heq, Thinning.probability_complement]
  grind

/-- The (3.11) lower and upper marginals from the shifted expectation
and the stated bounds on the mean, variance and mark cap. -/
theorem retained_marginal_bounds (law : FiniteLaw Ω) (vertices : List V)
    (load : V → Ω → Rat) (retainedWeight : Ω → Rat)
    {m M x δ u : Rat} (hM : 0 < M) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hδ1 : δ ≤ 1 / 2) (hu : 0 < u)
    (hMrng : m ≤ M ∧ M ≤ (1 + 2 * δ) * m) (hcut : m + u ≤ M - 1)
    (hmean : ∀ v ∈ vertices, law.expectation (load v) ≤ m)
    (hvar : ∀ v ∈ vertices, law.variance (load v) ≤ m)
    (hbudget : (vertices.length : Rat) * m ≤ δ * (u * u))
    (hshift : law.expectation retainedWeight =
      (m / M) * x * law.probability (Good vertices load (M - 1))) :
    (1 - 3 * δ) * x ≤ law.expectation retainedWeight ∧ law.expectation retainedWeight ≤ x := by
  let p := law.probability (Good vertices load (M - 1))
  have hplow : 1 - δ ≤ p := good_probability_ge law vertices load hu hcut hmean hvar hbudget
  have hpup : p ≤ 1 := law.probability_le_one _
  have hp0 : 0 ≤ p := law.probability_nonneg _
  have hδ2 := Rational.square_nonneg δ
  have hδhalf := Rat.div_mul_cancel (a := (1 : Rat)) (b := (2 : Rat)) (by decide)
  have hpos : 0 ≤ 1 - 2 * δ := by grind
  have hpos' : 0 ≤ 1 - δ := by grind
  have hmul : (1 - 2 * δ) * M ≤ m := by
    have h := Rat.mul_le_mul_of_nonneg_left hMrng.2 hpos
    apply Rat.le_trans h
    rw [← Rat.mul_assoc]
    have hfactor : (1 - 2 * δ) * (1 + 2 * δ) ≤ 1 := by grind
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hfactor hm
  have hlow := (Rational.le_div_iff hM).mpr hmul
  have hup : m / M ≤ 1 := (Rational.div_le_iff hM).mpr (by simpa only [Rat.one_mul] using hMrng.1)
  rw [hshift]
  change (1 - 3 * δ) * x ≤ m / M * x * p ∧ m / M * x * p ≤ x
  constructor
  · have hproduct := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlow hpos')
      (Rat.mul_le_mul_of_nonneg_left hplow (Rational.div_nonneg hm hM))
    have hsimple : 1 - 3 * δ ≤ (1 - 2 * δ) * (1 - δ) := by grind
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hsimple hproduct) hx
    rwa [Rat.mul_assoc, Rat.mul_comm p, ← Rat.mul_assoc] at h
  · have hproduct := Rat.mul_le_mul_of_nonneg_right hup hp0
    have hx' := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (by simpa only [Rat.one_mul] using hproduct) hpup) hx
    simpa only [Rat.one_mul, Rat.mul_assoc, Rat.mul_comm p] using hx'

private theorem natural_ceiling_cast {x : Rat} (hx : 0 ≤ x) :
    (x.ceil.toNat : Rat) = (x.ceil : Rat) := by
  have hi : 0 ≤ x.ceil := Rat.intCast_le_intCast.mp (Rat.le_trans hx Rat.le_ceil)
  change (((x.ceil.toNat : Nat) : Int) : Rat) = (x.ceil : Rat)
  rw [Int.toNat_of_nonneg hi]

/-- A sufficiently large sample intensity meets the joint cap and
variance-budget inequalities uniformly for all parts of rank at most r. -/
theorem exists_cap_parameters (r : Nat) {δ : Rat} (hδ : 0 < δ) :
    ∃ m₀ : Nat, ∀ m ≥ m₀, ∃ M : Nat, ∃ u : Rat,
      M = (((1 + δ) * (m : Rat)).ceil).toNat ∧
      0 < M ∧ 0 < u ∧
      (m : Rat) ≤ (M : Rat) ∧ (M : Rat) ≤ (1 + 2 * δ) * (m : Rat) ∧
      (m : Rat) + u ≤ (M : Rat) - 1 ∧
      (r : Rat) * (m : Rat) ≤ δ * (u * u) := by
  let δ3 := δ * δ * δ
  have hδ3 : 0 < δ3 := Rat.mul_pos (Rat.mul_pos hδ hδ) hδ
  let X := max (2 / δ) (4 * (r : Rat) / δ3)
  have hX : 0 ≤ X := by
    have h2 := Rational.div_nonneg (by decide : (0 : Rat) ≤ 2) hδ
    dsimp only [X]
    grind
  let m₀ := max 1 X.ceil.toNat
  refine ⟨m₀, ?_⟩
  intro m hm
  have hm0 : 0 < m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hmR : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr hm0
  have hXbound : X ≤ (m : Rat) := by
    apply Rat.le_trans (a := X) (b := (X.ceil.toNat : Rat))
    · rw [natural_ceiling_cast hX]
      exact Rat.le_ceil
    · exact Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hm)
  have hδm : 2 ≤ δ * (m : Rat) := by
    have hX2 : 2 / δ ≤ X := by dsimp only [X]; grind
    have h := (Rational.div_le_iff hδ).mp (Rat.le_trans hX2 hXbound)
    simpa only [Rat.mul_comm (m : Rat)] using h
  have hr : 4 * (r : Rat) ≤ δ3 * (m : Rat) := by
    have hXr : 4 * (r : Rat) / δ3 ≤ X := by dsimp only [X]; grind
    have h := (Rational.div_le_iff hδ3).mp (Rat.le_trans hXr hXbound)
    simpa only [Rat.mul_comm (m : Rat)] using h
  let u := δ * (m : Rat) / 2
  have hu : 0 < u := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by simpa only [Rat.zero_mul] using Rat.mul_pos hδ hmR)
  have huEq : u * 2 = δ * (m : Rat) := Rat.div_mul_cancel (by decide)
  let Y := (1 + δ) * (m : Rat)
  have hY : 0 ≤ Y :=
    Rat.mul_nonneg (Rat.le_of_lt (Rational.one_add_pos (Rat.le_of_lt hδ))) (Rat.le_of_lt hmR)
  let M := Y.ceil.toNat
  have hlo : Y ≤ (M : Rat) := by
    rw [show (M : Rat) = (Y.ceil : Rat) from natural_ceiling_cast hY]
    exact Rat.le_ceil
  have hhi : (M : Rat) < Y + 1 := by
    rw [show (M : Rat) = (Y.ceil : Rat) from natural_ceiling_cast hY]
    exact Rat.ceil_lt
  have hδm0 := Rat.mul_nonneg (Rat.le_of_lt hδ) (Rat.le_of_lt hmR)
  have hmM : (m : Rat) ≤ (M : Rat) := by dsimp only [Y] at hlo; grind
  have hM : 0 < M := Rat.natCast_pos.mp (Rational.lt_of_lt_of_le hmR hmM)
  have hMhi : (M : Rat) ≤ (1 + 2 * δ) * (m : Rat) := by
    dsimp only [Y] at hhi
    grind
  have hgap : (m : Rat) + u ≤ (M : Rat) - 1 := by
    dsimp only [Y] at hlo
    grind
  have hbudget : (r : Rat) * (m : Rat) ≤ δ * (u * u) := by
    have h := Rat.mul_le_mul_of_nonneg_right hr (Rat.le_of_lt hmR)
    have heq : δ3 * (m : Rat) * (m : Rat) = 4 * (δ * (u * u)) := by
      have ht : δ * (m : Rat) = u * 2 := huEq.symm
      have hp := congrArg (fun z : Rat => δ * (z * z)) ht
      change δ * ((δ * (m : Rat)) * (δ * (m : Rat))) = δ * ((u * 2) * (u * 2)) at hp
      dsimp only [δ3]
      grind
    rw [heq] at h
    apply Rat.le_of_mul_le_mul_left _ (by decide : (0 : Rat) < 4)
    rwa [← Rat.mul_assoc]
  exact ⟨M, u, rfl, hM, hu, hmM, hMhi, hgap, hbudget⟩

end AlonKim.PoissonRetention
