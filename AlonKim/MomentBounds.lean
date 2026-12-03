import AlonKim.ProductLaw

/-! Rational concentration for sums of bounded independent inputs.
The ordered distinct moments give a tail bound sufficient for the two
local-lemma applications without introducing an exponential function. -/

namespace AlonKim.MomentBounds

open LocalSelection (FiniteLaw ratSum ratSum_congr ratSum_mono
  ratSum_nonneg ratSum_mul_left ratSum_cons)
open ProductLaw (Configuration value product DependsOnValue)

variable {I A : Type}

/-- Each summand reads its own set of independent inputs. This includes the
    sample-by-sample functions of the first local-lemma application, as well
    as one-coordinate indicators in the second application. -/
structure IndependentSummands (A I : Type) (n : Nat) where
  get : I → Configuration A n → Rat
  reads : I → Fin n → Bool
  depends : ∀ i, DependsOnValue (reads i) (get i)
  disjoint : ∀ ⦃i j⦄, i ≠ j → ∀ z, reads i z = true → reads j z = false

namespace IndependentSummands

/-- The summand with index `i` depends only on input coordinate `i`. -/
def coordinate {n : Nat} (w : Fin n → A → Rat) : IndependentSummands A (Fin n) n where
  get i o := w i (value o i)
  reads i j := decide (j = i)
  depends i x y h := congrArg (w i) (h i (decide_eq_true rfl))
  disjoint := by
    intro i j hne z hz
    have hzi := of_decide_eq_true hz
    subst z
    exact decide_eq_false hne

/-- Apply a deterministic transformation to each summand. -/
def map {n : Nat} (w : IndependentSummands A I n) (f : I → Rat → Rat) :
    IndependentSummands A I n where
  get i o := f i (w.get i o)
  reads := w.reads
  depends i x y h := congrArg (f i) (w.depends i x y h)
  disjoint := w.disjoint

end IndependentSummands

/-- Sum the product of the entries over ordered choices of distinct positions. -/
def distinctMoment [DecidableEq I] (xs : List I) (f : I → Rat) : Nat → Rat
  | 0 => 1
  | m+1 => ratSum xs (fun i => f i * distinctMoment (xs.erase i) f m)

private theorem sum_erase [DecidableEq I] {xs : List I} {i : I}
    (hi : i ∈ xs) (f : I → Rat) : ratSum xs f = f i + ratSum (xs.erase i) f := by
  rw [← ratSum_cons]
  have hperm {L M : List I} (hp : L.Perm M) : ratSum L f = ratSum M f := by
    induction hp with
    | nil => rfl
    | cons a _ ih => rw [ratSum_cons, ratSum_cons, ih]
    | swap a b ys =>
      simp only [ratSum_cons, ← Rat.add_assoc, Rat.add_comm (f a) (f b)]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hperm (List.perm_cons_erase hi)

private theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (m : Nat) :
    a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem not_neg [DecidableEq I] (xs : List I) (f : I → Rat)
    (hn : ∀ i ∈ xs, 0 ≤ f i) (m : Nat) : 0 ≤ distinctMoment xs f m := by
  induction m generalizing xs with
  | zero => exact (by decide : (0 : Rat) ≤ 1)
  | succ m ih =>
    rw [distinctMoment]
    exact ratSum_nonneg fun i hi => Rat.mul_nonneg (hn i hi)
      (ih _ fun j hj => hn j (List.erase_subset hj))

private theorem le_sum_pow [DecidableEq I] (xs : List I) (f : I → Rat)
    (hn : ∀ i ∈ xs, 0 ≤ f i) (m : Nat) :
    distinctMoment xs f m ≤ (ratSum xs f) ^ m := by
  induction m generalizing xs with
  | zero => simp [distinctMoment, Rat.pow_zero]
  | succ m ih =>
    rw [distinctMoment, Rat.pow_succ, ← ratSum_mul_left]
    apply ratSum_mono
    intro i hi
    rw [Rat.mul_comm ((ratSum xs f) ^ m)]
    have hyp : ∀ j ∈ xs.erase i, 0 ≤ f j := fun j hj => hn j (List.erase_subset hj)
    have hsub : ratSum (xs.erase i) f ≤ ratSum xs f := by
      rw [sum_erase hi]
      simpa only [Rat.zero_add] using
        (Rat.add_le_add_right (c := ratSum (xs.erase i) f)).mpr (hn i hi)
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.le_trans (ih _ hyp) (pow_mono (ratSum_nonneg hyp) hsub m)) (hn i hi)

private theorem pow_le_distinct [DecidableEq I] (xs : List I) (f : I → Rat)
    (hf : ∀ i ∈ xs, 0 ≤ f i ∧ f i ≤ 1) (t : Rat) (ht : 0 ≤ t)
    (m : Nat) (hs : (m : Rat) + t ≤ ratSum xs f) :
    t ^ m ≤ distinctMoment xs f m := by
  induction m generalizing xs with
  | zero => simp [distinctMoment, Rat.pow_zero]
  | succ m ih =>
    rw [distinctMoment, Rat.pow_succ, Rat.mul_comm (t ^ m)]
    have hSum : t ≤ ratSum xs f := Rat.le_trans
      (by simpa only [Rat.zero_add] using
        (Rat.add_le_add_right (c := t)).mpr (Rat.natCast_nonneg (a := m+1))) hs
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hSum (Rat.pow_nonneg ht))
    rw [Rat.mul_comm (ratSum xs f), ← ratSum_mul_left]
    apply ratSum_mono
    intro i hi
    rw [Rat.mul_comm (t ^ m)]
    have hErase : (m : Rat) + t ≤ ratSum (xs.erase i) f := by
      have hCount : ((m : Rat) + t) + f i ≤ ratSum xs f := by
        apply Rat.le_trans ((Rat.add_le_add_left).mpr (hf i hi).2)
        have hcast : ((m : Rat) + t) + 1 = ((m + 1 : Nat) : Rat) + t := by
          rw [Rational.natCast_add]
          change ((m : Rat) + t) + 1 = ((m : Rat) + 1) + t
          ac_rfl
        rwa [hcast]
      rw [sum_erase hi, Rat.add_comm (f i)] at hCount
      exact (Rat.add_le_add_right).mp hCount
    exact Rat.mul_le_mul_of_nonneg_left
      (ih _ (fun j hj => hf j (List.erase_subset hj)) hErase) (hf i hi).1

private theorem distinctMoment_congr [DecidableEq I] (xs : List I) {f g : I → Rat}
    (h : ∀ i ∈ xs, f i = g i) (m : Nat) :
    distinctMoment xs f m = distinctMoment xs g m := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih =>
    simp only [distinctMoment]
    apply ratSum_congr
    intro i hi
    rw [h i hi, ih _ (fun i hi => h i (List.erase_subset hi))]

/-- Each summand is a function of one independent coordinate. The expectation
    of each ordered distinct moment equals that moment of the coordinate means. -/
theorem expectation_distinctMoment {n : Nat} (laws : Fin n → FiniteLaw A)
    [DecidableEq I] (w : IndependentSummands A I n) (xs : List I) (hnd : xs.Nodup) (m : Nat) :
    (product laws).expectation (fun o => distinctMoment xs (fun i => w.get i o) m) =
      distinctMoment xs (fun i => (product laws).expectation (w.get i)) m := by
  induction m generalizing xs with
  | zero => simp only [distinctMoment, FiniteLaw.expectation_const]
  | succ m ih =>
    simp only [distinctMoment, FiniteLaw.expectation_sum]
    apply ratSum_congr
    intro i hi
    let readsRest : Fin n → Bool := fun z => (xs.erase i).any (fun j => w.reads j z)
    have hRest : DependsOnValue readsRest
        (fun o => distinctMoment (xs.erase i) (fun j => w.get j o) m) := by
      intro x y h
      exact distinctMoment_congr _ (fun j hj => w.depends j x y
        (fun z hz => h z (List.any_eq_true.mpr ⟨j, hj, hz⟩))) m
    have hdisjoint : ∀ z : Fin n, w.reads i z = true → readsRest z = false := by
      intro z hz
      cases he : readsRest z with
      | false => rfl
      | true =>
        obtain ⟨j, hj, hjz⟩ := List.any_eq_true.mp he
        have hji := (List.Nodup.mem_erase_iff hnd).mp hj
        have hjfalse := w.disjoint (Ne.symm hji.1) z hz
        rw [hjfalse] at hjz
        contradiction
    rw [ProductLaw.expectation_independent_of_disjoint laws _ _ _ _ (w.depends i) hRest hdisjoint]
    rw [ih _ (List.erase_sublist.nodup hnd)]

private theorem div_pow_cancel {a b : Rat} (hb : b ≠ 0) (m : Nat) :
    (a / b) ^ m * b ^ m = a ^ m := by
  induction m with
  | zero => simp only [Rat.pow_zero, Rat.one_mul]
  | succ m ih =>
    simp only [Rat.pow_succ]
    have he : ((a / b) ^ m * (a / b)) * (b ^ m * b) =
        ((a / b) ^ m * b ^ m) * ((a / b) * b) := by
      simp only [Rat.mul_assoc]
      rw [← Rat.mul_assoc (a / b), Rat.mul_comm (a / b) (b ^ m), Rat.mul_assoc]
    rw [he, ih, Rat.div_mul_cancel hb]

/-- For independent `[0,1]` summands, the upper tail at scale `m+t` is at most
    `(μ/t)^m`, where `μ` is the mean. Choose `m` proportional to the upper-tail
    gap to obtain a geometric bound. -/
theorem probability_sum_ge {n : Nat} (laws : Fin n → FiniteLaw A)
    [DecidableEq I] (w : IndependentSummands A I n) (xs : List I) (hnd : xs.Nodup)
    (hb : ∀ i ∈ xs, ∀ o ∈ (product laws).outcomes, 0 ≤ w.get i o ∧ w.get i o ≤ 1)
    (m : Nat) {t : Rat} (ht : 0 < t) :
    (product laws).probability (fun o => (m : Rat) + t ≤ ratSum xs (fun i => w.get i o)) ≤
      (ratSum xs (fun i => (product laws).expectation (w.get i)) / t) ^ m := by
  classical
  let L := product laws
  let f (o : Configuration A n) (i : I) := w.get i o
  let Tail (o : Configuration A n) : Prop := (m : Rat) + t ≤ ratSum xs (f o)
  have hlower : t ^ m * L.probability Tail ≤
      L.expectation (fun o => distinctMoment xs (f o) m) := by
    rw [← L.expectation_indicator Tail]
    apply L.expectation_mono
    intro o ho
    by_cases he : Tail o
    · simp only [if_pos he]
      exact pow_le_distinct xs (f o) (fun i hi => hb i hi o ho) _ (Rat.le_of_lt ht) m he
    · simp only [if_neg he]
      exact not_neg xs (f o) (fun i hi => (hb i hi o ho).1) m
  have hupper : L.expectation (fun o => distinctMoment xs (f o) m) ≤
      (ratSum xs (fun i => L.expectation (fun o => f o i))) ^ m := by
    rw [expectation_distinctMoment laws w xs hnd]
    apply le_sum_pow
    intro i hi
    have h := L.expectation_mono (f := fun _ => 0) (g := fun o => f o i)
      (fun o ho => (hb i hi o ho).1)
    rwa [L.expectation_const] at h
  change L.probability Tail ≤ (ratSum xs (fun i => L.expectation (fun o => f o i)) / t) ^ m
  apply Rat.le_of_mul_le_mul_right (c := t ^ m) _ (Rat.pow_pos ht)
  rw [div_pow_cancel (Rat.ne_of_gt ht), Rat.mul_comm (L.probability Tail)]
  exact Rat.le_trans hlower hupper

private theorem halving (a : Rat) : a / 2 + a / 2 = a := by
  have h : (2 : Rat) = 1 + 1 := Rational.natCast_add 1 1
  calc
    a / 2 + a / 2 = (a / 2) * 2 := by
      rw [h, Rat.mul_add, Rat.mul_one]
    _ = a := Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)

private theorem cancel_scale {a b x : Rat} (hx : x ≠ 0) : (a * x) / (b * x) = a / b := by
  simp only [Rat.div_def, Rat.inv_mul_rev]
  rw [← Rat.mul_assoc, Rat.mul_assoc a, Rat.mul_inv_cancel _ hx, Rat.mul_one]

/-- A mean bound at scale `S` and an additive gap `δ*S` give a geometric
    upper-tail bound, with any natural exponent at most half that gap. -/
theorem probability_sum_ge_scaled {n : Nat} (laws : Fin n → FiniteLaw A)
    [DecidableEq I] (w : IndependentSummands A I n) (xs : List I) (hnd : xs.Nodup)
    (hb : ∀ i ∈ xs, ∀ o ∈ (product laws).outcomes, 0 ≤ w.get i o ∧ w.get i o ≤ 1)
    {S β δ : Rat} (hS : 0 < S) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (m : Nat) (hm : (m : Rat) ≤ (δ / 2) * S)
    (hMean : ratSum xs (fun i => (product laws).expectation (w.get i)) ≤ β * S) :
    (product laws).probability (fun o => (β + δ) * S ≤ ratSum xs (fun i => w.get i o)) ≤
      (β / (β + δ / 2)) ^ m := by
  let γ := β + δ / 2
  have hhalf : 0 < δ / 2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by simpa using hδ)
  have hγ : 0 < γ := by
    exact Rational.lt_of_lt_of_le hhalf (by
      simpa only [γ, Rat.zero_add] using (Rat.add_le_add_right (c := δ / 2)).mpr hβ)
  have ht := Rat.mul_pos hγ hS
  have hMargin : (m : Rat) + γ * S ≤ (β + δ) * S := by
    apply Rat.le_trans ((Rat.add_le_add_right).mpr hm)
    have he : (δ / 2) * S + γ * S = (β + δ) * S := by
      rw [← Rat.add_mul]
      have hγ' : δ / 2 + γ = β + δ := by
        change δ / 2 + (β + δ / 2) = β + δ
        rw [Rat.add_left_comm, halving]
      rw [hγ']
    rw [he]
    exact Rat.le_refl
  have hUpper := probability_sum_ge laws w xs hnd hb m ht
  have hsubset := (product laws).probability_mono
    (event := fun o => (β + δ) * S ≤ ratSum xs (fun i => w.get i o))
    (larger := fun o => (m : Rat) + γ * S ≤ ratSum xs (fun i => w.get i o))
    (fun _ _ h => Rat.le_trans hMargin h)
  apply Rat.le_trans hsubset (Rat.le_trans hUpper ?_)
  have hmeanNonneg : 0 ≤ ratSum xs (fun i => (product laws).expectation (w.get i)) := by
    apply ratSum_nonneg
    intro i hi
    have h := (product laws).expectation_mono (f := fun _ => 0) (g := w.get i)
      (fun o ho => (hb i hi o ho).1)
    rwa [FiniteLaw.expectation_const] at h
  have hPow := pow_mono (Rational.div_nonneg hmeanNonneg ht) (Rational.div_mono hMean ht) m
  rwa [cancel_scale (Rat.ne_of_gt hS)] at hPow

private theorem sum_complement (xs : List I) (w : I → Rat) :
    ratSum xs (fun i => 1 - w i) = (xs.length : Rat) - ratSum xs w := by
  induction xs with
  | nil => simp [Rat.sub_eq_add_neg, Rat.zero_add]
  | cons x xs ih =>
    simp only [ratSum_cons, ih, List.length_cons, Rational.natCast_add]
    grind

/-- Lower tail by applying the scaled upper-tail lemma to the complement
    summands, when the normalization scale is the number of samples. -/
theorem probability_sum_le_scaled {n : Nat} (laws : Fin n → FiniteLaw A)
    [DecidableEq I] (w : IndependentSummands A I n) (xs : List I) (hnd : xs.Nodup)
    (hb : ∀ i ∈ xs, ∀ o ∈ (product laws).outcomes, 0 ≤ w.get i o ∧ w.get i o ≤ 1)
    (hsize : 0 < xs.length)
    {β δ : Rat} (hβ : β ≤ 1) (hδ : 0 < δ) (m : Nat)
    (hm : (m : Rat) ≤ (δ / 2) * (xs.length : Rat))
    (hMean : β * (xs.length : Rat) ≤ ratSum xs
      (fun i => (product laws).expectation (w.get i))) :
    (product laws).probability (fun o => ratSum xs (fun i => w.get i o) ≤
      (β - δ) * (xs.length : Rat)) ≤ ((1 - β) / (1 - β + δ / 2)) ^ m := by
  let w' := w.map (fun _ x => 1 - x)
  have hb' : ∀ i ∈ xs, ∀ o ∈ (product laws).outcomes,
      0 ≤ w'.get i o ∧ w'.get i o ≤ 1 := by
    intro i hi o ho
    obtain ⟨ha, hb⟩ := hb i hi o ho
    exact ⟨(Rat.le_sub_iff).mpr (by simpa only [Rat.zero_add] using hb),
      (Rat.sub_right_le_iff_le_add).mpr (by
        simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1)).mpr ha)⟩
  have hβ' : 0 ≤ 1 - β := (Rat.le_sub_iff).mpr (by simpa only [Rat.zero_add] using hβ)
  have hMean' : ratSum xs (fun i => (product laws).expectation (w'.get i)) ≤
        (1 - β) * (xs.length : Rat) := by
    have he : ∀ i, (product laws).expectation (w'.get i) =
        1 - (product laws).expectation (w.get i) := by
      intro i
      simp only [w', IndependentSummands.map, FiniteLaw.expectation_sub, FiniteLaw.expectation_const]
    rw [funext he, sum_complement]
    simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul]
    exact (Rat.add_le_add_left).mpr (Rat.neg_le_neg_iff.mpr hMean)
  apply Rat.le_trans _ (probability_sum_ge_scaled laws w' xs hnd hb'
    (Rat.natCast_pos.mpr hsize) hβ' hδ m hm hMean')
  apply FiniteLaw.probability_mono
  intro o _ ho
  change (1 - β + δ) * (xs.length : Rat) ≤ ratSum xs (fun i => 1 - w.get i o)
  rw [sum_complement]
  apply (Rat.le_sub_iff).mpr
  have hbound := (Rat.add_le_add_left (c := (1 - β + δ) * (xs.length : Rat))).mpr ho
  have hid : (1 - β + δ) * (xs.length : Rat) + (β - δ) * (xs.length : Rat) =
      (xs.length : Rat) := by
    rw [← Rat.add_mul]
    have he : (1 - β + δ) + (β - δ) = 1 := by grind
    rw [he, Rat.one_mul]
  rwa [hid] at hbound

private theorem bernoulli_add {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + (n : Rat) * x ≤ (1 + x) ^ n := by
  have hnonneg : 0 ≤ 1 + x := Rat.add_nonneg (by decide) hx
  induction n with
  | zero =>
    change 1 + 0 * x ≤ (1 + x) ^ (0 : Nat)
    simp only [Rat.zero_mul, Rat.add_zero, Rat.pow_zero]
    exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right ih hnonneg)
    have h : (1 + (n : Rat) * x) * (1 + x) =
        (1 + ((n + 1 : Nat) : Rat) * x) + ((n : Rat) * x) * x := by
      rw [Rational.natCast_add]
      change (1 + (n : Rat) * x) * (1 + x) =
        (1 + ((n : Rat) + 1) * x) + ((n : Rat) * x) * x
      simp only [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.mul_one]
      ac_rfl
    rw [h]
    simpa only [Rat.add_zero] using (Rat.add_le_add_left).mpr
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hx) hx)

private theorem pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem pow_mul (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ n) ^ m := by
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.succ_mul, pow_add, Rat.pow_succ, ih]

private theorem mul_pow (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    simp only [Rat.pow_succ]
    calc
      _ = (a ^ n * b ^ n) * (a * b) := by rw [ih]
      _ = _ := by
        simp only [Rat.mul_assoc]
        rw [← Rat.mul_assoc (b ^ n), Rat.mul_comm (b ^ n) a, Rat.mul_assoc]

private theorem one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => exact Rat.pow_zero _
  | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]

private theorem positive_contraction_le_inverse_linear (r : Rat) (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    r ^ n * ((r⁻¹ - 1) * (n : Rat)) ≤ 1 := by
  have hinv : 1 < r⁻¹ := by
    apply (Rat.mul_lt_mul_right hr0).mp
    rw [Rat.one_mul, Rat.inv_mul_cancel _ (Rat.ne_of_gt hr0)]
    exact hr1
  have hx : 0 ≤ r⁻¹ - 1 := Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp hinv)
  have hBern : (r⁻¹ - 1) * (n : Rat) ≤ r⁻¹ ^ n := by
    have h := bernoulli_add hx n
    have he : 1 + (r⁻¹ - 1) = r⁻¹ := by
      rw [Rat.add_comm, Rat.sub_add_cancel]
    rw [he] at h
    apply Rat.le_trans _ h
    rw [Rat.mul_comm (r⁻¹ - 1)]
    simpa only [Rat.zero_add] using
      (Rat.add_le_add_right (c := (n : Rat) * (r⁻¹ - 1))).mpr
        (by decide : (0 : Rat) ≤ 1)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hBern (Rat.pow_nonneg (Rat.le_of_lt hr0)))
  rw [← mul_pow, Rat.mul_inv_cancel _ (Rat.ne_of_gt hr0), one_pow]
  exact Rat.le_refl

private theorem nat_bound (a : Rat) (ha : 0 ≤ a) : ∃ N : Nat, a ≤ (N : Rat) := by
  refine ⟨a.ceil.toNat, ?_⟩
  have hi : 0 ≤ a.ceil := Rat.intCast_le_intCast.mp (Rat.le_trans ha Rat.le_ceil)
  change a ≤ (((a.ceil.toNat : Nat) : Int) : Rat)
  rw [Int.toNat_of_nonneg hi]
  exact Rat.le_ceil

/-- A fixed geometric rate eventually beats the polynomial dependency bound
    of the rational local lemma. The exponent can be chosen as `(p+1)*N`. -/
theorem geometric_small_of_polynomial (r c : Rat) (p : Nat)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c) :
    ∃ N₀ : Nat, ∀ {N d : Nat}, N₀ ≤ N → ((d : Nat) : Rat) ≤ c * (N : Rat) ^ p →
      r ^ ((p + 1) * N) ≤ 1 / (4 * ((d : Rat) + 1)) := by
  by_cases hz : r = 0
  · refine ⟨1, ?_⟩
    intro N d hN _
    have hp : 0 < (p + 1) * N := Nat.mul_pos (by omega) (by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [hz, hk, Rat.pow_succ, Rat.mul_zero]
    exact Rational.div_nonneg (by decide)
      (Rat.mul_pos (by decide) (Rational.lt_of_le_of_lt Rat.natCast_nonneg
        (by simpa only [Rat.add_zero] using
          (Rat.add_lt_add_left (c := (d : Rat))).mpr (by decide : (0 : Rat) < 1))))
  have hr : 0 < r := Rat.lt_of_le_of_ne hr0 (Ne.symm hz)
  let x := r⁻¹ - 1
  have hx : 0 < x := (Rat.lt_iff_sub_pos _ _).mp (by
    apply (Rat.mul_lt_mul_right hr).mp
    rwa [Rat.one_mul, Rat.inv_mul_cancel _ hz])
  let K : Rat := 4 * (c + 1)
  have hK : 0 ≤ K := Rat.mul_nonneg (by decide) (Rat.add_nonneg hc (by decide))
  obtain ⟨C, hC⟩ := nat_bound (K / x ^ (p+1))
    (Rational.div_nonneg hK (Rat.pow_pos hx))
  refine ⟨max 1 C, ?_⟩
  intro N d hN hd
  have hN1 : 1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hCN : C ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have hNpos : 0 < (N : Rat) := Rat.natCast_pos.mpr (by omega)
  have hNp : 1 ≤ (N : Rat) ^ p := by
    have hn : (1 : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr hN1
    have h := pow_mono (by decide : (0 : Rat) ≤ 1) hn p
    rwa [one_pow] at h
  have hLarge := (Rational.div_le_iff (Rat.pow_pos (n := p+1) hx)).mp
    (Rat.le_trans hC (Rat.natCast_le_natCast.mpr hCN))
  have hScale : 4 * ((d : Rat) + 1) ≤ K * (N : Rat) ^ p := by
    unfold K
    rw [Rat.mul_assoc, Rat.add_mul, Rat.one_mul]
    exact Rat.mul_le_mul_of_nonneg_left (Rational.add_le_add hd hNp) (by decide)
  have hFactor : 4 * ((d : Rat) + 1) ≤ (x * (N : Rat)) ^ (p + 1) := by
    rw [mul_pow, Rat.pow_succ (N : Rat), ← Rat.mul_assoc,
      Rat.mul_comm (x ^ (p+1)) ((N : Rat) ^ p), Rat.mul_assoc]
    have hb := Rat.mul_le_mul_of_nonneg_left hLarge (Rat.pow_nonneg (n := p) (Rat.le_of_lt hNpos))
    rw [Rat.mul_comm (K : Rat)] at hScale
    rw [Rat.mul_comm (N : Rat)] at hb
    exact Rat.le_trans hScale hb
  have hdpos : 0 < (d : Rat) + 1 :=
    Rational.lt_of_le_of_lt Rat.natCast_nonneg
      (by simpa only [Rat.add_zero] using
        (Rat.add_lt_add_left (c := (d : Rat))).mpr (by decide : (0 : Rat) < 1))
  apply (Rational.le_div_iff (Rat.mul_pos (by decide) hdpos)).mpr
  rw [pow_mul]
  apply Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left hFactor (Rat.pow_nonneg (Rat.pow_nonneg hr0)))
  rw [← mul_pow]
  have hstep : r ^ N * (x * (N : Rat)) ≤ 1 :=
    positive_contraction_le_inverse_linear r hr hr1 N
  have hnonneg := Rat.mul_nonneg (Rat.pow_nonneg (n := N) hr0)
    (Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hNpos))
  have hLast := pow_mono hnonneg hstep (p+1)
  rwa [one_pow] at hLast

private theorem sqrt_ge_of_square {D a : Nat} (h : a * a ≤ D) : a ≤ D.sqrt := by
  by_cases hle : a ≤ D.sqrt
  · exact hle
  · have hl : D.sqrt + 1 ≤ a := by omega
    have hm := Nat.mul_le_mul hl hl
    have ht : D < (D.sqrt + 1) * (D.sqrt + 1) := Nat.lt_succ_sqrt D
    omega

/-- At scale at least `floor(√D)/2`, choose a moment exponent fitting any
    positive linear margin and whose geometric bound beats `C D^p` dependencies.
    All threshold choices are uniform in the size of the underlying instance. -/
theorem moment_exponent_of_sqrt_scale (r C α : Rat) (p : Nat)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ D₀ : Nat, ∀ {D d : Nat} {S : Rat}, D₀ ≤ D → (D.sqrt : Rat) ≤ 2 * S →
      (d : Rat) ≤ C * (D : Rat) ^ p → ∃ m : Nat,
        (m : Rat) ≤ α * S ∧ r ^ m ≤ 1 / (4 * ((d : Rat) + 1)) := by
  let M : Nat := p * 2 + 1
  obtain ⟨Q₁, hQ₁⟩ := nat_bound (2 * (M : Rat) / α)
    (Rational.div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hα)
  let Q := max 1 Q₁
  have hQpos : 0 < Q := Nat.le_max_left _ _
  have hQcast : 2 * (M : Rat) ≤ α * (Q : Rat) := by
    rw [Rat.mul_comm α]
    exact (Rational.div_le_iff hα).mp
      (Rat.le_trans hQ₁ (Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)))
  let K : Rat := (((2 * Q) * (2 * Q) : Nat) : Rat)
  let C' : Rat := C * K ^ p
  have hC' : 0 ≤ C' := Rat.mul_nonneg hC (Rat.pow_nonneg Rat.natCast_nonneg)
  obtain ⟨N₁, hRate⟩ := geometric_small_of_polynomial r C' (p * 2) hr0 hr1 hC'
  let N₀ := max 1 N₁
  refine ⟨(Q * N₀) * (Q * N₀), ?_⟩
  intro D d S hD hS hd
  let N := D.sqrt / Q
  have hNlo : N₀ ≤ N := by
    apply (Nat.le_div_iff_mul_le hQpos).mpr
    rw [Nat.mul_comm N₀]
    exact sqrt_ge_of_square hD
  have hNpos : 1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hNlo
  have hN₁ : N₁ ≤ N := Nat.le_trans (Nat.le_max_right _ _) hNlo
  have hNu : Q * N ≤ D.sqrt := Nat.mul_div_le D.sqrt Q
  have hUpper : D.sqrt + 1 ≤ (2 * Q) * N := by
    have hmod := Nat.mod_lt D.sqrt hQpos
    have hsum : D.sqrt % Q + Q * N = D.sqrt := Nat.mod_add_div ..
    have hQQ : Q ≤ Q * N := by
      simpa using Nat.mul_le_mul_left Q hNpos
    rw [Nat.mul_assoc]
    omega
  have hDnat : D ≤ ((2 * Q) * (2 * Q)) * (N * N) := by
    have h := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt D) (Nat.mul_le_mul hUpper hUpper))
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hDrat : (D : Rat) ≤ K * (N : Rat) ^ (2 : Nat) := by
    have h := Rat.natCast_le_natCast.mpr hDnat
    rw [Rational.natCast_mul, Rational.natCast_mul N N] at h
    simpa only [K, Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using h
  have hd' : (d : Rat) ≤ C' * (N : Rat) ^ (p * 2) := by
    have h := Rat.le_trans hd (Rat.mul_le_mul_of_nonneg_left
      (pow_mono Rat.natCast_nonneg hDrat p) hC)
    rw [mul_pow, ← pow_mul, ← Rat.mul_assoc] at h
    exact h
  refine ⟨M * N, ?_, hRate hN₁ hd'⟩
  have hMN : 2 * ((M : Rat) * (N : Rat)) ≤ α * (2 * S) := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right hQcast (Rat.natCast_nonneg (a := N))
    rw [Rat.mul_assoc, Rat.mul_assoc] at h₁
    have h₂ : (Q : Rat) * (N : Rat) ≤ 2 * S := by
      rw [← Rational.natCast_mul]
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr hNu) hS
    exact Rat.le_trans h₁ (Rat.mul_le_mul_of_nonneg_left h₂ (Rat.le_of_lt hα))
  rw [Rational.natCast_mul]
  apply Rat.le_of_mul_le_mul_left (c := (2 : Rat)) _ (by decide)
  rw [Rat.mul_comm (2 : Rat) (α * S), Rat.mul_assoc α, Rat.mul_comm S (2 : Rat)]
  exact hMN

section NegativeCorrelation

variable {Ω : Type} [DecidableEq I]

private def orderedPicks (items : List I) : Nat → List (List I)
  | 0 => [[]]
  | j+1 => items.flatMap fun a => (orderedPicks (items.erase a) j).map (a :: ·)

private theorem mem_orderedPicks {items choice : List I} {p : Nat}
    (hn : items.Nodup) (hc : choice ∈ orderedPicks items p) :
    choice.Nodup ∧ choice ⊆ items := by
  induction p generalizing items choice with
  | zero =>
    have hnil : choice = [] := List.mem_singleton.mp hc
    subst choice
    exact ⟨List.nodup_nil, List.nil_subset _⟩
  | succ p ih =>
    obtain ⟨a,ha,hmap⟩ := List.mem_flatMap.mp hc
    obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hnd,hsub⟩ := ih (List.erase_sublist.nodup hn) htail
    exact ⟨List.nodup_cons.mpr ⟨fun hm => ((List.Nodup.mem_erase_iff hn).mp (hsub hm)).1 rfl,hnd⟩,
      fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha)
        (fun ht => List.erase_subset (hsub ht))⟩

private theorem distinctMoment_eq_picks (items : List I) (p : Nat) (w : I → Rat) :
    distinctMoment items w p = ratSum (orderedPicks items p) (fun ys => (ys.map w).prod) := by
  induction p generalizing items with
  | zero => simp [distinctMoment, orderedPicks, ratSum_cons, Rat.add_zero]
  | succ p ih =>
    simp only [distinctMoment, orderedPicks, LocalSelection.ratSum_flatMap, LocalSelection.ratSum_map]
    apply ratSum_congr
    intro a _
    rw [ih]
    exact (ratSum_mul_left _ (w a) (fun (ys : List I) => (ys.map w).prod)).symm

omit [DecidableEq I] in
open Classical in
private theorem prod_indicator_eq {event : I → Ω → Prop} (items : List I) (o : Ω) :
    (items.map fun a => if event a o then (1 : Rat) else 0).prod =
      if ∀ a ∈ items, event a o then 1 else 0 := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    by_cases ha : event a o
    · rw [if_pos ha, Rat.one_mul]
      have he : (∀ b ∈ a :: items, event b o) ↔ ∀ b ∈ items, event b o := by
        constructor
        · exact fun h b hb => h b (List.mem_cons_of_mem a hb)
        · intro h b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact h b hb
      simp only [he]
    · rw [if_neg ha, Rat.zero_mul, if_neg (fun h => ha (h a List.mem_cons_self))]

open Classical in
/-- Ordered distinct moments need upper bounds on joint positive events.
Independence of the coordinates is one way to obtain those bounds. This
form also covers the set of bins that remain empty after iid throws. -/
theorem expectation_distinctMoment_le_of_joint {event : I → Ω → Prop}
    (law : FiniteLaw Ω) (items : List I) (hnd : items.Nodup) (m : Nat) (prob : I → Rat)
    (hJoint : ∀ s : List I, s.Nodup → s ⊆ items →
      law.probability (fun o => ∀ i ∈ s, event i o) ≤ (s.map prob).prod) :
    law.expectation (fun o => distinctMoment items (fun a => if event a o then 1 else 0) m) ≤
      distinctMoment items prob m := by
  have he := funext fun o => distinctMoment_eq_picks items m (fun a => if event a o then 1 else 0)
  rw [he, distinctMoment_eq_picks items m prob, law.expectation_sum]
  apply ratSum_mono
  intro s hs
  have h := mem_orderedPicks hnd hs
  have hprod : (fun o => (s.map (fun a => if event a o then (1 : Rat) else 0)).prod) =
      (fun o => if ∀ a ∈ s, event a o then 1 else 0) := funext (prod_indicator_eq s)
  rw [hprod]
  have hind := (law.expectation_indicator (fun o => ∀ i ∈ s, event i o) 1).trans (Rat.one_mul _)
  apply Rat.le_trans _ (hJoint s h.1 h.2)
  rw [← hind]
  apply law.expectation_mono
  intro o _
  by_cases ho : ∀ i ∈ s, event i o
  · simpa only [if_pos ho] using (Rat.le_refl (a := 1))
  · simpa only [if_neg ho] using (Rat.le_refl (a := 0))

open Classical in
/-- A geometric upper tail for indicator families with bounded joint
positive events. The bounds `prob` may exceed the actual marginals. -/
theorem probability_indicator_sum_ge_of_joint {event : I → Ω → Prop}
    (law : FiniteLaw Ω) (items : List I) (hnd : items.Nodup) (prob : I → Rat)
    (hprob : ∀ i ∈ items, 0 ≤ prob i)
    (hJoint : ∀ s : List I, s.Nodup → s ⊆ items →
      law.probability (fun o => ∀ i ∈ s, event i o) ≤ (s.map prob).prod)
    (m : Nat) {t : Rat} (ht : 0 < t) :
    law.probability (fun o => (m : Rat) + t ≤ ratSum items (fun i => if event i o then 1 else 0)) ≤
      (ratSum items prob / t) ^ m := by
  let x (o : Ω) (i : I) : Rat := if event i o then 1 else 0
  let tail (o : Ω) : Prop := (m : Rat) + t ≤ ratSum items (x o)
  have h₀ (i : I) (o : Ω) : 0 ≤ x o i ∧ x o i ≤ 1 := by
    unfold x
    split <;> decide
  have hlo : t ^ m * law.probability tail ≤ law.expectation (fun o => distinctMoment items (x o) m) := by
    rw [← law.expectation_indicator tail]
    apply law.expectation_mono
    intro o _
    by_cases hp : tail o
    · simp only [if_pos hp]
      exact pow_le_distinct items (x o) (fun i _ => h₀ i o) _ (Rat.le_of_lt ht) m hp
    · simp only [if_neg hp]
      exact not_neg items (x o) (fun i _ => (h₀ i o).1) m
  have hup : law.expectation (fun o => distinctMoment items (x o) m) ≤ (ratSum items prob) ^ m :=
    Rat.le_trans (expectation_distinctMoment_le_of_joint law items hnd m prob hJoint)
      (le_sum_pow items prob hprob m)
  change law.probability tail ≤ (ratSum items prob / t) ^ m
  apply Rat.le_of_mul_le_mul_right (c := t ^ m) _ (Rat.pow_pos ht)
  rw [div_pow_cancel (Rat.ne_of_gt ht), Rat.mul_comm (law.probability tail)]
  exact Rat.le_trans hlo hup

open Classical in
theorem probability_indicator_sum_ge_scaled_of_joint {event : I → Ω → Prop}
    (law : FiniteLaw Ω) (items : List I) (hnd : items.Nodup) (prob : I → Rat)
    (hprob : ∀ i ∈ items, 0 ≤ prob i)
    (hJoint : ∀ s : List I, s.Nodup → s ⊆ items →
      law.probability (fun o => ∀ i ∈ s, event i o) ≤ (s.map prob).prod)
    {S β δ : Rat} (hS : 0 < S) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (m : Nat) (hm : (m : Rat) ≤ (δ / 2) * S)
    (hMean : ratSum items prob ≤ β * S) :
    law.probability (fun o => (β + δ) * S ≤ ratSum items (fun i => if event i o then 1 else 0)) ≤
      (β / (β + δ / 2)) ^ m := by
  let γ := β + δ / 2
  have hhalf : 0 < δ / 2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    (by simpa using hδ)
  have hγ : 0 < γ :=
    Rational.lt_of_lt_of_le hhalf (by
      simpa only [γ, Rat.zero_add] using (Rat.add_le_add_right (c := δ / 2)).mpr hβ)
  have ht := Rat.mul_pos hγ hS
  have hMargin : (m : Rat) + γ * S ≤ (β + δ) * S := by
    apply Rat.le_trans ((Rat.add_le_add_right).mpr hm)
    have he : δ / 2 * S + γ * S = (β + δ) * S := by
      rw [← Rat.add_mul]
      have hγ' : δ / 2 + γ = β + δ := by
        change δ / 2 + (β + δ / 2) = β + δ
        rw [Rat.add_left_comm, halving]
      rw [hγ']
    rw [he]
    exact Rat.le_refl
  have hUpper := probability_indicator_sum_ge_of_joint law items hnd prob hprob hJoint m ht
  have hsubset := law.probability_mono
    (event := fun o => (β + δ) * S ≤ ratSum items (fun i => if event i o then 1 else 0))
    (larger := fun o => (m : Rat) + γ * S ≤ ratSum items (fun i => if event i o then 1 else 0))
    (fun _ _ h => Rat.le_trans hMargin h)
  apply Rat.le_trans hsubset (Rat.le_trans hUpper ?_)
  have hSum := ratSum_nonneg hprob
  have hPow := pow_mono (Rational.div_nonneg hSum ht) (Rational.div_mono hMean ht) m
  rwa [cancel_scale (Rat.ne_of_gt hS)] at hPow

end NegativeCorrelation

end AlonKim.MomentBounds
