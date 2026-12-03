import AlonKim.LocalSelection.BinaryProduct

/-!
Independent product laws and the finite rational Efron–Stein inequality.
-/

namespace AlonKim.LocalSelection

variable {Ω : Type}

variable {Ξ : Type}

/-- Variance decomposes into the expectation of the variance in the
second coordinate and the variance of its expectations. -/
theorem FiniteLaw.variance_product (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (f : Ω × Ξ → Rat) :
    (left.product right).variance f =
      left.expectation (fun a => right.variance (fun b => f (a, b))) +
        left.variance (fun a => right.expectation (fun b => f (a, b))) := by
  let g : Ω → Rat := fun a => right.expectation (fun b => f (a, b))
  have h : (fun a => right.variance (fun b => f (a, b))) =
      (fun a => right.expectation (fun b => f (a, b) * f (a, b)) - g a * g a) := by
    funext a
    exact right.variance_moment _
  rw [(left.product right).variance_moment, left.expectation_product, left.expectation_product,
    left.variance_moment, h, left.expectation_sub]
  change _ = (left.expectation (fun a => right.expectation (fun b => f (a, b) * f (a, b))) -
    left.expectation (fun a => g a * g a)) +
       (left.expectation (fun a => g a * g a) - left.expectation g * left.expectation g)
  grind

/-- Averaging over the second independent coordinate can only lower
the expected variance in the first coordinate. -/
theorem FiniteLaw.variance_expectation_le (left : FiniteLaw Ω) (right : FiniteLaw Ξ)
    (f : Ω → Ξ → Rat) :
    left.variance (fun a => right.expectation (f a)) ≤
      right.expectation (fun b => left.variance (f · b)) := by
  let h : Ω → Ξ → Rat := fun a b => f a b - left.expectation (f · b)
  let μ := left.expectation (fun a => right.expectation (f a))
  have hmean (a : Ω) : right.expectation (f a) - μ = right.expectation (h a) := by
    unfold h μ
    rw [right.expectation_sub, left.expectation_swap]
  unfold FiniteLaw.variance
  calc
    _ = left.expectation (fun a => right.expectation (h a) * right.expectation (h a)) := by
      unfold FiniteLaw.expectation
      apply ratSum_congr
      intro a _
      change left.mass a * ((right.expectation (f a) - μ) * (right.expectation (f a) - μ)) =
        left.mass a * (right.expectation (h a) * right.expectation (h a))
      rw [hmean]
    _ ≤ left.expectation (fun a => right.expectation (fun b => h a b * h a b)) := by
      apply left.expectation_mono
      intro a _
      have hs := right.variance_nonneg (h a)
      rw [right.variance_moment] at hs
      grind
    _ = _ := left.expectation_swap right _

/-- Single-coordinate resampling identity used by Efron–Stein. -/
theorem FiniteLaw.variance_resample_identity (law : FiniteLaw Ω) (f : Ω → Rat) :
    law.variance f = (1 / 2 : Rat) * (law.product law).expectation (fun p =>
      (f p.1 - f p.2) * (f p.1 - f p.2)) := by
  let μ := law.expectation f
  let q := law.expectation (fun a => f a * f a)
  have hterm (a : Ω) : law.expectation (fun b => (f a - f b) * (f a - f b)) =
      f a * f a + ((-2 * f a) * μ + q) := by
    calc
      _ = law.expectation (fun b => f a * f a + ((-2 * f a) * f b + f b * f b)) := by
        unfold FiniteLaw.expectation
        exact ratSum_congr fun _ _ => by grind
      _ = _ := by
        rw [law.expectation_add, law.expectation_add, law.expectation_const (f a * f a),
          law.expectation_const_mul (-2 * f a) f]
  have hcomb : law.expectation (fun a => law.expectation (fun b => (f a - f b) * (f a - f b))) =
      q + ((-2 * μ) * μ + q) := by
    have heq : (fun a => law.expectation (fun b => (f a - f b) * (f a - f b))) =
        (fun a => f a * f a + ((-2 * μ) * f a + q)) := by
      funext a
      rw [hterm]
      grind
    rw [heq, law.expectation_add, law.expectation_add, law.expectation_const_mul, law.expectation_const]
  rw [law.expectation_product, hcomb, law.variance_moment]
  change q - μ * μ = _
  grind


/-- Total expected squared change over all single-coordinate
resamplings. At each coordinate the two draws are independent
and the other coordinates agree in the two evaluations. -/
def resamplingEnergy {S : Type} (laws : List (FiniteLaw S)) :
    (ProductSample S laws.length → Rat) → Rat :=
  match laws with
  | [] => fun _ => 0
  | first :: rest => fun value =>
    (independentLaw rest).expectation (fun tail =>
        (first.product first).expectation (fun p =>
          let diff := value (p.1, tail) - value (p.2, tail)
          diff * diff)) +
      first.expectation (fun head => resamplingEnergy rest (fun tail => value (head, tail)))

/-- Efron–Stein for independent finite rational laws. -/
theorem variance_independent_le_half_resamplingEnergy {S : Type} (laws : List (FiniteLaw S))
    (value : ProductSample S laws.length → Rat) :
    (independentLaw laws).variance value ≤ (1 / 2 : Rat) * resamplingEnergy laws value := by
  induction laws with
  | nil =>
    have hvalue : value = fun _ => value () := by
      funext u
      cases u
      rfl
    rw [hvalue, FiniteLaw.variance_moment, FiniteLaw.expectation_const, FiniteLaw.expectation_const]
    change value () * value () - value () * value () ≤ (1 / 2 : Rat) * 0
    simp [Rat.sub_self]
  | cons first rest ih =>
    let tail := independentLaw rest
    let half : Rat := 1 / 2
    let varianceTail := fun h => tail.variance (fun t => value (h, t))
    let energyTail := fun h => resamplingEnergy rest (fun t => value (h, t))
    let meanTail := fun h => tail.expectation (fun t => value (h, t))
    let varianceHead := fun t => first.variance (fun h => value (h, t))
    let energyHead := fun t => (first.product first).expectation (fun p =>
      let diff := value (p.1, t) - value (p.2, t)
      diff * diff)
    have hhead : varianceHead = fun t => half * energyHead t := by
      funext t
      exact first.variance_resample_identity _
    change (first.product tail).variance value ≤
      half * (tail.expectation energyHead + first.expectation energyTail)
    calc
      _ = first.expectation varianceTail + first.variance meanTail :=
        first.variance_product tail value
      _ ≤ first.expectation (fun h => half * energyTail h) + tail.expectation varianceHead := by
        have hT : first.expectation varianceTail ≤ first.expectation (fun h => half * energyTail h) :=
          first.expectation_mono fun h _ => ih (fun t => value (h, t))
        have hH : first.variance meanTail ≤ tail.expectation varianceHead :=
          first.variance_expectation_le tail (fun h t => value (h, t))
        exact Rat.le_trans (Rat.add_le_add_right.mpr hT) (Rat.add_le_add_left.mpr hH)
      _ = _ := by
        rw [hhead, first.expectation_const_mul, tail.expectation_const_mul]
        grind

/-- In a product sample replace just one input coordinate. -/
def replaceSampleAt {S : Type} : {n : Nat} → ProductSample S n → Fin n → S → ProductSample S n
  | 0, _, i, _ => Fin.elim0 i
  | _n + 1, sample, i, value => Fin.cases (value, sample.2)
      (fun j => (sample.1, replaceSampleAt sample.2 j value)) i

@[simp] theorem sampleAt_replace_same {S : Type} {n : Nat} (sample : ProductSample S n)
    (i : Fin n) (value : S) : sampleAt (replaceSampleAt sample i value) i = value := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih sample.2 j

theorem sampleAt_replace_of_ne {S : Type} {n : Nat} (sample : ProductSample S n)
    (i j : Fin n) (value : S) (h : j ≠ i) :
    sampleAt (replaceSampleAt sample i value) j = sampleAt sample j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ _ => rfl
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ih sample.2 i j (fun he => h (congrArg Fin.succ he))

/-- A coordinate of a product sample has its given marginal law. -/
theorem expectation_sampleAt {S : Type} (laws : List (FiniteLaw S)) (i : Fin laws.length) (f : S → Rat) :
    (independentLaw laws).expectation (fun x => f (sampleAt x i)) = (laws.get i).expectation f := by
  induction laws with
  | nil => exact Fin.elim0 i
  | cons first rest ih =>
    cases i using Fin.cases with
    | zero =>
      change (first.product (independentLaw rest)).expectation (fun x => f x.1) = first.expectation f
      rw [FiniteLaw.expectation_product]
      simp only [FiniteLaw.expectation_const]
    | succ j =>
      change (first.product (independentLaw rest)).expectation
          (fun x => f (sampleAt x.2 j)) = (rest.get j).expectation f
      rw [FiniteLaw.expectation_product]
      change first.expectation (fun _ => (independentLaw rest).expectation
        (fun b => f (sampleAt b j))) = (rest.get j).expectation f
      rw [FiniteLaw.expectation_const]
      exact ih j

open Classical in
theorem probability_sampleAt {S : Type} (laws : List (FiniteLaw S))
    (i : Fin laws.length) (event : S → Prop) :
    (independentLaw laws).probability (fun x => event (sampleAt x i)) =
      (laws.get i).probability event := by
  let ind : S → Rat := fun x => if event x then 1 else 0
  calc
    _ = (independentLaw laws).expectation (fun x => ind (sampleAt x i)) := by
      simpa only [ind, Rat.one_mul] using
        ((independentLaw laws).expectation_indicator (fun x => event (sampleAt x i)) 1).symm
    _ = (laws.get i).expectation ind := expectation_sampleAt laws i ind
    _ = _ := by simpa only [ind, Rat.one_mul] using (laws.get i).expectation_indicator event 1

private def coordinateEnergy {S : Type} (laws : List (FiniteLaw S))
    (f : ProductSample S laws.length → Rat) (i : Fin laws.length) : Rat :=
  (independentLaw laws).expectation (fun x =>
    (laws.get i).expectation (fun y =>
      let diff := f x - f (replaceSampleAt x i y)
      diff * diff))

/-- Expanding the recursive resampling energy by input coordinate. -/
private theorem resamplingEnergy_eq_sum {S : Type} (laws : List (FiniteLaw S))
    (f : ProductSample S laws.length → Rat) :
    resamplingEnergy laws f = ratSum (List.finRange laws.length) (coordinateEnergy laws f) := by
  induction laws with
  | nil => rfl
  | cons first rest ih =>
    let tail := independentLaw rest
    let value (a b : S) (t : ProductSample S rest.length) :=
      (f (a, t) - f (b, t)) * (f (a, t) - f (b, t))
    have hhead : coordinateEnergy (first :: rest) f 0 =
        tail.expectation (fun t => (first.product first).expectation (fun p => value p.1 p.2 t)) := by
      change (first.product tail).expectation (fun x => first.expectation (fun y => value x.1 y x.2)) = _
      rw [FiniteLaw.expectation_product, FiniteLaw.expectation_swap first tail]
      apply ratSum_congr
      intro t _
      change tail.mass t * first.expectation (fun a => first.expectation (fun b => value a b t)) =
        tail.mass t * (first.product first).expectation (fun p => value p.1 p.2 t)
      rw [FiniteLaw.expectation_product]
    have htail (i : Fin rest.length) : coordinateEnergy (first :: rest) f i.succ =
        first.expectation (fun a => coordinateEnergy rest (fun t => f (a, t)) i) := by
      change (first.product tail).expectation (fun x =>
        (rest.get i).expectation (fun y =>
          (f x - f (x.1, replaceSampleAt x.2 i y)) *
            (f x - f (x.1, replaceSampleAt x.2 i y)))) = _
      exact FiniteLaw.expectation_product _ _ _
    change tail.expectation (fun t => (first.product first).expectation (fun p => value p.1 p.2 t))
        + first.expectation (fun a => resamplingEnergy rest (fun t => f (a, t))) =
      ratSum (List.finRange (rest.length + 1)) (coordinateEnergy (first :: rest) f)
    rw [List.finRange_succ, ratSum_cons, ratSum_map, hhead]
    congr 1
    have hEq : (fun a => resamplingEnergy rest (fun t => f (a, t))) =
        (fun a => ratSum (List.finRange rest.length) (coordinateEnergy rest (fun t => f (a, t)))) :=
      funext fun a => ih (fun t => f (a, t))
    rw [hEq, FiniteLaw.expectation_sum]
    apply ratSum_congr
    intro i _
    exact (htail i).symm

/-- Efron–Stein on a common space of two independent product samples.
The first is the original input and the second supplies all copies
used for resampling. -/
theorem variance_independent_le_half_sum_replacement {S : Type} (laws : List (FiniteLaw S))
    (value : ProductSample S laws.length → Rat) :
    let law := independentLaw laws
    (law.product law).variance (fun p => value p.1) ≤
      (1 / 2 : Rat) * ratSum (List.finRange laws.length) (fun i =>
        (law.product law).expectation (fun p =>
          let diff := value p.1 - value (replaceSampleAt p.1 i (sampleAt p.2 i))
          diff * diff)) := by
  let law := independentLaw laws
  have hm (f : ProductSample S laws.length → Rat) :
      (law.product law).expectation (fun p => f p.1) = law.expectation f := by
    rw [FiniteLaw.expectation_product]
    simp only [FiniteLaw.expectation_const]
  have hv : (law.product law).variance (fun p => value p.1) = law.variance value := by
    rw [FiniteLaw.variance_moment, FiniteLaw.variance_moment, hm value,
      hm (fun x => value x * value x)]
  have hEnergy (i : Fin laws.length) :
      (law.product law).expectation (fun p =>
        let diff := value p.1 - value (replaceSampleAt p.1 i (sampleAt p.2 i))
        diff * diff) = coordinateEnergy laws value i := by
    rw [FiniteLaw.expectation_product]
    unfold coordinateEnergy
    apply ratSum_congr
    intro x _
    let f : S → Rat := fun y =>
      let diff := value x - value (replaceSampleAt x i y)
      diff * diff
    change law.mass x * law.expectation (fun b => f (sampleAt b i)) =
      law.mass x * (laws.get i).expectation f
    rw [expectation_sampleAt laws i f]
  change (law.product law).variance (fun p => value p.1) ≤ _
  rw [hv]
  refine Rat.le_trans (variance_independent_le_half_resamplingEnergy laws value) ?_
  rw [resamplingEnergy_eq_sum]
  refine Rat.mul_le_mul_of_nonneg_left ?_ ?_
  · apply ratSum_mono
    intro i _
    rw [hEnergy i]
    exact Rat.le_refl
  · rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_succ 1)))

end AlonKim.LocalSelection
