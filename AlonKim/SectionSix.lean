import AlonKim.MomentBounds
import AlonKim.AssignmentWeights
import AlonKim.AuxiliaryConstruction

/-! The two concentration and local-lemma stages of Section 6, for finite
    rational input laws. Hypotheses state the calculated means and the
    dependency bounds in reusable form. -/

namespace AlonKim.SectionSix

open LocalSelection (FiniteLaw ratSum ratSum_mono ratSum_congr ratSum_const ratSum_filter_where)
open ProductLaw (Configuration DependsOn product sharesInput)
open MomentBounds (IndependentSummands)

variable {A I J : Type}

private theorem half_pos {δ : Rat} (hδ : 0 < δ) : 0 < δ / 2 :=
  (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by simpa using hδ)

private theorem add_gap_pos {β g : Rat} (hβ : 0 ≤ β) (hg : 0 < g) : 0 < β + g :=
  Rational.lt_of_lt_of_le hg (by
    simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := g)).mpr hβ)

private theorem ratio_ge_zero {β g : Rat} (hβ : 0 ≤ β) (hg : 0 < g) :
    0 ≤ β / (β + g) :=
  Rational.div_nonneg hβ (add_gap_pos hβ hg)

private theorem ratio_lt_one {β g : Rat} (hβ : 0 ≤ β) (hg : 0 < g) :
    β / (β + g) < 1 := by
  apply (Rat.div_lt_iff (add_gap_pos hβ hg)).mpr
  simpa only [Rat.one_mul, Rat.add_zero] using (Rat.add_lt_add_left (c := β)).mpr hg

private theorem ratio_mono {a b g : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hg : 0 < g) :
    a / (a + g) ≤ b / (b + g) := by
  have hb := Rat.le_trans ha hab
  apply (Rational.le_div_iff (add_gap_pos hb hg)).mpr
  have hswap : (a / (a + g)) * (b + g) = (a * (b + g)) / (a + g) := by
    simp only [Rat.div_def]
    rw [Rat.mul_assoc, Rat.mul_comm (a + g)⁻¹, ← Rat.mul_assoc]
  rw [hswap]
  apply (Rational.div_le_iff (add_gap_pos ha hg)).mpr
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_comm a b]
  exact (Rat.add_le_add_left).mpr (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hg))

private theorem rat_pow_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (m : Nat) :
    a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans ha h)))

/-- A bad event for one original edge depends only on the union of the
    coordinate supports of its normalized terms. -/
def normalizerInputs {n : Nat} (samples : List I) (w : IndependentSummands A I n)
    (z : Fin n) : Bool :=
  samples.any (fun j => w.reads j z)

theorem sum_dependsOn {n : Nat} (samples : List I) (w : IndependentSummands A I n) :
    ProductLaw.DependsOnValue (normalizerInputs samples w) (fun o =>
      ratSum samples (fun j => w.get j o)) := by
  intro x y hv
  apply ratSum_congr
  intro j hj
  apply w.depends j x y
  exact fun z hz => hv z (List.any_eq_true.mpr ⟨j, hj, hz⟩)

/-- First local-lemma application. Given the normalized expected lower bound
    for each `Z_f` and its polynomial dependency degree, one simultaneous
    choice attains the stated lower margin for every original edge. -/
theorem simultaneous_lower_of_means (β δ C : Rat) (p : Nat)
    (hβ : β ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ D₀ : Nat, ∀ {A I J : Type} [DecidableEq I] {D d n : Nat} (laws : Fin n → FiniteLaw A)
      (samples : List I) (_hs : samples.Nodup) (events : List J) (_he : events.Nodup)
      (weights : J → IndependentSummands A I n) (reads : J → Fin n → Bool),
      D₀ ≤ D → 0 < samples.length → (D.sqrt : Rat) ≤ 2 * (samples.length : Rat) →
      (d : Rat) ≤ C * (D : Rat) ^ p →
      (∀ f ∈ events, ((events.filter (sharesInput reads f)).length ≤ d)) →
      (∀ f, DependsOn (reads f) (fun o =>
        ratSum samples (fun j => (weights f).get j o) < (β - δ) * (samples.length : Rat))) →
      (∀ f ∈ events, ∀ j ∈ samples, ∀ o ∈ (product laws).outcomes,
        0 ≤ (weights f).get j o ∧ (weights f).get j o ≤ 1) →
      (∀ f ∈ events, β * (samples.length : Rat) ≤
        ratSum samples (fun j => (product laws).expectation ((weights f).get j))) →
      ∃ o ∈ (product laws).outcomes, ∀ f ∈ events,
        (β - δ) * (samples.length : Rat) ≤ ratSum samples (fun j => (weights f).get j o) := by
  let g := δ / 2
  let a := 1 - β
  let rate := a / (a + g)
  have hg : 0 < g := half_pos hδ
  have ha : 0 ≤ a := (Rat.le_sub_iff).mpr (by simpa only [Rat.zero_add] using hβ)
  obtain ⟨D₀, hD₀⟩ := MomentBounds.moment_exponent_of_sqrt_scale rate C g p
    (ratio_ge_zero ha hg) (ratio_lt_one ha hg) hC hg
  refine ⟨D₀, ?_⟩
  intro A I J inst D d n laws samples hs events he weights reads hD hspos hscale hd hDegree hDepends hBounds hMeans
  obtain ⟨m, hm, hp⟩ := hD₀ hD hscale hd
  let bad (f : J) (o : Configuration A n) :=
    ratSum samples (fun j => (weights f).get j o) < (β - δ) * (samples.length : Rat)
  have hProb (f : J) (hf : f ∈ events) : (product laws).probability (bad f) ≤
      1 / (4 * ((d : Rat) + 1)) := by
    apply Rat.le_trans _ hp
    apply Rat.le_trans _ (MomentBounds.probability_sum_le_scaled laws (weights f)
      samples hs (hBounds f hf) hspos hβ hδ m hm (hMeans f hf))
    exact (product laws).probability_mono (fun _ _ h => Rat.le_of_lt h)
  obtain ⟨o, ho, hAvoid⟩ := LocalLemma.symmetric_avoids_of_rational_bound
    (product laws) bad events (sharesInput reads) d hProb hDegree
    (ProductLaw.independentOfNonneighbors_sharesInput laws reads bad events hDepends) he
  exact ⟨o, ho, fun f hf => Rat.not_lt.mp (hAvoid f hf)⟩

/-- Second local-lemma application. Means may have different coefficients for
    degrees and codegrees. Each bad event admits a positive linear margin at
    scale `S`, and all event incidences have polynomial dependency count. -/
theorem simultaneous_upper_of_means (βMax δ C : Rat) (p : Nat)
    (hβMax : 0 ≤ βMax) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ D₀ : Nat, ∀ {A I J : Type} [DecidableEq I] {D d n : Nat} {S : Rat} (laws : Fin n → FiniteLaw A)
      (events : List J) (_he : events.Nodup)
      (indices : J → List I) (_hi : ∀ j ∈ events, (indices j).Nodup)
      (weights : J → IndependentSummands A I n) (reads : J → Fin n → Bool)
      (β cutoff : J → Rat),
      D₀ ≤ D → 0 < S → (D.sqrt : Rat) ≤ 2 * S →
      (d : Rat) ≤ C * (D : Rat) ^ p →
      (∀ j ∈ events, (events.filter (sharesInput reads j)).length ≤ d) →
      (∀ j, DependsOn (reads j) (fun o => cutoff j <
        ratSum (indices j) (fun i => (weights j).get i o))) →
      (∀ j ∈ events, ∀ i ∈ indices j, ∀ o ∈ (product laws).outcomes,
        0 ≤ (weights j).get i o ∧ (weights j).get i o ≤ 1) →
      (∀ j ∈ events, 0 ≤ β j ∧ β j ≤ βMax ∧ (β j + δ) * S ≤ cutoff j ∧
        ratSum (indices j) (fun i => (product laws).expectation ((weights j).get i)) ≤ β j * S) →
      ∃ o ∈ (product laws).outcomes, ∀ j ∈ events,
        ratSum (indices j) (fun i => (weights j).get i o) ≤ cutoff j := by
  let g := δ / 2
  let rate := βMax / (βMax + g)
  have hg : 0 < g := half_pos hδ
  obtain ⟨D₀, hD₀⟩ := MomentBounds.moment_exponent_of_sqrt_scale rate C g p
    (ratio_ge_zero hβMax hg) (ratio_lt_one hβMax hg) hC hg
  refine ⟨D₀, ?_⟩
  intro A I J inst D d n S laws events he indices hi weights reads β cutoff hD hS hScale hd hDegree hDepends hBounds hMeans
  obtain ⟨m, hm, hp⟩ := hD₀ hD hScale hd
  let bad (j : J) (o : Configuration A n) := cutoff j < ratSum (indices j) (fun i => (weights j).get i o)
  have hProb (j : J) (hj : j ∈ events) : (product laws).probability (bad j) ≤
      1 / (4 * ((d : Rat) + 1)) := by
    obtain ⟨hβ, hβup, hcutoff, hMean⟩ := hMeans j hj
    have htail := MomentBounds.probability_sum_ge_scaled laws (weights j) (indices j)
      (hi j hj) (hBounds j hj) hS hβ hδ m hm hMean
    have hratio := rat_pow_mono (ratio_ge_zero hβ hg) (ratio_mono hβ hβup hg) m
    exact Rat.le_trans ((product laws).probability_mono (fun _ _ h =>
      Rat.le_trans hcutoff (Rat.le_of_lt h))) (Rat.le_trans htail (Rat.le_trans hratio hp))
  obtain ⟨o, ho, hAvoid⟩ := LocalLemma.symmetric_avoids_of_rational_bound
    (product laws) bad events (sharesInput reads) d hProb hDegree
    (ProductLaw.independentOfNonneighbors_sharesInput laws reads bad events hDepends) he
  exact ⟨o, ho, fun j hj => Rat.not_lt.mp (hAvoid j hj)⟩

end AlonKim.SectionSix
