import AlonKim.LocalSelection.FiniteProbability
import AlonKim.Rational

/-! The symmetric Lovász local lemma for finite rational probability laws.
We use the sufficient condition `p ≤ x * (1 - x)^d` for an auxiliary
parameter `0 ≤ x < 1`, where `d` bounds the number of neighbours. -/

namespace AlonKim.LocalLemma

open LocalSelection (FiniteLaw ratSum)

variable {J Ω : Type}

/-- Simultaneous avoidance of the given event labels. -/
def avoids (bad : J → Ω → Prop) (indices : List J) (o : Ω) : Prop :=
  ∀ i ∈ indices, ¬ bad i o

private theorem probability_congr (law : FiniteLaw Ω) {p q : Ω → Prop}
    (h : ∀ o, p o ↔ q o) : law.probability p = law.probability q :=
  congrArg law.probability (funext fun o => propext (h o))

private theorem probability_nonneg (law : FiniteLaw Ω) (p : Ω → Prop) :
    0 ≤ law.probability p := by
  unfold FiniteLaw.probability ratSum
  apply Rational.sum_nonneg
  intro o ho
  split
  · exact law.mass_nonneg o ho
  · exact Rat.le_refl

private theorem probability_avoids_nil (law : FiniteLaw Ω) (bad : J → Ω → Prop) :
    law.probability (avoids bad []) = 1 := by
  unfold FiniteLaw.probability
  simpa [avoids] using law.total_mass

private theorem probability_avoids_congr (law : FiniteLaw Ω) (bad : J → Ω → Prop)
    {L M : List J} (h : L.Perm M) : law.probability (avoids bad L) = law.probability (avoids bad M) :=
  probability_congr law (fun _ => ⟨fun ht i hi => ht i (h.mem_iff.mpr hi),
    fun ht i hi => ht i (h.mem_iff.mp hi)⟩)

private theorem avoids_cons_iff (bad : J → Ω → Prop) (j : J) (T : List J) (o : Ω) :
    avoids bad (j :: T) o ↔ avoids bad T o ∧ ¬ bad j o := by
  simp only [avoids, List.mem_cons]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inr hi), h j (Or.inl rfl)⟩
  · rintro ⟨hT, hj⟩ i (rfl | hi)
    · exact hj
    · exact hT i hi

private theorem avoid_cons_step (law : FiniteLaw Ω) (bad : J → Ω → Prop) {x : Rat}
    {j : J} {T : List J}
    (hcond : law.probability (fun o => bad j o ∧ avoids bad T o) ≤ x *
      law.probability (avoids bad T)) :
    (1 - x) * law.probability (avoids bad T) ≤ law.probability (avoids bad (j :: T)) := by
  have hs := law.probability_split (avoids bad T) (bad j)
  have h1 := probability_congr law (fun o => and_comm (a := avoids bad T o) (b := bad j o))
  have h2 := probability_congr law (fun o => (avoids_cons_iff bad j T o).symm)
  rw [h1, h2] at hs
  have hmul : (1 - x) * law.probability (avoids bad T) =
      law.probability (avoids bad T) - x * law.probability (avoids bad T) := by
    simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul]
  rw [hmul]
  apply (Rat.sub_right_le_iff_le_add).mpr
  conv => lhs; rw [hs, Rat.add_comm (law.probability (fun o => bad j o ∧ avoids bad T o))]
  exact Rat.add_le_add_left.mpr hcond

private theorem pow_antitone {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {m n : Nat} (hmn : m ≤ n) : r ^ n ≤ r ^ m := by
  induction hmn with
  | refl => exact Rat.le_refl
  | step _ ih =>
    rw [Rat.pow_succ]
    exact Rat.le_trans
      (by simpa only [Rat.mul_one] using
        Rat.mul_le_mul_of_nonneg_left hr1 (Rat.pow_nonneg hr0)) ih

section

variable (law : FiniteLaw Ω) (bad : J → Ω → Prop) (events : List J)
variable (depends : J → J → Bool) (d : Nat) (x : Rat)

/-- Local independence sufficient for the usual local lemma induction.
    For a bad event, this requires independence from simultaneous avoidance
    of any list of its non-neighbours. -/
def independentOfNonneighbors : Prop :=
  ∀ i ∈ events, ∀ T : List J,
    (∀ j ∈ T, j ∈ events ∧ j ≠ i ∧ depends i j = false) →
    law.probability (fun o => bad i o ∧ avoids bad T o) =
      law.probability (bad i) * law.probability (avoids bad T)

private theorem avoid_append_lower (hr0 : 0 ≤ 1 - x) {n : Nat}
    (hstep : ∀ S : List J, S.length < n → S.Nodup → S ⊆ events →
      ∀ j ∈ events, j ∉ S →
        law.probability (fun o => bad j o ∧ avoids bad S o) ≤ x *
          law.probability (avoids bad S))
    (T U : List J) (hnd : (T ++ U).Nodup) (hsub : T ++ U ⊆ events)
    (hLen : (T ++ U).length ≤ n) :
    (1 - x) ^ T.length * law.probability (avoids bad U) ≤
      law.probability (avoids bad (T ++ U)) := by
  induction T with
  | nil => simp [Rat.pow_zero, Rat.one_mul]
  | cons j T ih =>
    change (j :: (T ++ U)).Nodup at hnd
    obtain ⟨hj, hT⟩ := List.nodup_cons.mp hnd
    have hjIn : j ∈ events := hsub (by simp)
    have hsubT : T ++ U ⊆ events := fun _ hm => hsub (List.mem_cons_of_mem _ hm)
    have hLenT : (T ++ U).length < n := by
      change (T ++ U).length + 1 ≤ n at hLen
      omega
    have hcond := hstep (T ++ U) hLenT hT hsubT j hjIn hj
    have hrec := ih hT hsubT (Nat.le_of_lt hLenT)
    apply Rat.le_trans _ (avoid_cons_step law bad hcond)
    rw [List.length_cons, Rat.pow_succ, Rat.mul_comm ((1 - x) ^ T.length), Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left hrec hr0

/-- Inductive bound on every bad event after imposing avoidance of others. -/
theorem conditional_bound (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hProb : ∀ i ∈ events, law.probability (bad i) ≤ x * (1 - x) ^ d)
    (hDegree : ∀ i ∈ events, ((events.filter (depends i)).length ≤ d))
    (hIndep : independentOfNonneighbors law bad events depends)
    (T : List J) (hNodup : T.Nodup) (hSubset : T ⊆ events) (i : J)
    (hi : i ∈ events) (hiT : i ∉ T) :
    law.probability (fun o => bad i o ∧ avoids bad T o) ≤ x * law.probability (avoids bad T) := by
  have hr0 : 0 ≤ 1 - x := (Rat.le_sub_iff).mpr (by simpa only [Rat.zero_add] using Rat.le_of_lt hx1)
  have hr1 : 1 - x ≤ 1 := (Rat.sub_right_le_iff_le_add).mpr (by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1)).mpr hx0)
  let bound (n : Nat) : Prop := ∀ S : List J, S.length = n → S.Nodup → S ⊆ events →
    ∀ j ∈ events, j ∉ S → law.probability (fun o => bad j o ∧ avoids bad S o) ≤
      x * law.probability (avoids bad S)
  have allBounds (n : Nat) : bound n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hLen hND hSub j hj hjNot
      let near := S.filter (depends j)
      let far := S.filter (fun t => !(depends j t))
      have hm : (near ++ far).Perm S := List.filter_append_perm (depends j) S
      have hn : (near ++ far).Nodup := hm.nodup_iff.mpr hND
      have hevents : near ++ far ⊆ events := fun z hz => hSub (hm.mem_iff.mp hz)
      have hnear : near.length ≤ d := by
        apply Nat.le_trans _ (hDegree j hj)
        have hnearND : near.Nodup := List.filter_sublist.nodup hND
        apply hnearND.length_le_of_subset
        intro t ht
        exact List.mem_filter.mpr ⟨hSub (List.mem_filter.mp ht).1, (List.mem_filter.mp ht).2⟩
      have hlocal : ∀ U : List J, U.length < n → U.Nodup → U ⊆ events →
          ∀ t ∈ events, t ∉ U →
            law.probability (fun o => bad t o ∧ avoids bad U o) ≤ x *
              law.probability (avoids bad U) := by
        intro U hU hUND hUSub
        exact ih U.length hU U rfl hUND hUSub
      have hprod := avoid_append_lower law bad events x hr0 hlocal near far hn hevents
        (Nat.le_of_eq (hm.length_eq.trans hLen))
      rw [probability_avoids_congr law bad hm] at hprod
      have hnonadj : ∀ t ∈ far, t ∈ events ∧ t ≠ j ∧ depends j t = false := by
        intro t ht
        obtain ⟨hmem, hflag⟩ := List.mem_filter.mp ht
        refine ⟨hSub hmem, fun h => hjNot (h ▸ hmem), ?_⟩
        cases hd : depends j t
        · rfl
        · simp [hd] at hflag
      have hmul : law.probability (fun o => bad j o ∧ avoids bad far o) =
          law.probability (bad j) * law.probability (avoids bad far) :=
        hIndep j hj far hnonadj
      have hinc : law.probability (fun o => bad j o ∧ avoids bad S o) ≤
          law.probability (fun o => bad j o ∧ avoids bad far o) :=
        law.probability_mono (fun _ _ h => ⟨h.1, fun t ht => h.2 t (List.mem_filter.mp ht).1⟩)
      have hscale := probability_nonneg law (avoids bad far)
      have hpow : (1 - x) ^ d ≤ (1 - x) ^ near.length := pow_antitone hr0 hr1 hnear
      calc
        _ ≤ law.probability (bad j) * law.probability (avoids bad far) := hmul ▸ hinc
        _ ≤ (x * (1 - x) ^ d) * law.probability (avoids bad far) :=
          Rat.mul_le_mul_of_nonneg_right (hProb j hj) hscale
        _ ≤ x * law.probability (avoids bad S) := by
          rw [Rat.mul_assoc]
          exact Rat.mul_le_mul_of_nonneg_left
            (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpow hscale) hprod) hx0
  exact allBounds T.length T rfl hNodup hSubset i hi hiT

/-- Finite symmetric Lovász local lemma. There is positive probability that
    none of the events occur. -/
theorem symmetric_probability_pos (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hProb : ∀ i ∈ events, law.probability (bad i) ≤ x * (1 - x) ^ d)
    (hDegree : ∀ i ∈ events, ((events.filter (depends i)).length ≤ d))
    (hIndep : independentOfNonneighbors law bad events depends) (hNodup : events.Nodup) :
    0 < law.probability (avoids bad events) := by
  have hr : 0 < 1 - x := (Rat.lt_iff_sub_pos x 1).mp hx1
  have hlocal : ∀ U : List J, U.length < events.length → U.Nodup → U ⊆ events →
      ∀ t ∈ events, t ∉ U →
        law.probability (fun o => bad t o ∧ avoids bad U o) ≤ x *
          law.probability (avoids bad U) := by
    intro U _ hU hUSub
    exact conditional_bound law bad events depends d x hx0 hx1 hProb hDegree hIndep U hU hUSub
  have h := avoid_append_lower law bad events x (Rat.le_of_lt hr) hlocal events []
    (by simpa using hNodup) (by simp) (by simp)
  rw [probability_avoids_nil law bad, Rat.mul_one, List.append_nil] at h
  exact Rat.not_le.mp (fun hre => (Rat.not_le.mpr (Rat.pow_pos hr)) (Rat.le_trans h hre))

private theorem exists_of_probability_pos (p : Ω → Prop) (h : 0 < law.probability p) :
    ∃ o ∈ law.outcomes, p o := by
  classical
  apply Classical.byContradiction
  intro hn
  have he : law.probability p = 0 := by
    unfold FiniteLaw.probability ratSum
    have heq : (law.outcomes.map fun o => if p o then law.mass o else 0) =
        law.outcomes.map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left
      intro o ho
      simp only [if_neg (fun hp => hn ⟨o, ho, hp⟩)]
    rw [heq, Rational.sum_const, Rat.mul_zero]
  rw [he] at h
  exact (Rat.not_lt.mpr Rat.le_refl) h

/-- Existence form of the finite symmetric local lemma. -/
theorem symmetric_avoids (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hProb : ∀ i ∈ events, law.probability (bad i) ≤ x * (1 - x) ^ d)
    (hDegree : ∀ i ∈ events, ((events.filter (depends i)).length ≤ d))
    (hIndep : independentOfNonneighbors law bad events depends) (hNodup : events.Nodup) :
    ∃ o ∈ law.outcomes, avoids bad events o :=
  exists_of_probability_pos law _ (symmetric_probability_pos law bad events depends d x
    hx0 hx1 hProb hDegree hIndep hNodup)

end

private theorem bernoulli_one_sub {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : Nat) :
    1 - (d : Rat) * x ≤ (1 - x) ^ d := by
  have hr : 0 ≤ 1 - x := (Rat.le_sub_iff).mpr (by simpa only [Rat.zero_add] using hx1)
  induction d with
  | zero =>
    change 1 - 0 * x ≤ (1 - x) ^ (0 : Nat)
    simp only [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.pow_zero]
    exact Rat.le_refl
  | succ d ih =>
    rw [Rat.pow_succ]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right ih hr)
    have hrest : 0 ≤ ((d : Rat) * x) * x :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hx0) hx0
    have hiden : (1 - (d : Rat) * x) * (1 - x) =
        (1 - ((d + 1 : Nat) : Rat) * x) + ((d : Rat) * x) * x := by
      rw [Rational.natCast_add]
      change (1 - (d : Rat) * x) * (1 - x) =
        (1 - ((d : Rat) + 1) * x) + ((d : Rat) * x) * x
      simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.mul_one,
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.neg_add]
      ac_rfl
    rw [hiden]
    simpa only [Rat.add_zero] using (Rat.add_le_add_left).mpr hrest

private theorem mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

/-- A rational sufficient criterion avoiding any use of the real constant
    `e`. This constant is sufficient when the event bounds vanish faster
    than the inverse dependency degree, as required in Section 6. -/
theorem sufficient_rational_criterion (d : Nat) :
    ∃ x : Rat, 0 ≤ x ∧ x < 1 ∧
      1 / (4 * ((d : Rat) + 1)) ≤ x * (1 - x) ^ d := by
  let u : Rat := (d : Rat) + 1
  have hu1 : 1 ≤ u := by
    rw [← Rat.zero_add 1]
    exact (Rat.add_le_add_right).mpr Rat.natCast_nonneg
  have hu0 : 0 < u := Rational.lt_of_lt_of_le (by decide : (0 : Rat) < 1) hu1
  have htwo : (0 : Rat) < 2 := by decide
  have hfour : (0 : Rat) < 4 := by decide
  let x := 1 / (2 * u)
  have hx : 0 ≤ x := Rational.div_nonneg (by decide) (Rat.mul_pos htwo hu0)
  have hux : u * x = 1 / 2 := by
    have hreview : u * x = ((1 / 2) / u) * u := by
      simp only [x, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]
    rw [hreview, Rat.div_mul_cancel (Rat.ne_of_gt hu0)]
  have hxHalf : x ≤ 1 / 2 := by
    rw [← hux]
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hu1 hx
  have hx1 : x < 1 := Rational.lt_of_le_of_lt hxHalf (by decide +kernel)
  have hdu : (d : Rat) ≤ u := by
    simpa only [Rat.add_zero] using
      (Rat.add_le_add_left (c := (d : Rat))).mpr (by decide : (0 : Rat) ≤ 1)
  have hdHalf : (d : Rat) * x ≤ 1 / 2 := by
    rw [← hux]
    exact Rat.mul_le_mul_of_nonneg_right hdu hx
  have hhalf_sum : ((1 : Rat) / 2) + 1/2 = 1 := by decide +kernel
  have hhalf_sq : (1 : Rat) / 2 ≤ (1 - x) ^ d := by
    apply Rat.le_trans _ (bernoulli_one_sub hx (Rat.le_of_lt hx1) d)
    apply (Rat.le_sub_iff).mpr
    have hsum : ((1 : Rat) / 2) + 1/2 ≤ 1 := by
      rw [hhalf_sum]
      exact Rat.le_refl
    exact Rat.le_trans ((Rat.add_le_add_left).mpr hdHalf)
      hsum
  refine ⟨x, hx, hx1, Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left hhalf_sq hx)⟩
  change 1 / (4 * u) ≤ x * (1/2)
  apply (Rational.div_le_iff (Rat.mul_pos hfour hu0)).mpr
  have hhalf4 : ((1 : Rat) / 2) * 4 = 2 := by decide +kernel
  have hhalf2 : ((1 : Rat) / 2) * 2 = 1 := by decide +kernel
  have hidentity : x * (1 / 2) * (4 * u) = (u * x) * (((1 : Rat) / 2) * 4) := by
    simp only [Rat.mul_comm, mul_left_comm, Rat.mul_assoc]
  rw [hidentity, hux, hhalf4, hhalf2]
  exact Rat.le_refl

/-- A finite symmetric local lemma with the sufficient bound
    `p ≤ 1 / (4(d+1))`. -/
theorem symmetric_avoids_of_rational_bound (law : FiniteLaw Ω) (bad : J → Ω → Prop)
    (events : List J) (depends : J → J → Bool) (d : Nat)
    (hProb : ∀ i ∈ events, law.probability (bad i) ≤ 1 / (4 * ((d : Rat) + 1)))
    (hDegree : ∀ i ∈ events, ((events.filter (depends i)).length ≤ d))
    (hIndep : independentOfNonneighbors law bad events depends) (hNodup : events.Nodup) :
    ∃ o ∈ law.outcomes, avoids bad events o := by
  obtain ⟨x, hx0, hx1, hbound⟩ := sufficient_rational_criterion d
  exact symmetric_avoids law bad events depends d x hx0 hx1
    (fun i hi => Rat.le_trans (hProb i hi) hbound) hDegree hIndep hNodup

end AlonKim.LocalLemma
