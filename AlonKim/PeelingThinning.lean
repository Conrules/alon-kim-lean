import AlonKim.Peeling
import AlonKim.Thinning

/-! The round order supplies the mass condition for reverse insertion. -/

namespace AlonKim.Peeling

open LocalSelection

variable {A V : Type} [DecidableEq A] [DecidableEq V]

def conflict (support : A → List V) (a b : A) : Prop :=
  intersects support a b = true

omit [DecidableEq A] in
theorem conflict_symm (support : A → List V) (a b : A) :
    conflict support a b → conflict support b a := by
  intro hab
  obtain ⟨v, ha, hb⟩ := intersects_iff.mp hab
  exact intersects_iff.mpr ⟨v, hb, ha⟩

/-- A list of survivors in removal order, with the order within a round
left free. All retained members were removed by the same peeling run. -/
def RemovalSchedule (support : A → List V) (weight : A → Rat)
    (r : Nat) (original chosen : List A) (round : A → Nat) : Prop :=
  (∀ a ∈ chosen, RemovedAt support weight r original (round a) a) ∧
  chosen.Pairwise (fun a b => round a ≤ round b)

theorem reverseFeasible_of_schedule (support : A → List V) (weight : A → Rat)
    {r : Nat} {original chosen : List A} (round : A → Nat)
    (hOriginal : original.Nodup) (hChosen : chosen.Nodup)
    (hNonneg : ∀ a ∈ original, 0 ≤ weight a)
    (hNonempty : ∀ a ∈ original, support a ≠ [])
    (hs : RemovalSchedule support weight r original chosen round) :
    Thinning.ReverseFeasible (conflict support) weight (coefficient r) chosen := by
  classical
  induction chosen with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨hremoved, hsorted⟩ := hs
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    obtain ⟨haNot, hRest⟩ := List.nodup_cons.mp hChosen
    have hRemovedRest : ∀ b ∈ rest, RemovedAt support weight r original (round b) b :=
      fun b hb => hremoved b (List.mem_cons_of_mem a hb)
    have hRestSchedule : RemovalSchedule support weight r original rest round :=
      ⟨hRemovedRest, htail⟩
    refine ⟨ih hRest hRestSchedule, ?_⟩
    let current := removeRounds support weight r original (round a)
    have hg : current.Nodup := (removeRounds_sublist (round a)).nodup hOriginal
    have ha : RemovedAt support weight r original (round a) a := hremoved a (by simp)
    have haOriginal : a ∈ original :=
      (removeRounds_sublist (round a)).subset (mem_current_of_removed_later (Nat.le_refl _) ha)
    have hmemCurrent (b : A) (hb : b ∈ rest) : b ∈ current :=
      mem_current_of_removed_later (hhead b hb) (hRemovedRest b hb)
    let good (b : A) : Prop :=
      decide (b ∈ rest) = true ∧ b ≠ a ∧ intersects support a b = true
    let remaining := rest.filter (fun b => decide (conflict support a b))
    let charged := current.filter (fun b => decide (good b))
    have hperm : remaining.Perm charged := by
      apply (List.perm_ext_iff_of_nodup (hRest.filter _) (hg.filter _)).mpr
      intro b
      change b ∈ remaining ↔ b ∈ charged
      simp only [remaining, charged, List.mem_filter, decide_eq_true_eq, good, conflict]
      constructor
      · rintro ⟨hb, hi⟩
        exact ⟨hmemCurrent b hb, hb, fun heq => haNot (heq ▸ hb),
          @of_decide_eq_true (conflict support a b) (Classical.propDecidable _) hi⟩
      · rintro ⟨_, hb, _, hi⟩
        exact ⟨hb, @decide_eq_true (conflict support a b) (Classical.propDecidable _) hi⟩
    have heq := Rational.sum_perm hperm weight
    change ratSum remaining weight ≤ _
    unfold ratSum
    rw [heq]
    unfold charged
    rw [Rational.sum_filter]
    simpa only [decide_eq_true_eq, good, current] using
      earlier_conflictWeight_le hOriginal hNonneg ha (hNonempty a haOriginal)
        (fun b => decide (b ∈ rest))

/-- Applying reverse thinning to a removal schedule gives the precise
marginals on the surviving parts. -/
theorem exists_matching_of_schedule (support : A → List V) (weight : A → Rat)
    {r : Nat} {original chosen : List A} (round : A → Nat) {C' : Rat}
    (hC' : 0 < C') (hC : coefficient r ≤ C')
    (hOriginal : original.Nodup) (hChosen : chosen.Nodup)
    (hPositive : ∀ a ∈ original, 0 < weight a)
    (hNonempty : ∀ a ∈ original, support a ≠ [])
    (hs : RemovalSchedule support weight r original chosen round) :
    ∃ Ω : Type, ∃ law : FiniteLaw Ω, ∃ selected : A → Ω → Prop,
      (∀ a ∈ chosen, law.probability (selected a) = weight a / C') ∧
      (∀ a ∉ chosen, ∀ o, ¬ selected a o) ∧
      ∀ o, IsMatching support (fun a => selected a o) := by
  have hpos (a : A) (ha : a ∈ chosen) : 0 < weight a := by
    have hr := hs.1 a ha
    apply hPositive
    exact (removeRounds_sublist (round a)).subset
      (mem_current_of_removed_later (Nat.le_refl _) hr)
  have hbudget := reverseFeasible_of_schedule support weight round hOriginal hChosen
    (fun a ha => Rat.le_of_lt (hPositive a ha)) hNonempty hs
  obtain ⟨Ω, law, selected, hm, hnone, hmatching⟩ :=
    Thinning.exists_matching_with_marginals (conflict support) (conflict_symm support)
      weight hC' hC chosen hChosen hpos hbudget
  refine ⟨Ω, law, selected, hm, hnone, ?_⟩
  intro o a b ha hb hab hmeet
  exact hmatching a b o hab ha hb (intersects_iff.mpr hmeet)

end AlonKim.Peeling
