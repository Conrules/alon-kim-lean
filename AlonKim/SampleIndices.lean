import AlonKim.Transfer
import AlonKim.Rational
import AlonKim.FiniteList

/-! Every deterministic index is repeated the same number of times
in the sampling schedule of Section 6. -/

namespace AlonKim.SampleIndices

def index {P copies : Nat} (sample : Fin (P * copies)) : Fin P :=
  ⟨sample.val / copies, by
    have hcopies : 0 < copies := by
      by_cases h : copies = 0
      · have := sample.isLt
        simp [h] at this
      · exact Nat.pos_of_ne_zero h
    exact (Nat.div_lt_iff_lt_mul hcopies).mpr sample.isLt⟩

def sample {P copies : Nat} (p : Fin P) (j : Fin copies) : Fin (P * copies) :=
  ⟨p.val * copies + j.val, by
    have h := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt p.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h
    have := j.isLt
    omega⟩

theorem index_sample {P copies : Nat} (p : Fin P) (j : Fin copies) :
    index (sample p j) = p := by
  apply Fin.ext
  change (p.val * copies + j.val) / copies = p.val
  rw [Nat.mul_comm p.val, Nat.add_comm, Nat.add_mul_div_left _ _ j.pos,
    Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private def withinIndex {P copies : Nat} (s : Fin (P * copies)) : Fin copies :=
  ⟨s.val % copies, Nat.mod_lt _ (by
    by_cases h : copies = 0
    · have := s.isLt
      simp [h] at this
    · exact Nat.pos_of_ne_zero h)⟩

private theorem withinIndex_sample {P copies : Nat} (p : Fin P) (j : Fin copies) :
    withinIndex (sample p j) = j := by
  apply Fin.ext
  change (p.val * copies + j.val) % copies = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem sample_index_within {P copies : Nat} (s : Fin (P * copies)) :
    sample (index s) (withinIndex s) = s := by
  apply Fin.ext
  change (s.val / copies) * copies + s.val % copies = s.val
  rw [Nat.mul_comm, Nat.add_comm]
  exact Nat.mod_add_div _ _

private theorem enumeration_perm (P copies : Nat) :
    ((List.finRange P).flatMap (fun d => (List.finRange copies).map (sample d))).Perm
      (List.finRange (P * copies)) := by
  let all := (List.finRange P).flatMap (fun d => (List.finRange copies).map (sample d))
  have hn : all.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro d _
      apply List.Pairwise.map (sample d) _ (List.nodup_finRange copies)
      intro i j hij h
      exact hij ((withinIndex_sample d i).symm.trans ((congrArg withinIndex h).trans
        (withinIndex_sample d j)))
    · apply (List.nodup_finRange P).imp
      intro a b hab i hi j hj h
      obtain ⟨i', _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hj
      exact hab ((index_sample a i').symm.trans ((congrArg index h).trans (index_sample b j')))
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
  intro j
  constructor
  · intro _
    exact List.mem_finRange _
  · intro _
    exact List.mem_flatMap.mpr ⟨index j, List.mem_finRange _, List.mem_map.mpr
      ⟨withinIndex j, List.mem_finRange _, sample_index_within j⟩⟩

theorem count_repeated {P copies : Nat} (good : Fin P → Bool) :
    (List.finRange (P * copies)).countP (fun j => good (index j)) =
      (List.finRange P).countP good * copies := by
  rw [← (enumeration_perm P copies).countP_eq]
  rw [List.countP_flatMap]
  have h : (List.finRange P).map
      (fun p => ((List.finRange copies).map (sample p)).countP (fun j => good (index j))) =
      (List.finRange P).map (fun p => if good p then copies else 0) := by
    apply List.map_congr_left
    intro p _
    rw [List.countP_map]
    simp only [Function.comp_def, index_sample]
    cases good p <;> simp
  simpa only [Function.comp_def, h] using FiniteList.sum_indicator_mul (List.finRange P) good copies

/-- The proportion of good deterministic indices is preserved by taking the
same number of independent copies for every index. -/
theorem good_fraction_repeated {P copies : Nat} (good : Fin P → Bool) {fraction : Rat}
    (hgood : fraction * (P : Rat) ≤ ((List.finRange P).countP good : Rat)) :
    fraction * ((P * copies : Nat) : Rat) ≤
      ((List.finRange (P * copies)).countP (fun j => good (index j)) : Rat) := by
  rw [count_repeated, Rational.natCast_mul, Rational.natCast_mul, ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right hgood Rat.natCast_nonneg

end AlonKim.SampleIndices
