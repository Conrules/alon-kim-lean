import AlonKim.LocalSelection.Rules
import AlonKim.Rational
import AlonKim.FiniteList

/-! Combining the profit-interval matchings in Section 3.3. -/

namespace AlonKim.ProfitIntervals

open LocalSelection

variable {A V : Type} [DecidableEq A]

def Blocked (support : A → List V) (interval : A → Int) (candidates : List A) (a : A) :
    Prop :=
  ∃ b ∈ candidates, interval a < interval b ∧ Meets support a b

noncomputable def combined (support : A → List V) (interval : A → Int) (candidates : List A) :
    List A :=
  open Classical in candidates.filter (fun a => decide (¬ Blocked support interval candidates a))

omit [DecidableEq A] in
theorem mem_combined_iff {support : A → List V} {interval : A → Int}
    {candidates : List A} {a : A} :
    a ∈ combined support interval candidates ↔
      a ∈ candidates ∧ ¬ Blocked support interval candidates a := by
  classical
  simp [combined]

omit [DecidableEq A] in
/-- Each interval is a matching, and a lower member is deleted even
when the higher member witnessing its deletion is itself deleted. -/
theorem combined_matching (support : A → List V) (interval : A → Int) (candidates : List A)
    (hwithin : ∀ a ∈ candidates, ∀ b ∈ candidates, a ≠ b → interval a = interval b →
      ¬ Meets support a b) :
    IsMatching support (· ∈ combined support interval candidates) := by
  intro a b ha hb hne hmeet
  obtain ⟨ha', hqa⟩ := mem_combined_iff.mp ha
  obtain ⟨hb', hqb⟩ := mem_combined_iff.mp hb
  rcases Int.lt_trichotomy (interval a) (interval b) with hab | hab | hab
  · exact hqa ⟨b, hb', hab, hmeet⟩
  · exact hwithin a ha' b hb' hne hab hmeet
  · exact hqb ⟨a, ha', hab, meets_symm hmeet⟩

noncomputable def removed (support : A → List V) (interval : A → Int) (candidates : List A) :
    List A :=
  open Classical in candidates.filter (fun a => decide (Blocked support interval candidates a))

omit [DecidableEq A] in
theorem mem_removed_iff {support : A → List V} {interval : A → Int}
    {candidates : List A} {a : A} :
    a ∈ removed support interval candidates ↔ a ∈ candidates ∧ Blocked support interval candidates a := by
  classical
  simp [removed]

private noncomputable def chargedTo (support : A → List V) (interval : A → Int)
    (candidates : List A) (a : A) : A :=
  open Classical in if h : Blocked support interval candidates a then h.choose else a

omit [DecidableEq A] in
private theorem chargedTo_spec (support : A → List V) (interval : A → Int)
    (candidates : List A) (a : A) (ha : a ∈ removed support interval candidates) :
    let b := chargedTo support interval candidates a
    b ∈ candidates ∧ interval a < interval b ∧ Meets support a b := by
  classical
  have hex := (mem_removed_iff.mp ha).2
  rw [chargedTo, dif_pos hex]
  exact hex.choose_spec

/-- The interval-merging loss, before setting the profit ratio to
(2^{-g}). Each removed member is charged to a higher blocker,
and any blocker receives at most (B) charges. -/
theorem removed_profit_le (support : A → List V) (interval : A → Int) (candidates : List A)
    (hn : candidates.Nodup) (profit : A → Rat) (hprofit : ∀ a ∈ candidates, 0 ≤ profit a)
    {B : Nat} {gapRatio : Rat} (hgap : 0 ≤ gapRatio)
    (hB : ∀ b ∈ candidates,
      candidates.countP (fun a => open Classical in
        decide (interval a < interval b ∧ Meets support a b)) ≤ B)
    (hratio : ∀ a ∈ candidates, ∀ b ∈ candidates, interval a < interval b →
      Meets support a b → profit a ≤ profit b * gapRatio) :
    ((removed support interval candidates).map profit).sum ≤
      (B : Rat) * ((candidates.map profit).sum) * gapRatio := by
  classical
  let L := removed support interval candidates
  let charge := chargedTo support interval candidates
  have hr (a : A) (ha : a ∈ L) :
      charge a ∈ candidates ∧ interval a < interval (charge a) ∧ Meets support a (charge a) :=
    chargedTo_spec support interval candidates a ha
  have hcharge : (L.map profit).sum ≤ (L.map (fun a => profit (charge a) * gapRatio)).sum := by
    apply Rational.sum_le_sum
    intro a ha
    have hk := hr a ha
    exact hratio a (mem_removed_iff.mp ha).1 (charge a) hk.1 hk.2.1 hk.2.2
  rw [Rational.sum_mul, Rational.sum_group L hn charge (fun a ha => (hr a ha).1) profit] at hcharge
  have hc (b : A) (hb : b ∈ candidates) :
      L.countP (fun a => decide (charge a = b)) ≤ B := by
    calc
      _ ≤ L.countP (fun a => decide (interval a < interval b ∧ Meets support a b)) := by
        apply List.countP_mono_left
        intro a ha he
        have heq := of_decide_eq_true he
        exact decide_eq_true (heq ▸ (hr a ha).2)
      _ ≤ candidates.countP (fun a => decide (interval a < interval b ∧ Meets support a b)) :=
        List.filter_sublist.countP_le
      _ ≤ B := hB b hb
  have hsum :
      (candidates.map (fun b => (L.countP (fun a => decide (charge a = b)) : Rat) * profit b)).sum
        ≤ (B : Rat) * (candidates.map profit).sum := by
    rw [Rat.mul_comm, ← Rational.sum_mul]
    apply Rational.sum_le_sum
    intro b hb
    rw [Rat.mul_comm (profit b)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hc b hb)) (hprofit b hb)
  exact Rat.le_trans hcharge (Rat.mul_le_mul_of_nonneg_right hsum hgap)

private theorem add_mod_small {a b p : Nat} (ha : a < p) (hb : b < p) :
    (a + b) % p = if a + b < p then a + b else a + b - p := by
  by_cases h : a + b < p
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · have hlt : a + b - p < p := by omega
    rw [if_neg h]
    rw [Nat.mod_eq (a + b) p, if_pos (by omega : 0 < p ∧ p ≤ a + b),
      Nat.mod_eq_of_lt hlt]

private theorem rotate_inj {p : Nat} (a : Fin p) : Function.Injective (fun b => a + b) := by
  intro b c heq
  apply Fin.ext
  have h := congrArg Fin.val heq
  rw [Fin.val_add, Fin.val_add, add_mod_small a.isLt b.isLt, add_mod_small a.isLt c.isLt] at h
  by_cases hb : a.val + b.val < p <;> by_cases hc : a.val + c.val < p <;>
    simp only [hb, hc, if_true, if_false] at h <;> omega

private theorem rotate_surj {p : Nat} (a y : Fin p) : ∃ d : Fin p, a + d = y := by
  by_cases h : a.val ≤ y.val
  · let d : Fin p := ⟨y.val - a.val, by have := y.isLt; omega⟩
    refine ⟨d, Fin.ext ?_⟩
    rw [Fin.val_add]
    have heq : a.val + d.val = y.val := by dsimp only [d]; omega
    rw [heq, Nat.mod_eq_of_lt y.isLt]
  · let d : Fin p := ⟨p + y.val - a.val, by have := a.isLt; omega⟩
    refine ⟨d, Fin.ext ?_⟩
    rw [Fin.val_add]
    have heq : a.val + d.val = p + y.val := by dsimp only [d]; have := a.isLt; omega
    rw [heq, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

private theorem rotate_perm {p : Nat} (a : Fin p) :
    ((List.finRange p).map (fun d => a + d)).Perm (List.finRange p) := by
  have hN : ((List.finRange p).map (fun d => a + d)).Nodup :=
    List.Pairwise.map _ (fun _ _ h heq => h (rotate_inj a heq)) (List.nodup_finRange p)
  apply (List.perm_ext_iff_of_nodup hN (List.nodup_finRange p)).mpr
  intro y
  constructor
  · intro _
    exact List.mem_finRange y
  · intro _
    obtain ⟨d, h⟩ := rotate_surj a y
    exact List.mem_map.mpr ⟨d, List.mem_finRange d, h⟩

private theorem base_residue_count {p g : Nat} (hg : g ≤ p) :
    (List.finRange p).countP (fun j => decide (j.val < g)) = g := by
  rw [List.countP_eq_length_filter]
  let small := (List.finRange g).map (Fin.castLE hg)
  have hn : small.Nodup := List.Pairwise.map (Fin.castLE hg)
    (fun _ _ h heq => h (Fin.ext (congrArg (fun i : Fin p => i.val) heq)))
    (List.nodup_finRange g)
  have hperm : ((List.finRange p).filter (fun j => decide (j.val < g))).Perm small := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange p).filter _) hn).mpr
    intro j
    constructor
    · intro hj
      let b : Fin g := ⟨j.val, of_decide_eq_true (List.mem_filter.mp hj).2⟩
      exact List.mem_map.mpr ⟨b, List.mem_finRange b, Fin.ext rfl⟩
    · intro hj
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true b.isLt⟩
  exact hperm.length_eq.trans (by simp [small])

def deletionFlag {p : Nat} (g : Nat) (residue shift : Fin p) : Bool :=
  decide ((residue + shift).val < g)

/-- Each profit class is deleted for exactly (g) shifts modulo (p).
Writing rotation as addition just changes the sign of the shift index. -/
theorem deletion_count {p g : Nat} (hg : g ≤ p) (a : Fin p) :
    (List.finRange p).countP (deletionFlag g a) = g := by
  have h := (rotate_perm a).countP_eq (fun j => decide (j.val < g))
  rw [List.countP_map] at h
  exact h.trans (base_residue_count hg)

omit [DecidableEq A] in
/-- Summed over all shifts, retaining residues preserves exactly
(p-g) copies of the profit of every member. -/
theorem shifted_retained_profit {p g : Nat} (hg : g ≤ p) (items : List A)
    (residue : A → Fin p) (profit : A → Rat) :
    ((List.finRange p).map (fun d =>
      ((items.filter (fun a => !deletionFlag g (residue a) d)).map profit).sum)).sum =
        ((p - g : Nat) : Rat) * (items.map profit).sum := by
  simp only [Rational.sum_filter]
  rw [Rational.sum_swap, Rat.mul_comm, ← Rational.sum_mul]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [← Rational.sum_filter, Rational.sum_const]
  have h := List.length_eq_countP_add_countP (l := List.finRange p) (deletionFlag g (residue a))
  rw [List.length_finRange, deletion_count hg, List.countP_eq_length_filter] at h
  have hnot : (fun d : Fin p => decide (¬ deletionFlag g (residue a) d = true)) =
      (fun d => !deletionFlag g (residue a) d) := by
    funext d
    cases deletionFlag g (residue a) d <;> simp
  rw [hnot] at h
  have hkeep :
      ((List.finRange p).filter (fun d => !deletionFlag g (residue a) d)).length = p - g := by
    omega
  rw [hkeep, Rat.mul_comm]

end AlonKim.ProfitIntervals
