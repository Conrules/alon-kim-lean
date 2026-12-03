import AlonKimAnalysis.ProfitDiscretization

/-!
# Averaging the deletions and combining interval matchings

Each level is retained for exactly `l` shifts. Combining means deleting a
lower candidate whenever it conflicts with any original higher candidate.
The conflict degree bounds how often any higher candidate can be charged.
-/

open scoped BigOperators

namespace AlonKimAnalysis.DyadicCombination

open ProfitDiscretization

noncomputable section

private theorem kept_count (g l : ℕ) :
    (Finset.univ.filter (fun d : Fin (g + l) => g ≤ d.val)).card = l := by
  classical
  let kept := Finset.univ.filter (fun d : Fin (g + l) => g ≤ d.val)
  have hcard : (Finset.univ : Finset (Fin l)).card = kept.card := by
    apply Finset.card_bij (fun a _ => Fin.natAdd g a)
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.natAdd]⟩
    · intro a _ b _ hab
      apply Fin.ext
      have hval := congrArg Fin.val hab
      change g + a.val = g + b.val at hval
      omega
    · intro b hb
      have hbg : g ≤ b.val := (Finset.mem_filter.mp hb).2
      have hbl := b.isLt
      let a : Fin l := ⟨b.val - g, by omega⟩
      refine ⟨a, Finset.mem_univ _, Fin.ext ?_⟩
      change g + (b.val - g) = b.val
      omega
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Summing over all equally weighted shifts counts each retained level
exactly `l` times. -/
theorem sum_keep_one_level (g l : ℕ) (h : 0 < period g l) (k : ℤ) (p : ℝ) :
    (∑ d : Fin (g + l), if retained g l d.val k then p else 0) = (l : ℝ) * p := by
  classical
  have hcast : (↑(g + l) : ℤ) = period g l := by simp [period]
  have hP : 0 < g + l := by
    have : 0 < (↑(g + l) : ℤ) := hcast ▸ h
    exact_mod_cast this
  have : NeZero (g + l) := ⟨hP.ne'⟩
  have hmod := Int.emod_nonneg k h.ne'
  let b : Fin (g + l) := ⟨(k % period g l).toNat, by
    have hbound : (↑((k % period g l).toNat) : ℤ) < ↑(g + l) := by
      rw [Int.toNat_of_nonneg hmod, hcast]
      exact Int.emod_lt_of_pos k h
    exact_mod_cast hbound⟩
  have hres (d : Fin (g + l)) : residue g l d.val k = ((b + d).val : ℤ) := by
    rw [residue, Fin.val_add, Int.natCast_mod, Int.natCast_add, hcast]
    change (k + (d.val : ℤ)) % period g l =
      ((↑((k % period g l).toNat) : ℤ) + (d.val : ℤ)) % period g l
    rw [Int.toNat_of_nonneg hmod, Int.emod_add_emod]
  have hkeep (d : Fin (g + l)) : retained g l d.val k ↔ g ≤ (b + d).val := by
    unfold retained
    rw [hres]
    exact Int.ofNat_le
  have hsum : (∑ d : Fin (g + l), if retained g l d.val k then p else 0) =
      ∑ d : Fin (g + l), if g ≤ d.val then p else 0 :=
    Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun d => by
      change (if retained g l d.val k then p else 0) = (if g ≤ (b + d).val then p else 0)
      simp only [hkeep])
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, kept_count, nsmul_eq_mul]

/-- Expected retained weight over all shifts, in unnormalized sum form. -/
theorem sum_keep_all_levels {ι : Type*} [Fintype ι] (g l : ℕ) (h : 0 < period g l)
    (k : ι → ℤ) (p : ι → ℝ) :
    (∑ d : Fin (g + l), ∑ a, if retained g l d.val (k a) then p a else 0) =
      (l : ℝ) * ∑ a, p a := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => sum_keep_one_level g l h (k a) (p a))

theorem exists_interval_parameters (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g l : ℕ, 0 < g ∧ 0 < l ∧ (B : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) ≤ δ ∧
      (g : ℝ) / ((g : ℝ) + l) ≤ δ := by
  obtain ⟨g, hg⟩ := exists_nat_gt ((B : ℝ) / δ)
  have hgR : 0 < (g : ℝ) := (div_nonneg (Nat.cast_nonneg _) hδ.le).trans_lt hg
  obtain ⟨l, hl⟩ := exists_nat_gt ((g : ℝ) / δ)
  have hlR : 0 < (l : ℝ) := (div_pos hgR hδ).trans hl
  have hpow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n hn =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
  refine ⟨g, l, by exact_mod_cast hgR, by exact_mod_cast hlR, ?_, ?_⟩
  · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ g)).mpr
    calc
      _ ≤ (g : ℝ) * δ := ((div_lt_iff₀ hδ).mp hg).le
      _ = δ * g := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (by norm_num)).trans (hpow g)) hδ.le
  · apply (div_le_iff₀ (add_pos hgR hlR)).mpr
    calc
      _ ≤ (l : ℝ) * δ := ((div_lt_iff₀ hδ).mp hl).le
      _ = δ * l := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgR.le) hδ.le

section Combining

variable {ι : Type*}

def blocked (conflicts : ι → ι → Prop) (level : ι → ℤ)
    (candidates : Finset ι) (a : ι) : Prop :=
  ∃ b ∈ candidates, level a < level b ∧ conflicts a b

def combined (conflicts : ι → ι → Prop) (level : ι → ℤ) (candidates : Finset ι) : Finset ι :=
  open Classical in candidates.filter (fun a => ¬ blocked conflicts level candidates a)

theorem mem_combined_iff {conflicts : ι → ι → Prop} {level : ι → ℤ}
    {candidates : Finset ι} {a : ι} :
    a ∈ combined conflicts level candidates ↔
      a ∈ candidates ∧ ¬ blocked conflicts level candidates a := by
  classical
  simp [combined]

theorem combined_matching (conflicts : ι → ι → Prop)
    (hsymm : ∀ ⦃a b⦄, conflicts a b → conflicts b a)
    (level : ι → ℤ) (candidates : Finset ι)
    (hwithin : ∀ a ∈ candidates, ∀ b ∈ candidates,
      a ≠ b → level a = level b → ¬ conflicts a b) :
    ∀ a ∈ combined conflicts level candidates, ∀ b ∈ combined conflicts level candidates,
      a ≠ b → ¬ conflicts a b := by
  intro a ha b hb hne hmeet
  obtain ⟨haC, haN⟩ := mem_combined_iff.mp ha
  obtain ⟨hbC, hbN⟩ := mem_combined_iff.mp hb
  rcases lt_trichotomy (level a) (level b) with hlt | heq | hgt
  · exact haN ⟨b, hbC, hlt, hmeet⟩
  · exact hwithin a haC b hbC hne heq hmeet
  · exact hbN ⟨a, haC, hgt, hsymm hmeet⟩

/-- The combined matching loses at most a fraction `B * gap` of the
total candidate profit. No within-interval matching assumption is needed
for the weighted estimate itself. -/
theorem combined_profit_lower (conflicts : ι → ι → Prop) (level : ι → ℤ)
    (candidates : Finset ι) (profit : ι → ℝ) (hprofit : ∀ a ∈ candidates, 0 ≤ profit a)
    {B : ℕ} {gap : ℝ} (hgap : 0 ≤ gap)
    (hB : ∀ b ∈ candidates, (open Classical in
      candidates.filter (fun a => level a < level b ∧ conflicts a b)).card ≤ B)
    (hratio : ∀ a ∈ candidates, ∀ b ∈ candidates, level a < level b →
      conflicts a b → profit a ≤ gap * profit b) :
    (1 - (B : ℝ) * gap) * (∑ a ∈ candidates, profit a) ≤
      ∑ a ∈ combined conflicts level candidates, profit a := by
  classical
  let bad := candidates.filter (blocked conflicts level candidates)
  let charge (a : ι) := if h : blocked conflicts level candidates a then h.choose else a
  have hcharge (a : ι) (ha : a ∈ bad) :
      charge a ∈ candidates ∧ level a < level (charge a) ∧ conflicts a (charge a) := by
    have h := (Finset.mem_filter.mp ha).2
    dsimp only [charge]
    rw [dif_pos h]
    exact h.choose_spec
  have hremoved : (∑ a ∈ bad, profit a) ≤ (B : ℝ) * gap * ∑ a ∈ candidates, profit a := by
    calc
      _ ≤ ∑ a ∈ bad, gap * profit (charge a) := Finset.sum_le_sum (fun a ha => by
        obtain ⟨hb, hl, hm⟩ := hcharge a ha
        exact hratio a (Finset.mem_filter.mp ha).1 (charge a) hb hl hm)
      _ = ∑ b ∈ candidates, ∑ a ∈ bad with charge a = b, gap * profit (charge a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a ha => (hcharge a ha).1)
          (fun a => gap * profit (charge a))).symm
      _ ≤ ∑ b ∈ candidates, ((B : ℝ) * gap) * profit b := by
        apply Finset.sum_le_sum
        intro b hb
        let charged := bad.filter (fun a => charge a = b)
        have hcard : charged.card ≤ B := by
          refine (Finset.card_le_card (s := charged)
            (t := candidates.filter (fun a => level a < level b ∧ conflicts a b)) ?_).trans (hB b hb)
          intro a ha
          obtain ⟨haBad, haEq⟩ := Finset.mem_filter.mp ha
          have hs := (hcharge a haBad).2
          rw [haEq] at hs
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haBad).1, hs⟩
        change (∑ a ∈ charged, gap * profit (charge a)) ≤ _
        calc
          _ = ∑ _a ∈ charged, gap * profit b :=
            Finset.sum_congr rfl (fun _ ha => by rw [(Finset.mem_filter.mp ha).2])
          _ = (charged.card : ℝ) * (gap * profit b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B : ℝ) * (gap * profit b) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hgap (hprofit b hb))
          _ = _ := (mul_assoc ..).symm
      _ = _ := (Finset.mul_sum ..).symm
  have hsplit : (∑ a ∈ bad, profit a) + (∑ a ∈ combined conflicts level candidates, profit a) =
      ∑ a ∈ candidates, profit a :=
    Finset.sum_filter_add_sum_filter_not candidates (blocked conflicts level candidates) profit
  rw [sub_mul, one_mul]
  linarith only [hremoved, hsplit]

end Combining

end

end AlonKimAnalysis.DyadicCombination
