import AlonKimAnalysis.GroupThinning

/-! Restrict fresh inclusion coins and the thinning recursion to present labels. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace AlonKimAnalysis.GroupThinning

variable {A B : Type}

def restrictCoins (e : B ↪ A) (u : A → ℝ) : B → ℝ := fun b => u (e b)

theorem measurable_restrictCoins (e : B ↪ A) : Measurable (restrictCoins e) :=
  measurable_pi_iff.mpr fun b => measurable_pi_apply (e b)

variable [Fintype A] [Fintype B]

/-- Restricting a product of probability laws along an embedding gives
the product of the corresponding component laws. -/
theorem pi_map_embedding {X : Type} [MeasurableSpace X] (law : A → Measure X)
    [∀ a, IsProbabilityMeasure (law a)] (e : B ↪ A) :
    (Measure.pi law).map (fun u b => u (e b)) = Measure.pi (fun b => law (e b)) := by
  classical
  have hInd : iIndepFun (fun (a : A) (u : A → X) => u a) (Measure.pi law) :=
    iIndepFun_pi (X := fun _ : A => id) (fun _ => aemeasurable_id)
  have h := (hInd.precomp e.injective).map_fun_eq_pi_map
    (fun b => (measurable_pi_apply (e b)).aemeasurable)
  change (Measure.pi law).map (fun u b => u (e b)) =
    Measure.pi (fun b => (Measure.pi law).map (Function.eval (e b))) at h
  rw [h]
  apply congrArg Measure.pi
  funext b
  simpa using Measure.pi_map_eval law (e b)

/-- Labels that never receive a thinning group have no effect on the
law of the independent inclusion coins read by the other labels. -/
theorem coins_map_embedding (e : B ↪ A) :
    (coins A).map (restrictCoins e) = coins B := by
  exact pi_map_embedding (fun _ : A => coinLaw) e

/-- Adding labels outside the retained family leaves the outcome on
embedded labels unchanged, with no averaging or almost-everywhere condition. -/
theorem chosen_embedding (e : B ↪ A) (adjA : A → A → Prop) (adjB : B → B → Prop)
    (groupA : A → Option ℕ) (groupB : B → Option ℕ) (targetA : A → ℝ) (targetB : B → ℝ)
    (hAdj : ∀ b c, adjA (e b) (e c) ↔ adjB b c)
    (hGroup : ∀ b, groupA (e b) = groupB b)
    (hTarget : ∀ b, targetA (e b) = targetB b)
    (hOutside : ∀ a, a ∉ Set.range e → groupA a = none) :
    ∀ t u b, chosen adjA groupA targetA t u (e b) ↔
      chosen adjB groupB targetB t (restrictCoins e u) b := by
  classical
  intro t
  induction t with
  | zero => exact fun _ _ => Iff.rfl
  | succ t ih =>
    intro u b
    let E := freeSet adjA (chosen adjA groupA targetA t) (e b)
    let F := freeSet adjB (chosen adjB groupB targetB t) b
    have hEF : E = (restrictCoins e) ⁻¹' F := by
      ext w
      change (∀ a, adjA (e b) a → ¬ chosen adjA groupA targetA t w a) ↔
        ∀ c, adjB b c → ¬ chosen adjB groupB targetB t (restrictCoins e w) c
      constructor
      · intro h c hc hchosen
        exact h (e c) ((hAdj b c).mpr hc) ((ih w c).mpr hchosen)
      · intro h a ha hchosen
        by_cases hmem : a ∈ Set.range e
        · obtain ⟨c,rfl⟩ := hmem
          exact h c ((hAdj b c).mp ha) ((ih w c).mp hchosen)
        · obtain ⟨group, _, hactive⟩ := chosen_group_before hchosen
          rw [hOutside a hmem] at hactive
          cases hactive
    have hF : MeasurableSet F := measurableSet_freeSet adjB _ (measurableSet_chosen adjB groupB targetB t) b
    have hMass : (coins A).real E = (coins B).real F := by
      unfold Measure.real
      rw [hEF, ← Measure.map_apply (measurable_restrictCoins e) hF, coins_map_embedding]
    by_cases h : groupB b = some t
    · have hA := (hGroup b).trans h
      simp only [chosen, if_pos h, if_pos hA]
      change (u ∈ E ∧ u (e b) < targetA (e b) / (coins A).real E) ↔
        (restrictCoins e u ∈ F ∧ restrictCoins e u b < targetB b / (coins B).real F)
      rw [hMass, hTarget, hEF]
      exact Iff.rfl
    · have hn : groupA (e b) ≠ some t := fun hb => h ((hGroup b).symm.trans hb)
      simpa only [chosen, if_neg h, if_neg hn] using ih u b

/-- In particular, the inclusion probability agrees under the embedded
experiment and the experiment on the retained family. -/
theorem chosen_measure_embedding (e : B ↪ A) (adjA : A → A → Prop) (adjB : B → B → Prop)
    (groupA : A → Option ℕ) (groupB : B → Option ℕ) (targetA : A → ℝ) (targetB : B → ℝ)
    (hAdj : ∀ b c, adjA (e b) (e c) ↔ adjB b c)
    (hGroup : ∀ b, groupA (e b) = groupB b)
    (hTarget : ∀ b, targetA (e b) = targetB b)
    (hOutside : ∀ a, a ∉ Set.range e → groupA a = none) (t : ℕ) (b : B) :
    coins A {u | chosen adjA groupA targetA t u (e b)} =
      coins B {u | chosen adjB groupB targetB t u b} := by
  have hset : {u | chosen adjA groupA targetA t u (e b)} =
      (restrictCoins e) ⁻¹' {u | chosen adjB groupB targetB t u b} :=
    Set.ext fun u => chosen_embedding e adjA adjB groupA groupB targetA targetB hAdj hGroup hTarget hOutside t u b
  rw [hset, ← Measure.map_apply (measurable_restrictCoins e)
    (measurableSet_chosen adjB groupB targetB t b), coins_map_embedding]

end AlonKimAnalysis.GroupThinning
