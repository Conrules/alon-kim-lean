import AlonKimAnalysis.Regularization
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi

/-! A single independent-activation step of the ordinary-colouring
nibble. This file records exact event probabilities and overlap bounds. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal

namespace AlonKim.Analysis.Nibble

noncomputable section

variable {n : Nat} {V : Type} [DecidableEq V]

abbrev Edge (n : Nat) := Fin n

def vertices (H : MultiHypergraph n V) (e : Edge n) : Finset V :=
  (H.vertices e).toFinset

def incident (H : MultiHypergraph n V) (A : Finset V) (v : V) : Finset (Edge n) :=
  Finset.univ.filter (fun e => vertices H e ⊆ A ∧ v ∈ vertices H e)

/-- The available edges meeting a set of vertices. -/
def touching (H : MultiHypergraph n V) (A S : Finset V) : Finset (Edge n) :=
  S.biUnion (incident H A)

@[simp]
theorem mem_incident (H : MultiHypergraph n V) (A : Finset V) (v : V) (e : Edge n) :
    e ∈ incident H A v ↔ vertices H e ⊆ A ∧ v ∈ vertices H e := by simp [incident]

@[simp]
theorem mem_touching (H : MultiHypergraph n V) (A S : Finset V) (e : Edge n) :
    e ∈ touching H A S ↔ vertices H e ⊆ A ∧ ∃ v ∈ S, v ∈ vertices H e := by
  simp only [touching, Finset.mem_biUnion, mem_incident]
  aesop

theorem incident_empty_of_notMem (H : MultiHypergraph n V) {A : Finset V} {v : V} (hv : v ∉ A) :
    incident H A v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hsub, hmem⟩ := (mem_incident H A v e).mp he
  exact hv (hsub hmem)

theorem incident_card_le (H : MultiHypergraph n V) (A : Finset V) (v : V) :
    (incident H A v).card ≤ H.degree v := by
  classical
  have hE : (List.finRange n).toFinset = (Finset.univ : Finset (Edge n)) := by ext e; simp
  have hcard := (List.nodup_finRange n).card_eq_countP (P := fun e => v ∈ H.vertices e)
  rw [hE] at hcard
  change (incident H A v).card ≤ (List.finRange n).countP (fun e => decide (v ∈ H.vertices e))
  rw [← hcard]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [vertices] using ((mem_incident H A v e).mp he).2⟩

theorem inter_card_le_codegree (H : MultiHypergraph n V) (A : Finset V) (v w : V) :
    ((incident H A v) ∩ (incident H A w)).card ≤ H.codegree v w := by
  classical
  have hE : (List.finRange n).toFinset = (Finset.univ : Finset (Edge n)) := by ext e; simp
  have hcard := (List.nodup_finRange n).card_eq_countP
    (P := fun e => v ∈ H.vertices e ∧ w ∈ H.vertices e)
  rw [hE] at hcard
  change _ ≤ (List.finRange n).countP (fun e => decide (v ∈ H.vertices e ∧ w ∈ H.vertices e))
  rw [← hcard]
  apply Finset.card_le_card
  intro e he
  have h := Finset.mem_inter.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    List.mem_toFinset.mp ((mem_incident H A v e).mp h.1).2,
    List.mem_toFinset.mp ((mem_incident H A w e).mp h.2).2⟩

theorem touching_card_le_sum (H : MultiHypergraph n V) (A S : Finset V) :
    (touching H A S).card ≤ ∑ v ∈ S, (incident H A v).card :=
  Finset.card_biUnion_le

/-- The difference between counting touching edges once and counting all
incidences is bounded by the sum of the possible pair overlaps. -/
theorem sum_incident_le_touching_add (H : MultiHypergraph n V) (A S : Finset V)
    {C : Nat} (hC : H.CodegreeLE C) :
    (∑ v ∈ S, (incident H A v).card) ≤ (touching H A S).card + C * S.card ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [touching]
  | @insert v S hv ih =>
    have hi : ((incident H A v) ∩ touching H A S).card ≤ S.card * C := by
      have hsub : (incident H A v) ∩ touching H A S ⊆
          S.biUnion (fun w => (incident H A v) ∩ incident H A w) := by
        intro e he
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp he
        obtain ⟨w, hw, h₃⟩ := Finset.mem_biUnion.mp h₂
        exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_inter.mpr ⟨h₁, h₃⟩⟩
      apply (Finset.card_le_card hsub).trans
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ w ∈ S, C := Finset.sum_le_sum fun w hw =>
          (inter_card_le_codegree H A v w).trans (hC (fun h => hv (h ▸ hw)))
        _ = _ := by simp
    rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
    have htouch : touching H A (insert v S) = incident H A v ∪ touching H A S := by
      simp [touching, Finset.biUnion_insert]
    rw [htouch]
    have hcard := Finset.card_union_add_card_inter (incident H A v) (touching H A S)
    have hbound : C * S.card ^ 2 + S.card * C ≤ C * (S.card + 1) ^ 2 := by
      nlinarith
    omega

def noFlags {ι : Type*} (F : Finset ι) : Set (ι → Bool) :=
  {w | ∀ e ∈ F, w e = false}

def isolatedFlag {ι : Type*} [DecidableEq ι] (F : Finset ι) (e : ι) : Set (ι → Bool) :=
  {w | w e = true ∧ w ∈ noFlags (F.erase e)}

/-- Vertices touched by any activated available edge are removed from the
pool for subsequent rounds. -/
def survive (H : MultiHypergraph n V) (A : Finset V) (w : Edge n → Bool) : Finset V :=
  open Classical in A.filter (fun v => w ∈ noFlags (incident H A v))

@[simp]
theorem mem_survive (H : MultiHypergraph n V) (A : Finset V) (w : Edge n → Bool) (v : V) :
    v ∈ survive H A w ↔ v ∈ A ∧ w ∈ noFlags (incident H A v) := by
  classical
  simp [survive]

theorem subset_survive_iff (H : MultiHypergraph n V) (A S : Finset V) (w : Edge n → Bool) :
    S ⊆ survive H A w ↔ S ⊆ A ∧ w ∈ noFlags (touching H A S) := by
  simp only [Finset.subset_iff, mem_survive, noFlags, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun v hv => (h hv).1, ?_⟩
    intro e he
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp he
    exact (h hv).2 e hve
  · rintro ⟨hsub, hflags⟩ v hv
    exact ⟨hsub hv, fun e he => hflags e (Finset.mem_biUnion.mpr ⟨v, hv, he⟩)⟩

/-- An activated available edge joins the matching if it is isolated
among the activated edges of this round. -/
def accepted (H : MultiHypergraph n V) (A : Finset V) (w : Edge n → Bool) (e : Edge n) : Prop :=
  vertices H e ⊆ A ∧ w ∈ isolatedFlag (touching H A (vertices H e)) e

theorem accepted_disjoint (H : MultiHypergraph n V) (A : Finset V) (w : Edge n → Bool)
    {e f : Edge n} (he : accepted H A w e) (hf : accepted H A w f) (hne : e ≠ f) :
    ¬ H.Intersects e f := by
  rintro ⟨v, hve, hvf⟩
  have hmeet : f ∈ (touching H A (vertices H e)).erase e :=
    Finset.mem_erase.mpr ⟨hne.symm, (mem_touching H _ _ _).mpr
      ⟨hf.1, v, List.mem_toFinset.mpr hve, List.mem_toFinset.mpr hvf⟩⟩
  have hzero : w f = false := he.2.2 f hmeet
  simpa [hzero] using hf.2.1

theorem accepted_avoids_future (H : MultiHypergraph n V) (A : Finset V) (w : Edge n → Bool)
    {e : Edge n} (he : accepted H A w e) :
    Disjoint (vertices H e) (survive H A w) := by
  apply Finset.disjoint_left.mpr
  intro v hv hs
  have hs' : w ∈ noFlags (incident H A v) := ((mem_survive H A w v).mp hs).2
  have hflag := hs' e ((mem_incident H A v e).mpr ⟨he.1, hv⟩)
  exact Bool.noConfusion (hflag.symm.trans he.2.1)

/-- Independent Bernoulli edge-activation flags for one round. -/
def flagLaw (ι : Type*) [Fintype ι] (p : unitInterval) : Measure (ι → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false p)

instance flagLaw_isProbability (ι : Type*) [Fintype ι] (p : unitInterval) :
    IsProbabilityMeasure (flagLaw ι p) := by unfold flagLaw; infer_instance

private theorem prob_rectangle {ι : Type*} [Fintype ι] (p : unitInterval) (sets : ι → Set Bool) :
    (flagLaw ι p).real (Set.univ.pi sets) = ∏ i, (bernoulliMeasure true false p).real (sets i) := by
  unfold flagLaw
  simp [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

theorem flagLaw_noFlags {ι : Type*} [Fintype ι] (p : unitInterval) (F : Finset ι) :
    (flagLaw ι p).real (noFlags F) = (1 - (p : ℝ)) ^ F.card := by
  classical
  let S (i : ι) : Set Bool := if i ∈ F then {false} else Set.univ
  have heq : noFlags F = Set.univ.pi S := by
    ext w
    simp only [noFlags, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, S]
    constructor
    · intro h i
      by_cases hi : i ∈ F <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  rw [heq, prob_rectangle]
  have hprob (i : ι) : (bernoulliMeasure true false p).real (S i) =
      if i ∈ F then 1 - (p : ℝ) else 1 := by
    by_cases hi : i ∈ F
    · simp only [S, hi, if_true]
      exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by decide) rfl
    · simp [S, hi]
  simp_rw [hprob]
  rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem flagLaw_isolatedFlag {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (F : Finset ι) {e : ι} (he : e ∈ F) :
    (flagLaw ι p).real (isolatedFlag F e) = (p : ℝ) * (1 - (p : ℝ)) ^ (F.card - 1) := by
  classical
  let S (i : ι) : Set Bool := if i = e then {true} else if i ∈ F then {false} else Set.univ
  have heq : isolatedFlag F e = Set.univ.pi S := by
    ext w
    simp only [isolatedFlag, noFlags, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, S]
    constructor
    · rintro ⟨hw, hf⟩ i
      by_cases hie : i = e
      · simpa [hie] using hw
      · by_cases hi : i ∈ F
        · simp [hie, hi, hf i (Finset.mem_erase.mpr ⟨hie, hi⟩)]
        · simp [hie, hi]
    · intro h
      refine ⟨by simpa using h e, fun i hi => ?_⟩
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      simpa [hne, hm] using h i
  rw [heq, prob_rectangle]
  have hprob (i : ι) : (bernoulliMeasure true false p).real (S i) =
      if i ∈ F then (if i = e then (p : ℝ) else 1 - (p : ℝ)) else 1 := by
    by_cases h : i = e
    · subst i
      simp only [S, he, if_true]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)
    · by_cases hi : i ∈ F
      · simp only [S, h, hi, if_true, if_false]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by decide) rfl
      · simp [S, h, hi]
  simp_rw [hprob]
  rw [Finset.prod_ite_mem_eq, ← Finset.prod_erase_mul F _ he]
  have hh : (∏ i ∈ F.erase e, if i = e then (p : ℝ) else 1 - (p : ℝ)) =
      ∏ _ ∈ F.erase e, (1 - (p : ℝ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.mem_erase.mp hi).1
  rw [hh, Finset.prod_const, Finset.card_erase_of_mem he, if_pos rfl, mul_comm]

end

end AlonKim.Analysis.Nibble
