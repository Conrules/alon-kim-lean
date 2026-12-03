import AlonKim.MomentBounds
import AlonKim.SamplingProductBlocks
import AlonKim.SamplingLocalReads
import AlonKim.GreedyRemainder
import AlonKim.Thinning

/-! Independent copies of a local matching sampler supply one batch of
colours in a Pippenger–Spencer type argument. The residual degree has an
upper tail from the joint probabilities of edges left uncoloured. -/

namespace AlonKim.KahnBatch

open LocalSelection
open ProductLaw (Configuration product value DependsOn)
open SamplingProductBlocks
open SamplingLocalReads (Near)
open OriginalDependency (Adjacent)

variable {n R : Nat} {V : Type} {H : MultiHypergraph n V}

/-- Each edge selection is determined by independent inputs in a ball of
fixed radius. The walk begins at a vertex of the edge. -/
structure LocalizedMatching (H : MultiHypergraph n V) (R : Nat) where
  N : Nat
  Input : Type
  laws : Fin N → FiniteLaw Input
  chosen : Configuration Input N → Fin n → Prop
  matching : ∀ o ⦃a b⦄, a ≠ b → chosen o a → chosen o b → ¬ H.Intersects a b
  reads : Fin n → Fin N → Bool
  depends : ∀ f, DependsOn (reads f) (fun o => chosen o f)
  location : Fin N → V
  local_reads : ∀ f z, reads f z = true →
    ∃ u ∈ H.vertices f, Near (Adjacent H) R u (location z)

private theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (hle : a ≤ b) (j : Nat) :
    a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp only [Rat.pow_zero, Rat.le_refl]
  | succ j ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hle (Rat.pow_nonneg (Rat.le_trans ha hle)))

private theorem activity_const {X : Type} (r : Rat) (xs : List X) :
    walkActivityWeight (fun _ => r) xs = r ^ xs.length := by
  induction xs with
  | nil => simp only [walkActivityWeight, List.length_nil, Rat.pow_zero]
  | cons a xs ih =>
    rw [walkActivityWeight, ih, List.length_cons, Rat.pow_succ, Rat.mul_comm]

private theorem prod_const {X : Type} (r : Rat) (xs : List X) :
    (xs.map (fun _ => r)).prod = r ^ xs.length := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Rat.pow_zero]
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, Rat.pow_succ, Rat.mul_comm]

private theorem pow_add (a : Rat) (i j : Nat) : a ^ (i + j) = a ^ i * a ^ j := by
  induction j with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ j ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem pow_mul (a : Rat) (i j : Nat) : (a ^ i) ^ j = a ^ (i * j) := by
  induction j with
  | zero => simp only [Nat.mul_zero, Rat.pow_zero]
  | succ j ih =>
    rw [Rat.pow_succ, ih, Nat.mul_succ, pow_add]

private theorem bernoulli_lower {p : Rat} (hp : 0 ≤ p) (hp1 : p ≤ 1) (l : Nat) :
    1 - (l : Rat) * p ≤ (1 - p) ^ l := by
  have hu : 0 ≤ 1 - p := (Rat.le_iff_sub_nonneg _ _).mp hp1
  induction l with
  | zero =>
    change (1 : Rat) - 0 * p ≤ (1 - p) ^ (0 : Nat)
    simp only [Rat.pow_zero, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.le_refl]
  | succ l ih =>
    have hmul := Rat.mul_le_mul_of_nonneg_right ih hu
    have hstep : 1 - ((l + 1 : Nat) : Rat) * p ≤ (1 - (l : Rat) * p) * (1 - p) := by
      rw [Rational.natCast_add, Rat.natCast_ofNat]
      have hn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := l)) hp) hp
      grind
    rw [Rat.pow_succ]
    exact Rat.le_trans hstep hmul

private theorem probability_or_eq_add_of_disjoint {Ω : Type} (law : FiniteLaw Ω)
    (p q : Ω → Prop) (hd : ∀ o, p o → ¬ q o) :
    law.probability (fun o => p o ∨ q o) = law.probability p + law.probability q := by
  have ht := law.probability_split (fun o => p o ∨ q o) p
  have h₁ : (fun o => (p o ∨ q o) ∧ p o) = p := by
    funext o
    exact propext ⟨And.right, fun h => ⟨Or.inl h,h⟩⟩
  have h₂ : (fun o => (p o ∨ q o) ∧ ¬p o) = q := by
    funext o
    exact propext ⟨fun h => h.1.elim (fun hp => (h.2 hp).elim) id,
      fun hq => ⟨Or.inr hq, fun hp => hd o hp hq⟩⟩
  rw [h₁, h₂] at ht
  exact ht

private theorem probability_exists_eq_sum {Ω F : Type} (law : FiniteLaw Ω)
    (event : F → Ω → Prop) (xs : List F) (hn : xs.Nodup)
    (hd : ∀ o a, a ∈ xs → ∀ b, b ∈ xs → a ≠ b → event a o → ¬ event b o) :
    law.probability (fun o => ∃ a ∈ xs, event a o) =
      ratSum xs (fun a => law.probability (event a)) := by
  induction xs with
  | nil => simp [FiniteLaw.probability, ratSum_zero]
  | cons a xs ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
    have he : (fun o => ∃ b ∈ a :: xs, event b o) = fun o => event a o ∨ ∃ b ∈ xs, event b o := by
      funext o
      exact propext (by simp)
    rw [he, probability_or_eq_add_of_disjoint, ratSum_cons]
    · rw [ih hnd (fun o b hb c hc => hd o b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))]
    · intro o hA ⟨b,hb,hB⟩
      exact hd o a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
        (fun h => ha (h.symm ▸ hb)) hA hB

namespace LocalizedMatching

variable (S : LocalizedMatching H R)

noncomputable def marginal (f : Fin n) : Rat :=
  (product S.laws).probability (fun o => S.chosen o f)

def batchLaws (s : Nat) : Fin (slots S.N s) → FiniteLaw S.Input :=
  blockLaws (fun _ : Fin s => S.laws)

abbrev Outcome (s : Nat) := Configuration S.Input (slots S.N s)

def picked {s : Nat} (f : Fin n) (j : Fin s) (o : S.Outcome s) : Prop :=
  S.chosen (block S.N s j o) f

def missed {s : Nat} (f : Fin n) (o : S.Outcome s) : Prop :=
  ∀ j : Fin s, ¬ S.picked f j o

noncomputable def colour {s : Nat} (o : S.Outcome s) (f : Fin n) : Option (Fin s) :=
  (List.finRange s).find? (fun j => @decide (S.picked f j o) (Classical.propDecidable _))

theorem colour_eq_none_iff {s : Nat} (o : S.Outcome s) (f : Fin n) :
    S.colour o f = none ↔ S.missed f o := by
  unfold colour missed
  rw [List.find?_eq_none]
  simp

theorem colour_proper {s : Nat} (o : S.Outcome s) {e f : Fin n} {j : Fin s}
    (hne : e ≠ f) (hm : H.Intersects e f) (he : S.colour o e = some j) :
    S.colour o f ≠ some j := by
  intro hf
  have hget (g : Fin n) (hg : S.colour o g = some j) : S.picked g j o := by
    have h := List.find?_some
      (p := fun i : Fin s => @decide (S.picked g i o) (Classical.propDecidable _)) hg
    exact @of_decide_eq_true _ (Classical.propDecidable _) h
  have hae := hget e he
  have haf := hget f hf
  exact S.matching _ hne hae haf hm

private theorem badRound_depends_block (xs : List (Fin n)) (s : Nat) (j : Fin s) :
    DependsOn (fun z => decide ((coordinate S.N s z).1 = j))
      (fun o => ∀ f ∈ xs, ¬ S.picked f j o) := by
  intro o o' hagree
  have he (f : Fin n) : S.picked f j o = S.picked f j o' := by
    apply S.depends f
    intro z _
    rw [value_block, value_block]
    apply hagree
    exact decide_eq_true (congrArg Prod.fst (coordinate_embed S.N s j z))
  exact propext ⟨fun h f hf hp => h f hf ((he f).symm ▸ hp), fun h f hf hp => h f hf (he f ▸ hp)⟩

theorem probability_all_missed (xs : List (Fin n)) (s : Nat) :
    (product (S.batchLaws s)).probability (fun o => ∀ f ∈ xs, S.missed f o) =
      ((product S.laws).probability (fun o => ∀ f ∈ xs, ¬ S.chosen o f)) ^ s := by
  let events (j : Fin s) (o : S.Outcome s) := ∀ f ∈ xs, ¬ S.picked f j o
  let mask (j : Fin s) (z : Fin (slots S.N s)) := decide ((coordinate S.N s z).1 = j)
  have hDisj : ∀ ⦃i j : Fin s⦄, i ≠ j → ∀ z, mask i z = true → mask j z = false := by
    intro i j hij z hz
    exact decide_eq_false (fun h => hij ((of_decide_eq_true hz).symm.trans h))
  have hi := ProductLaw.independentFamily_of_disjoint (S.batchLaws s) mask events
    (S.badRound_depends_block xs s) hDisj
  have he : (fun o => ∀ f ∈ xs, S.missed f o) = fun o => ∀ j ∈ List.finRange s, events j o := by
    funext o
    exact propext ⟨fun h j _ f hf => h f hf j, fun h f hf j => h j (List.mem_finRange _) f hf⟩
  rw [he, hi _ (List.nodup_finRange s)]
  have hOne (j : Fin s) : (product (S.batchLaws s)).probability (events j) =
      (product S.laws).probability (fun o => ∀ f ∈ xs, ¬ S.chosen o f) :=
    probability_block (fun _ => S.laws) j (fun o => ∀ f ∈ xs, ¬ S.chosen o f)
  rw [funext hOne, activity_const, List.length_finRange]

theorem probability_none_in_star [DecidableEq V] (xs : List (Fin n)) (hn : xs.Nodup)
    (v : V) (hv : ∀ f ∈ xs, v ∈ H.vertices f) :
    (product S.laws).probability (fun o => ∀ f ∈ xs, ¬ S.chosen o f) =
      1 - ratSum xs (S.marginal) := by
  have he : (fun o => ∀ f ∈ xs, ¬ S.chosen o f) = fun o => ¬ ∃ f ∈ xs, S.chosen o f := by
    funext o
    exact propext ⟨fun h ⟨f,hf,hp⟩ => h f hf hp, fun h f hf hp => h ⟨f,hf,hp⟩⟩
  have ht := probability_exists_eq_sum (product S.laws) (fun f o => S.chosen o f) xs hn
    (fun o a ha b hb hab hp hq => S.matching o hab hp hq ⟨v,hv a ha,hv b hb⟩)
  rw [he, Thinning.probability_complement, ht]
  rfl

theorem probability_missed_subset_le [DecidableEq V] (xs : List (Fin n)) (hn : xs.Nodup)
    (v : V) (hv : ∀ f ∈ xs, v ∈ H.vertices f) (s : Nat) {p β : Rat}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hβ : (1 - p) ^ s ≤ β)
    (hMin : ∀ f ∈ xs, p ≤ S.marginal f) :
    (product (S.batchLaws s)).probability (fun o => ∀ f ∈ xs, S.missed f o) ≤
      (xs.map (fun _ => β)).prod := by
  rw [S.probability_all_missed, S.probability_none_in_star xs hn v hv, prod_const]
  have h0 : 0 ≤ 1 - ratSum xs S.marginal := by
    rw [← S.probability_none_in_star xs hn v hv]
    exact (product S.laws).probability_nonneg _
  have hSum : (xs.length : Rat) * p ≤ ratSum xs S.marginal := by
    rw [← ratSum_const]
    exact ratSum_mono hMin
  have hlim : 1 - ratSum xs S.marginal ≤ (1 - p) ^ xs.length := by
    have h := bernoulli_lower hp hp1 xs.length
    grind
  have hfirst := pow_mono h0 hlim s
  rw [pow_mul, Nat.mul_comm xs.length s, ← pow_mul] at hfirst
  exact Rat.le_trans hfirst (pow_mono (Rat.pow_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hp1)) hβ xs.length)

variable [DecidableEq V]

def incident (v : V) : List (Fin n) :=
  (List.finRange n).filter (fun f => decide (v ∈ H.vertices f))

private theorem incident_length (v : V) : (incident (H := H) v).length = H.degree v := by
  simp only [incident, MultiHypergraph.degree, List.countP_eq_length_filter]

open Classical in
theorem uncoveredDegree_eq_sum {s : Nat} (o : S.Outcome s) (v : V) :
    (GreedyRemainder.uncoveredDegree H (S.colour o) v : Rat) =
      ratSum (incident (H := H) v) (fun f => if S.missed f o then 1 else 0) := by
  have he (f : Fin n) : (S.colour o f).isNone = @decide (S.missed f o) (Classical.propDecidable _) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isNone_iff_eq_none, decide_eq_true_eq, colour_eq_none_iff]
  unfold GreedyRemainder.uncoveredDegree GreedyRemainder.uncovered
  have hswap : ((List.finRange n).filter (fun a => (S.colour o a).isNone)).filter
      (fun f => decide (v ∈ H.vertices f)) =
      ((incident (H := H) v).filter (fun a => @decide (S.missed a o) (Classical.propDecidable _))) := by
    simp only [incident, List.filter_filter, he, Bool.and_comm]
  rw [hswap, ← ratSum_filter_where]
  simp only [ratSum_const]
  exact (Rat.mul_one _).symm

theorem probability_degree_ge (D s : Nat) (hD : 0 < D) (hDegree : H.DegreeLE D)
    {p β δ : Rat} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hβ : (1 - p) ^ s ≤ β)
    (hMin : ∀ f, p ≤ S.marginal f) (hδ : 0 < δ) (m : Nat)
    (hm : (m : Rat) ≤ (δ / 2) * (D : Rat)) (v : V) :
    (product (S.batchLaws s)).probability (fun o =>
      (β + δ) * (D : Rat) ≤ (GreedyRemainder.uncoveredDegree H (S.colour o) v : Rat)) ≤
      (β / (β + δ / 2)) ^ m := by
  have hβ₀ : 0 ≤ β := Rat.le_trans (Rat.pow_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hp1)) hβ
  have he : (fun o : S.Outcome s =>
      (β + δ) * (D : Rat) ≤ (GreedyRemainder.uncoveredDegree H (S.colour o) v : Rat)) =
      (fun o : S.Outcome s => (β + δ) * (D : Rat) ≤
        ratSum (incident (H := H) v) (fun f => @ite Rat (S.missed f o) (Classical.propDecidable _) 1 0)) := by
    funext o
    rw [S.uncoveredDegree_eq_sum]
  rw [he]
  refine MomentBounds.probability_indicator_sum_ge_scaled_of_joint
    _ _ ((List.nodup_finRange n).filter _) (fun _ => β) (fun _ _ => hβ₀)
    ?_ (Rat.natCast_pos.mpr hD) hβ₀ hδ m hm ?_
  · intro xs hn hsub
    exact S.probability_missed_subset_le xs hn v
      (fun f hf => of_decide_eq_true (List.mem_filter.mp (hsub hf)).2)
      s hp hp1 hβ (fun f _ => hMin f)
  · rw [ratSum_const]
    change ((incident (H := H) v).length : Rat) * β ≤ β * (D : Rat)
    rw [incident_length]
    rw [Rat.mul_comm β (D : Rat)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hDegree v)) hβ₀

noncomputable def readsDegree (s : Nat) (v : V) (z : Fin (slots S.N s)) : Bool :=
  @decide (∃ f, v ∈ H.vertices f ∧ S.reads f (coordinate S.N s z).2 = true)
    (Classical.propDecidable _)

theorem readsDegree_local {s : Nat} (v : V) (z : Fin (slots S.N s))
    (hz : S.readsDegree s v z = true) :
    Near (Adjacent H) (R + 1) v (S.location (coordinate S.N s z).2) := by
  obtain ⟨f,hv,hRead⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hz
  obtain ⟨u,hu,hPath⟩ := S.local_reads f _ hRead
  by_cases h : v = u
  · exact h.symm ▸ hPath.mono (Nat.le_succ _)
  · exact hPath.prepend (show Adjacent H v u from ⟨h,f,hv,hu⟩)

private theorem degree_depends {s : Nat} (v : V) (T : Rat) :
    DependsOn (S.readsDegree s v) (fun o =>
      T ≤ (GreedyRemainder.uncoveredDegree H (S.colour o) v : Rat)) := by
  intro x y agree
  have hProp (f : Fin n) (hf : v ∈ H.vertices f) (j : Fin s) :
      S.picked f j x = S.picked f j y := by
    apply S.depends
    intro z hz
    rw [value_block, value_block]
    apply agree
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact ⟨f,hf, by simpa only [coordinate_embed] using hz⟩
  have hDegree : (GreedyRemainder.uncoveredDegree H (S.colour x) v : Rat) =
      (GreedyRemainder.uncoveredDegree H (S.colour y) v : Rat) := by
    rw [S.uncoveredDegree_eq_sum, S.uncoveredDegree_eq_sum]
    apply ratSum_congr
    intro f hf
    have hf' : v ∈ H.vertices f := of_decide_eq_true (List.mem_filter.mp hf).2
    have hm : S.missed f x ↔ S.missed f y := by
      unfold missed
      simp only [hProp f hf']
    by_cases hx : S.missed f x
    · simp only [if_pos hx, if_pos (hm.mp hx)]
    · simp only [if_neg hx, if_neg (fun hy => hx (hm.mpr hy))]
  exact congrArg (fun x : Rat => T ≤ x) hDegree

private theorem shared_read_vertices_near {s : Nat} {u v : V}
    (h : ProductLaw.sharesInput (S.readsDegree s) u v = true) :
    Near (Adjacent H) (2 * (R + 1)) u v := by
  obtain ⟨z, _, hz⟩ := List.any_eq_true.mp h
  obtain ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hz
  have h₀ := S.readsDegree_local u z hu
  have h₁ := S.readsDegree_local v z hv
  have hn := h₀.concat (h₁.reverse (by
    intro x y h
    exact OriginalDependency.adjacent_symm h))
  simpa only [Nat.two_mul] using hn

theorem shared_read_bound {s D k : Nat} (hu : H.Uniform k) (hk : 0 < k) (hD : 0 < D)
    (hDegree : H.DegreeLE D) (v : V) :
    ((CodegreePartition.vertexUniverse H).filter (ProductLaw.sharesInput (S.readsDegree s) v)).length ≤
      k ^ (2 * (R + 1)) * D ^ (2 * (R + 1)) := by
  let m := 2 * (R + 1)
  let B := (k - 1) * D
  let events := CodegreePartition.vertexUniverse H
  have hn : events.Nodup := FiniteList.nodup_distinct _
  have hsub : events.filter (ProductLaw.sharesInput (S.readsDegree s) v) ⊆
      Scales.ballVertices (OriginalDependency.neighbors H) v m := by
    intro w hw
    obtain ⟨xs,hwalk,hlen⟩ := S.shared_read_vertices_near (List.mem_filter.mp hw).2
    exact hwalk.mem_ballVertices (OriginalDependency.neighbors H)
      (fun {_ _} h => OriginalDependency.adjacent_mem_neighbors h) hlen
  apply Nat.le_trans (List.Nodup.length_le_of_subset (hn.filter _) hsub)
  apply Nat.le_trans (Scales.length_ballVertices_le _ B
    (OriginalDependency.neighbors_length_le H hu hDegree) m v)
  apply Nat.le_trans (OriginalDependency.ballSizeBound_le_pow B m)
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have heq : B + D = k * D := by
    have he := congrArg (fun a => a * D) (Nat.sub_add_cancel (show 1 ≤ k from hk))
    simpa only [B, Nat.add_mul, Nat.one_mul] using he
  omega

end LocalizedMatching

/-- A batch of independent local matchings with large enough marginals
simultaneously reduces every vertex's remaining degree. The cutoff is
uniform in the number of edges, in the laws, and in the sample count. -/
theorem exists_low_degree_batch (k R : Nat) (hk : 0 < k) {β δ : Rat}
    (hβ : 0 ≤ β) (hδ : 0 < δ) :
    ∃ D₀ : Nat, ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V)
      (D s : Nat), D₀ ≤ D → 0 < D → H.Uniform k → H.DegreeLE D →
      ∀ (experiment : LocalizedMatching H R) (p : Rat), 0 ≤ p → p ≤ 1 → (1 - p) ^ s ≤ β →
        (∀ f, p ≤ experiment.marginal f) →
        ∃ old : Fin n → Option (Fin s),
          (∀ ⦃e f c⦄, e ≠ f → H.Intersects e f → old e = some c → old f ≠ some c) ∧
          ∀ v, (GreedyRemainder.uncoveredDegree H old v : Rat) < (β + δ) * (D : Rat) := by
  let p := 2 * (R + 1)
  let rate := β / (β + δ / 2)
  have hδ2 : 0 < δ / 2 := by
    apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
    simpa only [Rat.zero_mul] using hδ
  have hden : 0 < β + δ / 2 := by grind
  have hr0 : 0 ≤ rate := Rational.div_nonneg hβ hden
  have hr1 : rate < 1 := (Rat.div_lt_iff hden).mpr (by rw [Rat.one_mul]; grind)
  have hc : 0 ≤ ((k ^ p : Nat) : Rat) := Rat.natCast_nonneg
  obtain ⟨D₀, exponent⟩ := MomentBounds.moment_exponent_of_sqrt_scale rate
    ((k ^ p : Nat) : Rat) (δ / 2) p hr0 hr1 hc hδ2
  refine ⟨D₀, ?_⟩
  intro n V inst H D s hD₀ hD hu hDegree S q hq hq1 hpower hlo
  let d := k ^ p * D ^ p
  have hd : (d : Rat) ≤ ((k ^ p : Nat) : Rat) * (D : Rat) ^ p := by
    dsimp only [d]
    rw [Rational.natCast_mul]
    have he : ((D ^ p : Nat) : Rat) = (D : Rat) ^ p := by
      induction p with
      | zero => simp only [Nat.pow_zero, Rat.natCast_ofNat, Rat.pow_zero]
      | succ p ih => rw [Nat.pow_succ, Rat.pow_succ, Rational.natCast_mul, ih]
    rw [he]
    exact Rat.le_refl
  have hS : (D.sqrt : Rat) ≤ 2 * (D : Rat) := by
    have ht : D.sqrt ≤ D := by
      by_cases h0 : D.sqrt = 0
      · omega
      · have h1 : 1 ≤ D.sqrt := by omega
        have hm := Nat.mul_le_mul_left D.sqrt h1
        rw [Nat.mul_one] at hm
        exact Nat.le_trans hm (Nat.sqrt_le D)
    have h := Rat.natCast_le_natCast.mpr ht
    have hn : 0 ≤ (D : Rat) := Rat.natCast_nonneg
    grind
  obtain ⟨m, hm, hsmall⟩ := exponent hD₀ hS hd
  let bad (v : V) (o : S.Outcome s) :=
    (β + δ) * (D : Rat) ≤ (GreedyRemainder.uncoveredDegree H (S.colour o) v : Rat)
  let events := CodegreePartition.vertexUniverse H
  obtain ⟨o, _, hGood⟩ := LocalLemma.symmetric_avoids_of_rational_bound
    (product (S.batchLaws s)) bad events (ProductLaw.sharesInput (S.readsDegree s)) d
    (fun v _ => Rat.le_trans (S.probability_degree_ge D s hD hDegree hq hq1 hpower hlo hδ m hm v) hsmall)
    (fun v _ => S.shared_read_bound hu hk hD hDegree v)
    (ProductLaw.independentOfNonneighbors_sharesInput (S.batchLaws s) _ bad events
      (fun v => S.degree_depends v ((β + δ) * (D : Rat)))) (FiniteList.nodup_distinct _)
  refine ⟨S.colour o, fun _ _ _ => S.colour_proper o, ?_⟩
  intro v
  by_cases hv : v ∈ events
  · exact (Rat.not_le).mp (hGood v hv)
  · have hz : GreedyRemainder.uncoveredDegree H (S.colour o) v = 0 := by
      unfold GreedyRemainder.uncoveredDegree
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro f _ h
        exact hv (CodegreePartition.mem_vertexUniverse H (of_decide_eq_true h))
    rw [hz]
    exact Rat.mul_pos (by grind) (Rat.natCast_pos.mpr hD)

end AlonKim.KahnBatch
