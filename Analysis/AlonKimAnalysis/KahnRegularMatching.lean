import AlonKim.KahnIteration
import AlonKimAnalysis.Regularization

/-! Regular, local, near-uniform matchings suffice for ordinary asymptotic
edge colouring. Regularize each residual instance, apply a short batch,
then restrict the partial colouring before the next batch. -/

noncomputable section

namespace AlonKim.Analysis

open AlonKim.KahnBatch
open AlonKim.Reduction
open AlonKim.GreedyRemainder

/-- The finite nibble input on exactly regular simple uniform hypergraphs. -/
def RegularMatchingFor (k : Nat) : Prop :=
  ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∃ R : Nat, ∃ ξ : ℚ, 0 < ξ ∧ ∃ d₀ : Nat,
      ∀ {n : Nat} {V : Type} [DecidableEq V] (H : MultiHypergraph n V) (D : Nat),
        d₀ ≤ D → 0 < D → H.Uniform k → H.NoParallel → (∀ v, H.degree v = D) →
        AlonKim.Reduction.CodegreeRatLE H (ξ * (D : ℚ)) →
        ∃ S : LocalizedMatching H R, ∀ f, (1 - ε) / (D : ℚ) ≤ S.marginal f

private theorem one_sub_pow_mul_le_one {p : ℚ} (_hp : 0 ≤ p) (hp₁ : p ≤ 1) (s : Nat) :
    (1 - p) ^ s * (1 + (s : ℚ) * p) ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : (1 - p) * (1 + ((s + 1 : Nat) : ℚ) * p) ≤ 1 + (s : ℚ) * p := by
      push_cast
      have hn : 0 ≤ ((s : ℚ) + 1) * p ^ 2 := by positivity
      nlinarith
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg (sub_nonneg.mpr hp₁) _)).trans ih

section Restrict

variable {n k p D s : Nat} {V : Type} [DecidableEq V] [Fact p.Prime]

private theorem pullback_uncoveredDegree (H : MultiHypergraph n V) (hk : 0 < k)
    (old : Fin (Fintype.card (Label H k p D)) → Option (Fin s)) {v : V}
    (hv : v ∈ CodegreePartition.vertexUniverse H) :
    uncoveredDegree H (old ∘ extension_edge H hk) v ≤
      uncoveredDegree (regularExtension H hk) old (extension_vertex H hk ⟨v,hv⟩) := by
  let U := (uncovered (old ∘ extension_edge H hk)).filter (fun e => decide (v ∈ H.vertices e))
  let G := regularExtension H (k := k) (p := p) (D := D) hk
  let w := extension_vertex H (p := p) hk ⟨v,hv⟩
  let U' := (uncovered old).filter (fun e => decide (w ∈ G.vertices e))
  let e := extension_edge H (p := p) (D := D) hk
  have hndU : U.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange _))
  have hnd : (U.map e).Nodup :=
    List.Pairwise.map e (fun _ _ h hEq => h (e.injective hEq)) hndU
  have hs : U.map e ⊆ U' := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hunc,hinc⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_finRange _, (List.mem_filter.mp hunc).2⟩, ?_⟩
    apply decide_eq_true
    exact (extension_incidence H (p := p) (D := D) hk ⟨v,hv⟩ a).mpr (of_decide_eq_true hinc)
  have hi := hnd.length_le_of_subset hs
  rw [List.length_map] at hi
  unfold uncoveredDegree
  refine hi.trans (le_of_eq ?_)
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  by_cases hm : w ∈ G.vertices a <;> simp [w, G, hm]

end Restrict

set_option maxHeartbeats 1200000 in
theorem efficientBatch_of_regularMatching {k : Nat} (hk : 2 ≤ k) (rounds : RegularMatchingFor k) :
    EfficientBatchFor k := by
  intro a ha
  let ε := min (1 / 16) (a / (8 * (1 + a)))
  have hε₀ : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁₆ : ε ≤ 1 / 16 := min_le_left _ _
  have hε₁ : ε < 1 := hε₁₆.trans_lt (by norm_num)
  have hεSlope : ε ≤ a / (8 * (1 + a)) := min_le_right _ _
  have hSlope : 1 ≤ (1 + a) * (1 - 4 * ε) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℚ) < 8 * (1 + a))).mp hεSlope
    nlinarith
  obtain ⟨R, ξ, hξ, d₀, sampler⟩ := rounds ε hε₀ hε₁
  let P := max 1 ⌈1 / ε⌉₊
  have hPN : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hP : 0 < (P : ℚ) := by exact_mod_cast hPN
  have hPe : 1 / (P : ℚ) ≤ ε := by
    have h := (Nat.le_ceil (1 / ε)).trans
      (show (⌈1 / ε⌉₊ : ℚ) ≤ (P : ℚ) by exact_mod_cast (le_max_right (1 : Nat) ⌈1 / ε⌉₊))
    apply (div_le_iff₀ hP).mpr
    simpa only [mul_comm ε] using (div_le_iff₀ hε₀).mp h
  let x := (1 - 2 * ε) / (P : ℚ)
  let β := 1 / (1 + x)
  let δ := ε / (P : ℚ)
  have hx : 0 < x := div_pos (by linarith) hP
  have hδ : 0 < δ := div_pos hε₀ hP
  have hβ : 0 < β := by positivity
  have hxP : x ≤ 1 / (P : ℚ) := div_le_div_of_nonneg_right (by linarith) hP.le
  have hεx : x ≤ ε := hxP.trans hPe
  have hx2 : x ^ 2 ≤ δ := by
    calc
      _ ≤ ε * (1 / (P : ℚ)) := by
        rw [pow_two]
        exact mul_le_mul hεx hxP hx.le hε₀.le
      _ = δ := by simp [δ, div_eq_mul_inv]
  have hBetaPlus : β + δ ≤ 1 - (1 - 4 * ε) / (P : ℚ) := by
    have hb : β ≤ 1 - x + δ := by
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1 + x)).mpr
      nlinarith [mul_nonneg hδ.le hx.le]
    calc
      β + δ ≤ 1 - x + δ + δ := by linarith
      _ = 1 - (1 - 4 * ε) / (P : ℚ) := by dsimp only [x, δ]; ring
  have hContraction : β + δ < 1 := hBetaPlus.trans_lt (by
    have h := div_pos (by linarith : 0 < 1 - 4 * ε) hP
    linarith)
  obtain ⟨d₁, batches⟩ := exists_low_degree_batch k R (by omega) hβ.le hδ
  let D₀ := max d₀ (max d₁ (max ⌈1 / ξ⌉₊ ⌈(P : ℚ) / ε⌉₊))
  refine ⟨ξ, hξ, D₀, ?_⟩
  intro n V inst H D hDcut hD hUniform hSimple hDegree hCode
  have hDCast : 0 < (D : ℚ) := by exact_mod_cast hD
  have hd₀ : d₀ ≤ D := by dsimp only [D₀] at hDcut; omega
  have hd₁ : d₁ ≤ D := by dsimp only [D₀] at hDcut; omega
  have hDξ : 1 ≤ ξ * (D : ℚ) := by
    have h := (Nat.le_ceil (1 / ξ)).trans
      (show (⌈1 / ξ⌉₊ : ℚ) ≤ (D : ℚ) by exact_mod_cast
        (show ⌈1 / ξ⌉₊ ≤ D from by dsimp only [D₀] at hDcut; omega))
    simpa only [mul_comm ξ] using (div_le_iff₀ hξ).mp h
  have hDδ : 1 ≤ δ * (D : ℚ) := by
    have h := (Nat.le_ceil ((P : ℚ) / ε)).trans
      (show (⌈(P : ℚ) / ε⌉₊ : ℚ) ≤ (D : ℚ) by exact_mod_cast
        (show ⌈(P : ℚ) / ε⌉₊ ≤ D from by dsimp only [D₀] at hDcut; omega))
    have h' := (div_le_iff₀ hε₀).mp h
    rw [show δ * (D : ℚ) = ε * (D : ℚ) / (P : ℚ) by dsimp only [δ]; ring]
    apply (le_div_iff₀ hP).mpr
    simpa [mul_comm] using h'
  let s := D / P
  have hSpend : (s : ℚ) ≤ (D : ℚ) / (P : ℚ) := by
    apply (le_div_iff₀ hP).mpr
    exact_mod_cast (Nat.div_mul_le_self D P)
  have hShare : ((D : ℚ) / (P : ℚ)) ≤ (s : ℚ) + 1 := by
    have hnat : D ≤ s * P + P := by
      dsimp only [s]
      have hmod := Nat.mod_lt D hPN
      have hsum := Nat.mod_add_div D P
      rw [Nat.mul_comm P] at hsum
      omega
    apply (div_le_iff₀ hP).mpr
    rw [add_mul, one_mul]
    exact_mod_cast hnat
  let q := (1 - ε) / (D : ℚ)
  have hq : 0 < q := div_pos (sub_pos.mpr hε₁) hDCast
  have hq₁ : q ≤ 1 := by
    apply (div_le_iff₀ hDCast).mpr
    have hD₁ : 1 ≤ (D : ℚ) := by exact_mod_cast hD
    linarith
  have hqS : x ≤ (s : ℚ) * q := by
    have hShare' : (1 - ε) * ((D : ℚ) / (P : ℚ)) ≤ (s : ℚ) := by
      have hprod : ε * ((D : ℚ) / (P : ℚ)) = δ * (D : ℚ) := by dsimp only [δ]; ring
      linarith only [hShare, hDδ, hprod, sub_mul 1 ε ((D : ℚ) / (P : ℚ)),
        one_mul ((D : ℚ) / (P : ℚ))]
    have h := mul_le_mul_of_nonneg_right hShare' hq.le
    have hEq : (1 - ε) * ((D : ℚ) / (P : ℚ)) * q = (1 - ε)^2 / (P : ℚ) := by
      dsimp only [q]
      field_simp
    rw [hEq] at h
    exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) hP.le).trans h
  have hpow : (1 - q) ^ s ≤ β := by
    calc
      _ ≤ 1 / (1 + (s : ℚ) * q) :=
        (le_div_iff₀ (by positivity)).mpr (one_sub_pow_mul_le_one hq.le hq₁ s)
      _ ≤ β := one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨p, hpr, hpPrime⟩ := Nat.exists_infinite_primes (max k D)
  let : Fact p.Prime := ⟨hpPrime⟩
  have hkp : k ≤ p := (le_max_left _ _).trans hpr
  have hDp : D ≤ p := (le_max_right _ _).trans hpr
  let G := regularExtension H (k := k) (p := p) (D := D) (by omega)
  have hGu : G.Uniform k := extension_uniform H (by omega) hUniform
  have hGSimple : G.NoParallel := extension_noParallel H hk hkp hDp hSimple
  have hGReg (v : Vertex H k p) : G.degree v = D := extension_regular H (by omega) hDegree v
  have hGdeg : G.DegreeLE D := fun v => (hGReg v).le
  have hGCode : AlonKim.Reduction.CodegreeRatLE G (ξ * (D : ℚ)) := by
    intro u w huw
    have h := extension_codegree H (p := p) (D := D) (by omega) hkp hDp huw
    by_cases hCopy : u.1 = w.1
    · rw [if_pos hCopy] at h
      have hne : u.2.val ≠ w.2.val := fun h' => huw (Prod.ext hCopy (Subtype.ext h'))
      exact (by exact_mod_cast h : (G.codegree u w : ℚ) ≤ H.codegree u.2.val w.2.val).trans (hCode hne)
    · rw [if_neg hCopy] at h
      exact (by exact_mod_cast h : (G.codegree u w : ℚ) ≤ 1).trans hDξ
  obtain ⟨S, hMin⟩ := sampler G D hd₀ hD hGu hGSimple hGReg hGCode
  obtain ⟨old, hProper, hRemaining⟩ := batches G D s hd₁ hD hGu hGdeg S q hq.le hq₁ hpow hMin
  let d := ⌊((β + δ) * (D : ℚ))⌋₊
  have hfloor : (d : ℚ) ≤ (β + δ) * (D : ℚ) := Nat.floor_le (by positivity)
  have hlt : d < D := by
    have hh : (β + δ) * (D : ℚ) < (D : ℚ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hContraction hDCast
    exact_mod_cast hfloor.trans_lt hh
  have hPlanned : ((D : ℚ) / (P : ℚ)) ≤ (1 + a) * ((D : ℚ) - (d : ℚ)) := by
    have h := mul_le_mul_of_nonneg_right hBetaPlus hDCast.le
    have hDrop : (1 - 4 * ε) * ((D : ℚ) / (P : ℚ)) ≤ (D : ℚ) - (d : ℚ) := by
      have heq : (1 - (1 - 4 * ε) / (P : ℚ)) * (D : ℚ) =
          (D : ℚ) - (1 - 4 * ε) * ((D : ℚ) / (P : ℚ)) := by ring
      rw [heq] at h
      linarith
    calc
      _ ≤ ((1 + a) * (1 - 4 * ε)) * ((D : ℚ) / (P : ℚ)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hSlope (by positivity : 0 ≤ (D : ℚ) / (P : ℚ))
      _ = (1 + a) * ((1 - 4 * ε) * ((D : ℚ) / (P : ℚ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDrop (by positivity)
  let index := extension_edge H (p := p) (D := D) (show 0 < k by omega)
  refine ⟨s,d,hlt,hSpend.trans hPlanned, old ∘ index, ?_, ?_⟩
  · intro e f c hef hmeet hcol
    obtain ⟨v,he,hf⟩ := hmeet
    let v' : UsedVertex H := ⟨v,CodegreePartition.mem_vertexUniverse H he⟩
    exact hProper (fun h => hef (index.injective h))
      ⟨extension_vertex H (p := p) (by omega) v',
        (extension_incidence H (p := p) (D := D) (by omega) v' e).mpr he,
        (extension_incidence H (p := p) (D := D) (by omega) v' f).mpr hf⟩ hcol
  · intro v
    by_cases hv : v ∈ CodegreePartition.vertexUniverse H
    · have hb := pullback_uncoveredDegree H (p := p) (k := k) (D := D) (by omega) old hv
      have hrem := hRemaining (extension_vertex H (p := p) (k := k) (by omega) ⟨v,hv⟩)
      exact hb.trans (AlonKim.KahnBatch.nat_le_floor hrem.le)
    · have hz : uncoveredDegree H (old ∘ index) v = 0 := by
        unfold uncoveredDegree
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro e _ h
          exact hv (CodegreePartition.mem_vertexUniverse H (of_decide_eq_true h))
      rw [hz]
      exact Nat.zero_le _

/-- Ordinary simple-uniform edge colouring follows from the finite
regular nibble matching input. -/
theorem simpleUniformKahn_of_regularMatching {k : Nat} (hk : 2 ≤ k)
    (rounds : RegularMatchingFor k) : AlonKim.Reduction.SimpleUniformKahn k :=
  simpleUniformKahn_of_efficientBatch k (efficientBatch_of_regularMatching hk rounds)

end AlonKim.Analysis
