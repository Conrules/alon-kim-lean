import AlonKim.FiniteList
import AlonKim.Reduction

/-! The (k=1) and (t=1) cases in the proof of Theorem 1.1. -/

namespace AlonKim.MultiHypergraph

variable {n : Nat} {V : Type} [DecidableEq V] {H : MultiHypergraph n V}

/-- In a (1)-simple multihypergraph, two distinct vertices can occur
together in at most one edge occurrence. -/
theorem codegreeLE_one_of_simple (hs : H.Simple 1) : H.CodegreeLE 1 := by
  intro u v huv
  unfold codegree
  apply FiniteList.countP_le_one_of_unique (List.nodup_finRange n)
  intro e _ f _ he hf
  by_cases hef : e = f
  · exact hef
  · have hnu : ([u, v] : List V).Nodup := by simp [huv]
    obtain ⟨hue, hve⟩ := of_decide_eq_true he
    obtain ⟨huf, hvf⟩ := of_decide_eq_true hf
    have hle := hs.common_length_le hef hnu
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx
                      · exact hue
                      · simpa using (List.mem_singleton.mp hx ▸ hve))
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx
                      · exact huf
                      · simpa using (List.mem_singleton.mp hx ▸ hvf))
    simp at hle

private def edgesAt (H : MultiHypergraph n V) (v : V) : List (Fin n) :=
  (List.finRange n).filter (fun e => decide (v ∈ H.vertices e))

private theorem mem_edgesAt {e : Fin n} {v : V} :
    e ∈ H.edgesAt v ↔ v ∈ H.vertices e := by
  simp [edgesAt]

/-- Parallel singleton edges at one vertex receive their positions in
that vertex's incidence list as distinct colours. -/
theorem colorable_of_uniform_one (hk : H.Uniform 1) {D : Nat} (hD : H.DegreeLE D) :
    H.Colorable D := by
  let v (e : Fin n) := (H.vertices e).head (H.nonempty e)
  have hve (e : Fin n) : H.vertices e = [v e] := by
    simpa only [List.getElem_zero_eq_head, v]
      using List.eq_getElem_of_length_eq_one (H.vertices e) (hk e)
  have hm (e : Fin n) : e ∈ H.edgesAt (v e) :=
    mem_edgesAt.mpr (List.head_mem (H.nonempty e))
  let colors (e : Fin n) : Fin D :=
    ⟨(H.edgesAt (v e)).idxOf e, by
      apply Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hm e))
      exact (List.countP_eq_length_filter ▸ hD (v e))⟩
  refine ⟨colors, ?_⟩
  intro e f hef hmeet hcolor
  obtain ⟨u, hue, huf⟩ := hmeet
  rw [hve e] at hue
  rw [hve f] at huf
  have hv : v e = v f :=
    (List.mem_singleton.mp hue).symm.trans (List.mem_singleton.mp huf)
  have hindex := congrArg Fin.val hcolor
  change (H.edgesAt (v e)).idxOf e = (H.edgesAt (v f)).idxOf f at hindex
  rw [← hv] at hindex
  have hf : f ∈ H.edgesAt (v e) := hv.symm ▸ hm f
  have hentry (g : Fin n) (hg : g ∈ H.edgesAt (v e)) :
      (H.edgesAt (v e))[(H.edgesAt (v e)).idxOf g]? = some g := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hg), List.getElem_idxOf]
  have he' := hentry e (hm e)
  rw [hindex, hentry f hf] at he'
  exact hef (Option.some.inj he'.symm)

end AlonKim.MultiHypergraph

namespace AlonKim.Reduction

theorem coefficient_one : coefficient 1 = 1 := by
  change 0 + 1 / 1 = (1 : Rat)
  rw [Rat.zero_add]
  simpa only [Rat.mul_one] using Rat.div_mul_cancel (a := (1 : Rat)) (b := (1 : Rat))
    (by decide)

/-- The singleton case of Theorem 1.1 is unconditional. -/
theorem mainFor_one : MainFor 1 1 := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n V inst H D _ hk _ hD
  refine ⟨D, ?_, H.colorable_of_uniform_one hk hD⟩
  rw [coefficient_one]
  have h : (1 : Rat) ≤ 1 + ε := by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1)).mpr (Rat.le_of_lt hε)
  simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right h
    (Rat.natCast_nonneg (a := D))

/-- A positive rational dominates the inverse of its denominator. -/
theorem one_le_mul_of_den_le {ξ : Rat} (hξ : 0 < ξ) {D : Nat} (hD : ξ.den ≤ D) :
    (1 : Rat) ≤ ξ * (D : Rat) := by
  have hnum : 0 < ξ.num := by
    simpa [Rat.lt_iff] using hξ
  have hprod : ξ * (ξ.den : Rat) = (ξ.num : Rat) := by
    calc
      ξ * (ξ.den : Rat) = ((ξ.num : Rat) / (ξ.den : Rat)) * (ξ.den : Rat) :=
        congrArg (· * (ξ.den : Rat))
          ((Rat.num_divInt_den ξ).symm.trans (Rat.divInt_eq_div ξ.num (ξ.den : Int)))
      _ = (ξ.num : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ξ.den_pos))
  calc
    (1 : Rat) ≤ (ξ.num : Rat) := Rat.intCast_le_intCast.mpr (by
      change (1 : Int) ≤ ξ.num
      omega)
    _ = ξ * (ξ.den : Rat) := hprod.symm
    _ ≤ ξ * (D : Rat) :=
      Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hD) (Rat.le_of_lt hξ)

/-- The (t=1) case follows from Kahn and the unit pair-codegree bound. -/
theorem mainFor_simple_of_kahn {k : Nat} (kahn : Kahn k) : MainFor k 1 := by
  intro ε hε
  obtain ⟨ξ, hξ, d₀, hkahn⟩ := kahn ε hε
  refine ⟨max d₀ ξ.den, ?_⟩
  intro n V inst H D hD hk hs hdeg
  have hd₀ : d₀ ≤ D := Nat.le_trans (Nat.le_max_left _ _) hD
  have hξD := one_le_mul_of_den_le hξ (Nat.le_trans (Nat.le_max_right _ _) hD)
  rw [coefficient_one]
  apply hkahn H (D : Rat) (Rat.natCast_le_natCast.mpr hd₀) hk.rankLE
  · intro v
    exact Rat.natCast_le_natCast.mpr (hdeg v)
  · intro u v huv
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr (H.codegreeLE_one_of_simple hs huv)) hξD

end AlonKim.Reduction
