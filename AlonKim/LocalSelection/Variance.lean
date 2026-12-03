import AlonKim.LocalSelection.Locality
import AlonKim.LocalSelection.Resampling
import AlonKim.ProductLaw

/-!
Assemble the finite rational variance proof for a local retained
matching followed by the independent proposal round.
-/

namespace AlonKim.LocalSelection

variable {A V Input Data F : Type}

/-- The group of inputs at a part determines its mark, the data
used by the old selection, and its proposal indicator. -/
structure RadiusSelectionKernel (A V Input Data : Type) where
  support : A → List V
  markCap : Nat
  radius : Nat
  mark : Input → Nat
  raw : Input → Data
  proposes : Input → Prop
  decidePart : A → RadiusView A (Nat × Data) → Prop

def RadiusSelectionKernel.oldSelected (kernel : RadiusSelectionKernel A V Input Data)
    (items : List A) (input : A → Input) : A → Prop :=
  radiusDecision items kernel.support (kernel.mark ∘ input) kernel.markCap
    (kernel.raw ∘ input) kernel.radius kernel.decidePart

def RadiusSelectionKernel.selected (kernel : RadiusSelectionKernel A V Input Data)
    (items : List A) (input : A → Input) : A → Prop :=
  Selected kernel.support (kernel.oldSelected items input) (kernel.proposes ∘ input)

def RadiusSelectionKernel.active (kernel : RadiusSelectionKernel A V Input Data) (x : Input) : Prop :=
  0 < kernel.mark x ∨ kernel.proposes x

/-- The variance estimate before inserting the two coefficient bounds.
The independence of activity events is supplied separately so that the
same inequality can also be used with other finite representations
of the independent input groups. -/
theorem variance_weightedRemaining_le_of_radius_kernel {laws : List (FiniteLaw Input)}
    (kernel : RadiusSelectionKernel (Fin laws.length) V Input Data)
    {edges : List F} {parts : F → List (Fin laws.length)} {a : Fin laws.length}
    {weight : F → Rat} (hweight : ∀ f ∈ edges, 0 ≤ weight f)
    {k : Nat} (hrank : ∀ b, (kernel.support b).length ≤ k)
    (hnonempty : ∀ b, kernel.support b ≠ [])
    (hold : ∀ inputs, IsMatching kernel.support (kernel.oldSelected (List.finRange laws.length) inputs))
    (neighbours : Fin laws.length → List (Fin laws.length)) (upper : Fin laws.length → Rat) (M : Rat)
    (hgraph : ∀ ⦃b c⦄, Meets kernel.support b c → c ∈ neighbours b)
    (hnonneg : ∀ b, 0 ≤ upper b) (hM : 0 ≤ M)
    (hrow : ∀ b, ratSum (neighbours b) upper ≤ M) :
    let law := independentLaw laws
    let pair := law.product law
    let original : Fin laws.length → (ProductSample Input laws.length × ProductSample Input laws.length)
        → Prop := fun b p => kernel.active (sampleAt p.1 b)
    let replacement : Fin laws.length → (ProductSample Input laws.length × ProductSample Input laws.length)
        → Prop := fun b p => kernel.active (sampleAt p.2 b)
    let K₁ := (1 + 2 * (k * kernel.markCap)) * (2 * (k * kernel.markCap) + 1) ^ kernel.radius + 2 * k
    let K₂ := 1 + 2 * ratSum (List.range (kernel.radius + 1)) (fun length => M ^ (length + 1))
    (∀ b, pair.probability (original b) ≤ upper b) →
    (∀ b, pair.probability (replacement b) ≤ upper b) →
    pair.IndependentFamily original →
    (∀ b, pair.IndependentFamily (replaceEvent original replacement b)) →
    pair.variance (fun p => weightedRemaining edges parts a weight
      (kernel.selected (List.finRange laws.length) (sampleAt p.1))) ≤
      (1 / 2 : Rat) * (K₁ : Rat) * K₂ *
        ratSum (List.finRange laws.length) (fun b =>
          pairInfluence edges parts a b weight * pairInfluence edges parts a b weight) := by
  let items := List.finRange laws.length
  let law := independentLaw laws
  let pair := law.product law
  let Ω := ProductSample Input laws.length × ProductSample Input laws.length
  let original : Fin laws.length → Ω → Prop := fun b p => kernel.active (sampleAt p.1 b)
  let replacement : Fin laws.length → Ω → Prop := fun b p => kernel.active (sampleAt p.2 b)
  let before : Ω → Fin laws.length → Prop := fun p => kernel.selected items (sampleAt p.1)
  let after : Fin laws.length → Ω → Fin laws.length → Prop := fun z p =>
    kernel.selected items (sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)))
  let K₁ := (1 + 2 * (k * kernel.markCap)) * (2 * (k * kernel.markCap) + 1) ^ kernel.radius + 2 * k
  let K₂ := 1 + 2 * ratSum (List.range (kernel.radius + 1)) (fun length => M ^ (length + 1))
  change (∀ b, pair.probability (original b) ≤ upper b) →
    (∀ b, pair.probability (replacement b) ≤ upper b) →
    pair.IndependentFamily original →
    (∀ b, pair.IndependentFamily (replaceEvent original replacement b)) → _
  intro hOriginal hReplacement hInd₀ hInd₁
  have complete (b : Fin laws.length) : b ∈ items := List.mem_finRange b
  have hnd : items.Nodup := List.nodup_finRange _
  have hCompleteParts : ∀ f ∈ edges, parts f ⊆ items := fun _ _ b _ => complete b
  have hcard (z) (_ : z ∈ items) (p) (_ : p ∈ pair.outcomes) :
      countWhere items (fun b => ¬ (before p b ↔ after z p b)) ≤ K₁ := by
    have same (b) (hb : b ≠ z) :
        sampleAt p.1 b = sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)) b :=
      (sampleAt_replace_of_ne p.1 z b (sampleAt p.2 z) hb).symm
    exact count_radius_selected_changes_le items kernel.support kernel.markCap k z
      (kernel.mark ∘ sampleAt p.1) (kernel.mark ∘ sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)))
      (kernel.raw ∘ sampleAt p.1) (kernel.raw ∘ sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)))
      (kernel.proposes ∘ sampleAt p.1) (kernel.proposes ∘ sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)))
      kernel.radius kernel.decidePart hnd complete hrank (hnonempty z)
      (fun b hb => congrArg kernel.mark (same b hb)) (fun b hb => congrArg kernel.raw (same b hb))
      (fun b hb => (congrArg kernel.proposes (same b hb)).to_iff)
      (hold (sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z))))
  have hpath (b z) (hne : z ≠ b) (p : ProductSample Input laws.length × ProductSample Input laws.length)
      (hd : ¬ (before p b ↔ after z p b)) :
      ∃ path ∈ shortWalks neighbours (kernel.radius + 1) b,
        path.getLast? = some z ∧ ActiveSimplePath original replacement b path p := by
    have same (c) (hc : c ≠ z) :
        sampleAt p.1 c = sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z)) c :=
      (sampleAt_replace_of_ne p.1 z c (sampleAt p.2 z) hc).symm
    let c := sampleAt p.1
    let c' := sampleAt (replaceSampleAt p.1 z (sampleAt p.2 z))
    have hc' : c' z = sampleAt p.2 z := sampleAt_replace_same _ _ _
    exact activeSimplePath_of_radius_selected_change items kernel.support neighbours hgraph
      kernel.markCap z (hnonempty z) (kernel.mark ∘ c) (kernel.mark ∘ c')
      (kernel.raw ∘ c) (kernel.raw ∘ c') (kernel.proposes ∘ c) (kernel.proposes ∘ c')
      kernel.radius kernel.decidePart
      (fun b hb => congrArg kernel.mark (same b hb)) (fun b hb => congrArg kernel.raw (same b hb))
      (fun b hb => (congrArg kernel.proposes (same b hb)).to_iff) original replacement p
      (fun b hb => Or.inl hb) (fun hb => Or.inl (hc' ▸ hb))
      (fun hb => Or.inr hb) (fun hb => Or.inr (hc' ▸ hb)) (Ne.symm hne) hd
  have hinfluence : ∀ b ∈ items,
      ratSum items (fun z => pair.probability (fun p => ¬ (before p b ↔ after z p b))) ≤ K₂ := by
    intro b _
    refine ratSum_influenceProbability_le_of_paths pair items hnd b neighbours upper (kernel.radius + 1) M
      (fun z p => ¬ (before p b ↔ after z p b)) (ActiveSimplePath original replacement b)
      hnonneg hM hrow (fun z _ hne p _ hd => hpath b z hne p hd) ?_
    intro path _
    exact probability_activeSimplePath_le pair original replacement b path upper
      hOriginal hReplacement hInd₀ hInd₁
  exact variance_weightedRemaining_le_of_resample_bounds pair (K₁ := K₁)
    before after hCompleteParts hweight hcard hinfluence
    (variance_independent_le_half_sum_replacement laws (fun s =>
      weightedRemaining edges parts a weight (kernel.selected items (sampleAt s))))

private theorem inv_le_of_pos_le {q Q : Rat} (hq : 0 < q) (hle : q ≤ Q) :
    Q⁻¹ ≤ q⁻¹ := by
  have hQ : 0 < Q := by grind
  refine Rat.le_of_mul_le_mul_right ?_ hQ
  rw [Rat.inv_mul_cancel Q (Rat.ne_of_gt hQ)]
  calc
    1 = q⁻¹ * q := (Rat.inv_mul_cancel q (Rat.ne_of_gt hq)).symm
    _ ≤ q⁻¹ * Q := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr hq))

open Classical in
/-- Lemma 5.1 in the finite rational model. The independent input
law may differ at each part. A local retained kernel supplies the
old matching decisions. Degree, codegree, vertex-load and activity
bounds are exactly the inputs used by the variance calculation. -/
theorem variance_weightedRemaining_le_of_radius_kernel_codegree {laws : List (FiniteLaw Input)}
    (kernel : RadiusSelectionKernel (Fin laws.length) V Input Data)
    (edges : List F) (parts : F → List (Fin laws.length)) (a : Fin laws.length)
    (v : Fin laws.length → Rat) (k D : Nat) (K₀ δ q : Rat)
    (hK₀ : 0 ≤ K₀) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hPartRank : ∀ b, (kernel.support b).length ≤ k) (hnonempty : ∀ b, kernel.support b ≠ [])
    (hold : ∀ inputs,
      IsMatching kernel.support (kernel.oldSelected (List.finRange laws.length) inputs))
    (hv : ∀ b, 0 ≤ v b)
    (hLoad : ∀ x, ratSum (List.finRange laws.length)
      (fun b => if x ∈ kernel.support b then v b else 0) ≤ 1)
    (hActivity : ∀ b, (laws.get b).probability kernel.active ≤ K₀ * v b)
    (hEdgeRank : ∀ f ∈ edges, (parts f).length ≤ k)
    (hDegree : edges.length ≤ D)
    (hCodegree : ∀ b, (countWhere edges (fun f => b ≠ a ∧ b ∈ parts f) : Rat) ≤ δ * (D : Rat)) :
    let law := independentLaw laws
    let selected := fun s => kernel.selected (List.finRange laws.length) (sampleAt s)
    let Q := jointSelectionProbability law selected parts
    let K₁ := (1 + 2 * (k * kernel.markCap)) * (2 * (k * kernel.markCap) + 1) ^ kernel.radius + 2 * k
    let K₂ := 1 + 2 * ratSum (List.range (kernel.radius + 1))
      (fun length => (K₀ * (k : Rat)) ^ (length + 1))
    (∀ f ∈ edges, q ≤ Q f) →
    law.variance (fun s => weightedRemaining edges parts a (fun f => (Q f)⁻¹) (selected s)) ≤
      ((1 / 2 : Rat) * (K₁ : Rat) * K₂ * (k : Rat)) * δ * (D : Rat) * (D : Rat) / (q * q) := by
  let items := List.finRange laws.length
  let law := independentLaw laws
  let pair := law.product law
  let Ω := ProductSample Input laws.length × ProductSample Input laws.length
  let original : Fin laws.length → Ω → Prop := fun b p => kernel.active (sampleAt p.1 b)
  let replacement : Fin laws.length → Ω → Prop := fun b p => kernel.active (sampleAt p.2 b)
  let selection := fun s => kernel.selected items (sampleAt s)
  let Q := jointSelectionProbability law selection parts
  let weight := fun f => (Q f)⁻¹
  let K₁ := (1 + 2 * (k * kernel.markCap)) * (2 * (k * kernel.markCap) + 1) ^ kernel.radius + 2 * k
  let M := K₀ * (k : Rat)
  let K₂ := 1 + 2 * ratSum (List.range (kernel.radius + 1)) (fun length => M ^ (length + 1))
  let upper := fun b => K₀ * v b
  let neighbours := closedNeighbours items kernel.support
  change (∀ f ∈ edges, q ≤ Q f) → _
  intro hqf
  have hQ₀ (f : F) (hf : f ∈ edges) : 0 < Q f := by have h := hqf f hf; grind
  have hWeight (f : F) (hf : f ∈ edges) : 0 ≤ weight f ∧ weight f ≤ q⁻¹ :=
    ⟨Rat.le_of_lt (Rat.inv_pos.mpr (hQ₀ f hf)), inv_le_of_pos_le hq (hqf f hf)⟩
  have hOriginal (b : Fin laws.length) : pair.probability (original b) ≤ upper b := by
    unfold original pair
    rw [law.probability_product_fst law (fun s => kernel.active (sampleAt s b)),
      probability_sampleAt laws b kernel.active]
    exact hActivity b
  have hReplacement (b : Fin laws.length) : pair.probability (replacement b) ≤ upper b := by
    unfold replacement pair
    rw [law.probability_product_snd law (fun s => kernel.active (sampleAt s b)),
      probability_sampleAt laws b kernel.active]
    exact hActivity b
  have hM : 0 ≤ M := Rat.mul_nonneg hK₀ (Rat.natCast_le_natCast.mpr (Nat.zero_le k))
  have hRow (b : Fin laws.length) : ratSum (neighbours b) upper ≤ M := by
    exact Rat.le_trans (ratSum_closedNeighbours_mul_weight_le_of_load b hK₀ (fun c _ => hv c) hLoad)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (hPartRank b)) hK₀)
  have hInd₀ : pair.IndependentFamily original :=
    ProductLaw.independentFamily_list_coordinate_pair laws (fun _ first _ => kernel.active first)
  have hInd₁ (z : Fin laws.length) : pair.IndependentFamily (replaceEvent original replacement z) :=
    ProductLaw.independentFamily_list_coordinate_pair laws (fun b first second =>
      (b = z ∧ kernel.active second) ∨ (b ≠ z ∧ kernel.active first))
  have hVar := variance_weightedRemaining_le_of_radius_kernel
    kernel (edges := edges) (parts := parts) (a := a) (weight := weight)
    (fun f hf => (hWeight f hf).1) hPartRank hnonempty hold neighbours upper M
    (fun _ c hb => mem_closedNeighbours.mpr ⟨List.mem_finRange c, hb⟩)
    (fun b => Rat.mul_nonneg hK₀ (hv b)) hM hRow hOriginal hReplacement hInd₀ hInd₁
  have hSquared := ratSum_pairInfluence_sq_le_of_codegree
    (a := a) (parts := parts) (weight := weight) (items := items)
    (List.nodup_finRange _) hEdgeRank (Rat.natCast_le_natCast.mpr hDegree)
    (Rat.mul_nonneg hδ (Rat.natCast_le_natCast.mpr (Nat.zero_le D)))
    (Rat.le_of_lt (Rat.inv_pos.mpr hq)) (fun b _ => hCodegree b) hWeight
  have hK₂ : 0 ≤ K₂ := by
    unfold K₂
    exact Rat.add_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le 1))
      (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le 2))
        (ratSum_nonneg fun _ _ => Rat.pow_nonneg hM))
  have hfactor : 0 ≤ (1 / 2 : Rat) * (K₁ : Rat) * K₂ := by
    have hh : 0 ≤ (1 / 2 : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_succ 1)))
    exact Rat.mul_nonneg (Rat.mul_nonneg hh (Rat.natCast_le_natCast.mpr (Nat.zero_le _))) hK₂
  change law.variance (fun s => weightedRemaining edges parts a weight (selection s)) ≤
    ((1 / 2 : Rat) * (K₁ : Rat) * K₂ * (k : Rat)) * δ * (D : Rat) * (D : Rat) / (q * q)
  rw [← law.variance_product_fst law]
  refine Rat.le_trans hVar (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hSquared hfactor) ?_)
  change (1 / 2 : Rat) * (K₁ : Rat) * K₂ *
      ((k : Rat) * (δ * (D : Rat)) * (D : Rat) * q⁻¹ * q⁻¹) ≤
    ((1 / 2 : Rat) * (K₁ : Rat) * K₂ * (k : Rat)) * δ * (D : Rat) * (D : Rat) / (q * q)
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind

end AlonKim.LocalSelection
