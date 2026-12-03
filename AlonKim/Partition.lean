import AlonKim.FiniteList
import AlonKim.PartWeights
import AlonKim.Scales

/-! The labelled parts produced by Section 4, with a common enumeration
across original edge occurrences. -/

namespace AlonKim
namespace CodegreePartition

noncomputable section

variable {n k : Nat} {V : Type} [DecidableEq V]
variable (H : MultiHypergraph n V) (hk : H.Uniform k) (D : Nat)
variable (T : Scales.Thresholds (Scales.pairCount k + 1))

abbrev LevelCount (k : Nat) := Scales.pairCount k + 1

def level (e : Fin n) : Fin (LevelCount k) :=
  Scales.edgeLevel H.codegree D T (H.vertices e) (hk e)

def isPart (e : Fin n) (a : Scales.Part V (LevelCount k)) : Prop :=
  Scales.IsPart (H.vertices e) H.codegree D T (level H hk D T e) a

def partList : List (Scales.Part V (LevelCount k)) := by
  classical
  exact FiniteList.distinct <| (List.finRange n).flatMap fun e =>
    (H.vertices e).attach.map fun u => Scales.partAt H.codegree D T (level H hk D T e) u

theorem mem_partList {a : Scales.Part V (LevelCount k)} :
    a ∈ partList H hk D T ↔ ∃ e, isPart H hk D T e a := by
  classical
  simp [partList, isPart, Scales.IsPart]

theorem partList_nodup : (partList H hk D T).Nodup := by
  classical
  unfold partList
  exact FiniteList.nodup_distinct _

def labelledPart (a : Fin (partList H hk D T).length) : Scales.Part V (LevelCount k) :=
  (partList H hk D T)[a.val]

theorem labelledPart_injective :
    Function.Injective (labelledPart H hk D T) :=
  FiniteList.getElem_injective (partList_nodup H hk D T)

theorem labelledPart_used (a : Fin (partList H hk D T).length) :
    ∃ e, isPart H hk D T e (labelledPart H hk D T a) :=
  (mem_partList H hk D T).mp (List.getElem_mem a.isLt)

/-- A finite enumeration of the vertices in at least one edge. -/
def vertexUniverse (H : MultiHypergraph n V) : List V :=
  FiniteList.distinct ((List.finRange n).flatMap H.vertices)

theorem mem_vertexUniverse {e : Fin n} {v : V} (hv : v ∈ H.vertices e) :
    v ∈ vertexUniverse H :=
  FiniteList.mem_distinct.mpr (List.mem_flatMap.mpr ⟨e, List.mem_finRange _, hv⟩)

def vertexList (a : Fin (partList H hk D T).length) : List V := by
  classical
  exact (vertexUniverse H).filter fun v =>
    decide ((labelledPart H hk D T a).support v)

theorem mem_vertexList {a : Fin (partList H hk D T).length} {v : V} :
    v ∈ vertexList H hk D T a ↔ (labelledPart H hk D T a).support v := by
  classical
  simp only [vertexList, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  obtain ⟨e, he⟩ := labelledPart_used H hk D T a
  exact mem_vertexUniverse H (he.support_subset hv)

theorem vertexList_nodup (a : Fin (partList H hk D T).length) :
    (vertexList H hk D T a).Nodup := by
  classical
  unfold vertexList vertexUniverse
  exact (FiniteList.nodup_distinct _).filter _

theorem vertexList_ne_nil (a : Fin (partList H hk D T).length) :
    vertexList H hk D T a ≠ [] := by
  obtain ⟨_, he⟩ := labelledPart_used H hk D T a
  obtain ⟨v, hv⟩ := he.nonempty
  have hm := (mem_vertexList H hk D T).mpr hv
  intro hnil
  simp [hnil] at hm

def uses (e : Fin n) (a : Fin (partList H hk D T).length) : Bool := by
  classical
  exact decide (isPart H hk D T e (labelledPart H hk D T a))

theorem uses_iff {e : Fin n} {a : Fin (partList H hk D T).length} :
    uses H hk D T e a = true ↔ isPart H hk D T e (labelledPart H hk D T a) := by
  classical
  simp [uses]

/-- The partition from threshold components, in the finite incidence model. -/
def parts : EdgeParts H (partList H hk D T).length where
  level e := (level H hk D T e).val
  partLevel a := (labelledPart H hk D T a).level.val
  vertices := vertexList H hk D T
  nodup := vertexList_nodup H hk D T
  nonempty := vertexList_ne_nil H hk D T
  uses := uses H hk D T
  level_eq he := congrArg Fin.val ((uses_iff H hk D T).mp he).level_eq
  contained he hv := ((uses_iff H hk D T).mp he).support_subset
    ((mem_vertexList H hk D T).mp hv)
  cover := by
    intro e v hv
    obtain ⟨a, ha, hva, _⟩ := Scales.exists_unique_part_of_vertex
      H.codegree_comm (D := D) (thresholds := T) (i := level H hk D T e) hv
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ((mem_partList H hk D T).mpr ⟨e, ha⟩)
    let b : Fin (partList H hk D T).length := ⟨i, hi⟩
    refine ⟨b, (uses_iff H hk D T).mpr ?_, (mem_vertexList H hk D T).mpr ?_⟩
    · change isPart H hk D T e (partList H hk D T)[i]
      rwa [hia]
    · change (partList H hk D T)[i].support v
      rwa [hia]
  unique_part := by
    intro e a b v ha hb hva hvb
    have ha' := (uses_iff H hk D T).mp ha
    have hb' := (uses_iff H hk D T).mp hb
    have hva' := (mem_vertexList H hk D T).mp hva
    have hvb' := (mem_vertexList H hk D T).mp hvb
    obtain ⟨x, _, _, huniq⟩ := Scales.exists_unique_part_of_vertex H.codegree_comm
      (D := D) (thresholds := T) (i := level H hk D T e) (ha'.support_subset hva')
    exact labelledPart_injective H hk D T
      ((huniq _ ha' hva').trans (huniq _ hb' hvb').symm)
  used a := by
    obtain ⟨e, he⟩ := labelledPart_used H hk D T a
    exact ⟨e, (uses_iff H hk D T).mpr he⟩
  same_label := by
    intro a b hlevel hverts
    apply labelledPart_injective H hk D T
    have hlevel' : (labelledPart H hk D T a).level = (labelledPart H hk D T b).level :=
      Fin.ext hlevel
    have hs : (labelledPart H hk D T a).support = (labelledPart H hk D T b).support := by
      funext v
      apply propext
      exact ((mem_vertexList H hk D T).symm.trans (hverts v)).trans
        (mem_vertexList H hk D T)
    have hext {x y : Scales.Part V (LevelCount k)}
        (hl : x.level = y.level) (hv : x.support = y.support) : x = y := by
      cases x
      cases y
      congr
    exact hext hlevel' hs

/-- The strict co-occurrence estimate of (E3) for the actual partition. -/
theorem jointMultiplicity_lt {e : Fin n} {a b : Fin (partList H hk D T).length}
    (hD : 0 < D) (ha : (parts H hk D T).uses e a = true)
    (hb : (parts H hk D T).uses e b = true) (hne : a ≠ b) :
    ((parts H hk D T).jointMultiplicity a b : Rat) <
      T.δ (labelledPart H hk D T a).level.succ * (D : Rat) := by
  have ha' := (uses_iff H hk D T).mp ha
  have hb' := (uses_iff H hk D T).mp hb
  obtain ⟨u, hu⟩ := ha'.nonempty
  obtain ⟨v, hv⟩ := hb'.nonempty
  have hab : labelledPart H hk D T a ≠ labelledPart H hk D T b :=
    fun he => hne (labelledPart_injective H hk D T he)
  have hcount := (parts H hk D T).jointMultiplicity_le_codegree
    ((mem_vertexList H hk D T).mpr hu) ((mem_vertexList H hk D T).mpr hv)
  exact Rational.lt_of_le_of_lt (Rat.natCast_le_natCast.mpr hcount)
    (Scales.cross_codegree_lt_at_edgeLevel (hk e) H.codegree_comm hD ha' hb' hab hu hv)

/-- A uniform edge through (v) contributes exactly (k-1) to the sum of
point-pair codegrees at (v). -/
theorem sum_codegree_eq (hUniform : H.Uniform k) (v : V) :
    (((vertexUniverse H).filter (fun u => decide (u ≠ v))).map (H.codegree v)).sum =
      H.degree v * (k - 1) := by
  let U := (vertexUniverse H).filter (fun u => decide (u ≠ v))
  have hU : U.Nodup := (FiniteList.nodup_distinct _).filter _
  have count (e : Fin n) :
      U.countP (fun u => decide (v ∈ H.vertices e ∧ u ∈ H.vertices e)) =
        (if decide (v ∈ H.vertices e) then k - 1 else 0) := by
    by_cases he : v ∈ H.vertices e
    · simp only [he, true_and, decide_true, if_true, List.countP_eq_length_filter]
      let W := U.filter (fun u => decide (u ∈ H.vertices e))
      change W.length = k - 1
      have hv : v ∉ W := by simp [W, U]
      have hW : (v :: W).Nodup := List.nodup_cons.mpr ⟨hv, hU.filter _⟩
      have hmem : ∀ u, u ∈ v :: W ↔ u ∈ H.vertices e := by
        intro u
        simp only [W, U, List.mem_cons, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨_, hu⟩)
          · exact he
          · exact hu
        · intro hu
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨⟨mem_vertexUniverse H hu, huv⟩, hu⟩
      have hperm := (List.perm_ext_iff_of_nodup hW (H.nodup e)).mpr hmem
      have hsize := hperm.length_eq
      rw [hUniform e, List.length_cons] at hsize
      omega
    · simp [he]
  change (U.map (H.codegree v)).sum = _
  unfold MultiHypergraph.codegree MultiHypergraph.degree
  rw [FiniteList.sum_countP_swap]
  simp only [count]
  exact FiniteList.sum_indicator_mul _ _ _

theorem sum_codegree_le (hUniform : H.Uniform k) {D : Nat} (hdeg : H.DegreeLE D) (v : V) :
    (((vertexUniverse H).filter (fun u => decide (u ≠ v))).map (H.codegree v)).sum ≤
      (k - 1) * D := by
  rw [sum_codegree_eq H hUniform v, Nat.mul_comm (k - 1) D]
  exact Nat.mul_le_mul_right (k - 1) (hdeg v)

def levelBound (k : Nat) (δ : Rat) : Nat :=
  Scales.partCountBound (Scales.naturalDegreeBound k δ) k

/-- The number of level-(i) actual parts through a vertex is bounded
independently of the input size and the degree bound. -/
theorem count_incident_at_level_le (hD : 0 < D) (hdeg : H.DegreeLE D)
    (v : V) (i : Fin (LevelCount k)) (hδ : 0 < T.δ i.castSucc) :
    ((parts H hk D T).incident v).countP (fun a => decide ((parts H hk D T).partLevel a = i.val))
      ≤ levelBound k (T.δ i.castSucc) := by
  rw [List.countP_eq_length_filter]
  let indexes := ((parts H hk D T).incident v).filter
    (fun a => decide ((parts H hk D T).partLevel a = i.val))
  let labelled := indexes.map (labelledPart H hk D T)
  have hin : indexes.Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  have hn : labelled.Nodup := List.Pairwise.map (labelledPart H hk D T)
    (fun _ _ h he => h (labelledPart_injective H hk D T he)) hin
  have hparts (a : Scales.Part V (LevelCount k)) (ha : a ∈ labelled) :
      a.level = i ∧ a.support v ∧ ∃ e : Fin n, isPart H hk D T e a := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hbv, hbi⟩ := List.mem_filter.mp hb
    exact ⟨Fin.ext (of_decide_eq_true hbi),
      (mem_vertexList H hk D T).mp (of_decide_eq_true (List.mem_filter.mp hbv).2),
      labelledPart_used H hk D T b⟩
  have hbound := Scales.parts_through_vertex_le_uniform (vertexUniverse H) H.vertices
    (level H hk D T) (fun _ _ hv => mem_vertexUniverse H hv) H.codegree_comm
    hD i hδ v (fun e => hk.rankLE e) (sum_codegree_le H hk hdeg) labelled hn hparts
  simpa only [labelled, indexes, List.length_map, levelBound] using hbound

/-- E4 for the partition constructed above, with the manuscript's
per-level increment budget. -/
theorem sum_adjustedWeight_le_one (hD : 0 < D) (hdeg : H.DegreeLE D)
    {θ : Rat} (hθ : 0 ≤ θ) (v : V) (ν : Nat → Rat)
    (hδ : ∀ i : Fin (LevelCount k), 0 < T.δ i.castSucc)
    (hν : ∀ i < LevelCount k, 0 ≤ ν i)
    (hbudget : ∀ i : Fin (LevelCount k),
       (levelBound k (T.δ i.castSucc) : Rat) * ν i.val ≤ θ / (LevelCount k : Rat)) :
    (((parts H hk D T).incident v).map ((parts H hk D T).adjustedWeight D θ ν)).sum ≤ 1 := by
  let F (i : Nat) := if h : i < LevelCount k then
      levelBound k (T.δ (⟨i, h⟩ : Fin (LevelCount k)).castSucc) else 0
  apply (parts H hk D T).sum_adjustedWeight_le_one_of_level_bounds hD hdeg hθ ν v
    (L := LevelCount k) (Nat.succ_pos _) (fun a => (labelledPart H hk D T a).level.isLt)
    F hν
  · intro i hi
    simpa [F, hi] using count_incident_at_level_le H hk D T hD hdeg v ⟨i, hi⟩ (hδ ⟨i, hi⟩)
  · intro i hi
    simpa [F, hi] using hbudget ⟨i, hi⟩

def increments {k : Nat} (T : Scales.Thresholds (LevelCount k)) (θ : Rat) (i : Nat) : Rat :=
  if h : i < LevelCount k then Scales.levelIncrement k θ
    (T.δ (⟨i, h⟩ : Fin (LevelCount k)).castSucc) else 0

theorem increments_pos {k : Nat} (T : Scales.Thresholds (LevelCount k))
    {θ : Rat} (hθ : 0 < θ) {i : Nat} (hi : i < LevelCount k) :
    0 < increments T θ i := by
  rw [increments, dif_pos hi]
  exact (Scales.levelIncrement_spec k hθ _).1

theorem sum_adjustedWeight_le_one_of_increments (hD : 0 < D) (hdeg : H.DegreeLE D)
    {θ : Rat} (hθ : 0 < θ) (v : V)
    (hδ : ∀ i : Fin (LevelCount k), 0 < T.δ i.castSucc) :
    (((parts H hk D T).incident v).map
      ((parts H hk D T).adjustedWeight D θ (increments T θ))).sum ≤ 1 := by
  apply sum_adjustedWeight_le_one H hk D T hD hdeg (Rat.le_of_lt hθ) v
    (increments T θ) hδ (fun _ hi => Rat.le_of_lt (increments_pos T hθ hi))
  intro i
  let F : Nat := levelBound k (T.δ i.castSucc)
  have hF : 0 < F := Nat.pow_pos (by decide)
  have hL : 0 < LevelCount k := Nat.succ_pos _
  have hLF : (0 : Rat) < ((LevelCount k * F : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos hL hF)
  have hi := i.isLt
  have hspec : increments T θ i.val ≤ θ / ((LevelCount k * F : Nat) : Rat) := by
    rw [increments, dif_pos hi]
    exact (Scales.levelIncrement_spec k hθ _).2.2
  have hsmall := (Rational.le_div_iff hLF).mp hspec
  apply (Rational.le_div_iff (Rat.natCast_pos.mpr hL)).mpr
  rw [Rat.mul_comm (F : Rat), Rat.mul_assoc, ← Rational.natCast_mul, Nat.mul_comm F]
  exact hsmall

end
end CodegreePartition
end AlonKim
