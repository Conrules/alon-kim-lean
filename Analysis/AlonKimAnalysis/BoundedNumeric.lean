import AlonKim.BoundedProfitParameters
import AlonKim.WalkCounting
import AlonKimAnalysis.BoundedDecoder
import AlonKimAnalysis.UniformLabelLayers

/-! Quantitative bounds for the bounded-profit decoder on its compact
active family. These connect the executable layered state to the matrix
estimates in (3.3)–(3.5) and the marked-column estimate in (3.7). -/

noncomputable section

open MeasureTheory BigOperators

namespace AlonKimAnalysis.BoundedNumeric

open AlonKim AlonKim.LocalSelection AlonKim.GradientEstimates
open AlonKim.HallDeficiency AlonKim.WalkCounting
open AlonKim.BoundedProfitParameters
open AlonKim.LayerMatrix (Column Row columns rows columnAt rowAt matrix rhs)
open AlonKimAnalysis.RationalGrid (uniformLaw gridRat gridRat_mem_Icc MarkingBound)

theorem coefficient_eq {r : ℕ} (hr : 0 < r) :
    Peeling.coefficient r = Reduction.coefficient r := by
  unfold Peeling.coefficient Reduction.coefficient
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]

/-- Parameter choices in the order required by the paper. -/
structure Parameters (r M : ℕ) (Rprofit σ : ℚ) where
  μ : ℚ
  μpos : 0 < μ
  slack : 1 - σ / 3 < Reduction.coefficient r /
    ((Reduction.coefficient r + μ) * (1 + μ))
  early : Early r M (r * M) ((1 + μ) * Rprofit) σ
  τ : ℚ
  τpos : 0 < τ
  τlt : τ < 1
  grid : ℕ
  mark : MarkingBound ((1 + μ) * Rprofit) μ early.ξ early.ω τ ((r + 1) * max M early.L) grid
  late : Late early τ

abbrev Parameters.settings {r M : ℕ} {Rprofit σ : ℚ} (P : Parameters r M Rprofit σ) :
    BoundedDecoder.Settings where
  L := P.early.L
  Q := P.early.Q
  J := P.early.J
  T := P.late.T
  grid := P.grid
  Lpos := P.early.Lpos
  Qpos := P.early.Qpos
  Tpos := P.late.Tpos
  Λ := P.early.Λ
  H := P.early.H
  β := P.early.β
  τ := P.τ
  μ := P.μ
  cap := Reduction.coefficient r + P.μ

theorem exists_parameters {r M : ℕ} (hr : 2 ≤ r) (hM : 0 < M)
    {Rprofit σ : ℚ} (hR : 1 ≤ Rprofit) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    Nonempty (Parameters r M Rprofit σ) := by
  have hR0 : 0 ≤ Rprofit := zero_le_one.trans hR
  obtain ⟨μ, hμ, hratio, P, hlate⟩ :=
    exists_ordered_parameters r M (r * M) (by omega) hM
      (Reduction.coefficient_ge_one hr) hR0 hσ hσ1
  obtain ⟨τ, hτ, hτ1, g, hmark⟩ := RationalGrid.exists_rationalGrid_marking_bound
    (by positivity : 0 ≤ (1 + μ) * Rprofit) hμ P.ξrange.1 P.ωpos ((r + 1) * max M P.L)
  obtain ⟨Q⟩ := hlate τ hτ
  exact ⟨⟨μ, hμ, hratio, P, τ, hτ, hτ1, g, hmark, Q⟩⟩

section Geometry

variable {n L r M : ℕ} {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem columnRows_nodup (H : MultiHypergraph n V) (c : Column n L) :
    (LayerMatrix.columnRows H c).Nodup := by
  unfold LayerMatrix.columnRows
  have hp : ((H.vertices c.1).map (fun v => Sum.inl (v, c.2)) : List (Row V n L)).Nodup :=
    (H.nodup c.1).map (fun _ _ he => congrArg Prod.fst (Sum.inl.inj he))
  rw [List.nodup_append]
  refine ⟨hp, List.nodup_singleton _, ?_⟩
  intro a ha b hb h
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_singleton.mp hb] at h
  cases h

theorem columnNeighbors_length_le (H : MultiHypergraph n V) (hr : H.RankLE r)
    (hD : H.DegreeLE M) (c : Column n L) :
    (columnNeighbors (LayerMatrix.columnRows H) (columns n L) c).length ≤
      (r + 1) * max M L := by
  apply column_degree_bound _ _ (LayerMatrix.columns_nodup n L) r (max M L) _ _ c
  · intro a _
    simpa [LayerMatrix.columnRows] using Nat.add_le_add_right (hr a.1) 1
  intro i
  refine le_trans (b := (LayerMatrix.rowColumns H i).length)
    (((LayerMatrix.columns_nodup n L).filter _).length_le_of_subset ?_) ?_
  · intro b hb
    exact (LayerMatrix.mem_rowColumns_iff H i b).mpr ((LayerMatrix.mem_columnRows_iff H i b).mp
      (by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2))
  have hrows (i : Row V n L) : (LayerMatrix.rowColumns H i).length ≤ max M L := by
    cases i with
    | inl p =>
      simp only [LayerMatrix.rowColumns, List.length_map, LayerMatrix.incidentEdges,
        ← List.countP_eq_length_filter]
      exact (hD p.1).trans (Nat.le_max_left _ _)
    | inr a => simp [LayerMatrix.rowColumns]
  exact hrows i

def vertexOf (H : MultiHypergraph n V) (a : Fin n) : V :=
  (H.vertices a).head (H.nonempty a)

omit [DecidableEq V] in
theorem vertexOf_mem (H : MultiHypergraph n V) (a : Fin n) :
    vertexOf H a ∈ H.vertices a := List.head_mem _

def rowIndex (H : MultiHypergraph n V) (i : Row V n L) (hi : i ∈ rows H L) :
    Fin (rows H L).length :=
  ⟨(List.getElem_of_mem hi).choose, (List.getElem_of_mem hi).choose_spec.choose⟩

theorem rowAt_rowIndex (H : MultiHypergraph n V) (i : Row V n L) (hi : i ∈ rows H L) :
    rowAt H (rowIndex H i hi) = i := (List.getElem_of_mem hi).choose_spec.choose_spec

def vertexRowOf (H : MultiHypergraph n V) (c : Column n L) :
    Fin (rows H L).length :=
  rowIndex H (.inl (vertexOf H c.1, c.2))
    (LayerMatrix.vertexRow_mem H _ _ (CodegreePartition.mem_vertexUniverse H (vertexOf_mem H c.1)))

theorem rowAt_vertexRowOf (H : MultiHypergraph n V) (c : Column n L) :
    rowAt H (vertexRowOf H c) = .inl (vertexOf H c.1, c.2) := rowAt_rowIndex .. 

theorem vertexRowOf_properties (H : MultiHypergraph n V) (h : Fin n → ℚ) (hD : H.DegreeLE M)
    (j : Fin (columns n L).length) :
    matrix H L (vertexRowOf H (columnAt j)) j = true ∧
      rhs H L h (vertexRowOf H (columnAt j)) = 1 ∧
      (IncidenceMatrix.nonzeroColumns (matrix H L) (vertexRowOf H (columnAt j))).length ≤ M := by
  refine ⟨?_, ?_, ?_⟩
  · unfold matrix
    apply decide_eq_true
    rw [rowAt_vertexRowOf]
    exact ⟨rfl, vertexOf_mem H _⟩
  · simp [rhs, rowAt_vertexRowOf]
  · have hp := (LayerMatrix.mapped_nonzeroColumns H L (vertexRowOf H (columnAt j))).length_eq
    rw [List.length_map, rowAt_vertexRowOf] at hp
    rw [hp]
    simp only [LayerMatrix.rowColumns, List.length_map, LayerMatrix.incidentEdges,
      ← List.countP_eq_length_filter]
    exact hD _

theorem columnAt_surjective :
    Function.Surjective (columnAt : Fin (columns n L).length → Column n L) := by
  intro c
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (LayerMatrix.col_mem c)
  exact ⟨⟨i, hi⟩, he⟩

theorem map_finRange_get {X : Type} (xs : List X) :
    (List.finRange xs.length).map (fun i => xs[i.val]) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem sum_columnAt (f : Column n L → ℚ) :
    ratSum (List.finRange (columns n L).length) (fun j => f (columnAt j)) =
      ratSum (columns n L) f := by
  have h := map_finRange_get (columns n L)
  change (List.finRange (columns n L).length).map (columnAt : _ → _) = columns n L at h
  calc
    _ = ratSum ((List.finRange (columns n L).length).map columnAt) f := (ratSum_map ..).symm
    _ = _ := congrArg (fun s => ratSum s f) h

end Geometry

section CompactInput

variable {r M n : ℕ} {Rprofit σ : ℚ} {V : Type} [DecidableEq V]

/-- The compact family contains just the live members. -/
structure CompactInput (n : ℕ) (V : Type) [DecidableEq V] (r M : ℕ) (Rprofit : ℚ) where
  graph : MultiHypergraph n V
  rank : graph.RankLE r
  h : Fin n → ℚ
  z : Fin n → ℚ
  hmin : ∀ a, (1 : ℚ) / M ≤ h a
  hmax : ∀ a, h a ≤ 1
  zmin : ∀ a, 1 ≤ z a
  zmax : ∀ a, z a ≤ Rprofit
  load : LayerMatrix.FractionalLoadLE graph h

variable (P : Parameters r M Rprofit σ) (x : CompactInput n V r M Rprofit)

abbrev GridSamples (P : Parameters r M Rprofit σ) (n : ℕ) :=
  Column n P.early.L → Fin (P.grid + 1)

abbrev LabelSamples (P : Parameters r M Rprofit σ) (n : ℕ) :=
  Column n P.early.L → Fin P.early.Q

def perturbedState (g : GridSamples P n) : LayerKernel.State (Fin n) P.early.L :=
  fun a j => gridRat (x.z a) ((1 + P.μ) * x.z a) (g (a, j))

def u (g : GridSamples P n) (t : ℕ) : LayerKernel.State (Fin n) P.early.L :=
  LayerKernel.iterate x.graph.vertices (List.finRange n) x.h (perturbedState P x g)
    P.early.Λ P.early.H t

def y (g : GridSamples P n) (t : ℕ) : LayerKernel.State (Fin n) P.early.L :=
  LayerKernel.pruned x.graph.vertices (List.finRange n) x.h (perturbedState P x g) (u P x g t)
    P.early.Λ P.early.β P.τ

def nearStationary (g : GridSamples P n) (t : ℕ) (c : Column n P.early.L) : Prop :=
  |LayerKernel.residual x.graph.vertices (List.finRange n) x.h (perturbedState P x g)
    (u P x g t) P.early.Λ c.1 c.2| ≤ P.τ

def marked (g : GridSamples P n) (t : ℕ) : List (Column n P.early.L) :=
  markedColumns (LayerMatrix.columnRows x.graph) (columns n P.early.L)
    (nearStationary P x g t) P.early.ξ

theorem h_pos (hM : 0 < M) (a : Fin n) : 0 < x.h a := by
  exact (by positivity : (0 : ℚ) < 1 / M).trans_le (x.hmin a)

theorem graph_degree_le (hM : 0 < M) : x.graph.DegreeLE M :=
  LayerMatrix.degree_le_of_min_weight x.graph hM x.h x.load x.hmin

theorem w_bounds (g : GridSamples P n) (c : Column n P.early.L) :
    x.z c.1 ≤ (perturbedState P x g) c.1 c.2 ∧
      (perturbedState P x g) c.1 c.2 ≤ (1 + P.μ) * x.z c.1 := by
  have hgap : x.z c.1 ≤ (1 + P.μ) * x.z c.1 := by
    have h := mul_nonneg P.μpos.le (zero_le_one.trans (x.zmin c.1))
    nlinarith
  exact gridRat_mem_Icc hgap (g c)

theorem w_upper (g : GridSamples P n) (c : Column n P.early.L) :
    (perturbedState P x g) c.1 c.2 ≤ (1 + P.μ) * Rprofit :=
  (w_bounds P x g c).2.trans (mul_le_mul_of_nonneg_left (x.zmax _) (by linarith [P.μpos]))

theorem w_nonneg (g : GridSamples P n) (c : Column n P.early.L) :
    0 ≤ (perturbedState P x g) c.1 c.2 :=
  (zero_le_one.trans (x.zmin c.1)).trans (w_bounds P x g c).1

theorem rhs_pos (hM : 0 < M) (i : Fin (rows x.graph P.early.L).length) :
    0 < rhs x.graph P.early.L x.h i := by
  have hL : (0 : ℚ) < (P.early.L : ℚ) := by exact_mod_cast P.early.Lpos
  unfold rhs
  split
  · norm_num
  · exact mul_pos hL (h_pos x hM _)

theorem y_nonneg_le_u (g : GridSamples P n) (t : ℕ) (c : Column n P.early.L) :
    0 ≤ y P x g t c.1 c.2 ∧ y P x g t c.1 c.2 ≤ u P x g t c.1 c.2 := by
  obtain ⟨j, rfl⟩ := columnAt_surjective c
  have hu := IncidenceMatrix.iterate_in_cube (matrix x.graph P.early.L)
    (rhs x.graph P.early.L x.h) (LayerKernel.indexState (perturbedState P x g)) P.early.Λ P.early.H t
  rw [LayerKernel.iterate_eq_indexState] at hu
  let g' := IncidenceMatrix.gradient (matrix x.graph P.early.L) (rhs x.graph P.early.L x.h)
    (LayerKernel.indexState (perturbedState P x g)) P.early.Λ (LayerKernel.indexState (u P x g t))
  have h0 := PruningLoss.pruned_nonneg (matrix x.graph P.early.L) (rhs x.graph P.early.L x.h)
    (LayerKernel.indexState (u P x g t)) g'
    P.early.β P.τ (fun j' => (hu j').1) j
  have h1 := (PruningLoss.pruned_le_scaled (matrix x.graph P.early.L) (rhs x.graph P.early.L x.h)
    (LayerKernel.indexState (u P x g t)) g'
    P.early.β P.τ (fun j' => (hu j').1) j).trans
      (FeasibleScaling.scaled_le _ _ _ (fun j' => (hu j').1) j)
  dsimp only [g'] at h0 h1
  rw [LayerKernel.pruned_eq_indexState] at h0 h1
  exact ⟨h0, h1⟩

theorem rowLoad_y_le (hM : 0 < M) (g : GridSamples P n) (t : ℕ)
    (row : Row V n P.early.L) (hrow : row ∈ rows x.graph P.early.L) :
    LayerKernel.rowLoad x.graph.vertices (List.finRange n) (y P x g t) row ≤
      LayerKernel.rowCap x.h row := by
  let i := rowIndex x.graph row hrow
  have hi : rowAt x.graph i = row := rowAt_rowIndex _ _ _
  refine le_of_eq_of_le (by rw [← hi, ← LayerKernel.rowLoad_eq_apply]) ?_
  rw [← hi, ← LayerKernel.rowCap_eq_rhs, show LayerKernel.indexState (y P x g t) =
    PruningLoss.pruned (matrix x.graph P.early.L) (rhs x.graph P.early.L x.h)
      (LayerKernel.indexState (u P x g t))
      (IncidenceMatrix.gradient _ _ (LayerKernel.indexState (perturbedState P x g)) P.early.Λ
        (LayerKernel.indexState (u P x g t))) P.early.β P.τ by
      symm
      exact LayerKernel.pruned_eq_indexState _ _ _ _ _ _ _]
  apply PruningLoss.pruned_feasible _ _ _ _ _ _ (rhs_pos P x hM)
  unfold u
  rw [← LayerKernel.iterate_eq_indexState]
  exact fun j => (IncidenceMatrix.iterate_in_cube _ _ _ _ _ t j).1

theorem y_upper (hM : 0 < M) (g : GridSamples P n) (t : ℕ) (c : Column n P.early.L) :
    y P x g t c.1 c.2 ≤ 1 := by
  let v := vertexOf x.graph c.1
  have hv : v ∈ x.graph.vertices c.1 := vertexOf_mem _ _
  have hrow := rowLoad_y_le P x hM g t (.inl (v, c.2))
    (LayerMatrix.vertexRow_mem _ _ _ (CodegreePartition.mem_vertexUniverse _ hv))
  change ratSum (LayerKernel.incident x.graph.vertices (List.finRange n) v)
    (fun a => y P x g t a c.2) ≤ 1 at hrow
  apply le_trans _ hrow
  apply ratSum_ge_term
  · simp [LayerKernel.incident, hv]
  · intro a _
    exact (y_nonneg_le_u P x g t (a, c.2)).1

theorem y_member_sum_le (hM : 0 < M) (g : GridSamples P n) (t : ℕ) (a : Fin n) :
    ratSum (List.finRange P.early.L) (fun j => y P x g t a j) ≤
      (P.early.L : ℚ) * x.h a :=
  rowLoad_y_le P x hM g t (.inr a) (LayerMatrix.memberRow_mem x.graph a)

theorem nearStationary_of_positive (g : GridSamples P n) (t : ℕ) (c : Column n P.early.L)
    (h : 0 < y P x g t c.1 c.2) : nearStationary P x g t c := by
  unfold y LayerKernel.pruned at h
  simp only [List.mem_finRange, if_true] at h
  split at h
  · exact (lt_irrefl (0 : ℚ) h).elim
  · rename_i hn
    apply abs_le.mpr
    exact ⟨not_lt.mp (fun hg => hn (Or.inr (Or.inr (Or.inl hg)))),
      not_lt.mp (fun hg => hn (Or.inr (Or.inr (Or.inr hg))))⟩

/-- The small-ball estimate with the actual row excesses from the
layered iterate substituted for the arbitrary row parameters. -/
theorem expected_marked_le (hM : 0 < M) (t : ℕ) :
    (uniformLaw (GridSamples P n)).expectation (fun g => ((marked P x g t).length : ℚ)) ≤
      (n : ℚ) * (P.early.L : ℚ) * P.early.ω := by
  let L := P.early.L
  let lo (c : Column n L) := x.z c.1
  let hi (c : Column n L) := (1 + P.μ) * x.z c.1
  let p (g : GridSamples P n) (i : Row V n L) :=
    P.early.Λ * IncidenceMatrix.pos
      (LayerKernel.rowLoad x.graph.vertices (List.finRange n) (u P x g t) i -
       LayerKernel.rowCap x.h i)
  have hgap : ∀ c, P.μ ≤ hi c - lo c := by
    intro c
    have h := mul_le_mul_of_nonneg_left (x.zmin c.1) P.μpos.le
    dsimp [lo, hi]
    linarith
  have hs : ∀ c, -((1 + P.μ) * Rprofit) ≤ lo c ∧ hi c ≤ (1 + P.μ) * Rprofit := by
    intro c
    have hR : 0 ≤ Rprofit := zero_le_one.trans ((x.zmin c.1).trans (x.zmax c.1))
    have hμ : 0 ≤ 1 + P.μ := by linarith [P.μpos]
    refine ⟨?_, mul_le_mul_of_nonneg_left (x.zmax _) hμ⟩
    have h₁ : 0 ≤ (1 + P.μ) * Rprofit := mul_nonneg hμ hR
    have h₂ : 1 ≤ lo c := x.zmin _
    linarith
  have hbound := P.mark (Column n L) (Row V n L) (LayerMatrix.columnRows x.graph) (columns n L)
    (columnRows_nodup x.graph) (columnNeighbors_length_le x.graph x.rank (graph_degree_le x hM))
    (fun _ _ => 1) lo hi hgap hs p
  have he (g : GridSamples P n) : (fun c : Column n L =>
      |gridRat (lo c) (hi c) (g c) -
        ratSum (LayerMatrix.columnRows x.graph c) (fun i => 1 * p g i)| ≤ P.τ) =
      nearStationary P x g t := by
    funext c
    simp only [one_mul, p, ratSum_mul_left]
    rfl
  simp_rw [he] at hbound
  simpa only [marked, LayerMatrix.columns_length, Nat.cast_mul] using hbound

def idealProfit : ℚ := ratSum (List.finRange n) (fun a => x.z a * x.h a)

theorem idealProfit_nonneg (hM : 0 < M) : 0 ≤ idealProfit x := by
  apply ratSum_nonneg
  intro a _
  exact mul_nonneg (zero_le_one.trans (x.zmin a)) (h_pos x hM a).le

theorem cardinal_le_mul_idealProfit (hM : 0 < M) : (n : ℚ) ≤ (M : ℚ) * idealProfit x := by
  have ht : (n : ℚ) * (1 / (M : ℚ)) ≤ idealProfit x := by
    calc
      _ = ratSum (List.finRange n) (fun _ => 1 / (M : ℚ)) := by
        rw [ratSum_const, List.length_finRange]
      _ ≤ _ := ratSum_mono (fun a _ => (x.hmin a).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (x.zmin a) (h_pos x hM a).le))
  have hm : 0 < (M : ℚ) := by exact_mod_cast hM
  have ht' := (mul_le_mul_iff_of_pos_right hm).mpr ht
  rwa [mul_assoc, div_mul_cancel₀ _ hm.ne', mul_one, mul_comm (idealProfit x)] at ht'

theorem weighted_iterate_progress (hM : 0 < M) (hR : 1 ≤ Rprofit)
    (g : GridSamples P n) (t : ℕ) (ht : P.late.T ≤ t) :
    (P.early.L : ℚ) * idealProfit x -
        (P.early.H / (2 * (P.late.T : ℚ))) * ((P.early.L : ℚ) * (n : ℚ)) ≤
      LayerProfit.weightedProfit (fun c => perturbedState P x g c.1 c.2)
        (fun c => u P x g t c.1 c.2) := by
  let L := P.early.L
  let A := matrix x.graph L
  let b := rhs x.graph L x.h
  let w := LayerKernel.indexState (perturbedState P x g)
  let init := LayerMatrix.initial n L x.h
  let U := LayerKernel.indexState (u P x g t)
  have hΛ : 0 ≤ P.early.Λ := zero_le_one.trans P.early.Λge
  have hW : 0 ≤ (1 + P.μ) * Rprofit :=
    mul_nonneg (by linarith [P.μpos]) (zero_le_one.trans hR)
  have hmain := (IncidenceMatrix.incidence_iterate_estimates A b w init hΛ hW
    (fun j => w_upper P x g (columnAt j)) P.early.Hpos
    (LayerMatrix.nonzeroColumns_le x.graph L M (graph_degree_le x hM))
    (LayerMatrix.nonzeroRows_le x.graph L r x.rank)
    (fun i => (rhs_pos P x hM i).le) (LayerMatrix.initial_feasible x.graph L x.h x.load)
    (fun j => ⟨(h_pos x hM (columnAt j).1).le, x.hmax _⟩) P.late.Tpos ht).1
  change dot w init - P.early.H * ((columns n L).length : ℚ) / (2 * (P.late.T : ℚ)) ≤
    IncidenceMatrix.objective A b w P.early.Λ
      (IncidenceMatrix.iterate A b w P.early.Λ P.early.H t) at hmain
  have hIter : IncidenceMatrix.iterate A b w P.early.Λ P.early.H t = U :=
    LayerKernel.iterate_eq_indexState _ _ _ _ _ _
  rw [hIter] at hmain
  have hobj : IncidenceMatrix.objective A b w P.early.Λ U ≤ dot w U := by
    unfold IncidenceMatrix.objective
    exact sub_le_self _ (mul_nonneg (div_nonneg hΛ (by norm_num)) (sqNorm_nonneg _))
  have hdot : dot w U = LayerProfit.weightedProfit (fun c => perturbedState P x g c.1 c.2)
      (fun c => u P x g t c.1 c.2) :=
    sum_columnAt (fun c => perturbedState P x g c.1 c.2 * u P x g t c.1 c.2)
  have hinit : (L : ℚ) * idealProfit x ≤ dot w init := by
    have hn : dot w init = LayerProfit.weightedProfit
        (fun c => perturbedState P x g c.1 c.2) (fun c => x.h c.1) :=
      sum_columnAt (fun c : Column n L => perturbedState P x g c.1 c.2 * x.h c.1)
    rw [hn]
    have hge : LayerProfit.weightedProfit (fun c : Column n L => x.z c.1)
        (fun c => x.h c.1) ≤ LayerProfit.weightedProfit
        (fun c => perturbedState P x g c.1 c.2) (fun c => x.h c.1) :=
      ratSum_mono (fun c _ => mul_le_mul_of_nonneg_right (w_bounds P x g c).1 (h_pos x hM c.1).le)
    have hc : LayerProfit.weightedProfit (fun c : Column n L => x.z c.1)
        (fun c => x.h c.1) = (L : ℚ) * idealProfit x := by
      rw [LayerProfit.weightedProfit_by_layers]
      rw [show (fun j : Fin L => LayerProfit.profitInLayer x.z (fun c => x.h c.1) j) =
        (fun _ => idealProfit x) by rfl, ratSum_const, List.length_finRange]
    exact hc ▸ hge
  have hsize : P.early.H * ((columns n L).length : ℚ) / (2 * (P.late.T : ℚ)) =
      (P.early.H / (2 * (P.late.T : ℚ))) * ((L : ℚ) * (n : ℚ)) := by
    rw [LayerMatrix.columns_length, Nat.cast_mul]
    ring
  exact (sub_le_sub_right hinit _).trans (by rw [← hsize, ← hdot]; exact hmain.trans hobj)

private theorem sum_range'_time (T : ℕ) (f : ℕ → ℚ) :
    ((List.range' T T).map f).sum = ratSum (List.finRange T) (fun d => f (T + d.val)) := by
  rw [List.range'_eq_map_range, List.map_map]
  have hf : ((List.finRange T).map Fin.val) = List.range T := by
    apply List.ext_getElem <;> simp
  rw [← hf, List.map_map]
  rfl

theorem average_pruning_loss_le (hM : 0 < M) (hR : 1 ≤ Rprofit) (g : GridSamples P n) :
    ratSum (List.finRange P.late.T) (fun d =>
        LayerProfit.pruningLoss (fun c => u P x g (P.late.T + d.val) c.1 c.2)
          (fun c => y P x g (P.late.T + d.val) c.1 c.2)) / (P.late.T : ℚ) ≤
      ((P.early.L : ℚ) * (n : ℚ)) * P.late.E₁ := by
  let L := P.early.L
  let A := matrix x.graph L
  let b := rhs x.graph L x.h
  let w := LayerKernel.indexState (perturbedState P x g)
  let init := LayerMatrix.initial n L x.h
  let row (j : Fin (columns n L).length) := vertexRowOf x.graph (columnAt j)
  have hΛ : 0 < P.early.Λ := zero_lt_one.trans_le P.early.Λge
  have hW : 0 ≤ (1 + P.μ) * Rprofit :=
    mul_nonneg (by linarith [P.μpos]) (zero_le_one.trans hR)
  have hcore := PruningLoss.average_pruning_loss_le A b w init row
    (vertexRowOf_properties x.graph x.h (graph_degree_le x hM))
    (LayerMatrix.nonzeroColumns_le x.graph L M (graph_degree_le x hM))
    (LayerMatrix.nonzeroRows_le x.graph L r x.rank)
    (by simpa only [LayerMatrix.columns_length] using LayerMatrix.rows_length_le x.graph x.rank P.early.Lpos)
    (rhs_pos P x hM) (fun j => ⟨(h_pos x hM (columnAt j).1).le, x.hmax _⟩)
    (LayerMatrix.initial_feasible x.graph L x.h x.load) hΛ hW
    (fun j => w_upper P x g (columnAt j)) P.early.χpos.le
    (by simpa only [Nat.cast_add, Nat.cast_one] using P.early.excess)
    P.early.Hpos P.late.γpos P.late.γβ P.late.γhalf P.late.γτ P.late.Tpos
  let U (s : ℕ) := IncidenceMatrix.iterate A b w P.early.Λ P.early.H s
  let Y (s : ℕ) := PruningLoss.pruned A b (U s)
    (IncidenceMatrix.gradient A b w P.early.Λ (U s)) P.early.β P.τ
  let loss (s : ℕ) := ratSum (List.finRange (columns n L).length) (fun j => U s j - Y s j)
  change ((List.range' P.late.T P.late.T).map loss).sum / (P.late.T : ℚ) ≤
    ((columns n L).length : ℚ) * P.late.E₁ at hcore
  have hLoss (s : ℕ) : loss s = LayerProfit.pruningLoss (fun c => u P x g s c.1 c.2)
      (fun c => y P x g s c.1 c.2) := by
    have hU : U s = LayerKernel.indexState (u P x g s) :=
      LayerKernel.iterate_eq_indexState _ _ _ _ _ _
    have hY : Y s = LayerKernel.indexState (y P x g s) := by
      unfold Y
      rw [hU]
      exact LayerKernel.pruned_eq_indexState _ _ _ _ _ _ _
    unfold loss
    rw [hU, hY]
    exact sum_columnAt (fun c => u P x g s c.1 c.2 - y P x g s c.1 c.2)
  rw [sum_range'_time] at hcore
  simp_rw [hLoss] at hcore
  rw [LayerMatrix.columns_length, Nat.cast_mul, mul_comm (n : ℚ)] at hcore
  exact hcore

def positives (g : GridSamples P n) (t : ℕ) (j : Fin P.early.L) : List (Fin n) :=
  (List.finRange n).filter (fun a => decide (0 < y P x g t a j))

def kept (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n) (j : Fin P.early.L) : List (Fin n) :=
  PeelingLabels.scheduled x.graph.vertices (fun a => y P x g t a j) r
    (positives P x g t j) P.early.J (fun a => lab (a, j))

def keep (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n) (c : Column n P.early.L) : Bool :=
  decide (c.1 ∈ kept P x g t lab c.2)

def marginal (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n) (c : Column n P.early.L) : ℚ :=
  LayerProfit.retainedWeight (fun c => y P x g t c.1 c.2) (keep P x g t lab) c / P.settings.cap

theorem positives_nodup (g : GridSamples P n) (t : ℕ) (j : Fin P.early.L) :
    (positives P x g t j).Nodup := (List.nodup_finRange _).filter _

theorem kept_subset (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n) (j : Fin P.early.L) :
    kept P x g t lab j ⊆ positives P x g t j := by
  intro a ha
  obtain ⟨i, hi, _⟩ := PeelingLabels.mem_scheduled.mp ha
  exact (Peeling.removeRounds_sublist i.val).subset (Peeling.mem_current_of_removed_later le_rfl hi)

theorem positives_load_le (hM : 0 < M) (g : GridSamples P n) (t : ℕ) (j : Fin P.early.L) (v : V) :
    Peeling.load x.graph.vertices (fun a => y P x g t a j) (positives P x g t j) v ≤ 1 := by
  apply (Peeling.load_mono_sublist (List.filter_sublist : List.Sublist (positives P x g t j) (List.finRange n))
    (fun a _ => (y_nonneg_le_u P x g t (a, j)).1) v).trans
  unfold Peeling.load
  by_cases hv : v ∈ CodegreePartition.vertexUniverse x.graph
  · have h := rowLoad_y_le P x hM g t (.inl (v, j)) (LayerMatrix.vertexRow_mem _ v j hv)
    simpa only [LayerKernel.rowLoad, LayerKernel.incident, LayerKernel.rowCap, ratSum,
      Rational.sum_filter, decide_eq_true_eq] using h
  · have h : ∀ a, v ∉ x.graph.vertices a := fun _ h => hv (CodegreePartition.mem_vertexUniverse _ h)
    simp only [h, if_false, Rational.sum_const, mul_zero, zero_le_one]

theorem positives_conflict_degree_le (hM : 0 < M) (g : GridSamples P n) (t : ℕ) (j : Fin P.early.L)
    {a : Fin n} (ha : a ∈ positives P x g t j) :
    (PeelingLabels.distinctConflicts x.graph.vertices (positives P x g t j) a).length ≤ r * M := by
  apply PeelingLabels.conflict_degree_le _ _ (positives_nodup P x g t j) r M (fun b _ => x.rank b) _ ha
  intro v
  have h := (List.filter_sublist : List.Sublist (positives P x g t j) (List.finRange n)).filter
    (fun a => decide (v ∈ x.graph.vertices a))
  have h' := h.length_le
  simp only [← List.countP_eq_length_filter] at h'
  exact h'.trans (graph_degree_le x hM v)

/-- Applying the Hall argument to the positive columns leaves the per-layer
representatives needed by the peeling estimate. -/
theorem layer_representatives (hn : 0 < n) (g : GridSamples P n) (t : ℕ) :
    ∃ b : Fin P.early.L → ℕ,
      (((List.finRange P.early.L).map b).sum : ℚ) ≤
        ((marked P x g t).length : ℚ) + P.early.ξ * ((columns n P.early.L).length : ℚ) + (n : ℚ) ∧
      ∀ j, Nonempty (Peeling.AlmostRepresented x.graph.vertices (positives P x g t j) (b j)) := by
  let L := P.early.L
  let pos := (columns n L).filter (fun c => decide (0 < y P x g t c.1 c.2))
  let vertexRows (c : Column n L) := (x.graph.vertices c.1).map (fun v => (v, c.2))
  obtain ⟨b, hb, hR⟩ := exists_layer_nearTransversals_of_marking
    (fun c : Column n L => x.graph.vertices c.1) vertexRows (LayerMatrix.columnRows x.graph)
    Prod.snd (columns n L) pos ((LayerMatrix.columns_nodup n L).filter _)
    (fun {_} hc => (List.mem_filter.mp hc).1) (nearStationary P x g t)
    (fun c hc => nearStationary_of_positive P x g t c (of_decide_eq_true (List.mem_filter.mp hc).2))
    P.early.ξ P.early.ξrange.1.le
    (by
      intro c _ v hv
      simp only [LayerMatrix.columnRows, List.mem_append, List.mem_map, List.mem_singleton] at hv
      obtain ⟨w, hw, he⟩ := hv.resolve_right (by simp)
      exact List.mem_map.mpr ⟨w, hw, Sum.inl.inj he⟩)
    (by
      intro c _ v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ⟨rfl, hw⟩)
  refine ⟨b, hb, fun j => ?_⟩
  obtain ⟨T⟩ := hR j
  let U := T.toPeeling (vertexOf x.graph ⟨0, hn⟩)
  have hmem (a : Fin n) (ha : a ∈ positives P x g t j) :
      (a, j) ∈ columnsInLayer pos Prod.snd j := by
    exact mem_columnsInLayer.mpr ⟨List.mem_filter.mpr
      ⟨LayerMatrix.col_mem _, (List.mem_filter.mp ha).2⟩, rfl⟩
  refine ⟨⟨U.discarded.map Prod.fst, by simpa only [List.length_map] using U.bound,
    fun a => U.representative (a, j), ?_, ?_⟩⟩
  · intro a ha hkeep
    exact U.incident (a, j) (hmem a ha) (fun h => hkeep (List.mem_map_of_mem h))
  · intro a ha c hc hkeep hkeep' he
    exact congrArg Prod.fst (U.unique (a, j) (hmem a ha) (c, j) (hmem c hc)
      (fun h => hkeep (List.mem_map_of_mem h)) (fun h => hkeep' (List.mem_map_of_mem h)) he)

theorem discardCount_eq_sum (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n) :
    (LayerProfit.discardCount (fun c => y P x g t c.1 c.2) (keep P x g t lab) : ℚ) =
      ratSum (List.finRange P.early.L) (fun j =>
        (((positives P x g t j).length - (kept P x g t lab j).length : ℕ) : ℚ)) := by
  classical
  let L := P.early.L
  let D := (columns n L).filter (fun c =>
    @decide (0 < y P x g t c.1 c.2 ∧ keep P x g t lab c = false) (Classical.propDecidable _))
  have hD (c : Column n L) : c ∈ D ↔ c ∈ columns n L ∧
      0 < y P x g t c.1 c.2 ∧ keep P x g t lab c = false := by
    simp only [D, List.mem_filter, decide_eq_true_eq]
  have hcount : LayerProfit.discardCount (fun c => y P x g t c.1 c.2) (keep P x g t lab) = D.length := rfl
  rw [hcount, ← sum_columnsInLayer_length D Prod.snd]
  unfold ratSum
  rw [Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  let failed := (positives P x g t j).filter (fun a => !keep P x g t lab (a, j))
  let survived := (positives P x g t j).filter (fun a => keep P x g t lab (a, j))
  have hs : survived.Perm (kept P x g t lab j) := by
    apply (List.perm_ext_iff_of_nodup ((positives_nodup P x g t j).filter _)
      (PeelingLabels.scheduled_nodup (positives_nodup P x g t j))).mpr
    intro a
    change a ∈ survived ↔ _
    simp only [survived, List.mem_filter, keep, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨kept_subset P x g t lab j h, h⟩⟩
  have hd : (columnsInLayer D Prod.snd j).Perm (failed.map (·, j)) := by
    apply (List.perm_ext_iff_of_nodup (((LayerMatrix.columns_nodup n L).filter _).filter _)
      (((positives_nodup P x g t j).filter _).map (fun _ _ he => congrArg Prod.fst he))).mpr
    intro c
    change c ∈ columnsInLayer D Prod.snd j ↔ c ∈ failed.map (·, j)
    obtain ⟨a, k⟩ := c
    rw [mem_columnsInLayer]
    constructor
    · rintro ⟨hm, rfl⟩
      have hm' := (hD _).mp hm
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨List.mem_finRange _, decide_eq_true hm'.2.1⟩, by simp [hm'.2.2]⟩, rfl⟩
    · rintro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      cases he
      have hb' := List.mem_filter.mp hb
      exact ⟨(hD _).mpr ⟨LayerMatrix.col_mem _,
        of_decide_eq_true (List.mem_filter.mp hb'.1).2, by simpa using hb'.2⟩, rfl⟩
  have htot := List.length_eq_length_filter_add
    (l := positives P x g t j) (fun a => keep P x g t lab (a, j))
  have htot' : (positives P x g t j).length = survived.length + failed.length := htot
  exact congrArg (fun k : ℕ => (k : ℚ)) (show (columnsInLayer D Prod.snd j).length =
    (positives P x g t j).length - (kept P x g t lab j).length by
      have h₁ := hs.length_eq
      have h₂ := hd.length_eq
      rw [List.length_map] at h₂
      omega)

/-- The expected number of discarded positive columns for each actual
deterministic time, over the independent grid and label inputs. -/
theorem expected_discard_le (hr : 0 < r) (hM : 0 < M) (hn : 0 < n) (t : ℕ) :
    letI : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
    ((uniformLaw (GridSamples P n)).product (uniformLaw (LabelSamples P n))).expectation
      (fun s => (LayerProfit.discardCount (fun c => y P x s.1 t c.1 c.2)
        (keep P x s.1 t s.2) : ℚ)) ≤
      ((P.early.L : ℚ) * (n : ℚ)) * P.early.E₂ := by
  let : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  let b (g : GridSamples P n) := (layer_representatives P x hn g t).choose
  have hb (g : GridSamples P n) := (layer_representatives P x hn g t).choose_spec
  have hm := expected_marked_le P x hM t
  have hm' : (uniformLaw (GridSamples P n)).expectation (fun g => ((marked P x g t).length : ℚ)) ≤
      P.early.ω * ((P.early.L : ℚ) * (n : ℚ)) := by linarith
  have h := PeelingLabels.layered_removalLoss_average_le (uniformLaw (GridSamples P n))
    P.early.Lpos hn P.early.Qpos r P.early.J (r * M) hr P.early.ξ P.early.ω x.graph.vertices
    (fun g j => positives P x g t j) (fun g j a => y P x g t a j)
    b (fun g => ((marked P x g t).length : ℚ)) hm'
    (by
      intro g _
      have hg := (hb g).1
      rw [Nat.cast_list_sum, List.map_map] at hg
      change ratSum (List.finRange P.early.L) (fun j => (b g j : ℚ)) ≤ _ at hg
      simpa only [LayerMatrix.columns_length, Nat.cast_mul, mul_comm (n : ℚ)] using hg)
    (fun g _ j => positives_nodup P x g t j) (fun g _ j => (hb g).2 j)
    (fun g _ j a _ => (y_nonneg_le_u P x g t (a, j)).1)
    (fun g _ j v => positives_load_le P x hM g t j v)
    x.graph.nodup x.rank (fun g _ j _ ha => positives_conflict_degree_le P x hM g t j ha)
  have hN : 0 < (P.early.L : ℚ) * (n : ℚ) :=
    mul_pos (by exact_mod_cast P.early.Lpos) (by exact_mod_cast hn)
  have h' := (div_le_iff₀ hN).mp h
  change _ ≤ P.early.E₂ * _ at h'
  rw [mul_comm P.early.E₂] at h'
  rw [FiniteLaw.expectation_product]
  refine le_trans ?_ h'
  apply FiniteLaw.expectation_mono
  intro g _
  simp_rw [discardCount_eq_sum, FiniteLaw.expectation_sum]
  apply ratSum_mono
  intro j _
  exact (UniformLabelLayers.expectation_layer j P.early.Qpos (fun lab =>
    (((positives P x g t j).length -
      (PeelingLabels.scheduled x.graph.vertices (fun a => y P x g t a j) r
        (positives P x g t j) P.early.J lab).length : ℕ) : ℚ))).le

abbrev PreSamples (P : Parameters r M Rprofit σ) (n : ℕ) :=
  GridSamples P n × LabelSamples P n

def preLaw (P : Parameters r M Rprofit σ) (n : ℕ) : FiniteLaw (PreSamples P n) :=
  letI : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  (uniformLaw (GridSamples P n)).product (uniformLaw (LabelSamples P n))

def timeLaw (P : Parameters r M Rprofit σ) : FiniteLaw (Fin P.late.T) :=
  letI : NeZero P.late.T := ⟨P.late.Tpos.ne'⟩
  uniformLaw (Fin P.late.T)

def totalLaw (P : Parameters r M Rprofit σ) (n : ℕ) :=
  (timeLaw P).product (preLaw P n)

private theorem uniform_expectation_perm {X : Type} [Fintype X] [Nonempty X]
    (e : Equiv.Perm X) (f : X → ℚ) :
    (uniformLaw X).expectation (fun a => f (e a)) = (uniformLaw X).expectation f := by
  classical
  apply LayerProfit.expectation_eq_of_preservesLaw
  refine ⟨?_, fun _ _ => rfl⟩
  let xs := (Finset.univ : Finset X).toList
  change (xs.map e).Perm xs
  apply (List.perm_ext_iff_of_nodup ((Finset.univ : Finset X).nodup_toList.map e.injective)
    (Finset.univ : Finset X).nodup_toList).mpr
  intro a
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
  exact e.surjective a

theorem timeLaw_expectation (f : Fin P.late.T → ℚ) :
    (timeLaw P).expectation f = ratSum (List.finRange P.late.T) f / (P.late.T : ℚ) := by
  classical
  let xs := (Finset.univ : Finset (Fin P.late.T)).toList
  have hp : xs.Perm (List.finRange P.late.T) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by
      intro a
      simp)
  change ratSum xs (fun a => (Fintype.card (Fin P.late.T) : ℚ)⁻¹ * f a) = _
  have he : ratSum xs f = ratSum (List.finRange P.late.T) f := Rational.sum_perm hp f
  rw [Fintype.card_fin, ratSum_mul_left, he, mul_comm, div_eq_mul_inv]

private theorem expectation_swap {X Y : Type} (left : FiniteLaw X) (right : FiniteLaw Y) (f : X → Y → ℚ) :
    left.expectation (fun x => right.expectation (f x)) =
      right.expectation (fun y => left.expectation (fun x => f x y)) := by
  unfold FiniteLaw.expectation
  simp_rw [← ratSum_mul_left]
  rw [ratSum_swap left.outcomes right.outcomes]
  apply ratSum_congr
  intro y _
  apply ratSum_congr
  intro x _
  ring

private def layerPerm {W : Type} (e : Equiv.Perm (Fin P.early.L)) :
    Equiv.Perm (Column n P.early.L → W) where
  toFun f c := f (c.1, e c.2)
  invFun f c := f (c.1, e.symm c.2)
  left_inv f := by funext c; simp
  right_inv f := by funext c; simp

theorem marginal_reindex (g : GridSamples P n) (t : ℕ) (lab : LabelSamples P n)
    (e : Equiv.Perm (Fin P.early.L)) (a : Fin n) (j : Fin P.early.L) :
    marginal P x (layerPerm P e g) t (layerPerm P e lab) (a, j) =
      marginal P x g t lab (a, e j) := by
  have hw : perturbedState P x (layerPerm P e g) =
      LayerKernel.reindexLayer e (perturbedState P x g) := rfl
  have hu : u P x (layerPerm P e g) t = LayerKernel.reindexLayer e (u P x g t) := by
    unfold u
    rw [hw, LayerKernel.iterate_reindexLayer]
  have hy (b : Fin n) : y P x (layerPerm P e g) t b j = y P x g t b (e j) := by
    unfold y
    rw [hw, hu, LayerKernel.pruned_reindexLayer]
  have hp : positives P x (layerPerm P e g) t j = positives P x g t (e j) := by
    unfold positives
    congr 1
    funext b
    rw [hy]
  have hm : kept P x (layerPerm P e g) t (layerPerm P e lab) j = kept P x g t lab (e j) := by
    unfold kept
    rw [hp, funext hy]
    rfl
  unfold marginal LayerProfit.retainedWeight keep
  simp only [hm, hy]

theorem preLaw_exchangeable (t : ℕ) :
    LayerProfit.LayerExchangeable (preLaw P n)
      (fun s c => marginal P x s.1 t s.2 c) := by
  classical
  let : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  let G := uniformLaw (GridSamples P n)
  let L := uniformLaw (LabelSamples P n)
  intro a j k
  let e : Equiv.Perm (Fin P.early.L) := Equiv.swap k j
  have he : e k = j := Equiv.swap_apply_left _ _
  change (G.product L).expectation _ = (G.product L).expectation _
  rw [FiniteLaw.expectation_product, FiniteLaw.expectation_product]
  calc
    _ = G.expectation (fun g => L.expectation (fun lab =>
        marginal P x (layerPerm P e g) t (layerPerm P e lab) (a, k))) := by
      simp only [marginal_reindex, he]
    _ = G.expectation (fun g => L.expectation (fun lab =>
        marginal P x (layerPerm P e g) t lab (a, k))) := by
      congr 1
      funext g
      exact uniform_expectation_perm (layerPerm P (n := n) (W := Fin P.early.Q) e)
        (fun lab => marginal P x (layerPerm P e g) t lab (a, k))
    _ = _ := uniform_expectation_perm (layerPerm P (n := n) (W := Fin (P.grid + 1)) e)
      (fun g => L.expectation (fun lab => marginal P x g t lab (a, k)))

theorem totalLaw_exchangeable :
    LayerProfit.LayerExchangeable (totalLaw P n)
      (fun s c => marginal P x s.2.1 (P.late.T + s.1.val) s.2.2 c) := by
  intro a j k
  rw [totalLaw, FiniteLaw.expectation_product, FiniteLaw.expectation_product]
  congr 1
  funext d
  exact preLaw_exchangeable P x (P.late.T + d.val) a j k

theorem cap_pos (hr : 2 ≤ r) : 0 < P.settings.cap := by
  have h := Reduction.coefficient_ge_one hr
  change 0 < Reduction.coefficient r + P.μ
  linarith [P.μpos]

theorem cap_ge_coefficient (hr : 2 ≤ r) : Peeling.coefficient r ≤ P.settings.cap := by
  rw [coefficient_eq (by omega)]
  change _ ≤ Reduction.coefficient r + P.μ
  linarith [P.μpos]

theorem preLaw_marginal_le (hr : 2 ≤ r) (hM : 0 < M) (t : ℕ)
    (a : Fin n) (j : Fin P.early.L) :
    (preLaw P n).expectation (fun s => marginal P x s.1 t s.2 (a, j)) ≤ x.h a / P.settings.cap := by
  exact LayerProfit.expected_marginal_in_layer_le (preLaw P n) (cap_pos P hr)
    (fun s c => y P x s.1 t c.1 c.2) (fun s c => marginal P x s.1 t s.2 c)
    (fun s c => keep P x s.1 t s.2 c) x.h (preLaw_exchangeable P x t)
    (fun s _ c => (y_nonneg_le_u P x s.1 t c).1)
    (fun s _ b => y_member_sum_le P x hM s.1 t b) (fun _ _ _ => rfl) a j

theorem totalLaw_pruning_loss_le (hM : 0 < M) (hR : 1 ≤ Rprofit) :
    (totalLaw P n).expectation (fun s => LayerProfit.pruningLoss
      (fun c => u P x s.2.1 (P.late.T + s.1.val) c.1 c.2)
      (fun c => y P x s.2.1 (P.late.T + s.1.val) c.1 c.2)) ≤
      ((P.early.L : ℚ) * (n : ℚ)) * P.late.E₁ := by
  let : NeZero P.early.Q := ⟨P.early.Qpos.ne'⟩
  let f (d : Fin P.late.T) (g : GridSamples P n) := LayerProfit.pruningLoss
    (fun c => u P x g (P.late.T + d.val) c.1 c.2) (fun c => y P x g (P.late.T + d.val) c.1 c.2)
  change ((timeLaw P).product ((uniformLaw (GridSamples P n)).product (uniformLaw (LabelSamples P n)))).expectation
    (fun s => f s.1 s.2.1) ≤ _
  rw [FiniteLaw.expectation_product]
  simp_rw [FiniteLaw.expectation_product, FiniteLaw.expectation_const]
  rw [expectation_swap]
  refine (FiniteLaw.expectation_mono _ (g := fun _ => ((P.early.L : ℚ) * (n : ℚ)) * P.late.E₁) ?_).trans_eq
    (FiniteLaw.expectation_const _ _)
  intro g _
  rw [timeLaw_expectation]
  exact average_pruning_loss_le P x hM hR g

theorem totalLaw_discard_le (hr : 2 ≤ r) (hM : 0 < M) (hn : 0 < n) :
    (totalLaw P n).expectation (fun s =>
      (LayerProfit.discardCount (fun c => y P x s.2.1 (P.late.T + s.1.val) c.1 c.2)
        (keep P x s.2.1 (P.late.T + s.1.val) s.2.2) : ℚ)) ≤
      ((P.early.L : ℚ) * (n : ℚ)) * P.early.E₂ := by
  rw [totalLaw, FiniteLaw.expectation_product]
  refine (FiniteLaw.expectation_mono _ (g := fun _ => ((P.early.L : ℚ) * (n : ℚ)) * P.early.E₂) ?_).trans_eq
    (FiniteLaw.expectation_const _ _)
  intro d _
  exact expected_discard_le P x (by omega) hM hn (P.late.T + d.val)

/-- Average profit for the chosen output layer and deterministic time. -/
theorem average_preLaw_profit_le (hr : 2 ≤ r) (hM : 0 < M) (hR : 1 ≤ Rprofit)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < n) (j : Fin P.early.L) :
    (1 - σ) * idealProfit x / Reduction.coefficient r ≤
      ratSum (List.finRange n) (fun a => x.z a *
        (ratSum (List.finRange P.late.T) (fun d =>
          (preLaw P n).expectation (fun s => marginal P x s.1 (P.late.T + d.val) s.2 (a, j))) /
        (P.late.T : ℚ))) := by
  let W := (1 + P.μ) * Rprofit
  have hW : 0 ≤ W := mul_nonneg (by linarith [P.μpos]) (zero_le_one.trans hR)
  let law := totalLaw P n
  let w (s : Fin P.late.T × PreSamples P n) (c : Column n P.early.L) :=
    perturbedState P x s.2.1 c.1 c.2
  let U (s : Fin P.late.T × PreSamples P n) (c : Column n P.early.L) :=
    u P x s.2.1 (P.late.T + s.1.val) c.1 c.2
  let Y (s : Fin P.late.T × PreSamples P n) (c : Column n P.early.L) :=
    y P x s.2.1 (P.late.T + s.1.val) c.1 c.2
  let m (s : Fin P.late.T × PreSamples P n) := marginal P x s.2.1 (P.late.T + s.1.val) s.2.2
  let k (s : Fin P.late.T × PreSamples P n) := keep P x s.2.1 (P.late.T + s.1.val) s.2.2
  have hgrad : (P.early.L : ℚ) * idealProfit x - (P.early.H / (2 * (P.late.T : ℚ))) *
      ((P.early.L : ℚ) * (n : ℚ)) ≤ law.expectation (fun s => LayerProfit.weightedProfit (w s) (U s)) := by
    exact (law.expectation_const _).symm.trans_le (law.expectation_mono (fun s _ =>
      weighted_iterate_progress P x hM hR s.2.1 _ (Nat.le_add_right _ _)))
  have h := LayerProfit.expected_layerProfit_lower law (cap_pos P hr) P.μpos.le hW x.z w U Y m k
    (fun s _ c => ⟨w_nonneg P x s.2.1 c, w_upper P x s.2.1 c, (w_bounds P x s.2.1 c).2⟩)
    (fun s _ c => ⟨(y_nonneg_le_u P x s.2.1 _ c).1, y_upper P x hM s.2.1 _ c,
      (y_nonneg_le_u P x s.2.1 _ c).2⟩)
    (fun _ _ _ => rfl) (totalLaw_exchangeable P x) j (idealProfit x) P.early.H P.late.T
    P.late.E₁ P.early.E₂ hgrad (totalLaw_pruning_loss_le P x hM hR) (totalLaw_discard_le P x hr hM hn)
  have htotal := LayerProfit.profit_lower_of_loss_budget
    (zero_lt_one.trans_le (Reduction.coefficient_ge_one hr))
    (mul_pos (cap_pos P hr) (by linarith [P.μpos])) hσ.le hσ1 (idealProfit_nonneg x hM)
    (Nat.cast_nonneg n) (by exact_mod_cast hM)
    (cardinal_le_mul_idealProfit x hM) (P.late.lossBudget) P.slack.le
  refine htotal.trans (h.trans_eq ?_)
  rw [LayerProfit.expectation_profitInLayer]
  apply ratSum_congr
  intro a _
  have he : law.expectation (fun s => m s (a, j)) =
      ratSum (List.finRange P.late.T) (fun d =>
          (preLaw P n).expectation (fun s => marginal P x s.1 (P.late.T + d.val) s.2 (a, j))) /
        (P.late.T : ℚ) := by
    unfold law totalLaw
    rw [FiniteLaw.expectation_product, timeLaw_expectation]
  rw [he]

end CompactInput

end AlonKimAnalysis.BoundedNumeric
