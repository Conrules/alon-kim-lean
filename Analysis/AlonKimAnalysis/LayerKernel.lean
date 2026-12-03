import AlonKim.LayerMatrix
import AlonKim.PruningLoss
import AlonKim.RadiusMaterialization
import AlonKimAnalysis.PeelingKernel

/-! A local presentation of the layered projected gradient and pruning
procedure. The same formulas are used for changing retained families and
for the fixed incidence matrices in the numerical proof. -/

noncomputable section

open BigOperators

namespace AlonKimAnalysis.LayerKernel

open AlonKim
open AlonKim.LocalSelection
open AlonKim.SamplingLocalReads (Near)

variable {A V : Type} [DecidableEq A] [DecidableEq V] {L : ℕ}

abbrev State (A : Type) (L : ℕ) := A → Fin L → ℚ
abbrev Row (A V : Type) (L : ℕ) := Sum (V × Fin L) A

def incident (support : A → List V) (F : List A) (v : V) : List A :=
  F.filter (fun a => decide (v ∈ support a))

def rowLoad (support : A → List V) (F : List A) (u : State A L) : Row A V L → ℚ
  | .inl (v, j) => ratSum (incident support F v) (fun a => u a j)
  | .inr a => ratSum (List.finRange L) (u a)

def rowCap (h : A → ℚ) : Row A V L → ℚ
  | .inl _ => 1
  | .inr a => (L : ℚ) * h a

def attachedRows (support : A → List V) (a : A) (j : Fin L) : List (Row A V L) :=
  (support a).map (fun v => Sum.inl (v, j)) ++ [Sum.inr a]

def residual (support : A → List V) (F : List A) (h : A → ℚ)
    (w u : State A L) (Λ : ℚ) (a : A) (j : Fin L) : ℚ :=
  w a j - Λ * ratSum (attachedRows support a j)
    (fun i => IncidenceMatrix.pos (rowLoad support F u i - rowCap h i))

def scaleFactor (support : A → List V) (F : List A) (h : A → ℚ)
    (u : State A L) (a : A) (j : Fin L) : ℚ :=
  ((attachedRows support a j).map (fun i => rowLoad support F u i / rowCap h i)).foldr max 1

/-- Absent labels have zero state. For a retained label, each iteration
uses state on its incident vertex rows and on its own member row. -/
def iterate (support : A → List V) (F : List A) (h : A → ℚ)
    (w : State A L) (Λ H : ℚ) : ℕ → State A L
  | 0 => fun _ _ => 0
  | t + 1 => fun a j =>
      if a ∈ F then
        let u := iterate support F h w Λ H t
        IncidenceMatrix.clamp (u a j + residual support F h w u Λ a j / H)
      else 0

def pruned (support : A → List V) (F : List A) (h : A → ℚ)
    (w u : State A L) (Λ β τ : ℚ) (a : A) (j : Fin L) : ℚ :=
  let g := residual support F h w u Λ a j
  if a ∈ F then
    if u a j < β ∨ 3 / 2 < u a j ∨ g < -τ ∨ τ < g then 0
    else (u a j) / scaleFactor support F h u a j
  else 0

private theorem foldr_max_perm {x y : List ℚ} (h : x.Perm y) :
    x.foldr max 1 = y.foldr max 1 := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b t => simp only [List.foldr_cons, max_left_comm]
  | trans _ _ hl hr => exact hl.trans hr

section MatrixAlignment

variable {n : ℕ} (H₀ : MultiHypergraph n V)

open AlonKim.LayerMatrix (columns rows rowAt columnAt matrix rhs)

def indexState (u : State (Fin n) L) : Fin (columns n L).length → ℚ :=
  fun i => u (columnAt i).1 (columnAt i).2

theorem rowLoad_eq_apply (u : State (Fin n) L) (i : Fin (rows H₀ L).length) :
    IncidenceMatrix.apply (matrix H₀ L) (indexState u) i =
      rowLoad H₀.vertices (List.finRange n) u (rowAt H₀ i) := by
  have h := Rational.sum_perm (LayerMatrix.mapped_nonzeroColumns H₀ L i) (fun c => u c.1 c.2)
  rw [List.map_map] at h
  rw [IncidenceMatrix.apply]
  change ((IncidenceMatrix.nonzeroColumns (matrix H₀ L) i).map
      ((fun c => u c.1 c.2) ∘ columnAt)).sum = _
  rw [h]
  cases hrow : rowAt H₀ i with
  | inl p =>
    obtain ⟨v, j⟩ := p
    simp [rowLoad, LayerMatrix.rowColumns, LayerMatrix.incidentEdges, incident, ratSum, Function.comp_def]
  | inr a =>
    simp [rowLoad, LayerMatrix.rowColumns, ratSum, Function.comp_def]

theorem rowCap_eq_rhs (h : Fin n → ℚ) (i : Fin (rows H₀ L).length) :
    rhs H₀ L h i = rowCap h (rowAt H₀ i) := by
  cases hrow : rowAt H₀ i <;> simp [rhs, rowCap, hrow]

theorem residual_eq_gradient (h : Fin n → ℚ) (w u : State (Fin n) L) (Λ : ℚ)
    (j : Fin (columns n L).length) :
    IncidenceMatrix.gradient (matrix H₀ L) (rhs H₀ L h) (indexState w) Λ (indexState u) j =
      residual H₀.vertices (List.finRange n) h w u Λ (columnAt j).1 (columnAt j).2 := by
  let p (i : Row (Fin n) V L) :=
    IncidenceMatrix.pos (rowLoad H₀.vertices (List.finRange n) u i - rowCap h i)
  have he : IncidenceMatrix.excess (matrix H₀ L) (rhs H₀ L h) (indexState u) =
      fun i => p (rowAt H₀ i) := by
    funext i
    rw [IncidenceMatrix.excess, rowLoad_eq_apply, rowCap_eq_rhs]
  have hp := Rational.sum_perm (LayerMatrix.mapped_nonzeroRows H₀ L j) p
  rw [List.map_map] at hp
  unfold IncidenceMatrix.gradient IncidenceMatrix.transposeApply residual ratSum
  rw [he]
  change _ - Λ * (((IncidenceMatrix.nonzeroRows (matrix H₀ L) j).map (p ∘ rowAt H₀)).sum) =
    _ - Λ * ((LayerMatrix.columnRows H₀ (columnAt j)).map p).sum
  rw [hp]
  rfl

theorem scaleFactor_eq_factor (h : Fin n → ℚ) (u : State (Fin n) L)
    (j : Fin (columns n L).length) :
    FeasibleScaling.factor (matrix H₀ L) (rhs H₀ L h) (indexState u) j =
      scaleFactor H₀.vertices (List.finRange n) h u (columnAt j).1 (columnAt j).2 := by
  let ratio (i : Row (Fin n) V L) := rowLoad H₀.vertices (List.finRange n) u i / rowCap h i
  have he : FeasibleScaling.ratio (matrix H₀ L) (rhs H₀ L h) (indexState u) =
      fun i => ratio (rowAt H₀ i) := by
    funext i
    rw [FeasibleScaling.ratio, rowLoad_eq_apply, rowCap_eq_rhs]
  have hf :
      FeasibleScaling.factor (matrix H₀ L) (rhs H₀ L h) (indexState u) j =
      ((IncidenceMatrix.nonzeroRows (matrix H₀ L) j).map
        (FeasibleScaling.ratio (matrix H₀ L) (rhs H₀ L h) (indexState u))).foldr max 1 := by
    unfold FeasibleScaling.factor
    generalize ((IncidenceMatrix.nonzeroRows (matrix H₀ L) j).map
      (FeasibleScaling.ratio (matrix H₀ L) (rhs H₀ L h) (indexState u))) = l
    induction l with
    | nil => rfl
    | cons z l ih =>
      change max z _ = max z _
      rw [ih]
  rw [hf, he]
  have hp := (LayerMatrix.mapped_nonzeroRows H₀ L j).map ratio
  rw [List.map_map] at hp
  exact foldr_max_perm hp

theorem iterate_eq_indexState (h : Fin n → ℚ) (w : State (Fin n) L) (Λ H : ℚ) (t : ℕ) :
    IncidenceMatrix.iterate (matrix H₀ L) (rhs H₀ L h) (indexState w) Λ H t =
      indexState (iterate H₀.vertices (List.finRange n) h w Λ H t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    unfold IncidenceMatrix.iterate IncidenceMatrix.step
    rw [ih]
    dsimp only
    rw [residual_eq_gradient]
    simp only [indexState, iterate, List.mem_finRange, if_true]

theorem pruned_eq_indexState (h : Fin n → ℚ) (w u : State (Fin n) L) (Λ β τ : ℚ) :
    PruningLoss.pruned (matrix H₀ L) (rhs H₀ L h) (indexState u)
      (IncidenceMatrix.gradient (matrix H₀ L) (rhs H₀ L h) (indexState w) Λ (indexState u)) β τ =
      indexState (pruned H₀.vertices (List.finRange n) h w u Λ β τ) := by
  funext j
  unfold PruningLoss.pruned FeasibleScaling.scaled
  rw [residual_eq_gradient, scaleFactor_eq_factor]
  simp only [indexState, pruned, List.mem_finRange, if_true]
  rfl

end MatrixAlignment

open AlonKim.Peeling (conflict intersects_iff)

omit [DecidableEq A] in
private theorem walk_join {adj : A → A → Prop} {a b c : A} {xs ys : List A}
    (hx : Scales.Walk adj a b xs) (hy : Scales.Walk adj b c ys) :
    ∃ zs, Scales.Walk adj a c zs ∧ zs.length + 1 = xs.length + ys.length := by
  induction hx with
  | single _ => exact ⟨ys, hy, by simp [Nat.add_comm]⟩
  | step hab _ ih =>
    obtain ⟨zs, hz, hlen⟩ := ih hy
    exact ⟨_ :: zs, .step hab hz, by simp only [List.length_cons]; omega⟩

omit [DecidableEq A] in
theorem near_add {adj : A → A → Prop} {a b c : A} {s t : ℕ}
    (hab : Near adj s a b) (hbc : Near adj t b c) : Near adj (s + t) a c := by
  obtain ⟨xs, hx, hlen⟩ := hab
  obtain ⟨ys, hy, hylen⟩ := hbc
  obtain ⟨zs, hz, hzs⟩ := walk_join hx hy
  exact ⟨zs, hz, by omega⟩

omit [DecidableEq A] in
theorem rowData_eq_of_near (support : A → List V) (present : A → Prop)
    {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    {h h' : A → ℚ} {u u' : State A L} (a : A) (j : Fin L)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) 1 a b →
      (b ∈ F ↔ b ∈ F') ∧ h b = h' b ∧ u b = u' b) :
    ∀ row ∈ attachedRows support a j,
      rowLoad support F u row = rowLoad support F' u' row ∧ rowCap h row = rowCap h' row := by
  let adj (x y : A) := conflict support x y ∧ present y
  intro row hrow
  rcases List.mem_append.mp hrow with hrow | hrow
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
    let G := incident support F v
    let G' := incident support F' v
    have memG (b : A) : b ∈ G ↔ b ∈ F ∧ v ∈ support b := by
      simp [G, incident]
    have memG' (b : A) : b ∈ G' ↔ b ∈ F' ∧ v ∈ support b := by
      simp [G', incident]
    have hread (b : A) (hbv : v ∈ support b) (hb : present b) :
        (b ∈ F ↔ b ∈ F') ∧ h b = h' b ∧ u b = u' b :=
      agree b ((Near.self adj 0 b).prepend ⟨intersects_iff.mpr ⟨v, hv, hbv⟩, hb⟩)
    have hperm : G.Perm G' := by
      apply (List.perm_ext_iff_of_nodup (hF.filter _) (hF'.filter _)).mpr
      intro b
      change b ∈ G ↔ b ∈ G'
      rw [memG, memG']
      constructor
      · rintro ⟨hb, hbv⟩
        exact ⟨(hread b hbv (hp b hb)).1.mp hb, hbv⟩
      · rintro ⟨hb, hbv⟩
        exact ⟨(hread b hbv (hp' b hb)).1.mpr hb, hbv⟩
    refine ⟨?_, rfl⟩
    change ratSum G (fun b => u b j) = ratSum G' (fun b => u' b j)
    calc
      _ = ratSum G (fun b => u' b j) := by
        apply ratSum_congr
        intro b hb
        obtain ⟨hbF, hbv⟩ := (memG b).mp hb
        rw [(hread b hbv (hp b hbF)).2.2]
      _ = _ := Rational.sum_perm hperm (fun b => u' b j)
  · rw [List.mem_singleton.mp hrow]
    have ha := agree a (Near.self adj 1 a)
    exact ⟨by simp only [rowLoad, ha.2.2], by simp only [rowCap, ha.2.1]⟩

theorem iterate_congr_of_near (support : A → List V) (present : A → Prop)
    {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    {h h' : A → ℚ} {w w' : State A L} (Λ H : ℚ) (t : ℕ) (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) t a b →
      (b ∈ F ↔ b ∈ F') ∧ h b = h' b ∧ w b = w' b) :
    iterate support F h w Λ H t a = iterate support F' h' w' Λ H t a := by
  let adj (x y : A) := conflict support x y ∧ present y
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    let u := iterate support F h w Λ H t
    let u' := iterate support F' h' w' Λ H t
    have hu (b : A) (hb : Near adj 1 a b) : u b = u' b := by
      refine ih b (fun c hc => agree c ?_)
      simpa only [Nat.add_comm 1 t] using near_add hb hc
    have hread (b : A) (hb : Near adj 1 a b) :=
      agree b (hb.mono (by omega : 1 ≤ t + 1))
    have ha := hread a (Near.self adj 1 a)
    have hau := hu a (Near.self adj 1 a)
    funext j
    by_cases ham : a ∈ F
    · have hampa := ha.1.mp ham
      have hrow := rowData_eq_of_near support present (u := u) (u' := u') hF hF' hp hp' a j
        (fun b hb => ⟨(hread b hb).1, (hread b hb).2.1, hu b hb⟩)
      have hres : residual support F h w u Λ a j = residual support F' h' w' u' Λ a j := by
        unfold residual
        rw [ha.2.2]
        congr 2
        apply ratSum_congr
        intro i hi
        rw [(hrow i hi).1, (hrow i hi).2]
      simp only [iterate, if_pos ham, if_pos hampa]
      change IncidenceMatrix.clamp (u a j + residual support F h w u Λ a j / H) =
        IncidenceMatrix.clamp (u' a j + residual support F' h' w' u' Λ a j / H)
      rw [hau, hres]
    · simp only [iterate, if_neg ham, if_neg (fun ha' => ham (ha.1.mpr ha'))]

/-- The state after (t) steps and its final scaling/stationarity test
read original member data only within radius (t+1). -/
theorem pruned_iterate_congr_of_near (support : A → List V) (present : A → Prop)
    {F F' : List A} (hF : F.Nodup) (hF' : F'.Nodup)
    (hp : ∀ b ∈ F, present b) (hp' : ∀ b ∈ F', present b)
    {h h' : A → ℚ} {w w' : State A L} (Λ H β τ : ℚ) (t : ℕ) (a : A)
    (agree : ∀ b, Near (fun x y => conflict support x y ∧ present y) (t + 1) a b →
      (b ∈ F ↔ b ∈ F') ∧ h b = h' b ∧ w b = w' b) :
    (fun j => pruned support F h w (iterate support F h w Λ H t) Λ β τ a j) =
    (fun j => pruned support F' h' w' (iterate support F' h' w' Λ H t) Λ β τ a j) := by
  let adj (x y : A) := conflict support x y ∧ present y
  let u := iterate support F h w Λ H t
  let u' := iterate support F' h' w' Λ H t
  have hu (b : A) (hb : Near adj 1 a b) : u b = u' b := by
    apply iterate_congr_of_near support present hF hF' hp hp' Λ H t b
    intro c hc
    exact agree c (by simpa only [Nat.add_comm 1 t] using near_add hb hc)
  have hread (b : A) (hb : Near adj 1 a b) :=
    agree b (hb.mono (by omega : 1 ≤ t + 1))
  have ha := hread a (Near.self adj 1 a)
  have hau := hu a (Near.self adj 1 a)
  funext j
  have hrow := rowData_eq_of_near support present (u := u) (u' := u') hF hF' hp hp' a j
    (fun b hb => ⟨(hread b hb).1, (hread b hb).2.1, hu b hb⟩)
  have hres : residual support F h w u Λ a j = residual support F' h' w' u' Λ a j := by
    unfold residual
    rw [ha.2.2]
    congr 2
    apply ratSum_congr
    intro i hi
    rw [(hrow i hi).1, (hrow i hi).2]
  have hscale : scaleFactor support F h u a j = scaleFactor support F' h' u' a j := by
    unfold scaleFactor
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [(hrow i hi).1, (hrow i hi).2]
  change pruned support F h w u Λ β τ a j = pruned support F' h' w' u' Λ β τ a j
  simp only [pruned, ha.1, hau, hres, hscale]

section Layers

def reindexLayer (e : Equiv.Perm (Fin L)) (u : State A L) : State A L :=
  fun a j => u a (e j)

def reindexRow (e : Equiv.Perm (Fin L)) : Row A V L → Row A V L
  | .inl (v, j) => .inl (v, e j)
  | .inr a => .inr a

omit [DecidableEq A] in
private theorem finRange_perm_reindex (e : Equiv.Perm (Fin L)) :
    ((List.finRange L).map e).Perm (List.finRange L) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).map e.injective)
    (List.nodup_finRange L)).mpr
  intro j
  simp [e.surjective j]

omit [DecidableEq A] in
theorem rowLoad_reindexLayer (support : A → List V) (F : List A)
    (e : Equiv.Perm (Fin L)) (u : State A L) (i : Row A V L) :
    rowLoad support F (reindexLayer e u) i = rowLoad support F u (reindexRow e i) := by
  cases i with
  | inl p => obtain ⟨v, j⟩ := p; rfl
  | inr a =>
    have h := Rational.sum_perm (finRange_perm_reindex e) (u a)
    rw [List.map_map] at h
    exact h

omit [DecidableEq A] [DecidableEq V] in
theorem rowCap_reindexRow (h : A → ℚ) (e : Equiv.Perm (Fin L)) (i : Row A V L) :
    rowCap h (reindexRow e i) = rowCap h i := by
  cases i with
  | inl p => obtain ⟨v, j⟩ := p; rfl
  | inr a => rfl

omit [DecidableEq A] [DecidableEq V] in
theorem attachedRows_reindexRow (support : A → List V) (e : Equiv.Perm (Fin L))
    (a : A) (j : Fin L) :
    (attachedRows support a j).map (reindexRow e) = attachedRows support a (e j) := by
  simp [attachedRows, reindexRow, List.map_map, Function.comp_def]

omit [DecidableEq A] in
theorem residual_reindexLayer (support : A → List V) (F : List A) (h : A → ℚ)
    (e : Equiv.Perm (Fin L)) (u w : State A L) (Λ : ℚ) (a : A) (j : Fin L) :
    residual support F h (reindexLayer e w) (reindexLayer e u) Λ a j =
      residual support F h w u Λ a (e j) := by
  unfold residual
  rw [← attachedRows_reindexRow support e a j]
  unfold ratSum
  rw [List.map_map]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, rowLoad_reindexLayer, rowCap_reindexRow]

omit [DecidableEq A] in
theorem scaleFactor_reindexLayer (support : A → List V) (F : List A) (h : A → ℚ)
    (e : Equiv.Perm (Fin L)) (u : State A L) (a : A) (j : Fin L) :
    scaleFactor support F h (reindexLayer e u) a j = scaleFactor support F h u a (e j) := by
  unfold scaleFactor
  rw [← attachedRows_reindexRow support e a j, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, rowLoad_reindexLayer, rowCap_reindexRow]

theorem iterate_reindexLayer (support : A → List V) (F : List A) (h : A → ℚ)
    (e : Equiv.Perm (Fin L)) (w : State A L) (Λ H : ℚ) (t : ℕ) :
    iterate support F h (reindexLayer e w) Λ H t = reindexLayer e (iterate support F h w Λ H t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext a j
    by_cases ha : a ∈ F
    · simp only [iterate, if_pos ha, ih, reindexLayer, residual_reindexLayer]
    · simp only [iterate, if_neg ha, reindexLayer]

theorem pruned_reindexLayer (support : A → List V) (F : List A) (h : A → ℚ)
    (e : Equiv.Perm (Fin L)) (u w : State A L) (Λ β τ : ℚ) (a : A) (j : Fin L) :
    pruned support F h (reindexLayer e w) (reindexLayer e u) Λ β τ a j =
      pruned support F h w u Λ β τ a (e j) := by
  simp only [pruned, residual_reindexLayer, scaleFactor_reindexLayer, reindexLayer]

end Layers

section Relabel

variable {B : Type} [DecidableEq B]

def embedRow (e : B ↪ A) : Row B V L → Row A V L
  | .inl vj => .inl vj
  | .inr b => .inr (e b)

omit [DecidableEq A] [DecidableEq B] in
theorem rowLoad_embedding (e : B ↪ A) (support : A → List V) (F : List B)
    (u : State A L) (i : Row B V L) :
    rowLoad support (F.map e) u (embedRow e i) = rowLoad (support ∘ e) F (u ∘ e) i := by
  cases i with
  | inl p =>
    obtain ⟨v, j⟩ := p
    simp [embedRow, rowLoad, incident, List.filter_map, ratSum_map, Function.comp_def]
  | inr b => rfl

omit [DecidableEq A] [DecidableEq V] [DecidableEq B] in
theorem rowCap_embedding (e : B ↪ A) (h : A → ℚ) (i : Row B V L) :
    rowCap h (embedRow e i) = rowCap (h ∘ e) i := by
  cases i <;> rfl

omit [DecidableEq A] [DecidableEq V] [DecidableEq B] in
theorem attachedRows_embedding (e : B ↪ A) (support : A → List V) (b : B) (j : Fin L) :
    attachedRows support (e b) j = (attachedRows (support ∘ e) b j).map (embedRow e) := by
  simp [attachedRows, embedRow, List.map_map, Function.comp_def]

omit [DecidableEq A] [DecidableEq B] in
theorem residual_embedding (e : B ↪ A) (support : A → List V) (F : List B) (h : A → ℚ)
    (w u : State A L) (Λ : ℚ) (b : B) (j : Fin L) :
    residual support (F.map e) h w u Λ (e b) j =
      residual (support ∘ e) F (h ∘ e) (w ∘ e) (u ∘ e) Λ b j := by
  unfold residual
  rw [attachedRows_embedding e support b j, ratSum_map]
  congr 2
  apply ratSum_congr
  intro i _
  simp only [Function.comp_apply, rowLoad_embedding, rowCap_embedding]

omit [DecidableEq A] [DecidableEq B] in
theorem scaleFactor_embedding (e : B ↪ A) (support : A → List V) (F : List B) (h : A → ℚ)
    (u : State A L) (b : B) (j : Fin L) :
    scaleFactor support (F.map e) h u (e b) j =
      scaleFactor (support ∘ e) F (h ∘ e) (u ∘ e) b j := by
  unfold scaleFactor
  rw [attachedRows_embedding e support b j, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, rowLoad_embedding, rowCap_embedding]

omit [DecidableEq A] [DecidableEq B] in
private theorem embedding_mem_map (e : B ↪ A) (F : List B) (b : B) :
    e b ∈ F.map e ↔ b ∈ F := by
  constructor
  · rintro h
    obtain ⟨b', hm, he⟩ := List.mem_map.mp h
    exact (e.injective he) ▸ hm
  · exact List.mem_map_of_mem

theorem iterate_embedding (e : B ↪ A) (support : A → List V) (F : List B)
    (h : A → ℚ) (w : State A L) (Λ H : ℚ) (t : ℕ) :
    iterate support (F.map e) h w Λ H t ∘ e =
      iterate (support ∘ e) F (h ∘ e) (w ∘ e) Λ H t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext b j
    by_cases hb : b ∈ F
    · simp only [Function.comp_apply, iterate, if_pos hb,
        if_pos ((embedding_mem_map e F b).mpr hb), residual_embedding]
      have hval : iterate support (F.map e) h w Λ H t (e b) j =
          iterate (support ∘ e) F (h ∘ e) (w ∘ e) Λ H t b j :=
        congrFun (congrFun ih b) j
      rw [ih, hval]
    · simp only [Function.comp_apply, iterate, if_neg hb,
        if_neg (fun h => hb ((embedding_mem_map e F b).mp h))]

theorem pruned_embedding (e : B ↪ A) (support : A → List V) (F : List B)
    (h : A → ℚ) (w u : State A L) (Λ β τ : ℚ) (b : B) (j : Fin L) :
    pruned support (F.map e) h w u Λ β τ (e b) j =
      pruned (support ∘ e) F (h ∘ e) (w ∘ e) (u ∘ e) Λ β τ b j := by
  simp only [pruned, (embedding_mem_map e F b), residual_embedding, scaleFactor_embedding,
    Function.comp_apply]

end Relabel

end AlonKimAnalysis.LayerKernel
