import Lean

/-! Finite labelled multihypergraphs, as used in Sections 1 and 2. -/

namespace AlonKim

/-- Labels in `Fin n` identify edge occurrences. Distinct labels may have the
same vertex set. The order of vertices in a list carries no incidence data. -/
structure MultiHypergraph (n : Nat) (V : Type) where
  vertices : Fin n → List V
  nodup : ∀ e, (vertices e).Nodup
  nonempty : ∀ e, vertices e ≠ []

namespace MultiHypergraph

variable {n : Nat} {V : Type}

/-- Two edge occurrences share a vertex. -/
def Intersects (H : MultiHypergraph n V) (e f : Fin n) : Prop :=
  ∃ v, v ∈ H.vertices e ∧ v ∈ H.vertices f

def Proper (H : MultiHypergraph n V) {C : Type} (color : Fin n → C) : Prop :=
  ∀ ⦃e f⦄, e ≠ f → H.Intersects e f → color e ≠ color f

/-- A colouring into this palette uses at most `q` colours. -/
def Colorable (H : MultiHypergraph n V) (q : Nat) : Prop :=
  ∃ color : Fin n → Fin q, H.Proper color

def RankLE (H : MultiHypergraph n V) (k : Nat) : Prop :=
  ∀ e, (H.vertices e).length ≤ k

def Uniform (H : MultiHypergraph n V) (k : Nat) : Prop :=
  ∀ e, (H.vertices e).length = k

theorem Uniform.rankLE {H : MultiHypergraph n V} {k : Nat} (h : H.Uniform k) :
    H.RankLE k :=
  fun e => Nat.le_of_eq (h e)

variable [DecidableEq V]

def Simple (H : MultiHypergraph n V) (r : Nat) : Prop :=
  ∀ ⦃e f⦄, e ≠ f →
    ((H.vertices e).filter (fun v => decide (v ∈ H.vertices f))).length ≤ r

def degree (H : MultiHypergraph n V) (v : V) : Nat :=
  (List.finRange n).countP (fun e => decide (v ∈ H.vertices e))

def codegree (H : MultiHypergraph n V) (u v : V) : Nat :=
  (List.finRange n).countP (fun e => decide (u ∈ H.vertices e ∧ v ∈ H.vertices e))

/-- The manuscript only uses maximum degree through upper bounds. -/
def DegreeLE (H : MultiHypergraph n V) (D : Nat) : Prop :=
  ∀ v, H.degree v ≤ D

/-- Upper bound on the maximum over distinct pairs. -/
def CodegreeLE (H : MultiHypergraph n V) (D : Nat) : Prop :=
  ∀ ⦃u v⦄, u ≠ v → H.codegree u v ≤ D

theorem codegree_comm (H : MultiHypergraph n V) (u v : V) :
    H.codegree u v = H.codegree v u := by
  unfold codegree
  apply List.countP_congr
  intro e _
  simp [and_comm]

theorem codegree_le_degree (H : MultiHypergraph n V) (u v : V) :
    H.codegree u v ≤ H.degree v := by
  unfold codegree degree
  apply List.countP_mono_left
  intro e _ he
  simpa using (of_decide_eq_true he).2

/-- A shared list of distinct vertices is bounded by the size of the intersection. -/
theorem Simple.common_length_le {H : MultiHypergraph n V} {r : Nat}
    (h : H.Simple r) {e f : Fin n} (hef : e ≠ f)
    {U : List V} (hU : U.Nodup)
    (he : ∀ v ∈ U, v ∈ H.vertices e) (hf : ∀ v ∈ U, v ∈ H.vertices f) :
    U.length ≤ r := by
  have hsub : ∀ v ∈ U, v ∈ (H.vertices e).filter (fun w => decide (w ∈ H.vertices f)) := by
    intro v hv
    simp [he v hv, hf v hv]
  exact Nat.le_trans (List.Nodup.length_le_of_subset hU hsub) (h hef)

end MultiHypergraph
end AlonKim
