import AlonKim.Scales

/-! Counting the neighbours of the two dependency graphs in Section 6. -/

namespace AlonKim.Dependencies

variable {Event Input A : Type}

/-- An event has a dependency on another event when they use a common input.
    Deleting the event itself from the resulting list can only lower the count. -/
def related (events : List Event) (inputs : List Input)
    (uses : Event → Input → Bool) (b : Event) : List Event :=
  events.filter (fun c => inputs.any (fun z => uses b z && uses c z))

theorem length_flatMap_le_mul {xs : List A} {f : A → List Event} {L : Nat}
    (h : ∀ a ∈ xs, (f a).length ≤ L) : (xs.flatMap f).length ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * L) L]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- If an event uses at most `D` inputs and each input affects at most `L`
    events, its dependency degree is at most `D * L`. -/
theorem related_length_le (events : List Event) (inputs : List Input)
    (uses : Event → Input → Bool) (b : Event) {D L : Nat}
    (hEvents : events.Nodup)
    (hInputs : (inputs.filter (uses b)).length ≤ D)
    (hEventsPerInput : ∀ z ∈ inputs, (events.filter (fun c => uses c z)).length ≤ L) :
    (related events inputs uses b).length ≤ D * L := by
  let candidates := (inputs.filter (uses b)).flatMap
    (fun z => events.filter (fun c => uses c z))
  have hsub : related events inputs uses b ⊆ candidates := by
    intro c hc
    have hh := List.mem_filter.mp hc
    obtain ⟨z, hz, hzBoth⟩ := List.any_eq_true.mp hh.2
    have hBoth : uses b z = true ∧ uses c z = true := by simpa using hzBoth
    exact List.mem_flatMap.mpr
      ⟨z, List.mem_filter.mpr ⟨hz, hBoth.1⟩, List.mem_filter.mpr ⟨hh.1, hBoth.2⟩⟩
  have hnodup : (related events inputs uses b).Nodup := List.filter_sublist.nodup hEvents
  have hlength := length_flatMap_le_mul (xs := inputs.filter (uses b))
    (fun z hz => hEventsPerInput z (List.mem_filter.mp hz).1)
  exact Nat.le_trans (hnodup.length_le_of_subset hsub)
    (Nat.le_trans hlength (Nat.mul_le_mul_right L hInputs))

/-- Give the degree and unordered-codegree tags potentially affected by a
    single edge assignment. The orientation of an unordered pair is the
    order of its two members in the input list. -/
def affectedTags (s : Nat) (parts : List A) : List (Fin s × Sum A (A × A)) :=
  (List.finRange s).flatMap (fun j =>
    (parts.map (fun a => (j, Sum.inl a))) ++
      (Scales.vertexPairs parts).map (fun pair => (j, Sum.inr pair)))

private theorem pairCount_mono {a b : Nat} (hab : a ≤ b) :
    Scales.pairCount a ≤ Scales.pairCount b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_add_left (Scales.pairCount _) _)

theorem affectedTags_length_le (s : Nat) (parts : List A) (k : Nat)
    (hParts : parts.length ≤ k) :
    (affectedTags s parts).length ≤ s * (k + Scales.pairCount k) := by
  unfold affectedTags
  have h := length_flatMap_le_mul
    (xs := List.finRange s)
    (f := fun j => (parts.map (fun a => (j, Sum.inl a))) ++
      (Scales.vertexPairs parts).map (fun pair => (j, Sum.inr pair)))
    (L := k + Scales.pairCount k)
    (fun _ _ => by simp only [List.length_append, List.length_map, Scales.length_vertexPairs]
                   exact Nat.add_le_add hParts (pairCount_mono hParts))
  simpa using h

end AlonKim.Dependencies
