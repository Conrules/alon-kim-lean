import AlonKim.LocalSelection.Influence
import AlonKim.Scales

/-!
The retained mark families from Definition 3.1 and the deterministic
part of the resampling locality argument in Lemma 5.1.
-/

namespace AlonKim.LocalSelection

variable {A V : Type}

/-- Sum of the marks incident to a vertex. -/
noncomputable def vertexMarks (items : List A) (support : A → List V)
    (marks : A → Nat) (v : V) : Nat :=
  open Classical in (items.map (fun a => if v ∈ support a then marks a else 0)).sum

/-- The retention rule (C2) applied to one realized vector of marks. -/
def RetainedMark (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (a : A) : Prop :=
  0 < marks a ∧ ∀ v ∈ support a, vertexMarks items support marks v ≤ cap

private theorem countWhere_le_sum_of_pos {T : Type} (items : List T)
    (p : T → Prop) (weight : T → Nat)
    (h : ∀ x ∈ items, p x → 0 < weight x) :
    countWhere items p ≤ (items.map weight).sum := by
  classical
  induction items with
  | nil => simp [countWhere]
  | cons x xs ih =>
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [countWhere_cons, List.map_cons, List.sum_cons]
    by_cases hp : p x
    · have hx := h x (List.mem_cons_self ..) hp
      simp [hp]
      omega
    · simp [hp]
      omega

/-- At most cap retained parts contain any given vertex. Each retained
part contributes at least one mark at that vertex. -/
theorem retainedMark_count_at_vertex_le (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (v : V) :
    countWhere items (fun a => RetainedMark items support marks cap a ∧ v ∈ support a) ≤ cap := by
  classical
  by_cases hload : vertexMarks items support marks v ≤ cap
  · apply Nat.le_trans _ hload
    unfold vertexMarks
    apply countWhere_le_sum_of_pos
    intro a _ h
    simp only [if_pos h.2]
    exact h.1.1
  · have hzero : countWhere items (fun a => RetainedMark items support marks cap a ∧ v ∈ support a) ≤
        countWhere items (fun _ => False) :=
      countWhere_mono fun _ _ ⟨ha, hv⟩ => hload (ha.2 v hv)
    have hfalse : countWhere items (fun _ => False) = 0 := by simp [countWhere]
    rw [hfalse] at hzero
    exact Nat.le_trans hzero (Nat.zero_le cap)

/-- The number of retained parts meeting a specified vertex list is
bounded by cap times its length. -/
theorem retainedMark_count_meeting_le (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (target : List V) :
    countWhere items (fun a =>
      RetainedMark items support marks cap a ∧ ∃ v ∈ target, v ∈ support a) ≤ target.length * cap := by
  let through : V → A → Prop := fun v a => RetainedMark items support marks cap a ∧ v ∈ support a
  have hsub : ∀ a ∈ items,
      (RetainedMark items support marks cap a ∧ ∃ v ∈ target, v ∈ support a) →
      ∃ v ∈ target, through v a := by
    rintro a _ ⟨hm, v, hv, hvas⟩
    exact ⟨v, hv, hm, hvas⟩
  calc
    _ ≤ countWhere items (fun a => ∃ v ∈ target, through v a) := countWhere_mono hsub
    _ ≤ (target.map fun v => countWhere items (through v)).sum :=
      countWhere_exists_mem_le items target through
    _ ≤ target.length * cap := by
      have hb (v : V) := retainedMark_count_at_vertex_le items support marks cap v
      clear hsub
      induction target with
      | nil => simp
      | cons v vs ih =>
        simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
          Nat.add_le_add (hb v) ih

/-- The union of the two retained families has at most twice as many
parts incident to the target. -/
theorem retainedMark_union_count_meeting_le (items : List A) (support : A → List V)
    (first second : A → Nat) (cap : Nat) (target : List V) :
    countWhere items (fun a =>
      (RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
      ∃ v ∈ target, v ∈ support a) ≤ 2 * (target.length * cap) := by
  let p : A → Prop := fun a => RetainedMark items support first cap a ∧
    ∃ v ∈ target, v ∈ support a
  let q : A → Prop := fun a => RetainedMark items support second cap a ∧
    ∃ v ∈ target, v ∈ support a
  have heq : (fun a =>
      (RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
      ∃ v ∈ target, v ∈ support a) = (fun a => p a ∨ q a) := by
    funext a
    exact propext or_and_right
  rw [heq]
  have hp : countWhere items p ≤ target.length * cap :=
    retainedMark_count_meeting_le items support first cap target
  have hq : countWhere items q ≤ target.length * cap :=
    retainedMark_count_meeting_le items support second cap target
  calc
    _ ≤ countWhere items p + countWhere items q := countWhere_or_le items p q
    _ ≤ _ := by omega

private theorem vertexMarks_eq_if_change_off_vertex {items : List A} {support : A → List V}
    {first second : A → Nat} {z : A} {v : V}
    (agree : ∀ a, a ≠ z → first a = second a) (hv : v ∉ support z) :
    vertexMarks items support first v = vertexMarks items support second v := by
  classical
  unfold vertexMarks
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases ha : a = z
  · subst a
    simp [hv]
  · simp [agree a ha]

/-- The retained data at a part other than z are unchanged if its
support does not meet the resampled part z. -/
theorem retainedMark_iff_of_disjoint_resample {items : List A} {support : A → List V}
    {first second : A → Nat} {cap : Nat} {z a : A}
    (agree : ∀ b, b ≠ z → first b = second b)
    (ha : a ≠ z) (hdisjoint : ¬ Meets support a z) :
    RetainedMark items support first cap a ↔ RetainedMark items support second cap a := by
  have hsum : ∀ v ∈ support a,
      vertexMarks items support first v = vertexMarks items support second v := by
    intro v hv
    exact vertexMarks_eq_if_change_off_vertex agree (fun hz => hdisjoint ⟨v, hv, hz⟩)
  unfold RetainedMark
  rw [agree a ha]
  exact and_congr Iff.rfl ⟨fun h v hv => hsum v hv ▸ h v hv, fun h v hv => (hsum v hv).symm ▸ h v hv⟩

/-- Parts where either the retained indicator or a retained mark can
change are contained in this initial set. It includes z for possible
changes of latter-stage randomness at z. -/
def RetentionSeed (items : List A) (support : A → List V)
    (first second : A → Nat) (cap : Nat) (z a : A) : Prop :=
  a = z ∨ ((RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
    Meets support a z)

theorem retentionSeed_of_retained_data_change {items : List A} {support : A → List V}
    {first second : A → Nat} {cap : Nat} {z a : A}
    (agree : ∀ b, b ≠ z → first b = second b)
    (hchange :
      ¬ (RetainedMark items support first cap a ↔ RetainedMark items support second cap a) ∨
      ((RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
        first a ≠ second a)) :
    RetentionSeed items support first second cap z a := by
  classical
  by_cases ha : a = z
  · exact Or.inl ha
  · rcases hchange with hstatus | hmark
    · have hm : Meets support a z := by
        by_cases hi : Meets support a z
        · exact hi
        · exact (hstatus (retainedMark_iff_of_disjoint_resample agree ha hi)).elim
      have hr : RetainedMark items support first cap a ∨ RetainedMark items support second cap a := by
        by_cases hf : RetainedMark items support first cap a
        · exact Or.inl hf
        · by_cases hs : RetainedMark items support second cap a
          · exact Or.inr hs
          · exact (hstatus ⟨fun h => (hf h).elim, fun h => (hs h).elim⟩).elim
      exact Or.inr ⟨hr, hm⟩
    · exact (hmark.2 (agree a ha)).elim

/-- The seed bound from the proof of Lemma 5.1. -/
theorem count_retentionSeed_le (items : List A) (support : A → List V)
    (first second : A → Nat) (cap : Nat) (z : A) (hnd : items.Nodup) :
    countWhere items (RetentionSeed items support first second cap z) ≤
      1 + 2 * ((support z).length * cap) := by
  let p : A → Prop := fun a => a = z
  let q : A → Prop := fun a =>
    (RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
      ∃ v ∈ support z, v ∈ support a
  have hsub : ∀ a ∈ items, RetentionSeed items support first second cap z a → p a ∨ q a := by
    intro a _
    rintro (heq | ⟨hr, v, hva, hvz⟩)
    · exact Or.inl heq
    · exact Or.inr ⟨hr, v, hvz, hva⟩
  calc
    _ ≤ countWhere items (fun a => p a ∨ q a) := countWhere_mono hsub
    _ ≤ countWhere items p + countWhere items q := countWhere_or_le items p q
    _ ≤ _ := Nat.add_le_add (countWhere_eq_le_one items hnd z)
      (retainedMark_union_count_meeting_le items support first second cap (support z))

variable {Ω : Type}

private theorem walk_erase_loops {adj : A → A → Prop} {u v : A} {xs : List A}
    (walk : Scales.Walk adj u v xs) :
    ∃ ys, Scales.Walk adj u v ys ∧ ys.Nodup ∧ ys.Sublist xs := by
  classical
  induction walk with
  | single a =>
    exact ⟨[a], .single a, by simp, List.Sublist.refl _⟩
  | @step a b c tail hab _ ih =>
    obtain ⟨ys, hy, hn, hsub⟩ := ih
    by_cases ha : a ∈ ys
    · obtain ⟨zs, hz, hzsub⟩ := hy.dropTo ha
      exact ⟨zs, hz, hzsub.nodup hn, (hzsub.trans hsub).cons _⟩
    · exact ⟨a :: ys, .step hab hy, List.nodup_cons.mpr ⟨ha, hn⟩, hsub.cons_cons _⟩

private theorem walk_tail_enumerated {adj : A → A → Prop} {u v : A} {xs : List A}
    (walk : Scales.Walk adj u v xs) (neighbours : A → List A)
    (hedge : ∀ ⦃a b⦄, adj a b → b ∈ neighbours a) :
    ∃ path, xs = u :: path ∧ path ∈ walks neighbours path.length u ∧
      (path = [] → u = v) ∧ (path ≠ [] → path.getLast? = some v) := by
  induction walk with
  | single a => exact ⟨[], rfl, by simp [walks], fun _ => rfl, by simp⟩
  | @step a b c tail hab _ ih =>
    obtain ⟨path, hp, hem, hlen, hlast⟩ := ih
    subst tail
    refine ⟨b :: path, rfl, ?_, by simp, ?_⟩
    · rw [List.length_cons, walks]
      exact List.mem_flatMap.mpr ⟨b, hedge hab, List.mem_map.mpr ⟨path, hem, rfl⟩⟩
    · intro _
      cases path with
      | nil => simpa using hlen rfl
      | cons x xs =>
        have h := hlast (by simp)
        simpa using h

private theorem walk_targets_active {adj : A → A → Prop} {u v : A}
    {xs : List A} (walk : Scales.Walk adj u v xs)
    {target : A → Prop} (hact : ∀ ⦃a b⦄, adj a b → target b) :
    ∀ path, xs = u :: path → ∀ x ∈ path, target x := by
  induction walk with
  | single a => simp
  | @step a b c tail hab tw ih =>
    obtain ⟨path, hp⟩ : ∃ path, tail = b :: path := by
      cases tw
      · exact ⟨[], rfl⟩
      · exact ⟨_, rfl⟩
    intro path' heq x hx
    have hpath : path' = b :: path := (List.cons.inj heq).2.symm.trans hp
    subst path'
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hact hab
    · exact ih path hp x hx'

/-- A sequence of local states sends a difference only one hop
per round. The initial recorded differences lie at the changed site
or at its neighbours. -/
private theorem walk_of_round_change {adj : A → A → Prop} (different : Nat → A → Prop)
    (resampled : A)
    (hinit : ∀ a, different 0 a → a = resampled ∨ adj a resampled)
    (hstep : ∀ t a, different (t + 1) a →
      different t a ∨ ∃ b, adj a b ∧ different t b)
    {rounds : Nat} {b : A} (hb : different rounds b) :
    ∃ xs, Scales.Walk adj b resampled xs ∧ xs.length ≤ rounds + 2 := by
  induction rounds generalizing b with
  | zero =>
    rcases hinit b hb with rfl | ha
    · exact ⟨[b], .single b, by simp⟩
    · exact ⟨[b, resampled], .step ha (.single _), by simp⟩
  | succ rounds ih =>
    rcases hstep rounds b hb with h | ⟨c, hbc, hc⟩
    · obtain ⟨xs, hw, hl⟩ := ih h
      exact ⟨xs, hw, by omega⟩
    · obtain ⟨xs, hw, hl⟩ := ih hc
      exact ⟨b :: xs, .step hbc hw, by simp; omega⟩

/-- The active-simple-path witness used in the resampling estimate.
The one-hop update hypothesis is the part of (C3) needed here. Only
the resampled site's copied activity can differ from its original
activity. -/
theorem activeSimplePath_of_round_change {adj : A → A → Prop} (neighbours : A → List A)
    (hedge : ∀ ⦃a b⦄, adj a b → b ∈ neighbours a)
    (different : Nat → A → Prop) (resampled : A)
    (hinit : ∀ a, different 0 a → a = resampled ∨ adj a resampled)
    (hstep : ∀ t a, different (t + 1) a →
      different t a ∨ ∃ b, adj a b ∧ different t b)
    (original replacement : A → Ω → Prop) (o : Ω)
    (hact : ∀ ⦃a b⦄, adj a b →
      (b ≠ resampled → original b o) ∧ (b = resampled → original b o ∨ replacement b o))
    {rounds : Nat} {b : A} (hne : b ≠ resampled) (hb : different rounds b) :
    ∃ path ∈ shortWalks neighbours (rounds + 1) b, path.getLast? = some resampled ∧
      ActiveSimplePath original replacement b path o := by
  obtain ⟨xs, hw, hl⟩ := walk_of_round_change different resampled hinit hstep hb
  obtain ⟨ys, wy, hn, hy⟩ := walk_erase_loops hw
  obtain ⟨path, hp, henum, hzero, hlast⟩ := walk_tail_enumerated wy neighbours hedge
  have hnonempty : path ≠ [] := fun he => hne (hzero he)
  have hpos : 0 < path.length := List.length_pos_iff.mpr hnonempty
  have hlen := Nat.le_trans hy.length_le hl
  rw [hp] at hlen hn
  simp only [List.length_cons] at hlen
  have hlength : path.length - 1 + 1 = path.length := by omega
  have hshort : path ∈ shortWalks neighbours (rounds + 1) b := by
    refine List.mem_flatMap.mpr ⟨path.length - 1, List.mem_range.mpr (by omega), ?_⟩
    simpa only [hlength] using henum
  have hfinish := hlast hnonempty
  have hall := walk_targets_active wy hact path hp
  refine ⟨path, hshort, hfinish, (List.nodup_cons.mp hn).2,
    (List.nodup_cons.mp hn).1, resampled, hfinish, ?_, ?_⟩
  · exact fun x hx hne' => (hall x hx).1 hne'
  · exact (hall resampled (List.mem_of_getLast? hfinish)).2 rfl


/-- Lists that cover all sites possibly affected after a bounded
number of one-hop updates. Repeated occurrences may be counted in
the bound. -/
def expandedSites (seeds : List A) (next : A → List A) : Nat → List A
  | 0 => seeds
  | n + 1 => (expandedSites seeds next n).flatMap fun a => a :: next a

private theorem length_flatMap_le_mul {B : Type} {xs : List A} {f : A → List B} {D : Nat}
    (hle : ∀ a ∈ xs, (f a).length ≤ D) :
    (xs.flatMap f).length ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (List.mem_cons_self ..)
    have hx := ih (fun b hb => hle b (List.mem_cons_of_mem _ hb))
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add ha hx

/-- With bounded neighbourhood size, expanding by one hop in each
round gives a uniform bound independent of the number of parts. -/
theorem expandedSites_length_le (seeds : List A) (next : A → List A) (D : Nat)
    (hD : ∀ a, (next a).length ≤ D) (rounds : Nat) :
    (expandedSites seeds next rounds).length ≤ seeds.length * (D + 1) ^ rounds := by
  induction rounds with
  | zero => simp [expandedSites]
  | succ n ih =>
    calc
      _ ≤ (expandedSites seeds next n).length * (D + 1) :=
        length_flatMap_le_mul (f := fun a => a :: next a)
          (fun a _ => Nat.add_le_add_right (hD a) 1)
      _ ≤ (seeds.length * (D + 1) ^ n) * (D + 1) :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A one-hop update cannot spread beyond the expanded sites. -/
theorem count_different_le_of_local_rounds (items seeds : List A) (next : A → List A)
    (hnd : items.Nodup) (D : Nat) (hD : ∀ a, (next a).length ≤ D)
    (different : Nat → A → Prop)
    (hinit : ∀ a, different 0 a → a ∈ seeds)
    (hstep : ∀ t a, different (t + 1) a →
      different t a ∨ ∃ b, a ∈ next b ∧ different t b)
    (rounds : Nat) :
    countWhere items (different rounds) ≤ seeds.length * (D + 1) ^ rounds := by
  classical
  have hcover : ∀ t a, different t a → a ∈ expandedSites seeds next t := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih =>
      intro a ha
      change a ∈ (expandedSites seeds next t).flatMap (fun b => b :: next b)
      rcases hstep t a ha with hb | ⟨b, hab, hb⟩
      · exact List.mem_flatMap.mpr ⟨a, ih a hb, List.mem_cons_self ..⟩
      · exact List.mem_flatMap.mpr ⟨b, ih b hb, List.mem_cons_of_mem _ hab⟩
  unfold countWhere
  exact Nat.le_trans (List.Nodup.length_le_of_subset (List.filter_sublist.nodup hnd)
    (fun a ha => hcover rounds a (of_decide_eq_true (List.mem_filter.mp ha).2)))
    (expandedSites_length_le seeds next D hD rounds)

/-- The size bound for the effect of one resampling on the
original matching, with changes moving through retained parts.
The proof uses the seed and neighbourhood cardinal bounds from
the mark cap. -/
theorem count_different_le_of_retained_rounds (items : List A) (support : A → List V)
    (first second : A → Nat) (cap k : Nat) (z : A)
    (hnd : items.Nodup) (complete : ∀ a, a ∈ items)
    (hrank : ∀ a, (support a).length ≤ k)
    (different : Nat → A → Prop)
    (hinit : ∀ a, different 0 a → RetentionSeed items support first second cap z a)
    (hstep : ∀ t a, different (t + 1) a → different t a ∨ ∃ b,
      (RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
        Meets support a b ∧ different t b)
    (rounds : Nat) :
    countWhere items (different rounds) ≤ (1 + 2 * (k * cap)) * (2 * (k * cap) + 1) ^ rounds := by
  classical
  let seeds := items.filter (fun a => @decide (RetentionSeed items support first second cap z a)
    (Classical.propDecidable _))
  let neighbour : A → A → Prop := fun b a =>
    (RetainedMark items support first cap a ∨ RetainedMark items support second cap a) ∧
      ∃ v ∈ support b, v ∈ support a
  let next : A → List A := fun b =>
    items.filter (fun a => @decide (neighbour b a) (Classical.propDecidable _))
  let D := 2 * (k * cap)
  have hnext (b : A) : (next b).length ≤ D :=
    Nat.le_trans (retainedMark_union_count_meeting_le items support first second cap (support b))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hrank b)))
  have hs : seeds.length ≤ 1 + 2 * (k * cap) :=
    Nat.le_trans (count_retentionSeed_le items support first second cap z hnd)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hrank z))) 1)
  refine Nat.le_trans (count_different_le_of_local_rounds items seeds next hnd D hnext different
    (fun a ha => List.mem_filter.mpr ⟨complete a, decide_eq_true (hinit a ha)⟩) ?_ rounds)
    (Nat.mul_le_mul_right _ hs)
  intro t a ha
  rcases hstep t a ha with hold | ⟨b, hr, ⟨v, hv₁, hv₂⟩, hb⟩
  · exact Or.inl hold
  · exact Or.inr ⟨b, List.mem_filter.mpr
      ⟨complete a, @decide_eq_true (neighbour b a) (Classical.propDecidable _) ⟨hr, v, hv₂, hv₁⟩⟩, hb⟩

/-- A simultaneous old-matching and proposal resampling changes
at most the number of old status changes plus the proposal-only
bound. -/
theorem count_selected_changes_le_of_old_bound {support : A → List V}
    {oldFirst oldSecond first second : A → Prop} {items : List A} {z : A} {K : Nat}
    (hnd : items.Nodup) (hold : IsMatching support oldSecond) (hz : support z ≠ [])
    (agree : ∀ ⦃b : A⦄, b ≠ z → (first b ↔ second b))
    (hbound : countWhere items (fun a => ¬ (oldFirst a ↔ oldSecond a)) ≤ K) :
    countWhere items (fun a =>
      ¬ (Selected support oldFirst first a ↔ Selected support oldSecond second a)) ≤
      K + 2 * (support z).length := by
  classical
  let p : A → Prop := fun a => ¬ (oldFirst a ↔ oldSecond a)
  let q : A → Prop := fun a =>
    ¬ (Selected support oldSecond first a ↔ Selected support oldSecond second a)
  have hsub : ∀ a ∈ items,
      ¬ (Selected support oldFirst first a ↔ Selected support oldSecond second a) → p a ∨ q a := by
    intro a _ hd
    by_cases h₀ : oldFirst a ↔ oldSecond a
    · exact Or.inr (fun h₁ => hd ((selected_iff_of_original_change h₀).trans h₁))
    · exact Or.inl h₀
  calc
    _ ≤ countWhere items (fun a => p a ∨ q a) := countWhere_mono hsub
    _ ≤ countWhere items p + countWhere items q := countWhere_or_le items p q
    _ ≤ _ := Nat.add_le_add hbound (count_proposal_changes_le hnd hold hz agree)

/-- The labelled local data read within a given radius in the
retained conflict graph. Absent vertices have no branches. -/
inductive RadiusView (Part Data : Type) : Type
  | node (localData : Option Data) (branches : List (Part × RadiusView Part Data))

def RadiusView.rootData {Data : Type} : RadiusView A Data → Option Data
  | .node data _ => data

noncomputable def visibleNeighbours {Data : Type} (items : List A) (adj : A → A → Prop)
    (data : A → Option Data) (a : A) : List A :=
  open Classical in items.filter (fun b => decide (adj a b ∧ data b ≠ none))

theorem mem_visibleNeighbours {Data : Type} {items : List A} {adj : A → A → Prop}
    {data : A → Option Data} {a b : A} :
    b ∈ visibleNeighbours items adj data a ↔ b ∈ items ∧ adj a b ∧ data b ≠ none := by
  classical
  simp [visibleNeighbours]

/-- The radius-R read-only view of an input. Each branch follows an
edge of the retained conflict graph, and the labels identify the
same part on different branches. -/
noncomputable def radiusView {Data : Type} (items : List A)
    (adj : A → A → Prop) (data : A → Option Data) : Nat → A → RadiusView A Data
  | 0, a => .node (data a) []
  | radius + 1, a => match data a with
    | none => .node none []
    | some value => .node (some value) ((visibleNeighbours items adj data a).map
        (fun b => (b, radiusView items adj data radius b)))

@[simp] theorem radiusView_rootData {Data : Type} (items : List A) (adj : A → A → Prop)
    (data : A → Option Data) (radius : Nat) (a : A) :
    (radiusView items adj data radius a).rootData = data a := by
  cases radius with
  | zero => rfl
  | succ n => cases h : data a <;> simp [radiusView, h, RadiusView.rootData]

private theorem radiusView_eq_of_absent {Data : Type} (items : List A) (adj : A → A → Prop)
    {first second : A → Option Data} (radius : Nat) {a : A}
    (h₀ : first a = none) (h₁ : second a = none) :
    radiusView items adj first radius a = radiusView items adj second radius a := by
  cases radius <;> simp [radiusView, h₀, h₁]

/-- Comparing two retained views one radius at a time produces
one-hop propagation of changed data. -/
theorem radiusView_ne_imp_ne_at_previous {Data : Type} (items : List A) (adj : A → A → Prop)
    (first second : A → Option Data) (radius : Nat) (a : A)
    (h : radiusView items adj first (radius + 1) a ≠ radiusView items adj second (radius + 1) a) :
    radiusView items adj first radius a ≠ radiusView items adj second radius a ∨
      ∃ b, adj a b ∧ (first b ≠ none ∨ second b ≠ none) ∧
        radiusView items adj first radius b ≠ radiusView items adj second radius b := by
  classical
  by_cases hhere : radiusView items adj first radius a = radiusView items adj second radius a
  · apply Or.inr
    apply Classical.byContradiction
    intro hremote
    have hlocal : ∀ b, adj a b → first b ≠ none ∨ second b ≠ none →
        radiusView items adj first radius b = radiusView items adj second radius b :=
      fun b hb hn => Classical.byContradiction fun hd => hremote ⟨b, hb, hn, hd⟩
    have hdata : ∀ b, adj a b → first b = second b := by
      intro b hb
      by_cases hp : first b ≠ none ∨ second b ≠ none
      · simpa only [radiusView_rootData] using congrArg RadiusView.rootData (hlocal b hb hp)
      · have hn₀ : first b = none := Classical.byContradiction fun h => hp (Or.inl h)
        have hn₁ : second b = none := Classical.byContradiction fun h => hp (Or.inr h)
        exact hn₀.trans hn₁.symm
    have hr : first a = second a := by
      simpa only [radiusView_rootData] using congrArg RadiusView.rootData hhere
    apply h
    cases hroot : first a with
    | none => exact radiusView_eq_of_absent items adj (radius + 1) hroot (hr.symm.trans hroot)
    | some value =>
      have hroot' : second a = some value := hr.symm.trans hroot
      have hneighbours : visibleNeighbours items adj first a = visibleNeighbours items adj second a := by
        unfold visibleNeighbours
        apply List.filter_congr
        intro b _
        by_cases hb : adj a b
        · simp [hb, hdata b hb]
        · simp [hb]
      simp only [radiusView, hroot, hroot']
      apply congrArg (RadiusView.node (some value))
      rw [← hneighbours]
      apply List.map_congr_left
      intro b hb
      have hstatus := mem_visibleNeighbours.mp hb
      rw [hlocal b hstatus.2.1 (Or.inl hstatus.2.2)]
  · exact Or.inl hhere

/-- The cap-based count of local-view changes for a radius-R
computation. Section 3's local data, after the mark cap, enter this
theorem through the payloads of the retained parts. -/
theorem count_radius_view_changes_le {Data : Type} (items : List A) (support : A → List V)
    (firstMarks secondMarks : A → Nat) (cap k : Nat) (z : A)
    (first second : A → Option Data) (radius : Nat)
    (hnd : items.Nodup) (complete : ∀ a, a ∈ items) (hrank : ∀ a, (support a).length ≤ k)
    (hFirst : ∀ a, first a ≠ none → RetainedMark items support firstMarks cap a)
    (hSecond : ∀ a, second a ≠ none → RetainedMark items support secondMarks cap a)
    (hseed : ∀ a, first a ≠ second a → RetentionSeed items support firstMarks secondMarks cap z a) :
    countWhere items (fun a => radiusView items (Meets support) first radius a ≠
      radiusView items (Meets support) second radius a) ≤
      (1 + 2 * (k * cap)) * (2 * (k * cap) + 1) ^ radius := by
  let different : Nat → A → Prop := fun n a =>
    radiusView items (Meets support) first n a ≠ radiusView items (Meets support) second n a
  apply count_different_le_of_retained_rounds items support firstMarks secondMarks cap k z hnd
    complete hrank different ?_ ?_ radius
  · intro a ha
    apply hseed a
    intro he
    exact ha (congrArg (fun data => RadiusView.node data []) he)
  · intro t a ha
    rcases radiusView_ne_imp_ne_at_previous items (Meets support) first second t a ha
        with hb | ⟨b, hab, _, hb⟩
    · exact Or.inl hb
    · have hlive : RetainedMark items support firstMarks cap a ∨
          RetainedMark items support secondMarks cap a := by
        by_cases h₀ : first a = none
        · by_cases h₁ : second a = none
          · exact (ha (radiusView_eq_of_absent items (Meets support) (t + 1) h₀ h₁)).elim
          · exact Or.inr (hSecond a h₁)
        · exact Or.inl (hFirst a h₀)
      exact Or.inr ⟨b, hlive, hab, hb⟩

/-- Payload used by a local kernel after the mark cap. The mark and
the raw auxiliary inputs are available only on retained parts. -/
noncomputable def retainedPayload {Data : Type} (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (raw : A → Data) (a : A) : Option (Nat × Data) :=
  open Classical in if RetainedMark items support marks cap a then some (marks a, raw a) else none

theorem retainedPayload_ne_none_iff {Data : Type} (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (raw : A → Data) (a : A) :
    retainedPayload items support marks cap raw a ≠ none ↔ RetainedMark items support marks cap a := by
  classical
  by_cases hr : RetainedMark items support marks cap a <;> simp [retainedPayload, hr]

theorem retentionSeed_of_payload_change {Data : Type} {items : List A} {support : A → List V}
    {firstMarks secondMarks : A → Nat} {firstRaw secondRaw : A → Data} {cap : Nat} {z a : A}
    (agreeMarks : ∀ b, b ≠ z → firstMarks b = secondMarks b)
    (agreeRaw : ∀ b, b ≠ z → firstRaw b = secondRaw b)
    (hchange : retainedPayload items support firstMarks cap firstRaw a ≠
      retainedPayload items support secondMarks cap secondRaw a) :
    RetentionSeed items support firstMarks secondMarks cap z a := by
  classical
  by_cases heq : a = z
  · exact Or.inl heq
  · apply retentionSeed_of_retained_data_change agreeMarks
    apply Or.inl
    intro h
    apply hchange
    have hmarks := agreeMarks a heq
    have hraw := agreeRaw a heq
    by_cases hr : RetainedMark items support firstMarks cap a
    · simp [retainedPayload, hr, h.mp hr, hmarks, hraw]
    · simp [retainedPayload, hr, mt h.mpr hr]

/-- A change in a retained view exposes an active simple path to the
resampled block. The input payload explicitly models (C2), and all
other blocks keep the same raw input and mark. -/
theorem activeSimplePath_of_retained_view_change {Data : Type}
    (items : List A) (support : A → List V) (neighbours : A → List A)
    (hgraph : ∀ ⦃a b⦄, Meets support a b → b ∈ neighbours a)
    (firstMarks secondMarks : A → Nat) (firstRaw secondRaw : A → Data) (cap : Nat) (z : A)
    (agreeMarks : ∀ b, b ≠ z → firstMarks b = secondMarks b)
    (agreeRaw : ∀ b, b ≠ z → firstRaw b = secondRaw b)
    (original replacement : A → Ω → Prop) (o : Ω)
    (hactive₀ : ∀ a, 0 < firstMarks a → original a o)
    (hactive₁ : 0 < secondMarks z → replacement z o)
    {radius : Nat} {a : A} (hne : a ≠ z)
    (hchange :
      radiusView items (Meets support) (retainedPayload items support firstMarks cap firstRaw) radius a ≠
      radiusView items (Meets support) (retainedPayload items support secondMarks cap secondRaw) radius a) :
    ∃ path ∈ shortWalks neighbours (radius + 1) a, path.getLast? = some z ∧
      ActiveSimplePath original replacement a path o := by
  classical
  let first := retainedPayload items support firstMarks cap firstRaw
  let second := retainedPayload items support secondMarks cap secondRaw
  let eligible : A → Prop := fun b =>
    (b ≠ z → original b o) ∧ (b = z → original b o ∨ replacement b o)
  let adj : A → A → Prop := fun a b => Meets support a b ∧ eligible b
  let different (n : Nat) (b : A) :=
    radiusView items (Meets support) first n b ≠ radiusView items (Meets support) second n b
  have hinitial (b : A) (hb : different 0 b) : b = z ∨ adj b z := by
    have hpayload : first b ≠ second b := fun h => hb (congrArg (fun d => RadiusView.node d []) h)
    by_cases heq : b = z
    · exact Or.inl heq
    · have hseed :=
        retentionSeed_of_payload_change (z := z) agreeMarks agreeRaw hpayload
      rcases hseed with he | ⟨_, hmeet⟩
      · exact (heq he).elim
      · have hmark : firstMarks z ≠ secondMarks z := by
          intro hm
          have all : firstMarks = secondMarks := by
            funext c
            by_cases hc : c = z
            · exact hc ▸ hm
            · exact agreeMarks c hc
          apply hpayload
          simp [first, second, all, retainedPayload, agreeRaw b heq]
        have hact : original z o ∨ replacement z o := by
          by_cases h0 : 0 < firstMarks z
          · exact Or.inl (hactive₀ z h0)
          · exact Or.inr (hactive₁ (by omega))
        exact Or.inr ⟨hmeet, fun h => (h rfl).elim, fun _ => hact⟩
  have hstep (n : Nat) (b : A) (hb : different (n + 1) b) :
      different n b ∨ ∃ c, adj b c ∧ different n c := by
    rcases radiusView_ne_imp_ne_at_previous items (Meets support) first second n b hb
      with hd | ⟨c, hc, hlocal, hdiff⟩
    · exact Or.inl hd
    · have hact : 0 < firstMarks c ∨ 0 < secondMarks c := by
        rcases hlocal with hp | hp
        · exact Or.inl ((retainedPayload_ne_none_iff ..).mp hp).1
        · exact Or.inr ((retainedPayload_ne_none_iff ..).mp hp).1
      refine Or.inr ⟨c, ⟨hc, ?_, ?_⟩, hdiff⟩
      · intro hc'
        rcases hact with hm | hm
        · exact hactive₀ c hm
        · exact hactive₀ c (by rwa [agreeMarks c hc'])
      · intro hc'
        subst c
        exact hact.elim (fun h => Or.inl (hactive₀ _ h)) (fun h => Or.inr (hactive₁ h))
  exact activeSimplePath_of_round_change (adj := adj) neighbours (fun _ _ h => hgraph h.1)
    different z hinitial hstep original replacement o (fun _ _ h => h.2) hne hchange

/-- An original matching decision after reading a retained radius-R
view. The same decision function and deterministic advice are fixed
in both samples. -/
def radiusDecision {Data : Type} (items : List A) (support : A → List V)
    (marks : A → Nat) (cap : Nat) (raw : A → Data) (radius : Nat)
    (decidePart : A → RadiusView A (Nat × Data) → Prop) (a : A) : Prop :=
  decidePart a (radiusView items (Meets support)
    (retainedPayload items support marks cap raw) radius a)

/-- The uniform bound K₁ for the final matching in the model given
by a radius-R original decision and one independent proposal round. -/
theorem count_radius_selected_changes_le {Data : Type}
    (items : List A) (support : A → List V) (cap k : Nat) (z : A)
    (firstMarks secondMarks : A → Nat) (firstRaw secondRaw : A → Data)
    (firstProposal secondProposal : A → Prop) (radius : Nat)
    (decidePart : A → RadiusView A (Nat × Data) → Prop)
    (hnd : items.Nodup) (complete : ∀ a, a ∈ items) (hrank : ∀ a, (support a).length ≤ k)
    (hz : support z ≠ [])
    (agreeMarks : ∀ a, a ≠ z → firstMarks a = secondMarks a)
    (agreeRaw : ∀ a, a ≠ z → firstRaw a = secondRaw a)
    (agreeProposal : ∀ ⦃a⦄, a ≠ z → (firstProposal a ↔ secondProposal a))
    (hold : IsMatching support (radiusDecision items support secondMarks cap secondRaw radius decidePart)) :
    countWhere items (fun a => ¬ (
      Selected support (radiusDecision items support firstMarks cap firstRaw radius decidePart)
        firstProposal a ↔
      Selected support (radiusDecision items support secondMarks cap secondRaw radius decidePart)
        secondProposal a)) ≤ (1 + 2 * (k * cap)) * (2 * (k * cap) + 1) ^ radius + 2 * k := by
  let f := retainedPayload items support firstMarks cap firstRaw
  let g := retainedPayload items support secondMarks cap secondRaw
  let K := (1 + 2 * (k * cap)) * (2 * (k * cap) + 1) ^ radius
  have hFirst (a : A) := (retainedPayload_ne_none_iff items support firstMarks cap firstRaw a).mp
  have hSecond (a : A) := (retainedPayload_ne_none_iff items support secondMarks cap secondRaw a).mp
  have hseed (a : A) (h : f a ≠ g a) := retentionSeed_of_payload_change agreeMarks agreeRaw h
  have hcount : countWhere items (fun a =>
      radiusView items (Meets support) f radius a ≠ radiusView items (Meets support) g radius a) ≤ K :=
    count_radius_view_changes_le items support firstMarks secondMarks cap k z f g radius hnd
      complete hrank hFirst hSecond hseed
  have hbound : countWhere items (fun a => ¬ (
      radiusDecision items support firstMarks cap firstRaw radius decidePart a ↔
      radiusDecision items support secondMarks cap secondRaw radius decidePart a)) ≤ K := by
    refine Nat.le_trans (countWhere_mono ?_) hcount
    intro a _ hd heq
    exact hd ((congrArg (decidePart a) heq).to_iff)
  exact Nat.le_trans (count_selected_changes_le_of_old_bound hnd hold hz agreeProposal hbound)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hrank z)) K)

/-- The active path in Lemma 5.1 for the final matching. If the
original status did not change, the proposal at z can only change
a status at a part meeting z. -/
theorem activeSimplePath_of_radius_selected_change {Data : Type}
    (items : List A) (support : A → List V) (neighbours : A → List A)
    (hgraph : ∀ ⦃a b⦄, Meets support a b → b ∈ neighbours a)
    (cap : Nat) (z : A) (hz : support z ≠ [])
    (firstMarks secondMarks : A → Nat) (firstRaw secondRaw : A → Data)
    (firstProposal secondProposal : A → Prop) (radius : Nat)
    (decidePart : A → RadiusView A (Nat × Data) → Prop)
    (agreeMarks : ∀ a, a ≠ z → firstMarks a = secondMarks a)
    (agreeRaw : ∀ a, a ≠ z → firstRaw a = secondRaw a)
    (agreeProposal : ∀ ⦃a⦄, a ≠ z → (firstProposal a ↔ secondProposal a))
    (original replacement : A → Ω → Prop) (o : Ω)
    (hactive₀ : ∀ a, 0 < firstMarks a → original a o)
    (hactive₁ : 0 < secondMarks z → replacement z o)
    (hproposal₀ : firstProposal z → original z o)
    (hproposal₁ : secondProposal z → replacement z o)
    {a : A} (hne : a ≠ z)
    (hchange : ¬ (
      Selected support (radiusDecision items support firstMarks cap firstRaw radius decidePart)
        firstProposal a ↔
      Selected support (radiusDecision items support secondMarks cap secondRaw radius decidePart)
        secondProposal a)) :
    ∃ path ∈ shortWalks neighbours (radius + 1) a, path.getLast? = some z ∧
      ActiveSimplePath original replacement a path o := by
  classical
  let f := radiusDecision items support firstMarks cap firstRaw radius decidePart
  let g := radiusDecision items support secondMarks cap secondRaw radius decidePart
  by_cases horig : f a ↔ g a
  · have hp : ¬ (Selected support g firstProposal a ↔ Selected support g secondProposal a) :=
      fun h => hchange ((selected_iff_of_original_change horig).trans h)
    have hmeet : Meets support a z :=
      Classical.byContradiction fun hd => hp (selected_iff_of_proposal_change hz agreeProposal hd)
    have hpz : ¬ (firstProposal z ↔ secondProposal z) := by
      intro hall
      have heq : firstProposal = secondProposal := by
        funext b
        apply propext
        by_cases hb : b = z
        · exact hb ▸ hall
        · exact agreeProposal hb
      exact hp (heq ▸ Iff.rfl)
    have hactive : original z o ∨ replacement z o := by
      by_cases h₀ : firstProposal z
      · exact Or.inl (hproposal₀ h₀)
      · by_cases h₁ : secondProposal z
        · exact Or.inr (hproposal₁ h₁)
        · exact (hpz ⟨fun h => (h₀ h).elim, fun h => (h₁ h).elim⟩).elim
    have hmem : [z] ∈ shortWalks neighbours (radius + 1) a := by
      refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
      exact List.mem_flatMap.mpr ⟨z, hgraph hmeet, by simp [walks]⟩
    refine ⟨[z], hmem, by simp, by simp, by simpa using hne, z, by simp, ?_, hactive⟩
    intro b hb hd
    exact (hd (List.mem_singleton.mp hb)).elim
  · have hv : radiusView items (Meets support)
        (retainedPayload items support firstMarks cap firstRaw) radius a ≠
        radiusView items (Meets support)
          (retainedPayload items support secondMarks cap secondRaw) radius a :=
      fun heq => horig ((congrArg (decidePart a) heq).to_iff)
    exact activeSimplePath_of_retained_view_change items support neighbours hgraph firstMarks secondMarks
      firstRaw secondRaw cap z agreeMarks agreeRaw original replacement o hactive₀ hactive₁ hne hv

end AlonKim.LocalSelection
