import AlonKim.FiniteList
import AlonKim.Rational

namespace AlonKim.Peeling

/-! The deterministic parallel removal argument in Section 3.2. -/

section

variable {A V : Type} [DecidableEq A] [DecidableEq V]

def intersects (support : A → List V) (a b : A) : Bool :=
  (support a).any (fun v => decide (v ∈ support b))

omit [DecidableEq A] in
theorem intersects_iff {support : A → List V} {a b : A} :
    intersects support a b = true ↔ ∃ v ∈ support a, v ∈ support b := by
  simp [intersects, List.any_eq_true]

def degree (support : A → List V) (F : List A) (v : V) : Nat :=
  F.countP (fun a => decide (v ∈ support a))

def load (support : A → List V) (weight : A → Rat) (F : List A) (v : V) : Rat :=
  (F.map (fun a => if v ∈ support a then weight a else 0)).sum

def conflictWeight (support : A → List V) (weight : A → Rat) (F : List A) (a : A) : Rat :=
  (F.map (fun b => if intersects support a b then weight b else 0)).sum

def coefficient (r : Nat) : Rat := (r : Rat) - 1 + 1 / (r : Rat)

private theorem sum_swap {X Y : Type} (xs : List X) (ys : List Y) (w : X → Y → Rat) :
    (xs.map (fun x => (ys.map (w x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => w x y)).sum)).sum := by
  induction xs with
  | nil => simp [Rational.sum_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Rational.sum_add, ih]

private theorem sum_if_const {X : Type} (xs : List X) (p : X → Bool) (c : Rat) :
    (xs.map (fun x => if p x then c else 0)).sum = (xs.countP p : Rat) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases p x <;> simp [Rat.add_mul, Rat.add_comm, Rat.add_zero]

private theorem single_le_sum {X : Type} [DecidableEq X] {xs : List X} (hn : xs.Nodup)
    {x : X} (hx : x ∈ xs) (w : X → Rat) (h0 : ∀ z ∈ xs, 0 ≤ w z) :
    w x ≤ (xs.map w).sum := by
  rw [← Rational.sum_single hn hx w]
  apply Rational.sum_le_sum
  intro z hz
  split <;> simp [h0 z hz]

private theorem load_without_self {support : A → List V} {weight : A → Rat} {F : List A}
    (hn : F.Nodup) {a : A} (ha : a ∈ F) {v : V} (hv : v ∈ support a) :
    (F.map (fun b => if v ∈ support b ∧ b ≠ a then weight b else 0)).sum =
      load support weight F v - weight a := by
  have heq : F.map (fun b => if v ∈ support b then weight b else 0) =
      F.map (fun b => (if a = b then weight b else 0) +
        (if v ∈ support b ∧ b ≠ a then weight b else 0)) := by
    apply List.map_congr_left
    intro b _
    by_cases hab : a = b
    · subst b
      simp [hv, Rat.add_zero]
    · simp [hab, Ne.symm hab, Rat.zero_add]
  have hload : load support weight F v = weight a +
      (F.map (fun b => if v ∈ support b ∧ b ≠ a then weight b else 0)).sum := by
    unfold load
    rw [heq, Rational.sum_add, Rational.sum_single hn ha]
  grind

private theorem weight_le_load {support : A → List V} {weight : A → Rat} {F : List A}
    (hn : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    {a : A} (ha : a ∈ F) {v : V} (hv : v ∈ support a) :
    weight a ≤ load support weight F v := by
  have h := single_le_sum hn ha (fun b => if v ∈ support b then weight b else 0) (by
    intro b hb
    split <;> simp [h0 b hb])
  simpa [load, hv] using h

/-- Count the pivot load and the remaining vertex loads, excluding the pivot
member itself from each of the latter. -/
theorem conflictWeight_le_pivot {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    {a : A} (ha : a ∈ F) (hn : (support a).Nodup) {v : V} (hv : v ∈ support a) :
    conflictWeight support weight F a ≤ load support weight F v +
      (((support a).erase v).map (fun u => load support weight F u - weight a)).sum := by
  let others := (support a).erase v
  let term (b : A) (u : V) := if u ∈ support b ∧ b ≠ a then weight b else (0 : Rat)
  have hothers : others.Nodup := List.erase_sublist.nodup hn
  have horig : ∀ u ∈ others, u ∈ support a := by
    intro u hu
    exact List.mem_of_mem_erase hu
  have hrewrite : (others.map (fun u => load support weight F u - weight a)).sum =
      (F.map (fun b => (others.map (term b)).sum)).sum := by
    rw [sum_swap F others term]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    exact (load_without_self hF ha (horig u hu)).symm
  unfold conflictWeight load
  change _ ≤ _ + (others.map (fun u => load support weight F u - weight a)).sum
  rw [hrewrite, ← Rational.sum_add]
  apply Rational.sum_le_sum
  intro b hb
  have hterm (u : V) : 0 ≤ term b u := by
    unfold term
    split <;> simp [h0 b hb]
  have hsum := Rational.sum_nonneg (xs := others) (fun u _ => hterm u)
  by_cases hp : v ∈ support b
  · have htrue := intersects_iff.mpr ⟨v, hv, hp⟩
    simp only [htrue, ↓reduceIte, hp]
    grind
  · by_cases hc : intersects support a b = true
    · obtain ⟨u, hua, hub⟩ := intersects_iff.mp hc
      have huv : u ≠ v := fun heq => hp (heq ▸ hub)
      have hba : b ≠ a := fun heq => hp (heq ▸ hv)
      have hu : u ∈ others := by
        exact (List.mem_erase_of_ne huv).mpr hua
      have hs := single_le_sum hothers hu (term b) (fun u _ => hterm u)
      simpa [term, hub, hba, hc, hp, Rat.zero_add] using hs
    · simpa [hc, hp, Rat.zero_add] using hsum

theorem conflictWeight_le_load_card {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    (hfeas : ∀ v, load support weight F v ≤ 1)
    {a : A} (ha : a ∈ F) (hn : (support a).Nodup) {v : V} (hv : v ∈ support a) :
    conflictWeight support weight F a ≤
      load support weight F v + ((support a).length - 1 : Nat) * (1 - weight a) := by
  have hp := conflictWeight_le_pivot hF h0 ha hn hv
  have hs := Rational.sum_le_sum (xs := (support a).erase v)
    (f := fun u => load support weight F u - weight a)
    (g := fun _ => 1 - weight a) (by
      intro u _
      have h := hfeas u
      grind)
  rw [Rational.sum_const, List.length_erase_of_mem hv] at hs
  exact Rat.le_trans hp (Rat.add_le_add_left.mpr hs)

private theorem sub_one_cast {n : Nat} (hn : 0 < n) :
    ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
  have hNat : n - 1 + 1 = n := by omega
  have hRat := congrArg (fun x : Nat => (x : Rat)) hNat
  rw [Rat.natCast_add] at hRat
  grind

/-- The high-weight branch of the argument at a chosen vertex. -/
theorem conflictWeight_le_of_heavy {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    (hfeas : ∀ v, load support weight F v ≤ 1)
    {a : A} (ha : a ∈ F) (hn : (support a).Nodup) {v : V} (hv : v ∈ support a)
    {r : Nat} (hrank : (support a).length ≤ r) (hy : 1 / (r : Rat) ≤ weight a) :
    conflictWeight support weight F a ≤ (support a).length -
      ((support a).length - 1 : Nat) * weight a ∧
      (support a).length - ((support a).length - 1 : Nat) * weight a ≤ coefficient r := by
  have hsize : 0 < (support a).length := List.length_pos_of_mem hv
  have hr : 0 < r := Nat.lt_of_lt_of_le hsize hrank
  have hrRat : (0 : Rat) < (r : Rat) := by exact_mod_cast hr
  have hya : weight a ≤ 1 := Rat.le_trans (weight_le_load hF h0 ha hv) (hfeas v)
  have hp := conflictWeight_le_load_card hF h0 hfeas ha hn hv
  have hcalc : (support a).length - ((support a).length - 1 : Nat) * weight a =
      1 + ((support a).length - 1 : Nat) * (1 - weight a) := by
    rw [sub_one_cast hsize]
    grind
  rw [hcalc]
  refine ⟨Rat.le_trans hp (Rat.add_le_add_right.mpr (hfeas v)), ?_⟩
  have hlen : (((support a).length - 1 : Nat) : Rat) ≤ ((r - 1 : Nat) : Rat) := by
    exact_mod_cast Nat.sub_le_sub_right hrank 1
  have hsize' := Rat.mul_le_mul_of_nonneg_right hlen (by grind : 0 ≤ 1 - weight a)
  have hr' : (0 : Rat) ≤ ((r - 1 : Nat) : Rat) := by exact_mod_cast Nat.zero_le (r - 1)
  have hsmall : 1 - weight a ≤ 1 - 1 / (r : Rat) := by grind
  have hprod := Rat.mul_le_mul_of_nonneg_left hsmall hr'
  have hcancel : (1 / (r : Rat)) * (r : Rat) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt hrRat)
  have hC : 1 + ((r - 1 : Nat) : Rat) * (1 - 1 / (r : Rat)) = coefficient r := by
    rw [sub_one_cast hr]
    unfold coefficient
    grind
  rw [← hC]
  exact Rat.add_le_add_left.mpr (Rat.le_trans hsize' hprod)

omit [DecidableEq A] in
private theorem load_le_degree_mul {support : A → List V} {weight : A → Rat}
    {F : List A} {v : V} (c : Rat) (hmax : ∀ b ∈ F, v ∈ support b → weight b ≤ c) :
    load support weight F v ≤ (degree support F v : Rat) * c := by
  unfold degree load
  rw [← sum_if_const]
  apply Rational.sum_le_sum
  intro b hb
  by_cases h : v ∈ support b <;> simp [h, hmax b hb]

/-- The low-weight branch, where at most `r` incident members each have weight at most `weight a`. -/
theorem conflictWeight_le_of_light {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    (hfeas : ∀ v, load support weight F v ≤ 1)
    {a : A} (ha : a ∈ F) (hn : (support a).Nodup) {v : V} (hv : v ∈ support a)
    {r : Nat} (hrank : (support a).length ≤ r) (hdegree : degree support F v ≤ r)
    (hmax : ∀ b ∈ F, v ∈ support b → weight b ≤ weight a)
    (hy : weight a < 1 / (r : Rat)) :
    conflictWeight support weight F a ≤
      (r : Rat) * weight a + ((support a).length - 1 : Nat) * (1 - weight a) ∧
      (r : Rat) * weight a + ((support a).length - 1 : Nat) * (1 - weight a) ≤
        (r : Rat) - 1 + weight a ∧
      (r : Rat) - 1 + weight a ≤ coefficient r := by
  have hya : weight a ≤ 1 := Rat.le_trans (weight_le_load hF h0 ha hv) (hfeas v)
  have hdegree' : (degree support F v : Rat) ≤ (r : Rat) := by exact_mod_cast hdegree
  have hload := Rat.le_trans (load_le_degree_mul (weight a) hmax)
    (Rat.mul_le_mul_of_nonneg_right hdegree' (h0 a ha))
  refine ⟨Rat.le_trans (conflictWeight_le_load_card hF h0 hfeas ha hn hv)
    (Rat.add_le_add_right.mpr hload), ?_, ?_⟩
  · have hsize : 0 < (support a).length := List.length_pos_of_mem hv
    have hr : 0 < r := Nat.lt_of_lt_of_le hsize hrank
    have hlen : (((support a).length - 1 : Nat) : Rat) ≤ ((r - 1 : Nat) : Rat) := by
      exact_mod_cast Nat.sub_le_sub_right hrank 1
    have hprod := Rat.mul_le_mul_of_nonneg_right hlen (by grind : 0 ≤ 1 - weight a)
    rw [sub_one_cast hr] at hprod
    grind
  · unfold coefficient
    grind

def unionVertices (support : A → List V) (F : List A) : List V :=
  FiniteList.distinct (F.flatMap support)

omit [DecidableEq A] in
theorem mem_unionVertices {support : A → List V} {F : List A} {v : V} :
    v ∈ unionVertices support F ↔ ∃ a ∈ F, v ∈ support a := by
  simp [unionVertices, List.mem_flatMap]

def lowDegreeVertices (support : A → List V) (F : List A) (r : Nat) : List V :=
  (unionVertices support F).filter (fun v => decide (degree support F v ≤ r))

/-- Discarding at most `b` labels makes the given vertex representatives incident and distinct. -/
structure AlmostRepresented (support : A → List V) (F : List A) (b : Nat) where
  discarded : List A
  bound : discarded.length ≤ b
  representative : A → V
  incident : ∀ a ∈ F, a ∉ discarded → representative a ∈ support a
  unique : ∀ a ∈ F, ∀ c ∈ F, a ∉ discarded → c ∉ discarded →
    representative a = representative c → a = c

omit [DecidableEq A] [DecidableEq V] in
def AlmostRepresented.restrict {support : A → List V} {G F : List A} {b : Nat}
    (h : AlmostRepresented support G b) (hsub : F ⊆ G) : AlmostRepresented support F b :=
  ⟨h.discarded, h.bound, h.representative, fun a ha => h.incident a (hsub ha),
    fun a ha c hc => h.unique a (hsub ha) c (hsub hc)⟩

theorem length_le_vertices_add {support : A → List V} {F : List A} (hn : F.Nodup)
    {b : Nat} (hrep : AlmostRepresented support F b) :
    F.length ≤ (unionVertices support F).length + b := by
  let deleted (a : A) : Bool := decide (a ∈ hrep.discarded)
  let kept := F.filter (fun a => decide (¬deleted a = true))
  have hkept : ∀ a ∈ kept, a ∈ F ∧ a ∉ hrep.discarded := by
    simp only [kept, deleted, List.mem_filter, decide_eq_true_eq]
    exact fun _ h => h
  have hdelsub : F.filter deleted ⊆ hrep.discarded := by
    intro a ha
    exact of_decide_eq_true ((List.mem_filter.mp ha).2)
  have hdel := List.Nodup.length_le_of_subset (List.Pairwise.filter _ hn) hdelsub
  have himageNodup : (kept.map hrep.representative).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ hn)
    intro a c ha hc hac heq
    exact hac (hrep.unique a (hkept a ha).1 c (hkept c hc).1 (hkept a ha).2
      (hkept c hc).2 heq)
  have himageSub : kept.map hrep.representative ⊆ unionVertices support F := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact mem_unionVertices.mpr ⟨a, (hkept a ha).1, hrep.incident a (hkept a ha).1 (hkept a ha).2⟩
  have hverts := himageNodup.length_le_of_subset himageSub
  have htotal := List.length_eq_countP_add_countP deleted (l := F)
  simp only [List.countP_eq_length_filter] at htotal
  have hcount : F.length = (F.filter deleted).length + kept.length := htotal
  rw [List.length_map] at hverts
  have hbound := hrep.bound
  omega

private theorem sum_le_sum_nat {X : Type} (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sum_const_nat {X : Type} (xs : List X) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem sum_add_nat {X : Type} (xs : List X) (f g : X → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

omit [DecidableEq A] in
theorem incidence_sum_le {support : A → List V} {F : List A}
    {r : Nat} (hrank : ∀ a ∈ F, (support a).length ≤ r) :
    ((unionVertices support F).map (degree support F)).sum ≤ r * F.length := by
  let vertices := unionVertices support F
  unfold degree
  rw [FiniteList.sum_countP_swap]
  have hle := sum_le_sum_nat F (fun a => vertices.countP (fun v => decide (v ∈ support a)))
    (fun _ => r) (by
      intro a ha
      rw [List.countP_eq_length_filter]
      have hn : vertices.Nodup := FiniteList.nodup_distinct _
      have hs : vertices.filter (fun v => decide (v ∈ support a)) ⊆ support a := by
        intro v hv
        exact of_decide_eq_true ((List.mem_filter.mp hv).2)
      have hn' : (vertices.filter (fun v => decide (v ∈ support a))).Nodup :=
        List.Pairwise.filter _ hn
      exact Nat.le_trans (hn'.length_le_of_subset hs) (hrank a ha))
  rw [sum_const_nat, Nat.mul_comm] at hle
  exact hle

omit [DecidableEq A] in
theorem incidence_sum_add_low_ge {support : A → List V} {F : List A} (r : Nat) :
    (r + 1) * (unionVertices support F).length ≤
      ((unionVertices support F).map (degree support F)).sum +
        r * (lowDegreeVertices support F r).length := by
  let verts := unionVertices support F
  let low (v : V) : Bool := decide (degree support F v ≤ r)
  have h := sum_le_sum_nat verts (fun _ => r + 1)
    (fun v => degree support F v + if low v then r else 0) (by
      intro v hv
      have hd : 0 < degree support F v := by
        obtain ⟨a, ha, hva⟩ := mem_unionVertices.mp hv
        exact List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true hva⟩
      by_cases hl : degree support F v ≤ r
      · simp only [low, hl, decide_true, ↓reduceIte]
        omega
      · simp only [low, hl, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega)
  rw [sum_const_nat, sum_add_nat, FiniteList.sum_indicator_mul, List.countP_eq_length_filter] at h
  simpa only [Nat.mul_comm, verts, low, lowDegreeVertices] using h

/-- The incidence count before the maximum-weight representative is selected at each low-degree vertex. -/
theorem low_degree_count {support : A → List V} {F : List A} (hF : F.Nodup)
    {r b : Nat} (hrank : ∀ a ∈ F, (support a).length ≤ r)
    (hrep : AlmostRepresented support F b) :
    F.length ≤ r * (lowDegreeVertices support F r).length + (r + 1) * b := by
  have hdegree := incidence_sum_le hrank
  have hlow := incidence_sum_add_low_ge (support := support) (F := F) r
  have hverts := Nat.mul_le_mul_left (r + 1) (length_le_vertices_add hF hrep)
  rw [Nat.mul_add] at hverts
  rw [Nat.add_mul, Nat.one_mul] at hverts
  omega

def inexpensiveMembers (support : A → List V) (weight : A → Rat) (F : List A)
    (r : Nat) : List A :=
  F.filter (fun a => decide (conflictWeight support weight F a ≤ coefficient r))

private def maxAt (support : A → List V) (weight : A → Rat) (F : List A) (v : V) :
    Option A :=
  (F.filter (fun b => decide (v ∈ support b))).maxOn? weight

omit [DecidableEq A] in
private theorem exists_maxAt {support : A → List V} {weight : A → Rat}
    {F : List A} {v : V} (hv : v ∈ unionVertices support F) :
    ∃ a, maxAt support weight F v = some a ∧ a ∈ F ∧ v ∈ support a ∧
      ∀ c ∈ F, v ∈ support c → weight c ≤ weight a := by
  let incident := F.filter (fun b => decide (v ∈ support b))
  obtain ⟨b, hb, hbv⟩ := mem_unionVertices.mp hv
  have hbIncident : b ∈ incident := List.mem_filter.mpr ⟨hb, decide_eq_true hbv⟩
  have hne := List.ne_nil_of_mem hbIncident
  let a := incident.maxOn weight hne
  have ha : a ∈ incident := List.maxOn_mem
  have ham := List.mem_filter.mp ha
  refine ⟨a, List.maxOn?_eq_some_maxOn hne, ham.1, of_decide_eq_true ham.2, ?_⟩
  intro c hc hcv
  have hcIncident : c ∈ incident := List.mem_filter.mpr ⟨hc, decide_eq_true hcv⟩
  exact List.le_apply_maxOn_of_mem hcIncident

omit [DecidableEq A] in
private theorem maxAt_incident {support : A → List V} {weight : A → Rat}
    {F : List A} {v : V} {a : A} (h : maxAt support weight F v = some a) :
    v ∈ support a := by
  exact of_decide_eq_true ((List.mem_filter.mp (List.maxOn?_mem h)).2)

theorem low_degree_count_le_inexpensive_mul {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ a ∈ F, 0 ≤ weight a)
    (hfeas : ∀ v, load support weight F v ≤ 1) (hn : ∀ a ∈ F, (support a).Nodup)
    {r : Nat} (hrank : ∀ a ∈ F, (support a).length ≤ r) :
    (lowDegreeVertices support F r).length ≤ (inexpensiveMembers support weight F r).length * r := by
  let low := lowDegreeVertices support F r
  let good := inexpensiveMembers support weight F r
  let chosen (v : V) (a : A) : Bool := decide (maxAt support weight F v = some a)
  have hlo : low.Nodup := List.Pairwise.filter _ (FiniteList.nodup_distinct _)
  have hgood : good.Nodup := List.Pairwise.filter _ hF
  have hchosen (v : V) (hv : v ∈ low) : ∃ a ∈ good, chosen v a = true := by
    obtain ⟨hvU, hd⟩ := List.mem_filter.mp hv
    obtain ⟨a, hpick, ha, hinc, hmax⟩ := exists_maxAt (weight := weight) hvU
    have hcheap : conflictWeight support weight F a ≤ coefficient r := by
      by_cases hy : 1 / (r : Rat) ≤ weight a
      · obtain ⟨h₁, h₂⟩ := conflictWeight_le_of_heavy hF h0 hfeas ha (hn a ha) hinc (hrank a ha) hy
        exact Rat.le_trans h₁ h₂
      · obtain ⟨h₁, h₂, h₃⟩ := conflictWeight_le_of_light hF h0 hfeas ha (hn a ha) hinc (hrank a ha)
          (of_decide_eq_true hd) hmax (Rat.not_le.mp hy)
        exact Rat.le_trans h₁ (Rat.le_trans h₂ h₃)
    exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hcheap⟩, decide_eq_true hpick⟩
  have hcount_one : ∀ v ∈ low, good.countP (chosen v) = 1 := by
    intro v hv
    have hpos := List.countP_pos_iff.mpr (hchosen v hv)
    have hle := FiniteList.countP_le_one_of_unique (p := chosen v) hgood (by
      intro a _ b _ ha hb
      exact Option.some.inj ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)))
    omega
  have hcount_le : ∀ a ∈ good, low.countP (fun v => chosen v a) ≤ r := by
    intro a ha
    rw [List.countP_eq_length_filter]
    have hsub : low.filter (fun v => chosen v a) ⊆ support a := by
      intro v hv
      exact maxAt_incident (of_decide_eq_true ((List.mem_filter.mp hv).2))
    have hnodup : (low.filter (fun v => chosen v a)).Nodup := List.Pairwise.filter _ hlo
    exact Nat.le_trans (hnodup.length_le_of_subset hsub) (hrank a (List.mem_filter.mp ha).1)
  have hsum : (good.map (fun a => low.countP (fun v => chosen v a))).sum = low.length := by
    rw [FiniteList.sum_countP_swap]
    have heq : low.map (fun v => good.countP (chosen v)) = low.map (fun _ => 1) :=
      List.map_congr_left hcount_one
    rw [heq, sum_const_nat, Nat.mul_one]
  rw [← hsum]
  have h := sum_le_sum_nat good (fun a => low.countP (fun v => chosen v a)) (fun _ => r) hcount_le
  rwa [sum_const_nat] at h

/-- At least `(|F|−(r+1)b)/r²` members have conflict weight at most `C`. -/
theorem inexpensive_count_bound {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ a ∈ F, 0 ≤ weight a)
    (hfeas : ∀ v, load support weight F v ≤ 1) (hn : ∀ a ∈ F, (support a).Nodup)
    {r b : Nat} (hrank : ∀ a ∈ F, (support a).length ≤ r)
    (hrep : AlmostRepresented support F b) :
    F.length ≤ r ^ 2 * (inexpensiveMembers support weight F r).length + (r + 1) * b := by
  have hlow := low_degree_count hF hrank hrep
  have hgood := low_degree_count_le_inexpensive_mul hF h0 hfeas hn hrank
  rw [Nat.mul_comm] at hgood
  have hmul := Nat.mul_le_mul_left r hgood
  rw [← Nat.mul_assoc, ← Nat.pow_two] at hmul
  omega

def removeRound (support : A → List V) (weight : A → Rat) (r : Nat) (F : List A) :
    List A := F.filter (fun a => decide (coefficient r < conflictWeight support weight F a))

def contraction (r : Nat) : Rat := 1 - 1 / (r : Rat) ^ (2 : Nat)

omit [DecidableEq A] in
private theorem round_length_add {support : A → List V} {weight : A → Rat}
    {F : List A} {r : Nat} :
    F.length = (inexpensiveMembers support weight F r).length +
      (removeRound support weight r F).length := by
  have h := List.length_eq_countP_add_countP
    (fun a => decide (conflictWeight support weight F a ≤ coefficient r)) (l := F)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h
  simpa only [inexpensiveMembers, removeRound, decide_eq_true_eq, Rat.not_le] using h

theorem removeRound_length_le {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ a ∈ F, 0 ≤ weight a)
    (hf : ∀ v, load support weight F v ≤ 1) (hn : ∀ a ∈ F, (support a).Nodup)
    {r b : Nat} (hr : 0 < r) (hrank : ∀ a ∈ F, (support a).length ≤ r)
    (hrep : AlmostRepresented support F b) :
    ((removeRound support weight r F).length : Rat) ≤
      contraction r * (F.length : Rat) + (((r + 1) * b : Nat) : Rat) / (r : Rat) ^ (2 : Nat) := by
  let n : Rat := F.length
  let g : Rat := (inexpensiveMembers support weight F r).length
  let error : Rat := ((r + 1) * b : Nat)
  let r2 : Rat := (r : Rat) ^ (2 : Nat)
  have hrRat : 0 < (r : Rat) := by exact_mod_cast hr
  have hr2 : 0 < r2 := Rat.pow_pos hrRat
  have hg : n ≤ r2 * g + error := by
    have h := inexpensive_count_bound hF h0 hf hn hrank hrep
    simp only [Nat.pow_two] at h
    dsimp [n, r2, g, error]
    rw [Rat.pow_succ, Rat.pow_one]
    exact_mod_cast h
  have hnum : n - error ≤ g * r2 := by grind
  have hfrac := (Rational.div_le_iff hr2).mpr hnum
  have hsplit : n = g + ((removeRound support weight r F).length : Rat) := by
    dsimp [n, g]
    exact_mod_cast (round_length_add (support := support) (weight := weight) (F := F) (r := r))
  change ((removeRound support weight r F).length : Rat) ≤ contraction r * n + error / r2
  have halg : n - (n - error) / r2 = contraction r * n + error / r2 := by
    change n - (n - error) / r2 = (1 - 1 / r2) * n + error / r2
    simp only [Rat.div_def]
    grind
  rw [← halg]
  grind

private theorem sum_map_mono_sublist {X : Type} {xs ys : List X} (hsub : List.Sublist xs ys)
    (f : X → Rat) (h0 : ∀ y ∈ ys, 0 ≤ f y) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction hsub with
  | slnil => exact Rat.le_refl
  | cons y _ ih =>
    have h := ih (fun z hz => h0 z (List.mem_cons_of_mem y hz))
    have hy := h0 y (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    grind
  | cons_cons y _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_le_add_left.mpr (ih (fun z hz => h0 z (List.mem_cons_of_mem y hz)))

omit [DecidableEq A] in
theorem load_mono_sublist {support : A → List V} {weight : A → Rat} {F G : List A}
    (h : List.Sublist F G) (h0 : ∀ a ∈ G, 0 ≤ weight a) (v : V) :
    load support weight F v ≤ load support weight G v := by
  unfold load
  apply sum_map_mono_sublist h
  intro a ha
  split <;> simp [h0 a ha]

def removeRounds (support : A → List V) (weight : A → Rat) (r : Nat) (F : List A) :
    Nat → List A
  | 0 => F
  | j + 1 => removeRound support weight r (removeRounds support weight r F j)

omit [DecidableEq A] in
theorem removeRounds_sublist {support : A → List V} {weight : A → Rat} {F : List A}
    {r : Nat} (J : Nat) : List.Sublist (removeRounds support weight r F J) F := by
  induction J with
  | zero => exact List.Sublist.refl _
  | succ j ih => exact List.Sublist.trans List.filter_sublist ih

private theorem contraction_nonneg {r : Nat} (hr : 0 < r) : 0 ≤ contraction r := by
  have hr1 : (1 : Rat) ≤ (r : Rat) := by exact_mod_cast hr
  have hr0 : (0 : Rat) ≤ (r : Rat) := by exact_mod_cast Nat.zero_le r
  have hrpos : (0 : Rat) < (r : Rat) := by exact_mod_cast hr
  have hpow := Rat.mul_le_mul_of_nonneg_right hr1 hr0
  rw [Rat.one_mul] at hpow
  have hfrac : 1 / (r : Rat) ^ (2 : Nat) ≤ 1 := by
    apply (Rational.div_le_iff (Rat.pow_pos hrpos)).mpr
    rw [Rat.one_mul, Rat.pow_succ, Rat.pow_one]
    exact Rat.le_trans hr1 hpow
  unfold contraction
  grind

/-- The deterministic bound after `J` parallel removal rounds. -/
theorem removeRounds_length_le {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ a ∈ F, 0 ≤ weight a)
    (hf : ∀ v, load support weight F v ≤ 1) (hn : ∀ a ∈ F, (support a).Nodup)
    {r b : Nat} (hr : 0 < r) (hrank : ∀ a ∈ F, (support a).length ≤ r)
    (hrep : AlmostRepresented support F b) (J : Nat) :
    ((removeRounds support weight r F J).length : Rat) ≤
      (contraction r) ^ J * (F.length : Rat) + (((r + 1) * b : Nat) : Rat) := by
  let n : Rat := F.length
  let error : Rat := ((r + 1) * b : Nat)
  let α := contraction r
  have herr : 0 ≤ error := by
    dsimp [error]
    exact_mod_cast Nat.zero_le ((r + 1) * b)
  change _ ≤ α ^ J * n + error
  induction J with
  | zero =>
    change n ≤ α ^ (0 : Nat) * n + error
    rw [Rat.pow_zero, Rat.one_mul]
    grind
  | succ J ih =>
    let G := removeRounds support weight r F J
    have hsub : List.Sublist G F := removeRounds_sublist J
    have hround := removeRound_length_le (hsub.nodup hF)
      (fun a ha => h0 a (hsub.subset ha))
      (fun v => Rat.le_trans (load_mono_sublist hsub h0 v) (hf v))
      (fun a ha => hn a (hsub.subset ha)) hr
      (fun a ha => hrank a (hsub.subset ha)) (hrep.restrict hsub.subset)
    have hmul := Rat.mul_le_mul_of_nonneg_left ih (contraction_nonneg hr)
    change ((removeRound support weight r G).length : Rat) ≤ α ^ (J + 1) * n + error
    apply Rat.le_trans hround
    change α * (G.length : Rat) + error / (r : Rat) ^ (2 : Nat) ≤ α ^ (J + 1) * n + error
    apply Rat.le_trans (Rat.add_le_add_right.mpr hmul)
    have hsum : α * error + error / (r : Rat) ^ (2 : Nat) = error := by
      change (1 - 1 / (r : Rat) ^ (2 : Nat)) * error + error / (r : Rat) ^ (2 : Nat) = error
      simp only [Rat.div_def]
      grind
    change α * (α ^ J * n + error) + error / (r : Rat) ^ (2 : Nat) ≤ α ^ (J + 1) * n + error
    rw [Rat.mul_add, Rat.add_assoc, hsum, Rat.pow_succ α J]
    rw [Rat.mul_comm (α ^ J) α, ← Rat.mul_assoc]
    exact Rat.le_refl

def RemovedAt (support : A → List V) (weight : A → Rat) (r : Nat) (F : List A)
    (j : Nat) (a : A) : Prop :=
  a ∈ inexpensiveMembers support weight (removeRounds support weight r F j) r

omit [DecidableEq A] in
theorem removeRounds_sublist_between {support : A → List V} {weight : A → Rat} {F : List A}
    {r j l : Nat} (hjl : j ≤ l) :
    List.Sublist (removeRounds support weight r F l) (removeRounds support weight r F j) := by
  induction l with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact List.Sublist.refl _
  | succ l ih =>
    by_cases heq : j = l + 1
    · subst j
      exact List.Sublist.refl _
    · have hprev : j ≤ l := by omega
      exact List.Sublist.trans List.filter_sublist (ih hprev)

omit [DecidableEq A] in
theorem mem_current_of_removed_later {support : A → List V} {weight : A → Rat}
    {F : List A} {r j l : Nat} {b : A} (hjl : j ≤ l)
    (hb : RemovedAt support weight r F l b) : b ∈ removeRounds support weight r F j :=
  (removeRounds_sublist_between hjl).subset ((List.mem_filter.mp hb).1)

/-- In the reverse order, the total weight of already considered neighbors of
the current member is at most `C - weight a`. The predicate `earlier` selects
the previous processed members inside the family before this removal round. -/
theorem earlier_conflictWeight_le {support : A → List V} {weight : A → Rat}
    {F : List A} (hF : F.Nodup) (h0 : ∀ b ∈ F, 0 ≤ weight b)
    {r j : Nat} {a : A} (ha : RemovedAt support weight r F j a) (hv : (support a) ≠ [])
    (earlier : A → Bool) :
    ((removeRounds support weight r F j).map (fun b =>
      if earlier b = true ∧ b ≠ a ∧ intersects support a b = true then weight b else 0)).sum ≤
        coefficient r - weight a := by
  let G := removeRounds support weight r F j
  let remaining (b : A) : Rat := if b ≠ a ∧ intersects support a b = true then weight b else 0
  have hG : List.Sublist G F := removeRounds_sublist j
  have hnodup : G.Nodup := hG.nodup hF
  have haG : a ∈ G := (List.mem_filter.mp ha).1
  have hconflict : conflictWeight support weight G a ≤ coefficient r :=
    of_decide_eq_true ((List.mem_filter.mp ha).2)
  have hself : intersects support a a = true :=
    intersects_iff.mpr ⟨(support a).head hv, List.head_mem hv, List.head_mem hv⟩
  have hsplit : conflictWeight support weight G a = weight a + (G.map remaining).sum := by
    unfold conflictWeight
    have hmap :
        G.map (fun b => if intersects support a b then weight b else 0) =
          G.map (fun b => (if a = b then weight b else 0) + remaining b) := by
      apply List.map_congr_left
      intro b _
      by_cases hab : a = b
      · subst b
        simp [hself, remaining, Rat.add_zero]
      · simp [hab, Ne.symm hab, remaining, Rat.zero_add]
    rw [hmap, Rational.sum_add, Rational.sum_single hnodup haG]
  have hle := Rational.sum_le_sum (xs := G)
    (f := fun b => if earlier b = true ∧ b ≠ a ∧ intersects support a b = true then weight b else 0)
    (g := remaining) (by
      intro b hb
      have hpos := h0 b (hG.subset hb)
      by_cases hba : b ≠ a <;> by_cases hi : intersects support a b = true <;>
        by_cases hp : earlier b = true <;> simp [hba, hi, hp, remaining, hpos])
  grind

end

end AlonKim.Peeling
