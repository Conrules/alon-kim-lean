import AlonKim.Rational

/-! The projected-gradient estimates (3.2) and (3.3) for finite
vectors of rational numbers. The next step is characterized by its
projection inequality, as in Section 3.1. -/

namespace AlonKim.GradientEstimates

abbrev Vec (n : Nat) := Fin n → Rat

variable {n : Nat}

def dot (x y : Vec n) : Rat :=
  ((List.finRange n).map (fun i => x i * y i)).sum

def sub (x y : Vec n) : Vec n := fun i => x i - y i

def sqNorm (x : Vec n) : Rat := dot x x

theorem sqNorm_nonneg (x : Vec n) : 0 ≤ sqNorm x := by
  apply Rational.sum_nonneg
  intro i _
  exact Rational.square_nonneg _

@[simp] theorem sub_self (u : Vec n) : sub u u = fun _ => 0 := by
  funext i
  exact Rat.sub_self

theorem dot_displacement (g v u next : Vec n) :
    dot g (sub v u) = dot g (sub v next) + dot g (sub next u) := by
  unfold dot
  rw [← Rational.sum_add]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [sub]
  grind

theorem twice_dot_displacement (v u next : Vec n) :
    2 * dot (sub next u) (sub v next) =
      sqNorm (sub v u) - sqNorm (sub v next) - sqNorm (sub next u) := by
  have hsum :
      sqNorm (sub v u) =
        dot (sub next u) (sub v next) + dot (sub next u) (sub v next) +
          sqNorm (sub v next) + sqNorm (sub next u) := by
    unfold sqNorm dot
    rw [← Rational.sum_add, ← Rational.sum_add, ← Rational.sum_add]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [sub]
    grind
  grind

theorem displacement_dot_reverse (u v : Vec n) :
    dot (sub v u) (sub u v) = -sqNorm (sub v u) := by
  have h : dot (sub v u) (sub u v) + sqNorm (sub v u) = 0 := by
    unfold sqNorm dot
    rw [← Rational.sum_add]
    have heq :
        (List.finRange n).map (fun i => sub v u i * sub u v i + sub v u i * sub v u i) =
          (List.finRange n).map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left
      intro i _
      simp only [sub]
      grind
    rw [heq, Rational.sum_const, Rat.mul_zero]
  grind

theorem dot_reverse (g u v : Vec n) :
    dot g (sub u v) = -dot g (sub v u) := by
  have h : dot g (sub u v) + dot g (sub v u) = 0 := by
    unfold dot
    rw [← Rational.sum_add]
    have heq :
        (List.finRange n).map (fun i => g i * sub u v i + g i * sub v u i) =
          (List.finRange n).map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left
      intro i _
      simp only [sub]
      grind
    rw [heq, Rational.sum_const, Rat.mul_zero]
  grind

/-- The two estimates in (3.2), derived from the first-order projection,
smoothness and concavity inequalities. -/
theorem projected_step_estimates {domain : Vec n → Prop} (F : Vec n → Rat)
    (g u next : Vec n) (H : Rat) (hu : domain u)
    (hprojection : ∀ v, domain v →
      dot g (sub v next) ≤ H * dot (sub next u) (sub v next))
    (hsmooth : F u + dot g (sub next u) - (H / 2) * sqNorm (sub next u) ≤ F next)
    (hconcavity : ∀ v, domain v → F v ≤ F u + dot g (sub v u)) :
    (H / 2) * sqNorm (sub next u) ≤ F next - F u ∧
      ∀ v, domain v → F v - F next ≤
        (H / 2) * (sqNorm (sub v u) - sqNorm (sub v next)) := by
  have hhalves : H / 2 + H / 2 = H := by
    have h := Rat.div_mul_cancel (a := H) (b := (2 : Rat)) (by decide)
    grind
  constructor
  · have hfirst := hprojection u hu
    rw [dot_reverse g u next, displacement_dot_reverse u next] at hfirst
    grind
  · intro v hv
    have hproj := hprojection v hv
    have hcon := hconcavity v hv
    rw [dot_displacement g v u next] at hcon
    have hpolar := twice_dot_displacement v u next
    have hscaled := congrArg (fun z : Rat => (H / 2) * z) hpolar
    have hpoly : H * dot (sub next u) (sub v next) + (H / 2) * sqNorm (sub next u) =
      (H / 2) * (sqNorm (sub v u) - sqNorm (sub v next)) := by
      change (H / 2) * (2 * dot (sub next u) (sub v next)) =
        (H / 2) * (sqNorm (sub v u) - sqNorm (sub v next) - sqNorm (sub next u)) at hscaled
      grind
    grind

private theorem sum_range_snoc (f : Nat → Rat) (s k : Nat) :
    ((List.range' s (k + 1)).map f).sum = ((List.range' s k).map f).sum + f (s + k) := by
  rw [List.range'_1_concat, List.map_append]
  rw [Rational.sum_append]
  simp [Rat.add_zero]

/-- Sum the one-step progress lower bounds over an interval. -/
theorem telescoped_progress {F progress : Nat → Rat}
    (hstep : ∀ j, progress j ≤ F (j + 1) - F j) (s len : Nat) :
    ((List.range' s len).map progress).sum ≤ F (s + len) - F s := by
  induction len with
  | zero => simp [Rat.sub_self]
  | succ len ih =>
    rw [sum_range_snoc]
    have h := hstep (s + len)
    have hadd := Rational.add_le_add ih h
    grind

theorem monotone_of_progress {F progress : Nat → Rat}
    (hstep : ∀ j, progress j ≤ F (j + 1) - F j)
    (hpos : ∀ j, 0 ≤ progress j) {s t : Nat} (hst : s ≤ t) : F s ≤ F t := by
  have h := telescoped_progress hstep s (t - s)
  rw [Nat.add_sub_of_le hst] at h
  exact (Rat.le_iff_sub_nonneg _ _).mpr
    (Rat.le_trans (Rational.sum_nonneg (fun j _ => hpos j)) h)

/-- The objective-value part of (3.3) with the initial distance bound
and the telescope supplied explicitly. -/
theorem objective_gap_of_telescoping {F potential : Nat → Rat} {opt h : Rat}
    (hprogress : ∀ j, F j ≤ F (j + 1))
    (hbound : ∀ j, opt - F (j + 1) ≤ h * (potential j - potential (j + 1)))
    (hh : 0 ≤ h) (hpotential : ∀ j, 0 ≤ potential j)
    {T s : Nat} (hT : 0 < T) (hTs : T ≤ s) :
    opt - h * potential 0 / (T : Rat) ≤ F s := by
  have hsum (j : Nat) : (j : Rat) * (opt - F j) ≤ h * (potential 0 - potential j) := by
    induction j with
    | zero => simp [Rat.sub_self]
    | succ j ih =>
      have hlocal := hbound j
      have hmono : (j : Rat) * (opt - F (j + 1)) ≤ (j : Rat) * (opt - F j) :=
        Rat.mul_le_mul_of_nonneg_left (by have := hprogress j; grind) Rat.natCast_nonneg
      have hh' := Rational.add_le_add (Rat.le_trans hmono ih) hlocal
      rw [Rational.natCast_add]
      grind
  have htop : (T : Rat) * (opt - F T) ≤ h * potential 0 :=
    Rat.le_trans (hsum T) (Rat.mul_le_mul_of_nonneg_left (by have := hpotential T; grind) hh)
  have hFT : opt - h * potential 0 / (T : Rat) ≤ F T := by
    have hh' := (Rational.le_div_iff (Rat.natCast_pos.mpr hT)).mpr
      (by rwa [Rat.mul_comm])
    grind
  apply Rat.le_trans hFT
  apply monotone_of_progress (progress := fun _ => 0) _ (fun _ => Rat.le_refl) hTs
  intro t
  exact (Rat.le_iff_sub_nonneg _ _).mp (hprogress t)

end AlonKim.GradientEstimates
