module

public import LeanOCO.Chapter02.Polyak
public import LeanOCO.Chapter03.SGD

/-!
# Optimization for Machine Learning · Chapter 8

A state consists of the two sequences y and z. State zero holds the two
initial vectors, so the first query is the point called x₂ in the notes.
We reuse the first-order models of LeanOCO and its finite-average bound.
The restarted method needs neither the optimal value nor a distance bound.
-/

@[expose] public section

namespace LeanOptML.Chapter08

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {η β : ℝ} {T : ℕ} {u : E}

/-- The gradient is queried at τ z + (1 - τ) y. -/
noncomputable def query (η β : ℝ) (s : E × E) : E :=
  let τ := 1 / (1 + η * β)
  τ • s.2 + (1 - τ) • s.1

/-- Both updates use the same gradient. -/
noncomputable def step (g : E → E) (η β : ℝ) (s : E × E) : E × E :=
  let x := query η β s
  let v := g x
  (x - (1 / β) • v, s.2 - η • v)

noncomputable def states (g : E → E) (η β : ℝ) (y z : E) : ℕ → E × E
  | 0 => (y, z)
  | t + 1 => step g η β (states g η β y z t)

/-- Algorithm 12. Average the T points at which gradients were computed. -/
noncomputable def phase (g : E → E) (η β : ℝ) (y z : E) (T : ℕ) : E :=
  sgdAverage T (fun t => query η β (states g η β y z t))

/-- The restarted method passes only the average to the next phase.
The second vector is always reset to the original starting point. -/
noncomputable def accelerated (g : E → E) (β : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | r + 1 => phase g (2 ^ r / β) β (accelerated g β x₀ r) x₀ (6 * 2 ^ r)

/-- The descent estimate used in Lemma 8.2 holds without convexity. -/
theorem descent (hs : UpperModel f g β) (hb : 0 < β) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * β * (f x - f (x - (1 / β) • g x)) := by
  have h := hs x (x - (1 / β) • g x)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  field_simp at h
  linarith only [h]

/-- Lemma 8.2. The cross term in the norm expansion has coefficient 2η. -/
theorem distance_step (hs : UpperModel f g β) (hb : 0 < β) (hη : 0 < η) (x z u : E) :
    2 * η * inner ℝ (g x) (z - u) ≤
      2 * η ^ 2 * β * (f x - f (x - (1 / β) • g x)) +
        (‖z - u‖ ^ 2 - ‖z - η • g x - u‖ ^ 2) := by
  rw [sub_right_comm z _ u, norm_sub_sq_real (z - u) (η • g x),
    real_inner_smul_right, real_inner_comm (g x), norm_smul, Real.norm_of_nonneg hη.le]
  linarith only [mul_le_mul_of_nonneg_left (descent hs hb x) (sq_nonneg η)]

/-- The interpolation identity for the choice τ = 1/(1+ηβ). -/
theorem interpolation (hb : 0 < β) (hη : 0 < η) (s : E × E) (v : E) :
    inner ℝ v (query η β s - s.2) = η * β * inner ℝ v (s.1 - query η β s) := by
  have h : 0 < 1 + η * β := by positivity
  simp only [query, inner_sub_right, inner_add_right, real_inner_smul_right]
  field_simp
  ring

/-- Lemma 8.3. Coupling cancels the value at the query point. -/
theorem coupled_step (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hη : 0 < η) (s : E × E) (u : E) :
    2 * η * inner ℝ (g (query η β s)) (query η β s - u) ≤
      2 * η ^ 2 * β * (f s.1 - f (step g η β s).1) +
        (‖s.2 - u‖ ^ 2 - ‖(step g η β s).2 - u‖ ^ 2) := by
  let x := query η β s
  have h := distance_step hs hb hη x s.2 u
  have hconv := hc x s.1
  have he : inner ℝ (g x) (x - u) =
      inner ℝ (g x) (s.2 - u) + η * β * inner ℝ (g x) (s.1 - x) := by
    have hh := interpolation hb hη s (g x)
    change inner ℝ (g x) (x - s.2) = η * β * inner ℝ (g x) (s.1 - x) at hh
    rw [← hh, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  change 2 * η * inner ℝ (g x) (x - u) ≤
    2 * η ^ 2 * β * (f s.1 - f (x - (1 / β) • g x)) +
      (‖s.2 - u‖ ^ 2 - ‖s.2 - η • g x - u‖ ^ 2)
  rw [he]
  linarith only [h, mul_le_mul_of_nonneg_left hconv (show 0 ≤ 2 * η ^ 2 * β by positivity)]

private theorem convex_of_support (hc : LowerModel f g 0) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hx := hc z x
  have hy := hc z y
  rw [inner_sub_right] at hx hy
  have hz : inner ℝ (g z) z = a * inner ℝ (g z) x + b * inner ℝ (g z) y := by
    change inner ℝ (g z) (a • x + b • y) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : (a + b) * f z = f z := by rw [hab, one_mul]
  have h2 : (a + b) * inner ℝ (g z) z = inner ℝ (g z) z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  change f z ≤ a * f x + b * f y
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hz, h1, h2]

/-- The one-phase estimate in Theorem 8.1. Only the initial z distance is used. -/
theorem phase_bound (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hη : 0 < η) (hm : ∀ a, f u ≤ f a) (y z : E) (hT : 0 < T) :
    (T : ℝ) * (f (phase g η β y z T) - f u) ≤
      η * β * (f y - f u) + ‖z - u‖ ^ 2 / (2 * η) := by
  let s := states g η β y z
  let x := fun t => query η β (s t)
  let p := fun t => 2 * η ^ 2 * β * f (s t).1 + ‖(s t).2 - u‖ ^ 2
  have hpos : 0 < 2 * η := by positivity
  have one (t : ℕ) : 2 * η * (f (x t) - f u) ≤ p t - p (t + 1) := by
    have h := hc (x t) u
    rw [← neg_sub (x t) u, inner_neg_right] at h
    have hstep := coupled_step hc hs hb hη (s t) u
    change 2 * η * inner ℝ (g (x t)) (x t - u) ≤
      2 * η ^ 2 * β * (f (s t).1 - f (s (t + 1)).1) +
        (‖(s t).2 - u‖ ^ 2 - ‖(s (t + 1)).2 - u‖ ^ 2) at hstep
    unfold p
    linarith only [hstep, mul_le_mul_of_nonneg_left h hpos.le]
  have hsum := sum_le_sum (s := range T) (fun t _ => one t)
  rw [← mul_sum, sum_range_sub' p] at hsum
  have hj := jensen_gap (x := x) (convex_of_support hc) hT (fun _ _ => Set.mem_univ _) u
  have he : p 0 = 2 * η ^ 2 * β * f y + ‖z - u‖ ^ 2 := rfl
  have hl : 2 * η ^ 2 * β * f u ≤ p T :=
    le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (hm (s T).1) (by positivity)) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add (2 * η) (η * β * (f y - f u)), mul_div_cancel₀ _ hpos.ne']
  change 2 * η * (T * (f (sgdAverage T x) - f u)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hj hpos.le, hsum, he, hl]

private theorem quarter {q h j B : ℝ} (hb : 0 < β) (hq : 0 < q)
    (hstart : h ≤ β * B / q ^ 2)
    (he : 6 * q * j ≤ q / β * β * h + B / (2 * (q / β))) :
    j ≤ β * B / (q ^ 2 * 4) := by
  apply le_of_mul_le_mul_left _ (show 0 < 6 * q by positivity)
  calc
    _ ≤ q / β * β * (β * B / q ^ 2) + B / (2 * (q / β)) :=
      he.trans (add_le_add (mul_le_mul_of_nonneg_left hstart (by positivity)) le_rfl)
    _ = _ := by field_simp <;> ring

private theorem four_pow (r : ℕ) : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- Each phase quarters the guaranteed gap. Phase lengths double. -/
theorem restarted_rate (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hm : ∀ a, f u ≤ f a) (x₀ : E) (R : ℕ) :
    f (accelerated g β x₀ R) - f u ≤ β * ‖x₀ - u‖ ^ 2 / 4 ^ R := by
  induction R with
  | zero =>
    rw [accelerated, pow_zero, div_one]
    linarith only [hs.gap_le_distance hb hm x₀, mul_nonneg hb.le (sq_nonneg ‖x₀ - u‖)]
  | succ r ih =>
    have h := phase_bound hc hs hb (show 0 < 2 ^ r / β by positivity) hm
      (accelerated g β x₀ r) x₀ (show 0 < 6 * 2 ^ r by positivity)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
    rw [accelerated, pow_succ (4 : ℝ) r, four_pow]
    rw [four_pow] at ih
    exact quarter hb (by positivity : 0 < (2 : ℝ) ^ r) ih h

/-- Number of gradient evaluations in the completed phases. -/
def evaluations (R : ℕ) : ℕ := ∑ r ∈ range R, 6 * 2 ^ r

theorem evaluations_eq (R : ℕ) : evaluations R = 6 * (2 ^ R - 1) := by
  have h : evaluations R + 6 = 6 * 2 ^ R := by
    induction R with
    | zero => simp [evaluations]
    | succ r ih =>
      rw [evaluations, sum_range_succ, pow_succ]
      unfold evaluations at ih
      omega
  rw [Nat.mul_sub, mul_one]
  omega

/-- Theorem 8.1. At every restart the output has an accelerated bound
in terms of the total number of gradients computed to date. -/
theorem acceleration (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hm : ∀ a, f u ≤ f a) (x₀ : E) (R : ℕ) :
    f (accelerated g β x₀ R) - f u ≤
      36 * β * ‖x₀ - u‖ ^ 2 / ((evaluations R : ℝ) + 6) ^ 2 := by
  have hcount : (evaluations R : ℝ) + 6 = 6 * (2 : ℝ) ^ R := by
    have h : evaluations R + 6 = 6 * 2 ^ R := by
      rw [evaluations_eq]
      have hp : 0 < (2 : ℕ) ^ R := by positivity
      rw [Nat.mul_sub, mul_one]
      omega
    exact_mod_cast h
  refine (restarted_rate hc hs hb hm x₀ R).trans_eq ?_
  rw [hcount, four_pow, div_eq_div_iff (by positivity) (by positivity)]
  ring

end LeanOptML.Chapter08
