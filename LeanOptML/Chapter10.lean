module

public import LeanOptML.NewtonLocal
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Chapter 10 · Robust Newton and fixed preconditioning

Iteration zero is the initial point. A direction can change at every
iteration. Only its two directional bounds at the current iterate enter
the proof. The two kinds of progress may occur in arbitrary order.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Real
open scoped Classical

/-- Damping uses the available pairing of the gradient and direction. -/
noncomputable def damping (q : ℝ) : ℝ := min (1/8) (1/(64 * √q))

/-- The trial step is short enough to invoke the local Taylor estimate. -/
theorem short_step {q r : ℝ} (hq : 0 < q) (hr : r^2 ≤ 2*q) :
    0 < damping q ∧ damping q ≤ 1/8 ∧ damping q * r ≤ 1/4 := by
  have hp := Real.sqrt_pos.mpr hq
  have hη : 0 < damping q := by
    unfold damping
    exact lt_min (by norm_num) (by positivity)
  have hc : damping q * √q ≤ 1/64 := by
    have h : damping q ≤ 1/(64 * √q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hs : (damping q * √q)^2 ≤ (1/64 : ℝ)^2 := by
    have hn := mul_nonneg hη.le hp.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc)
      (add_nonneg (by norm_num : (0:ℝ) ≤ 1/64) hn)]
  rw [mul_pow, Real.sq_sqrt hq.le] at hs
  have ht : (damping q * r)^2 ≤ 1/2048 := by
    rw [mul_pow]
    linarith only [hs, mul_le_mul_of_nonneg_left hr (sq_nonneg (damping q))]
  exact ⟨hη, min_le_left _ _, by nlinarith only [ht, sq_nonneg (damping q * r - 1/4)]⟩

/-- Lemma 10.6. A damped step decreases the gap by a fixed amount. -/
theorem damped_decrease {q h h' : ℝ} (hq : 0 < q) (hd : 1/8 ≤ √q)
    (ht : h' - h ≤ -(damping q) * q / 2) : h' ≤ h - 1/1024 := by
  have hp := Real.sqrt_pos.mpr hq
  have hu : 1/(64*√q) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd]
  have he : damping q * q = √q / 64 := by
    rw [damping, min_eq_right hu, div_mul_eq_mul_div, div_eq_div_iff (by positivity)
      (by norm_num)]
    linarith only [Real.sq_sqrt hq.le]
  linarith only [ht, he, hd]

/-- Every step either gives a fixed decrease or a contraction from a gap
of at most one. A stopped trajectory at its minimum also satisfies this. -/
def Progress (h h' : ℝ) : Prop :=
  h' ≤ h - 1/1024 ∨ (h ≤ 1 ∧ h' ≤ (63/64)*h)

/-- Count the damped steps and retain a geometric bound indexed by the
number of constant-step iterations. -/
theorem count_steps {h : ℕ → ℝ} {T : ℕ}
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress (h t) (h (t+1))) :
    ∃ d s : ℕ, d + s = T ∧ h T ≤ h 0 - (d:ℝ)/1024 ∧
      (0 < s → h T ≤ exp (-(s:ℝ)/64)) := by
  induction T with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨d, s, hds, hb, he⟩ := ih
      (fun j hj => hn j (Nat.le_succ_of_le hj))
      (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    rcases hs t (Nat.lt_succ_self t) with hd | ⟨hu, hc⟩
    · refine ⟨d+1, s, by omega, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith only [hb, hd]
      · intro hp
        linarith only [he hp, hd]
    · have hprev : h t ≤ exp (-(s:ℝ)/64) := by
        rcases Nat.eq_zero_or_pos s with h0 | hp
        · simpa [h0] using hu
        · exact he hp
      refine ⟨d, s+1, by omega, ?_, ?_⟩
      · linarith only [hb, hc, hn t (Nat.le_succ t)]
      · intro _
        rw [Nat.cast_succ, show -((s:ℝ)+1)/64 = -1/64 + -(s:ℝ)/64 by ring, Real.exp_add]
        have hr : (63:ℝ)/64 ≤ exp (-1/64) := by
          linarith only [Real.add_one_le_exp (-1/64)]
        exact hc.trans (mul_le_mul hr hprev (hn t (Nat.le_succ t)) (Real.exp_pos _).le)

/-- The iteration bound holds even if the two cases alternate. -/
theorem progress_rate {h : ℕ → ℝ} {T : ℕ} {ε : ℝ}
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress (h t) (h (t+1)))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 1024 * h 0 + 64 * log (1/ε) ≤ (T:ℝ)) : h T ≤ ε := by
  obtain ⟨d, s, hds, hd, he⟩ := count_steps hn hs
  have hb : (d:ℝ) ≤ 1024 * h 0 := by linarith only [hd, hn T le_rfl]
  have hc : (d:ℝ) + (s:ℝ) = (T:ℝ) := by exact_mod_cast hds
  have hlog : 0 ≤ log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr h1)
  rcases Nat.eq_zero_or_pos s with hz | hp
  · rw [hz, Nat.cast_zero] at hc
    linarith only [hd, hc, hT, hlog, hε]
  refine (he hp).trans ?_
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one] at hT
  exact (Real.exp_le_exp.mpr (show -(s:ℝ)/64 ≤ log ε by
    linarith only [hT, hb, hc])).trans_eq (Real.exp_log hε)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f l : E → ℝ} {g : E → E} {H : E → E → ℝ}
    {x u w : E} {v : ℕ → E → E} {T : ℕ} {ε : ℝ}

noncomputable def newtonStep (g : E → E) (x w : E) : E :=
  if g x = 0 then x else x - damping (inner ℝ (g x) w) • w

/-- Algorithm 14. The direction oracle may use a different estimate at
each step. A vanishing gradient leaves the returned point fixed. -/
noncomputable def robustNewton (g : E → E) (v : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t+1 =>
    let a := robustNewton g v x₀ t
    newtonStep g a (v t a)

/-- Both the inverse-Hessian sandwich and the relative direction error
criterion give these two bounds. -/
def GoodDirection (g : E → E) (H : E → E → ℝ) (l : E → ℝ) (x w : E) : Prop :=
  g x ≠ 0 → l x ^ 2 / 2 ≤ inner ℝ (g x) w ∧ H x w ^ 2 ≤ 2 * inner ℝ (g x) w

/-- The sampled direction criterion. Here R is a square root of the
Hessian at x and p is the exact Newton direction at that point. -/
theorem good_of_error (m : NewtonModel K f g H l u) (hx : x ∈ K)
    {R : E →ₗ[ℝ] E} {p : E} (hn : ∀ a, H x a = ‖R a‖)
    (hgrad : ∀ a, inner ℝ (R p) (R a) = inner ℝ (g x) a)
    (hl : l x = ‖R p‖) (he : ‖R (w-p)‖ ≤ l x / 2) : GoodDirection g H l x w := by
  intro _
  have hd := (abs_le.mp (m.dual x hx (w-p))).1
  have hp := hgrad p
  rw [real_inner_self_eq_norm_sq, ← hl] at hp
  rw [inner_sub_right, hn] at hd
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [map_sub, norm_sub_sq_real, real_inner_comm (R p), hgrad, ← hl] at hs
  constructor
  · linarith only [hd, hp, mul_le_mul_of_nonneg_left he (m.nonneg x hx)]
  · rw [hn]
    linarith only [hs, sq_nonneg (l x)]

/-- In the matrix version, A is the Hessian, J its inverse and B the
approximation. Test positivity of B on A(Bg) − 2g to prove the norm
bound without assuming the two matrices commute. -/
theorem good_of_sandwich {A B J : E →ₗ[ℝ] E}
    (hn : ∀ a, H x a ^ 2 = inner ℝ (A a) a)
    (hl : l x ^ 2 = inner ℝ (g x) (J (g x)))
    (hi : ∀ a, J (A a) = a) (hj : ∀ a, A (J a) = a)
    (hs : ∀ a b, inner ℝ a (B b) = inner ℝ (B a) b)
    (hlo : ∀ a, inner ℝ a (J a) / 2 ≤ inner ℝ a (B a))
    (hup : ∀ a, inner ℝ a (B a) ≤ 2 * inner ℝ a (J a)) :
    GoodDirection g H l x (B (g x)) := by
  intro _
  refine ⟨by rw [hl]; exact hlo _, ?_⟩
  let z := A (B (g x))
  have hpos (a : E) : 0 ≤ inner ℝ a (B a) := by
    have h := hn (J a)
    rw [hj] at h
    linarith only [hlo a, h, sq_nonneg (H x (J a))]
  have hh := hpos (z - (2:ℝ) • g x)
  have hc : inner ℝ (g x) (B z) = inner ℝ z (B (g x)) := by
    rw [hs, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hc] at hh
  have hz : J z = B (g x) := hi _
  have hu := hup z
  rw [hz] at hu
  rw [hn]
  change inner ℝ z (B (g x)) ≤ _
  linarith only [hh, hu]

theorem newton_step (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hw : GoodDirection g H l x w) :
    newtonStep g x w ∈ K ∧ Progress (f x - f u) (f (newtonStep g x w) - f u) := by
  by_cases hz : g x = 0
  · rw [newtonStep, ite_eq_left hz]
    have he := le_antisymm (m.stationary hx hz) (m.minimum x hx)
    exact ⟨hx, Or.inr (by simp [he])⟩
  obtain ⟨hl, hv⟩ := hw hz
  let q := inner ℝ (g x) w
  have hp := m.pos x hx hz
  have hq : 0 < q := lt_of_lt_of_le (by positivity : 0 < l x ^ 2 / 2) hl
  obtain ⟨hη, h8, hstep⟩ := short_step hq hv
  obtain ⟨hmem, ht⟩ := m.local_taylor hx w hη.le hstep
  rw [newtonStep, ite_eq_right hz]
  refine ⟨hmem, ?_⟩
  change l x ^ 2 / 2 ≤ q at hl
  change H x w ^ 2 ≤ 2*q at hv
  change f (x - damping q • w) - f x ≤ -damping q * q + damping q ^ 2 * H x w ^ 2 at ht
  change Progress (f x - f u) (f (x - damping q • w) - f u)
  have hd : (f (x - damping q • w) - f u) - (f x - f u) ≤ -damping q * q / 2 := by
    linarith only [ht, mul_le_mul_of_nonneg_left hv (sq_nonneg (damping q)),
      mul_nonneg (mul_nonneg hη.le hq.le) (sub_nonneg.mpr h8), mul_nonneg hη.le hq.le]
  rcases le_or_gt (1/8) (√q) with hbig | hsmall
  · exact Or.inl (damped_decrease hq hbig hd)
  · have hs : q ≤ 1/64 := by
      have ha := Real.sqrt_nonneg q
      nlinarith only [Real.sq_sqrt hq.le, mul_nonneg (sub_nonneg.mpr hsmall.le)
        (add_nonneg (by norm_num : (0:ℝ) ≤ 1/8) ha)]
    have hl' : l x ≤ 1/2 := by nlinarith only [hl, hs, sq_nonneg (l x - 1/2)]
    have hg := m.small_gap hx hl'
    have hη' : damping q = 1/8 := by
      apply min_eq_left
      rw [le_div_iff₀ (by positivity)]
      linarith only [hsmall]
    rw [hη'] at hd ⊢
    exact Or.inr ⟨by linarith only [hg, hl, hs], by linarith only [hd, hg, hl]⟩

/-- Robust Newton with the actual initial gap. The hypotheses on directions
concern only the path up to time T. The first contracting step already counts. -/
theorem robustNewton_rate (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 1024 * (f x - f u) + 64 * log (1/ε) ≤ (T:ℝ)) :
    f (robustNewton g v x T) - f u ≤ ε := by
  let a := robustNewton g v x
  have mem (t : ℕ) (ht : t ≤ T) : a t ∈ K := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      have ha := ih (by omega)
      exact (newton_step m ha (hv t ht ha)).1
  exact progress_rate (h := fun t => f (a t) - f u)
    (fun t ht => sub_nonneg.mpr (m.minimum _ (mem t ht)))
    (fun t ht => (newton_step m (mem t ht.le) (hv t ht (mem t ht.le))).2) hε h1 hT

/-- Theorem 10.5. An upper bound M on the initial gap suffices.
Compare the integer iteration count directly with the real threshold. -/
theorem robustNewton_bound (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε < 1) {M : ℝ} (hM : f x - f u ≤ M)
    (hT : 1024 * M + 64 * log (1/ε) ≤ (T:ℝ)) :
    f (robustNewton g v x T) - f u ≤ ε :=
  robustNewton_rate m hx hv hε h1.le (by linarith only [hM, hT])

/-- Compatibility with the rounded bound in earlier versions of the notes. -/
theorem robustNewton_ceiling (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε ≤ 1) {M : ℝ} (hM : f x - f u ≤ M)
    (hT : ⌈1024 * M⌉₊ + 1 + ⌈64 * log (1/ε)⌉₊ ≤ T) :
    f (robustNewton g v x T) - f u ≤ ε := by
  have ht : ((⌈1024 * M⌉₊ + 1 + ⌈64 * log (1/ε)⌉₊ : ℕ) : ℝ) ≤ (T:ℝ) :=
    Nat.cast_le.mpr hT
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at ht
  exact robustNewton_rate m hx hv hε h1 (by
    linarith only [hM, ht, Nat.le_ceil (1024 * M), Nat.le_ceil (64 * log (1/ε))])

/-- Algorithm 15 with step size 1/2. The map solve applies the inverse
of the fixed positive definite preconditioner to the supplied gradient. -/
noncomputable def preconditioned (solve g : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t+1 =>
    let a := preconditioned solve g x₀ t
    a - (1/2 : ℝ) • solve (g a)

/-- The first-order implications of the comparison P/2 ≤ Hess f ≤ 2P
on the domain of the iterates. -/
structure FixedModel (K : Set E) (f : E → ℝ) (g solve : E → E) (P : E →ₗ[ℝ] E)
    (u : E) : Prop where
  opt : u ∈ K
  minimum : ∀ x ∈ K, f u ≤ f x
  positive : ∀ a, 0 ≤ inner ℝ (P a) a
  symmetric : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b)
  inverse : ∀ x ∈ K, P (solve (g x)) = g x
  lower : ∀ x ∈ K, ∀ y ∈ K,
    f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) / 4 ≤ f y
  upper : ∀ x ∈ K, ∀ y ∈ K,
    f y ≤ f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x)

variable {solve : E → E} {P : E →ₗ[ℝ] E}

theorem preconditioned_step (m : FixedModel K f g solve P u) (hx : x ∈ K)
    (hy : x - (1/2 : ℝ) • solve (g x) ∈ K) :
    f (x - (1/2 : ℝ) • solve (g x)) - f u ≤ (3/4) * (f x - f u) := by
  have hinv := m.inverse x hx
  have hq := m.positive ((u-x) + (2:ℝ) • solve (g x))
  have hs : inner ℝ (P (u-x)) (solve (g x)) = inner ℝ (g x) (u-x) := by
    rw [m.symmetric, hinv, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hinv, hs] at hq
  have hu := m.upper x hx _ hy
  rw [sub_right_comm x _ x, sub_self, zero_sub] at hu
  simp only [map_neg, map_smul, hinv, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right] at hu
  linarith only [hq, hu, m.lower x hx u m.opt]

/-- Lemma 10.7. The local model only has to hold on a set containing
the initial point, the trajectory and the minimizer. -/
theorem preconditioned_rate (m : FixedModel K f g solve P u)
    (hm : ∀ t ≤ T, preconditioned solve g x t ∈ K) :
    f (preconditioned solve g x T) - f u ≤
      (f x - f u) * exp (-(T:ℝ)/8) := by
  induction T with
  | zero => simp [preconditioned]
  | succ t ih =>
    have prev := ih (fun i hi => hm i (Nat.le_succ_of_le hi))
    have hx := hm t (Nat.le_succ t)
    have h := preconditioned_step m hx (hm (t+1) le_rfl)
    have hr : (3:ℝ)/4 ≤ exp (-1/8) := by
      linarith only [Real.add_one_le_exp (-1/8)]
    rw [Nat.cast_succ, show -((t:ℝ)+1)/8 = -1/8 + -(t:ℝ)/8 by ring, Real.exp_add,
      ← mul_assoc, mul_comm (f x - f u), mul_assoc]
    exact h.trans (mul_le_mul hr prev (sub_nonneg.mpr (m.minimum _ hx)) (Real.exp_pos _).le)

end LeanOptML.Chapter10
