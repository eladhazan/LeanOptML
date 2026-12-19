module

public import LeanOCO.Chapter07.Offline
public import Lemmata.FrankWolfe.Proof.Sequences
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

/-!
# Optimization for Machine Learning · Chapter 9

Algorithm 13 uses the Hilbert-space iterates of Sebastian Pokutta's
*Frank–Wolfe: the core*. We combine the one-step estimate from LeanOCO
with the open-loop recurrence of Lemmata. Index zero is the first point
in the notes. All bounds begin after at least one update.
-/

@[expose] public section

namespace LeanOptML.Chapter09

open Lemmata.FrankWolfe.Hilbert
open scoped Gradient

/-- Step from the book's iterate t + 1 to t + 2. -/
noncomputable def weight (H : ℝ) (t : ℕ) : ℝ :=
  min 1 (2 * H / ((t : ℝ) + 1))

theorem weight_mem {H : ℝ} (hH : 1 ≤ H) (t : ℕ) :
    weight H t ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- Handle all full steps before applying Pokutta's open-loop recurrence
with a = 2H and offset 1. No bound on the initial gap is needed. -/
theorem clipped_rate {h : ℕ → ℝ} {H c : ℝ} {T : ℕ}
    (hH : 1 ≤ H) (hc : 0 ≤ c)
    (hrec : ∀ t, h (t + 1) ≤ (1 - weight H t) * h t + c * weight H t ^ 2)
    (hT : 0 < T) :
    h T ≤ 4 * H * c / ((T : ℝ) + 1) := by
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have full : ∀ t : ℕ, 0 < t → (t : ℝ) ≤ 2 * H →
      h t ≤ 4 * H * c / ((t : ℝ) + 1) := by
    rintro (_ | t) ht ht'
    · exact (Nat.lt_irrefl 0 ht).elim
    rw [Nat.cast_succ] at ht' ⊢
    have hw : weight H t = 1 :=
      min_eq_left ((one_le_div (by positivity : 0 < (t : ℝ) + 1)).mpr ht')
    have step := hrec t
    rw [hw, sub_self, zero_mul, one_pow, mul_one, zero_add] at step
    refine step.trans ?_
    rw [le_div_iff₀ (by positivity), mul_comm c]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht', hH]) hc
  let S := ⌊2 * H⌋₊
  have hS : 0 < S := Nat.floor_pos.mpr (by linarith only [hH])
  have hlow : (S : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hupp : 2 * H ≤ (S : ℝ) + 1 := (Nat.lt_floor_add_one (2 * H)).le
  rcases le_total T S with ht | ht
  · exact full T hT ((show (T : ℝ) ≤ S by exact_mod_cast ht).trans hlow)
  have hB : c * (2 * H) ^ 2 ≤ (2 * H - 1) * (4 * H * c) := by
    linarith only [mul_nonneg (mul_nonneg hp.le hc) (sub_nonneg.mpr hH)]
  refine Lemmata.FrankWolfe.rate_of_openLoop_recursion
    (by linarith only [hH]) hupp (by positivity) hB (full S hS hlow) ?_ T ht
  intro t hst
  have hst' : (S : ℝ) ≤ t := by exact_mod_cast hst
  have hw : weight H t = 2 * H / ((t : ℝ) + 1) :=
    min_eq_right ((div_le_one (by positivity : 0 < (t : ℝ) + 1)).mpr
      (by linarith only [hupp, hst']))
  have step := hrec t
  rw [hw, div_pow, ← mul_div_assoc] at step
  exact step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} {oracle : E → E} {f : E → ℝ} {x₁ u : E} {H β D : ℝ} {T : ℕ}

/-- Algorithm 13 with the schedule of Theorem 9.1. -/
noncomputable def conditionalGradient (oracle : E → E) (f : E → ℝ) (x₁ : E)
    (H : ℝ) : ℕ → E :=
  fwIterates oracle f (fun t _ => weight H t) x₁

/-- The specialization H = 1 is exactly Algorithm 25 from LeanOCO. -/
theorem unit_schedule (oracle : E → E) (f : E → ℝ) (x₁ : E) :
    conditionalGradient oracle f x₁ 1 = LeanOCO.Chapter07.conditionalGradient oracle f x₁ := by
  simp only [conditionalGradient, weight, mul_one, LeanOCO.Chapter07.conditionalGradient,
    LeanOCO.Chapter07.fwWeight]

theorem feasible (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hH : 1 ≤ H) (hx : x₁ ∈ K) (t : ℕ) :
    conditionalGradient oracle f x₁ H t ∈ K := by
  unfold conditionalGradient
  induction t with
  | zero => simpa only [fwIterates] using hx
  | succ t ih =>
    rw [fwIterates]
    exact LeanOCO.Chapter07.fwStep_mem hK ho ih (weight_mem hH t)

/-- Theorem 9.1, for all real H ≥ 1 and every feasible comparator.
The two first-order inequalities need only hold on K. -/
theorem conditionalGradient_rate_on (hK : Convex ℝ K)
    (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ a ∈ K, ∀ b ∈ K, f a + inner ℝ (∇ f a) (b - a) ≤ f b)
    (hs : ∀ a ∈ K, ∀ b ∈ K,
      f b ≤ f a + inner ℝ (∇ f a) (b - a) + β / 2 * ‖b - a‖ ^ 2)
    (hx : x₁ ∈ K) (hu : u ∈ K) (hH : 1 ≤ H) (hT : 0 < T) :
    f (conditionalGradient oracle f x₁ H T) - f u ≤
      2 * β * H * D ^ 2 / ((T : ℝ) + 1) := by
  have h := clipped_rate (h := fun t => f (conditionalGradient oracle f x₁ H t) - f u)
    (c := β / 2 * D ^ 2) hH (by positivity) (T := T) (by
      intro t
      simp only [conditionalGradient, fwIterates]
      exact LeanOCO.Chapter07.fw_descent hK ho hd hβ hl hs
        (feasible hK ho hH hx t) hu (weight_mem hH t)) hT
  exact h.trans_eq (by ring)

/-- A version using the differential assumptions of Lemmata. -/
theorem conditionalGradient_rate (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hf : ConvexOn ℝ Set.univ f)
    {L : NNReal} (hs : Lemmata.FrankWolfe.IsSmooth f L)
    (hx : x₁ ∈ K) (hu : u ∈ K) (hH : 1 ≤ H) (hT : 0 < T) :
    f (conditionalGradient oracle f x₁ H T) - f u ≤
      2 * (L : ℝ) * H * D ^ 2 / ((T : ℝ) + 1) := by
  have hid (a b : E) : inner ℝ (∇ f a) b = fderiv ℝ f a b := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine conditionalGradient_rate_on hK ho hd L.coe_nonneg ?_ ?_ hx hu hH hT
  · intro a _ b _
    rw [hid]
    exact Lemmata.FrankWolfe.add_fderiv_le_of_convexOn hf hs.1 a b
  · intro a _ b _
    rw [hid]
    exact hs.le_quadratic a b

/-- Section 9.2. The observed entries in the first row and first column
are 0, 1, 1. The bottom-right entry d is unobserved. Rank at most one
for a two-by-two matrix is the equation a d = b c. -/
noncomputable def observedLoss (a b c : ℝ) : ℝ :=
  (a ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2) / 2

/-- Every feasible completion has positive loss, yet there are feasible
completions with loss below every positive tolerance. -/
theorem completion_nonattainment :
    (∀ a b c d : ℝ, a * d = b * c → 0 < observedLoss a b c) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b c d : ℝ, a * d = b * c ∧ observedLoss a b c < ε) := by
  constructor
  · intro a b c d h
    unfold observedLoss
    by_contra! hle
    have ha : a = 0 := by
      by_contra ha
      linarith only [hle, sq_pos_of_ne_zero ha, sq_nonneg (b - 1), sq_nonneg (c - 1)]
    rw [ha, zero_mul] at h
    rcases mul_eq_zero.mp h.symm with hb | hc
    · rw [hb] at hle
      linarith only [hle, sq_nonneg a, sq_nonneg (c - 1)]
    · rw [hc] at hle
      linarith only [hle, sq_nonneg a, sq_nonneg (b - 1)]
  · intro ε hε
    refine ⟨Real.sqrt ε, 1, 1, (Real.sqrt ε)⁻¹, ?_, ?_⟩
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
    · unfold observedLoss
      rw [Real.sq_sqrt hε.le]
      linarith only [hε]

end LeanOptML.Chapter09
