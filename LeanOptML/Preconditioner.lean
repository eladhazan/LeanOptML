module

public import LeanOptML.Chapter10

/-!
# Chapter 10 · From Hessian comparison to the fixed-preconditioner rate

For a fixed matrix P, integrate the directional bounds P/2 ≤ Hess f ≤ 2P
along line segments in the domain. The resulting models apply directly
to the update in Algorithm 15.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Set

/-- A lower bound on the second derivative along a unit time interval
gives the quadratic lower bound at its right endpoint. -/
theorem chord_lower {F G : ℝ → ℝ} {r : ℝ}
    (hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Icc (0:ℝ) 1, ∃ c, HasDerivAt G c t ∧ r ≤ c) :
    F 0 + G 0 + r/2 ≤ F 1 := by
  let A (t : ℝ) := G t - t * r
  have ha : MonotoneOn A (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    obtain ⟨c, hc, hb⟩ := hG t ht
    refine ⟨_, hc.sub ((hasDerivAt_id' t).mul_const r), ?_⟩
    rw [one_mul]
    exact sub_nonneg.mpr hb
  let B (t : ℝ) := F t - t * G 0 - t^2 * (r/2)
  have hb : MonotoneOn B (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    refine ⟨_, ((hF t ht).sub ((hasDerivAt_id' t).mul_const (G 0))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (r/2)), ?_⟩
    have h := ha (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [A, zero_mul, sub_zero] at h
    norm_num
    linarith only [h]
  have h := hb (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [B] at h
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f : E → ℝ} {g solve : E → E} {P : E →ₗ[ℝ] E}
    {x u : E} {T : ℕ}

/-- The Hessian bounds are given in quadratic-form order, evaluated on
the directions of all lines through each point of the domain. -/
structure HessianComparison (K : Set E) (f : E → ℝ) (g : E → E)
    (P : E →ₗ[ℝ] E) : Prop where
  convex : Convex ℝ K
  grad : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    HasDerivAt (fun s : ℝ => f (x + s • w)) (inner ℝ (g (x + t • w)) w) t
  hess : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    ∃ c, HasDerivAt (fun s : ℝ => inner ℝ (g (x + s • w)) w) c t ∧
      inner ℝ (P w) w / 2 ≤ c ∧ c ≤ 2 * inner ℝ (P w) w

theorem HessianComparison.models (h : HessianComparison K f g P)
    {y : E} (hx : x ∈ K) (hy : y ∈ K) :
    f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) / 4 ≤ f y ∧
    f y ≤ f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) := by
  let w := y-x
  let F (t : ℝ) := f (x + t • w)
  let G (t : ℝ) := inner ℝ (g (x + t • w)) w
  let q := inner ℝ (P w) w
  have hy' : x + w = y := by unfold w; abel
  have mem (t : ℝ) (ht : t ∈ Icc 0 1) : x + t • w ∈ K := by
    have hxy := h.convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [← hy', sub_smul, one_smul, smul_add] at hxy
    rw [show x + t • w = x - t • x + (t • x + t • w) by abel]
    exact hxy
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F (G t) t := h.grad x w t (mem t ht)
  have hl : F 0 + G 0 + (q / 2) / 2 ≤ F 1 := by
    apply chord_lower hd
    intro t ht
    obtain ⟨c, hc, hb, _⟩ := h.hess x w t (mem t ht)
    exact ⟨c, hc, hb⟩
  have hu : -F 0 + -G 0 + (-(2 * q)) / 2 ≤ -F 1 := by
    apply chord_lower (F := fun t => -F t) (G := fun t => -G t) (r := -(2*q))
      (fun t ht => (hd t ht).neg)
    intro t ht
    obtain ⟨c, hc, _, hb⟩ := h.hess x w t (mem t ht)
    exact ⟨-c, hc.neg, neg_le_neg hb⟩
  simp only [F, G, q, zero_smul, add_zero, one_smul, hy'] at hl hu
  unfold w at hl hu
  constructor <;> linarith only [hl, hu]

/-- Lemma 10.7 starting from the Hessian inequalities themselves.
It suffices for the inverse solve to be exact on gradients in K. -/
theorem preconditioned_hessian_rate (h : HessianComparison K f g P)
    (hu : u ∈ K) (hmin : ∀ a ∈ K, f u ≤ f a)
    (hpos : ∀ a, 0 ≤ inner ℝ (P a) a)
    (hs : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hi : ∀ a ∈ K, P (solve (g a)) = g a)
    (hm : ∀ t ≤ T, preconditioned solve g x t ∈ K) :
    f (preconditioned solve g x T) - f u ≤ (f x - f u) * Real.exp (-(T:ℝ)/8) := by
  have m : FixedModel K f g solve P u := ⟨hu, hmin, hpos, hs, hi,
    fun _ ha _ hb => (h.models ha hb).1, fun _ ha _ hb => (h.models ha hb).2⟩
  exact preconditioned_rate m hm

end LeanOptML.Chapter10
