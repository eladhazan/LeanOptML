module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inverse Hessian estimates

Work with B = I - H/L, Dᵢ = I - Xᵢ and y = g/L. The desired direction u
satisfies y = u - B u. At each depth the sample space is a uniform word
over a finite population of component Hessians. The head is the freshest
sample, so multiplication order matters even for symmetric operators.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Finset Filter Topology

/-- Lemma 10.8. For a scaled positive definite matrix A ≤ I the spectral
condition is ‖1 - A‖ < 1 in operator norm. The sum is a two-sided inverse. -/
theorem inverse_series {R : Type*} [NormedRing R] [CompleteSpace R]
    (A : R) (h : ‖1 - A‖ < 1) :
    Summable (fun n : ℕ => (1 - A)^n) ∧
    A * (∑' n : ℕ, (1 - A)^n) = 1 ∧ (∑' n : ℕ, (1 - A)^n) * A = 1 := by
  refine ⟨summable_geometric_of_norm_lt_one h, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using mul_neg_geom_series (1 - A) h
  · simpa only [sub_sub_cancel] using geom_series_mul_neg (1 - A) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {D : ι → E →ₗ[ℝ] E} {B : E →ₗ[ℝ] E} {y u : E} {r : ℝ}

/-- Sampled product Qⱼ applied to the scaled gradient. -/
noncomputable def sampleProduct (D : ι → E →ₗ[ℝ] E) (y : E) :
    (j : ℕ) → (Fin j → ι) → E
  | 0, _ => y
  | j+1, w => D (w 0) (sampleProduct D y j (Fin.tail w))

/-- Definition 10.9. Sample a depth j of mass p j and an independent word. -/
noncomputable def singleEstimator (D : ι → E →ₗ[ℝ] E) (y : E)
    (p : ℕ → ℝ) (j : ℕ) (w : Fin j → ι) : E :=
  (p j)⁻¹ • sampleProduct D y j w

/-- Definition 10.10. Apply Wⱼ to y using a fresh index at every step. -/
noncomputable def recursiveEstimator (D : ι → E →ₗ[ℝ] E) (y : E) :
    (j : ℕ) → (Fin j → ι) → E
  | 0, _ => y
  | j+1, w => y + D (w 0) (recursiveEstimator D y j (Fin.tail w))

theorem recursiveEstimator_norm (hd : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (y : E) (j : ℕ) (w : Fin j → ι) :
    ‖recursiveEstimator D y j w‖ ≤ ((j : ℝ) + 1) * ‖y‖ := by
  induction j with
  | zero => simp [recursiveEstimator]
  | succ j ih =>
    rw [recursiveEstimator, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have h := (hd (w 0) _).trans (ih (Fin.tail w))
    linarith only [h]

noncomputable def sampleMean [Fintype ι] (f : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

private theorem mean_const [Fintype ι] [Nonempty ι] (x : E) :
    sampleMean (fun _ : ι => x) = x := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sampleMean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc.ne']

private theorem mean_next [Fintype ι] (j : ℕ) (f : (Fin (j+1) → ι) → E) :
    sampleMean f = sampleMean (fun w : Fin j → ι =>
      sampleMean (fun i : ι => f (Fin.cons i w))) := by
  let e := Fin.consEquiv (fun _ : Fin (j+1) => ι)
  unfold sampleMean
  rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    ← e.sum_comp f, Fintype.sum_prod_type, sum_comm, ← smul_sum, smul_smul]
  rfl

private theorem mean_linear [Fintype ι] (B : E →ₗ[ℝ] E) (f : ι → E) :
    sampleMean (fun i => B (f i)) = B (sampleMean f) := by
  rw [sampleMean, sampleMean, map_smul, map_sum]

private theorem mean_add [Fintype ι] [Nonempty ι] (x : E) (f : ι → E) :
    sampleMean (fun i => x + f i) = x + sampleMean f := by
  have h := mean_const (ι := ι) x
  unfold sampleMean at *
  rw [sum_add_distrib, smul_add, h]

private theorem power_bound (ρ : E → ℝ) (hr : 0 ≤ r) (hc : ∀ x, ρ (B x) ≤ r * ρ x)
    (x : E) (j : ℕ) : ρ ((B ^ j) x) ≤ r^j * ρ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ' r, mul_assoc]
    exact (hc ((B ^ j) x)).trans (mul_le_mul_of_nonneg_left ih hr)

variable [Fintype ι] [Nonempty ι]

theorem sampleProduct_mean (hd : ∀ x, sampleMean (fun i => D i x) = B x)
    (y : E) (j : ℕ) :
    sampleMean (sampleProduct D y j) = (B^j) y := by
  induction j with
  | zero =>
    change sampleMean (fun _ : Fin 0 → ι => y) = _
    rw [mean_const, pow_zero]
    rfl
  | succ j ih =>
    rw [mean_next j]
    simp only [sampleProduct, Fin.cons_zero, Fin.tail_cons, hd]
    rw [mean_linear, ih, pow_succ']
    rfl

/-- The expected direction is exactly the truncated series. -/
theorem recursiveEstimator_mean (hd : ∀ x, sampleMean (fun i => D i x) = B x)
    (hu : y = u - B u) (j : ℕ) :
    sampleMean (recursiveEstimator D y j) = u - (B^(j+1)) u := by
  induction j with
  | zero =>
    change sampleMean (fun _ : Fin 0 → ι => y) = _
    rw [mean_const, pow_one]
    exact hu
  | succ j ih =>
    rw [mean_next j]
    simp only [recursiveEstimator, Fin.cons_zero, Fin.tail_cons, mean_add, hd]
    rw [mean_linear, ih, map_sub, hu, pow_succ' B (j+1)]
    change u - B u + (B u - B ((B^(j+1)) u)) = u - B ((B^(j+1)) u)
    exact sub_add_sub_cancel _ _ _

/-- Apply with ρ the local norm and r = 1 - μ. -/
theorem recursiveEstimator_bias (hd : ∀ x, sampleMean (fun i => D i x) = B x)
    (hu : y = u - B u) (ρ : E → ℝ) (hr : 0 ≤ r)
    (hc : ∀ x, ρ (B x) ≤ r * ρ x) (j : ℕ) :
    ρ (u - sampleMean (recursiveEstimator D y j)) ≤ r^(j+1) * ρ u := by
  rw [recursiveEstimator_mean hd hu, sub_sub_cancel]
  exact power_bound ρ hr hc u (j+1)

omit [Fintype ι] [Nonempty ι] in
private theorem power_hasSum (hu : y = u - B u) (hr : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ x, ‖B x‖ ≤ r * ‖x‖) : HasSum (fun j : ℕ => (B^j) y) u := by
  have bound := power_bound (fun x : E => ‖x‖) hr hc
  have hs : Summable (fun j : ℕ => ‖(B^j) y‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (bound y)
      ((summable_geometric_of_lt_one hr hr1).mul_right ‖y‖)
  have he (j : ℕ) : ∑ k ∈ range j, (B^k) y = u - (B^j) u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, hu, map_sub, pow_succ]
      exact sub_add_sub_cancel _ _ _
  have hz : Tendsto (fun j : ℕ => (B^j) u) atTop (𝓝 0) := by
    apply squeeze_zero_norm (bound u)
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const ‖u‖
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs]
  simp only [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub hz

/-- Summing conditional means with their depth probabilities gives u. -/
theorem singleEstimator_mean (hd : ∀ x, sampleMean (fun i => D i x) = B x)
    (hu : y = u - B u) (hr : 0 ≤ r) (hr1 : r < 1) (hc : ∀ x, ‖B x‖ ≤ r * ‖x‖)
    {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) :
    HasSum (fun j => p j • sampleMean (singleEstimator D y p j)) u := by
  have he (j : ℕ) : p j • sampleMean (singleEstimator D y p j) = (B^j) y := by
    rw [← sampleProduct_mean hd]
    unfold sampleMean singleEstimator
    rw [← smul_sum, smul_comm (p j), smul_inv_smul₀ (hp j).ne']
  simp only [he]
  exact power_hasSum hu hr hr1 hc

/-- Integrability for the random-depth estimator. A contractive mean
of the norms suffices, as follows also from a second moment bound. -/
theorem singleEstimator_absolute (hc : ∀ x, sampleMean (fun i => ‖D i x‖) ≤ r * ‖x‖)
    (hr : 0 ≤ r) (hr1 : r < 1) (y : E) {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) :
    Summable (fun j => p j * sampleMean (fun w => ‖singleEstimator D y p j w‖)) := by
  have hb (j : ℕ) : sampleMean (fun w => ‖sampleProduct D y j w‖) ≤ r^j * ‖y‖ := by
    induction j with
    | zero =>
      change sampleMean (fun _ : Fin 0 → ι => ‖y‖) ≤ _
      rw [mean_const, pow_zero, one_mul]
    | succ j ih =>
      rw [mean_next j]
      simp only [sampleProduct, Fin.cons_zero, Fin.tail_cons]
      refine le_trans (b := r * sampleMean (fun w => ‖sampleProduct D y j w‖)) ?_ ?_
      · unfold sampleMean
        simp only [smul_eq_mul]
        rw [mul_left_comm r, mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun w _ => hc (sampleProduct D y j w)
      · rw [pow_succ' r, mul_assoc]
        exact mul_le_mul_of_nonneg_left ih hr
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_geometric_of_lt_one hr hr1).mul_right ‖y‖)
  · unfold sampleMean
    rw [smul_eq_mul]
    have := hp j
    positivity
  · simp only [singleEstimator, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le)]
    unfold sampleMean
    rw [smul_eq_mul, ← mul_sum, mul_left_comm (p j), mul_inv_cancel_left₀ (hp j).ne']
    exact hb j

end LeanOptML.Chapter10
