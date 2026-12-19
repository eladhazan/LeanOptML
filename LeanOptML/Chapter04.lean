module

public import LeanOCO.Chapter03.MeasureLowerBound
public import LeanOCO.Chapter03.MeasureSGD
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Optimization for Machine Learning · Chapter 4

The online-to-batch result draws a **round** uniformly, including repeated
decisions with their multiplicity. The hypotheses allow an arbitrary law of
examples. We need independence only between a prediction and its current
example. The projected updates, sign-game lower bound and noisy gradient
model are those of LeanOCO. Round zero is the first round in the notes.
-/

@[expose] public section

namespace LeanOptML.Chapter04

open Finset MeasureTheory ProbabilityTheory LeanOCO.Chapter03

section Generalization

variable {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]

/-- A fresh example replaces the current loss by the population risk,
even when the current decision is random. -/
theorem fresh_example {X : Ω → H} {Y : Ω → Z} {loss : H × Z → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hlaw : P.map Y = ν)
    (hfresh : IndepFun X Y P) (hi : Integrable loss ((P.map X).prod ν)) :
    Integrable (fun ω => loss (X ω, Y ω)) P ∧
    (∫ ω, ∫ z, loss (X ω, z) ∂ν ∂P) = ∫ ω, loss (X ω, Y ω) ∂P := by
  have he := hfresh.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  rw [hlaw] at he
  have hj : Integrable loss (P.map (fun ω => (X ω, Y ω))) := by
    rw [he]
    exact hi
  refine ⟨hj.comp_measurable (hx.prodMk hy), ?_⟩
  calc
    _ = ∫ h, ∫ z, loss (h, z) ∂ν ∂(P.map X) :=
      (integral_map hx.aemeasurable hi.integral_prod_left.aestronglyMeasurable).symm
    _ = ∫ p, loss p ∂((P.map X).prod ν) := (integral_prod loss hi).symm
    _ = ∫ p, loss p ∂(P.map (fun ω => (X ω, Y ω))) := by rw [he]
    _ = _ := integral_map (hx.prodMk hy).aemeasurable hj.aestronglyMeasurable

/-- Lemma 4.1. The left side is the expectation over an independent
uniform index and the entire run. No convexity or finite hypothesis
space is required. The regret upper bound holds against a fixed u. -/
theorem random_iterate {T : ℕ} (hT : 0 < T) (loss : H × Z → ℝ)
    (X : ℕ → Ω → H) (Y : ℕ → Ω → Z) (u : H) (R : ℝ)
    (hx : ∀ t < T, Measurable (X t)) (hy : ∀ t < T, Measurable (Y t))
    (hlaw : ∀ t < T, P.map (Y t) = ν) (hfresh : ∀ t < T, IndepFun (X t) (Y t) P)
    (hi : ∀ t < T, Integrable loss ((P.map (X t)).prod ν))
    (hu : Integrable (fun z => loss (u, z)) ν)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, loss (X t ω, Y t ω) ≤
      (∑ t ∈ range T, loss (u, Y t ω)) + R) :
    (∑ t ∈ range T, ∫ ω, ∫ z, loss (X t ω, z) ∂ν ∂P) / (T : ℝ) ≤
      (∫ z, loss (u, z) ∂ν) + R / T := by
  have hf (t : ℕ) (ht : t < T) :=
    fresh_example (hx t ht) (hy t ht) (hlaw t ht) (hfresh t ht) (hi t ht)
  have hc (t : ℕ) (ht : t < T) : Integrable (fun z => loss (u, z)) (P.map (Y t)) := by
    rw [hlaw t ht]
    exact hu
  have ia (t : ℕ) (ht : t ∈ range T) :
      Integrable (fun ω => loss (X t ω, Y t ω)) P := (hf t (mem_range.mp ht)).1
  have ib (t : ℕ) (ht : t ∈ range T) :
      Integrable (fun ω => loss (u, Y t ω)) P :=
    (hc t (mem_range.mp ht)).comp_measurable (hy t (mem_range.mp ht))
  have hm := integral_mono_ae (integrable_finsetSum _ ia)
    ((integrable_finsetSum _ ib).add (integrable_const R)) hr
  have ha : (∑ t ∈ range T, ∫ ω, ∫ z, loss (X t ω, z) ∂ν ∂P) =
      ∫ ω, ∑ t ∈ range T, loss (X t ω, Y t ω) ∂P := by
    rw [integral_finsetSum _ ia]
    exact sum_congr rfl fun t ht => (hf t (mem_range.mp ht)).2
  have hb : (∫ ω, ∑ t ∈ range T, loss (u, Y t ω) ∂P) =
      (T : ℝ) * (∫ z, loss (u, z) ∂ν) := by
    rw [integral_finsetSum _ ib]
    calc
      _ = ∑ _t ∈ range T, ∫ z, loss (u, z) ∂ν := by
        apply sum_congr rfl
        intro t ht
        have h := mem_range.mp ht
        rw [← integral_map (hy t h).aemeasurable (hc t h).aestronglyMeasurable, hlaw t h]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hpos : 0 < (T : ℝ) := by positivity
  rw [ha, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_finsetSum _ ib) (integrable_const R), hb,
    integral_const, probReal_univ, one_smul] at hm
  linarith only [hm]

end Generalization

section Online

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {T : ℕ} {D G α : ℝ} {x g : ℕ → E} {f : ℕ → E → ℝ}

/-- Theorem 4.2 (Algorithm 4). The imported result has coefficient 3/2. -/
theorem online_gradient_descent (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      3 * G * D * Real.sqrt T := by
  refine (run.regret_le_best hK hD hG hd hg hsub).trans ?_
  linarith only [show 0 ≤ G * D * Real.sqrt T by positivity]

/- Theorem 4.3. The independent random signs already give the expectation
lower bound in dimension one. The second version fixes one sequence in
advance, even for an arbitrary independent random seed. -/
export LeanOCO.Chapter03 (measure_expected_regret_lower_bound measure_regret_lower_bound)

/-- Theorem 4.4. Keep the actual squared gradients in the intermediate
bound. Indices start at zero, so the first denominator is 2α. -/
theorem strongly_convex (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      (∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1))) ∧
    (∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1))) ≤
      G ^ 2 / (2 * α) * (1 + Real.log T) := by
  constructor
  · let _ : Nonempty K := ⟨⟨x 0, run.start⟩⟩
    apply sub_le_comm.mp
    apply le_ciInf
    intro z
    let u : E := z.val
    have hu : u ∈ K := z.property
    let p : ℕ → ℝ := fun t => α * t * ‖x t - u‖ ^ 2 / 2
    have step : ∀ t ∈ range T, f t (x t) - f t u ≤
        p t - p (t+1) + ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1)) := by
      intro t ht
      have h := mem_range.mp ht
      have hη : 0 < ogdStrongRate α t := by unfold ogdStrongRate; positivity
      have hw : ogdStrongRate α t * (α * ((t : ℝ) + 1)) = 1 := by
        unfold ogdStrongRate
        field_simp
      have hin := run.two_inner_le hK hu h (le_refl ‖g t‖) hη hw
      have ht' := hsub t h u hu
      rw [norm_sub_rev u (x t), show u - x t = -(x t - u) by abel, inner_neg_right] at ht'
      have he : ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1)) =
          ogdStrongRate α t * ‖g t‖ ^ 2 / 2 := by
        unfold ogdStrongRate
        field_simp <;> ring
      rw [he]
      simp only [p, Nat.cast_succ]
      linarith only [hin, ht']
    have hs := sum_le_sum step
    rw [sum_sub_distrib, sum_add_distrib, sum_range_sub' p] at hs
    have hp : 0 ≤ p T := by unfold p; positivity
    rw [show p 0 = 0 by simp [p], zero_sub] at hs
    exact sub_le_comm.mp (hs.trans (add_le_of_nonpos_left (neg_nonpos.mpr hp)))
  · calc
      _ ≤ G ^ 2 / (2 * α) * (harmonic T : ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
        simp only [Nat.cast_succ]
        apply sum_le_sum
        intro t ht
        calc
          _ ≤ G ^ 2 / (2 * α * ((t : ℝ) + 1)) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2) (by positivity)
          _ = _ := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) (by positivity)

end Online

section Stochastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set E} {T : ℕ} {D G : ℝ} {f : E → ℝ} {grad : E → E}
    {x g : Ω → ℕ → E}

/-- Theorem 4.5 (Algorithm 5). Only the second moment is bounded.
The imported inequality even gives the smaller coefficient 3/2. -/
theorem stochastic_gradient_descent (hne : K.Nonempty)
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, LeanOCO.Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, ∀ u ∈ K, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤
      (⨅ z : K, f z.val) + 3 * G * D / Real.sqrt T := by
  refine (sgd_measure_bound_best hne run hf hD hG hT hd hsub hunb hi he hs hg).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith only [Real.sqrt_nonneg (T : ℝ)]))

end Stochastic

end LeanOptML.Chapter04

