# Optimization for Machine Learning in Lean

[![Lean proofs](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml)

A Lean 4 companion to Elad Hazan’s *Optimization for Machine Learning*. Work begins with Chapter 2.

## The Polyak step

Can a single step-size rule adapt to both smoothness and strong convexity without knowing either parameter? The [best-iterate theorem](LeanOptML/Chapter02.lean#L75) gives one index that satisfies every applicable bound. It uses the optimal value and the observed subgradients.

| Assumptions in addition to convexity | Upper bound on the best gap |
| --- | --- |
| Subgradients bounded by $G$ along the run | $G d_0 / \sqrt{T}$ |
| $\beta$-smooth | $2\beta d_0^2 / T$ |
| $\alpha$-strongly convex with bounded subgradients | $3 G^2 / (\alpha T)$ |
| Both curvature bounds | $\beta d_0^2 (1-\alpha/(4\beta))^T$ |

Here $d_0$ is the initial distance to a minimizer. The two smooth estimates require no bound on the subgradients.

## Chapter 2

The [Lean module](LeanOptML/Chapter02.lean) links the lecture notes to the following declarations. The numbering tracks the manuscript under review.

| Result | Declaration |
| --- | --- |
| 2.1 · Projection | `projection_distance` |
| 2.2 · First-order optimality | `optimality` |
| 2.3 · Distance, value and gradient norm | `strong_comparisons`, `smooth_comparisons` |
| Algorithm 1 · Polyak update | [`polyak`](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter02/Polyak.lean#L100), `step_at_optimum` |
| 2.4 · Convergence | `polyak_rates` |
| 2.5 · One-step decrease | `polyak_step` |

## Checking the proofs

With Git, Bash and [elan](https://lean-lang.org/install/) installed, run

```sh
git clone https://github.com/eladhazan/LeanOptML.git
cd LeanOptML
bash scripts/check.sh
```

The check builds the proofs, audits their axioms and replays the compiled module. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

The project imports [LeanOCO](https://github.com/eladhazan/LeanOCO/tree/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter02) for projection, first-order models and the Polyak trajectory. It uses [Mathlib](https://github.com/leanprover-community/mathlib4) for analysis and [Sebastian Pokutta’s Frank–Wolfe calculus in Lemmata](https://github.com/ZIB-IOL/lemmata/blob/f6a79862b77d3a62cd086e99bfae23c05e3fbed8/lean/Lemmata/FrankWolfe/Proof/Calculus.lean) to obtain the quadratic upper model from a Lipschitz derivative.

### Using other optimization libraries

The [strong convexity lemma](LeanOptML/StrongConvexity.lean#L25) accepts Mathlib’s `StrongConvexOn` on a convex set and any supporting vector there. It gives the quadratic lower bound used in the notes, including at a boundary point. The companion theorem `lowerModel_of_strongConvexOn` turns that statement into LeanOCO’s model for unconstrained problems.

[Optlib](https://github.com/optsuite/optlib#code-explanations) contributed gradient and strong convexity results to Mathlib. We use those shared definitions directly. For the differentiable version of the supporting inequality, see also [Optlib’s Strong_Convex_second_lower](https://github.com/optsuite/optlib/blob/main/Optlib/Convex/StronglyConvex.lean#L161).
