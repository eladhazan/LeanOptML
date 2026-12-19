# Optimization for Machine Learning in Lean

[![Lean proofs](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml/badge.svg?branch=leanoptimization-pilot)](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml)

[Browse the proofs](https://www.ehazan.com/LeanOptML/) · [Lecture notes and course materials](https://www.ehazan.com/optml/) · [LeanOCO](https://www.ehazan.com/LeanOCO/)

A Lean 4 companion to Version 1.0 of Elad Hazan’s *Optimization for Machine Learning*. The [proof index](docs/Book.md) covers the numbered results and algorithms of Chapters 1–11. It gives the mathematical assumptions and the exact statement proved in each case.

This pilot uses [LeanOptimization](https://github.com/eladhazan/LeanOptimization) for the first-order reductions, mirror descent, adaptive metrics, variance reduction, acceleration, conditional gradients and Newton estimates in Chapters 4–10. The Lake manifest pins both the shared library and the corresponding LeanOCO pilot.

## Chapters

| Chapter | Main results |
| --- | --- |
| [1. Introduction](LeanOptML/Chapter01.lean) | [Additive hardness](LeanOptML/MaxCut.lean) for smooth quadratic minimization, deterministic rounding and exact attainment on the box |
| [2. Optimization and analysis](LeanOptML/Chapter02.lean) | Projection, optimality and the [general distance recurrence](LeanOptML/Sequence.lean) |
| [3. Stochastic gradient descent](LeanOptML/Chapter03.lean) | [Backpropagation](LeanOptML/Backprop.lean), smooth descent and stationarity in expectation for SGD |
| [4. Generalization and nonsmooth optimization](LeanOptML/Chapter04.lean) | Online-to-batch conversion, upper and lower regret bounds and stochastic optimization |
| [5. Regularization](LeanOptML/Chapter05.lean) | Prediction with expert advice, linearized RFTL and a local mirror descent bound |
| [6. Adaptive regularization](LeanOptML/Chapter06.lean) | Matrix inequalities, full and diagonal AdaGrad with singular metrics |
| [7. Variance reduction](LeanOptML/Chapter07.lean) | [Projected epoch analysis](LeanOptML/Epoch.lean), [finite Azuma–Hoeffding bound](LeanOptML/Azuma.lean) and a shrinking ball with an explicit confidence guarantee |
| [8. Nesterov acceleration](LeanOptML/Chapter08.lean) | Two coupled estimates, a fixed-length phase and the accelerated rate after restarts |
| [9. The conditional gradient method](LeanOptML/Chapter09.lean) | Frank–Wolfe with clipped step sizes for every $H\ge 1$ and a matrix completion example |
| [10. Second-order methods](LeanOptML/Chapter10.lean) | [Self-concordance](LeanOptML/Polarization.lean), [preconditioning](LeanOptML/Preconditioner.lean), [inverse estimators](LeanOptML/Inverse.lean) and [sampling error](LeanOptML/Batch.lean) |
| [11. Hyperparameter optimization](LeanOptML/Chapter11.lean) | [Fourier inversion](LeanOptML/Fourier.lean), [random designs](LeanOptML/Coherence.lean), [LASSO](LeanOptML/Harmonica.lean) and [sparse recovery](LeanOptML/Sensing.lean) |

## Two results from the final chapters

[Robust Newton](LeanOptML/Chapter10.lean) uses the computable pairing of the gradient and the chosen direction. Every step gives either a fixed decrease or geometric contraction. The proof counts both kinds of steps even when they alternate. [The sampled method](LeanOptML/Sampled.lean) uses independent batches of recursive inverse estimates at each iterate.

[Harmonica](LeanOptML/Chapter11.lean) optimizes a noiseless Boolean objective of degree at most $d$ with at most $k$ nonzero coefficients. For a dictionary of $N$ monomials, $T \ge 128 k^2 \ln(20 N^2)$ independent uniform samples suffice with probability at least $0.9$. On one good sample table, the guarantee holds for every $\epsilon>0$ with penalty $T\epsilon/(16k)$ for the sum of squared residuals. The proof bounds the objective error of the returned configuration. The [noisy background result](LeanOptML/Recovery.lean) uses a separate restricted-isometry hypothesis from the literature.

## The Polyak step

The third term of the best-iterate guarantee in Theorem 2.4 is $4 G^2/(\alpha T)$. The [general sequence lemma](LeanOptML/Sequence.lean) gives this constant for the Polyak step by taking $\gamma=1$. The more specific [trajectory theorem](LeanOptML/Chapter02.lean) also gives the stronger constant 3. Both results use the optimal objective value and choose a single iterate for all applicable bounds.

## Sharing the proofs

[LeanOCO](https://github.com/eladhazan/LeanOCO) is a pinned dependency. Where the statements match, this project imports the existing results directly. The new proofs reuse the same notions of projection, first-order models, conditional unbiasedness and online regret. Both AdaGrad theorems use the diameter in the appropriate norm. The bound with coefficient $3/2$ at that step size implies the coefficient 2 in the lecture notes.

Chapter 9 retains the Lemmata iterates and uses the shared clipped schedule. The original proof uses [Lemmata’s open-loop recurrence](https://github.com/ZIB-IOL/lemmata/blob/f6a79862b77d3a62cd086e99bfae23c05e3fbed8/lean/Lemmata/FrankWolfe/Proof/Sequences.lean) after the full steps. At $H=1$ the iterates coincide with those of LeanOCO.

## Checking the proofs

With Git, Bash and [elan](https://lean-lang.org/install/) installed, run

```sh
git clone --branch leanoptimization-pilot https://github.com/eladhazan/LeanOptML.git
cd LeanOptML
bash scripts/check.sh
```

The check builds the proofs, audits their axioms and replays the compiled modules. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

The project imports [LeanOCO](https://github.com/eladhazan/LeanOCO/tree/4598bb716ba9a4b5db69e0592c26bba2a15b6fb1/LeanOCO) for the shared algorithms and proofs. It uses [Mathlib](https://github.com/leanprover-community/mathlib4) for analysis and [Sebastian Pokutta’s Frank–Wolfe calculus in Lemmata](https://github.com/ZIB-IOL/lemmata/blob/f6a79862b77d3a62cd086e99bfae23c05e3fbed8/lean/Lemmata/FrankWolfe/Proof/Calculus.lean) to obtain the quadratic upper model from a Lipschitz derivative.

### Using other optimization libraries

The [strong convexity lemma](LeanOptML/StrongConvexity.lean#L25) accepts Mathlib’s `StrongConvexOn` on a convex set and any supporting vector there. It gives the quadratic lower bound used in the notes, including at a boundary point. The companion theorem `lowerModel_of_strongConvexOn` turns that statement into LeanOCO’s model for unconstrained problems.

[Optlib](https://github.com/optsuite/optlib#code-explanations) contributed gradient and strong convexity results to Mathlib. We use those shared definitions directly. For the differentiable version of the supporting inequality, see also [Optlib’s Strong_Convex_second_lower](https://github.com/optsuite/optlib/blob/main/Optlib/Convex/StronglyConvex.lean#L161).
