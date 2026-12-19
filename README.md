# Optimization for Machine Learning in Lean

[![Lean proofs](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOptML/actions/workflows/lean.yml)

A Lean 4 companion to Elad Hazan’s *Optimization for Machine Learning*. The [proof index](docs/Book.md) covers the numbered results and algorithms of Chapters 1–6. It gives the mathematical assumptions and the exact statement proved in each case.

## Chapters

| Chapter | Main results |
| --- | --- |
| [1. Introduction](LeanOptML/Chapter01.lean) | The MAX-CUT reduction, independent rounding and exact attainment on the box |
| [2. Optimization and analysis](LeanOptML/Chapter02.lean) | Projection, optimality and the [general distance recurrence](LeanOptML/Sequence.lean) |
| [3. Stochastic gradient descent](LeanOptML/Chapter03.lean) | [Backpropagation](LeanOptML/Backprop.lean), smooth descent and stationarity in expectation for SGD |
| [4. Generalization and nonsmooth optimization](LeanOptML/Chapter04.lean) | Online-to-batch conversion, upper and lower regret bounds and stochastic optimization |
| [5. Regularization](LeanOptML/Chapter05.lean) | Prediction with expert advice, linearized RFTL and a local mirror descent bound |
| [6. Adaptive regularization](LeanOptML/Chapter06.lean) | Matrix inequalities, full and diagonal AdaGrad with singular metrics |

## The Polyak step

The third term of the best-iterate guarantee in Theorem 2.4 is $4 G^2/(\alpha T)$. The [general sequence lemma](LeanOptML/Sequence.lean) gives this constant for the Polyak step by taking $\gamma=1$. The more specific [trajectory theorem](LeanOptML/Chapter02.lean) also gives the stronger constant 3. Both results use the optimal objective value and choose a single iterate for all applicable bounds.

## Sharing the proofs

[LeanOCO](https://github.com/eladhazan/LeanOCO) is a pinned dependency. Where the statements match, this project imports the existing results directly. The new proofs reuse the same notions of projection, first-order models, conditional unbiasedness and online regret. Both AdaGrad theorems use the diameter in the appropriate norm. The bound with coefficient $3/2$ at that step size implies the coefficient 2 in the lecture notes.

## Checking the proofs

With Git, Bash and [elan](https://lean-lang.org/install/) installed, run

```sh
git clone https://github.com/eladhazan/LeanOptML.git
cd LeanOptML
bash scripts/check.sh
```

The check builds the proofs, audits their axioms and replays the compiled modules. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

The project imports [LeanOCO](https://github.com/eladhazan/LeanOCO/tree/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO) for the shared algorithms and proofs. It uses [Mathlib](https://github.com/leanprover-community/mathlib4) for analysis and [Sebastian Pokutta’s Frank–Wolfe calculus in Lemmata](https://github.com/ZIB-IOL/lemmata/blob/f6a79862b77d3a62cd086e99bfae23c05e3fbed8/lean/Lemmata/FrankWolfe/Proof/Calculus.lean) to obtain the quadratic upper model from a Lipschitz derivative.

### Using other optimization libraries

The [strong convexity lemma](LeanOptML/StrongConvexity.lean#L25) accepts Mathlib’s `StrongConvexOn` on a convex set and any supporting vector there. It gives the quadratic lower bound used in the notes, including at a boundary point. The companion theorem `lowerModel_of_strongConvexOn` turns that statement into LeanOCO’s model for unconstrained problems.

[Optlib](https://github.com/optsuite/optlib#code-explanations) contributed gradient and strong convexity results to Mathlib. We use those shared definitions directly. For the differentiable version of the supporting inequality, see also [Optlib’s Strong_Convex_second_lower](https://github.com/optsuite/optlib/blob/main/Optlib/Convex/StronglyConvex.lean#L161).
