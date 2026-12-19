# Optimization for Machine Learning · Proof index

The numbering follows Chapters 1–6 of the lecture notes. Click a declaration to open its proof or definition. Links to LeanOCO use the revision fixed in the [Lake configuration](../lakefile.toml). The notes use one-based round numbers for several algorithms whose Lean trajectories start at zero.

| Number | Lean declaration | Source |
| --- | --- | --- |
| 1.1 | [maxCut\_reduction](../LeanOptML/Chapter01.lean#L103) | LeanOptML |
| 2.1 | [projection\_distance](../LeanOptML/Chapter02.lean#L26) | LeanOptML |
| 2.2 | [optimality](../LeanOptML/Chapter02.lean#L31) | LeanOptML |
| 2.3 | [strong\_comparisons](../LeanOptML/Chapter02.lean#L47) | LeanOptML |
| 2.4 | [polyak\_book\_rates](../LeanOptML/Sequence.lean#L199) | LeanOptML |
| 2.5 | [sequence\_rates](../LeanOptML/Sequence.lean#L93) | LeanOptML |
| 3.1 | [backpropagation](../LeanOptML/Backprop.lean#L197) | LeanOptML |
| 3.2 | [gd\_stationarity](../LeanOptML/Chapter03.lean#L45) | LeanOptML |
| 3.3 | [convex\_gap](../LeanOptML/Chapter03.lean#L75) | LeanOptML |
| 3.4 | [sgd\_stationarity](../LeanOptML/Chapter03.lean#L119) | LeanOptML |
| 4.1 | [random\_iterate](../LeanOptML/Chapter04.lean#L53) | LeanOptML |
| 4.2 | [online\_gradient\_descent](../LeanOptML/Chapter04.lean#L104) | LeanOptML |
| 4.3 | [measure\_expected\_regret\_lower\_bound](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/MeasureLowerBound.lean#L48) | LeanOCO |
| 4.4 | [strongly\_convex](../LeanOptML/Chapter04.lean#L120) | LeanOptML |
| 4.5 | [stochastic\_gradient\_descent](../LeanOptML/Chapter04.lean#L183) | LeanOptML |
| 5.1 | [deterministic\_lower\_bound](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Experts.lean#L32) | LeanOCO |
| 5.2 | [expert\_guarantees](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Majority.lean#L152) | LeanOCO |
| 5.3 | [weighted\_majority](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Majority.lean#L143) | LeanOCO |
| 5.4 | [rwm](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Majority.lean#L110) | LeanOCO |
| 5.5 | [hedge](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Experts.lean#L119) | LeanOCO |
| 5.6 | [bregman](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Bregman.lean#L22) | LeanOCO |
| 5.7 | [agile\_regret](../LeanOptML/Chapter05.lean#L80) | LeanOptML |
| 6.1 | [trace\_increment](../LeanOptML/Chapter06.lean#L34) | LeanOptML |
| 6.2 | [trace\_optimum](../LeanOptML/Chapter06.lean#L80) | LeanOptML |
| 6.3 | [full\_adagrad](../LeanOptML/Chapter06.lean#L164) | LeanOptML |
| 6.4 | [full\_benchmark](../LeanOptML/Chapter06.lean#L128) | LeanOptML |
| 6.5 | [full\_regret\_trace](../LeanOptML/Chapter06.lean#L153) | LeanOptML |
| 6.6 | [full\_energy](../LeanOptML/Chapter06.lean#L136) | LeanOptML |
| 6.7 | [metric\_drift](../LeanOptML/Chapter06.lean#L147) | LeanOptML |
| 6.8 | [diagonal\_adagrad](../LeanOptML/Chapter06.lean#L177) | LeanOptML |
| Algorithm 1 | [polyak](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter02/Polyak.lean#L100) | LeanOCO |
| Algorithm 2 | [gd\_stationarity](../LeanOptML/Chapter03.lean#L45) | LeanOptML |
| Algorithm 3 | [sgd\_stationarity](../LeanOptML/Chapter03.lean#L119) | LeanOptML |
| Algorithm 4 | [ogd](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/OGD.lean#L24) | LeanOCO |
| Algorithm 5 | [sgd](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/SGD.lean#L31) | LeanOCO |
| Algorithm 6 | [hedge](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter01/Experts.lean#L119) | LeanOCO |
| Algorithm 7 | [IsRFTLRun](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/RFTL.lean#L27) | LeanOCO |
| Algorithm 8 | [IsAgileOMDRun](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/MirrorDescent.lean#L25) | LeanOCO |
| Algorithm 9 | [fullAdaGrad](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Full.lean#L80) | LeanOCO |
| Algorithm 10 | [diagAdaGrad](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Diagonal.lean#L130) | LeanOCO |

## Reading the statements

- **Chapter 1.** Each undirected edge is stored once. The proof gives the integer quadratic instance, the exact threshold equivalence and equality of the optimal values, with both randomized and deterministic rounding. The known NP-hardness of MAX-CUT and the underlying bit-cost model are external inputs.
- **Chapter 2.** The two parts of Lemma 2.3 use [strong convexity](../LeanOptML/Chapter02.lean#L47) and [smoothness](../LeanOptML/Chapter02.lean#L53). The [supporting inequality](../LeanOptML/StrongConvexity.lean#L25) is derived from Mathlib strong convexity. The general recurrence of Lemma 2.5 only needs to hold while the current gap is positive.
- **Chapter 3.** Backpropagation uses a register program of weighted accumulations and differentiable scalar operations. Arithmetic, register access and scalar derivatives have unit cost. The [empirical loss result](../LeanOptML/Backprop.lean#L210) sums the visits over all examples. Lemma 3.3 also gives the [strongly convex bound](../LeanOptML/Chapter03.lean#L83). Theorem 3.4 bounds the expected average of squared gradient norms before each update, which equals the expectation at an independent uniform index. The stochastic model states measurability and integrability conditions explicitly and tests unbiasedness against the current gradient.
- **Chapter 4.** For Lemma 4.1 an independent uniform index averages the risks of the predictions, including repeated predictions. The fresh-example identity uses product integration. Theorem 4.3 uses the one-dimensional instance of the random-sign lower bound, which suffices for the worst-case claim.
- **Chapter 5.** The prediction and expert guarantees are reused directly. Algorithm 8 has an [agile version](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/MirrorDescent.lean#L25) and a [lazy version](https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Bregman.lean#L120). The latter is equivalent to linearized RFTL. Theorem 5.7 takes the local dual pairing and the lower bound on the reverse divergence as hypotheses. It requires a gradient of the regularizer at the plays and allows a boundary comparator.
- **Chapter 6.** The matrix lemmas use positive semidefinite roots. A linear solve expresses the range condition for a singular matrix. The [cost identity](../LeanOptML/Chapter06.lean#L66) shows why the choice of solution does not matter. The two benchmark minima concern the gradients observed by the run. The bounds with positive diameter apply to nontrivial domains. Regret on a singleton is zero.

Exercises, bibliographic claims, and unnumbered examples lie outside this index. The build replays the Lean declarations and audits their axioms. The PDF prose itself is not machine-checked.
