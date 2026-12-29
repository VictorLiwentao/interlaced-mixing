# Theorem A in Lean

[Paper](paper/paper.pdf) · [Main declarations](Interlaced.lean) · [Axiom audit](Audit.lean) · [Forward mixing and noise](LEAN-CUT.md)

**`Interlaced.theoremA` proves Theorem A for an explicit process, with no hypotheses.** The probability measure is `Interlaced.Process.P` and the sequence of real-valued observations is `Interlaced.Process.X`. Every coordinate is measurable, takes values in $\{-1,1\}$, and has probability $1/2$ of equaling $1$. Integer shifts preserve the measure induced on the entire two-sided output path.

The theorem proves the bound $0\le\phi(n)\le\sqrt2(\log n)^{-1/4}$ for $n\ge2$ and convergence to zero. For every fixed positive spacing $h$, it proves $\rho^*(h)=1$, $\alpha^*(h)=1/4$, and all four limits in Theorem A. The correlation tends to one. Each of the two positive-sum events and their intersection have probability tending to $1/2$.

## Recheck the proof

Use [Elan](https://github.com/leanprover/elan) from the repository root. [lean-toolchain](lean-toolchain) selects Lean 4.35.0. [lake-manifest.json](lake-manifest.json) fixes the dependencies, including [mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command retrieves precompiled mathlib dependencies. The second builds the proof. The last prints the type of the main theorem and checks axiom dependencies. The main results use only `propext`, `Classical.choice` and `Quot.sound`. The [finite checks](VERIFICATION.md) and the PDF build are separate from the Lean verification.

## What the definitions quantify over

[Observers.lean](Interlaced/Observers.lean) defines `observed X S` as the supremum of the coordinate sigma fields for $t\in S$. The sets $S,T\subseteq\mathbb Z$ range over all nonempty sets with $|s-t|\ge h$ for each cross pair, including infinite sets. For `rhoStar`, admissible functions have finite second moments, strictly positive standard deviations and measurability with respect to their respective observations. The correlation in [Correlation.lean](Interlaced/Correlation.lean) is mathlib covariance divided by the product of standard deviations. For `alphaStar`, the functions are replaced by events in those same sigma fields.

[Process.lean](Interlaced/Process.lean) defines `phi` with all integer cuts and arbitrary positive-probability events in the observed past. It proves that the past and future sigma fields of the real signs agree with the sigma fields of the corresponding Boolean paths used in the forward estimate. Thus all three coefficients refer to the same process.

## Proof map

| Paper | Lean declarations | What is checked |
| --- | --- | --- |
| Sections 2 and 3 | [Hellinger](Interlaced/Hellinger.lean), [Source](Interlaced/Source.lean), [Support](Interlaced/Support.lean) | Construction on the product of independent uniforms, comparison of conditional laws, centering and readout noise. `Process.pattern_lower` bounds the probability of any prescribed sign pattern on a finite set $D$ below by $4^{-\lvert D\rvert}$. |
| Lemma 4.1, linear part | [Boundary](Interlaced/Boundary.lean), `linear_boundary` | The mean-square error is at most $2q+N/q^2$, including $q=N$. An integer interval count supplies the coefficients and orthogonality gives the exact sum of squares. |
| Lemma 4.1, clipping | [Windows](Interlaced/Windows.lean), `Signs.fourth`, `clipping_variance` | The unnormalized fourth moment is $3q^2-2q$. Independence of disjoint windows bounds the variance of the normalized clipping error by $6\lvert D\rvert/K^2$. |
| Lemma 4.1, assembly | [Scales](Interlaced/Scales.lean), [Approximation](Interlaced/Approximation.lean), `commonTerm_process` | A single absolute constant works for every sample length $N\ge2$, step $b\ge1$ and integer residue $a$. |
| Section 5 | [CommonTerm](Interlaced/CommonTerm.lean), [Events](Interlaced/Events.lean), `theoremA` | The correlation deficit is bounded by $8\delta^2$ once $\delta\le1/2$. The sign limits and the two supremum identities follow for every positive gap. |
| Final subsection | [Consecutive](Interlaced/Consecutive.lean), `consecutive_process` | For the sum $T_N$ over all times from $1$ to $N$, the ratio $\operatorname{Var}(T_N)/(N(\log\log N)^2/64)$ tends to one. Dividing $T_N$ by its standard deviation gives convergence in law to the standard Gaussian. |

## Details of the formal argument

* The common-term estimate uses the squared $L^2$ bound. The target coefficient is exactly $H_{\lfloor\log_2 N\rfloor}/(8b)$. The first positive hidden time has Lean index zero. In the progression proof, Lean scale index $j$ denotes paper scale $j+1$. The identity `Cut.signal_eq` checks the match to the forward proof.
* Standard deviations allow the clipping estimate to use variances throughout. The complete approximation error has mean zero, which converts the variance bound into the required second-moment estimate. For windows longer than the sample, the deterministic clipping bound and geometric summation suffice.
* The two observers use the finite progressions in the paper. The hidden sum serves only as a comparison variable. The proof uses mathlib's [central limit theorem](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Probability/CentralLimitTheorem.lean) and [convergence in distribution](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean). Applying the one-dimensional argument to the minimum of the normalized observed sums yields the intersection limit.
* The main proof instantiates the general estimate and convergence lemmas with the actual hidden signs, actual output and explicit probability law. The scope is the paper's forward-mixing example. The historical discussion and claims about other authors' models are outside the formalization.

Wentao Li initiated the research. The paper credits ChatGPT (OpenAI) with the construction and written proof. OpenAI Codex developed the Lean formalization.
