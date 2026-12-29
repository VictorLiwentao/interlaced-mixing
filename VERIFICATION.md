# Checking the interlaced mixing construction

[Manuscript](paper/paper.pdf) · [Source](paper/paper.tex) · [Project](README.md)

## The statement

[Bradley, Question 2, p. 114](https://arxiv.org/pdf/math/0511078#page=8) asks whether forward $\phi$-mixing implies $\rho^*$-mixing for arbitrary random sequences. A strictly stationary binary example suffices to disprove that implication. Bradley attributes the affirmative conjecture to his [1997 paper](https://doi.org/10.1016/S0304-4149%2897%2900090-2) and the negative prediction to Walter Philipp.

Question 5 concerns Markov chains. [Okechukwu](https://hexagonmath.org/2612.08917v1), [Shmalo](https://doi.org/10.5281/zenodo.23329716), [He](https://doi.org/10.5281/zenodo.24701087) and [Liu](https://github.com/ffxrqyzby954-create/bradley-interlaced-mixing/tree/8c3a1d8b65bff711371f5c01fa7915b5b9212e8b) use the Markov hypothesis. Bradley’s [2001 example](https://doi.org/10.1023/A:1017545123473) concerns ordinary maximal correlation mixing, a weaker assumption than forward uniform mixing.

## Proof dependencies

1. **Observed variables.** [Section 2](paper/paper.pdf#page=2) defines the output as a shift-equivariant function of two independent input sequences. Negating the input signs makes the bias symmetric. The independent uniforms give full support on finite output words. Only the output signs enter the witnesses.
2. **Uniformity in the past.** [Lemma 3.1](paper/paper.pdf#page=3) bounds the sum of squared differences in future conditional means for every pair of past sign sequences with the same future inputs. [Lemma 3.2](paper/paper.pdf#page=4) compares finite product laws. The comparison is applied before integrating over the future signs, since that integration can introduce dependence.
3. **Rare conditioning events.** [Proposition 3.3](paper/paper.pdf#page=4) extends the bound from cylinders to the future sigma field. Conditioning on the observed past changes only the distribution over past hidden inputs. The two future laws are mixtures of the same family of measures, so their distance is at most the diameter of that family.
4. **Clipping and boundary errors.** In [Lemma 4.1](paper/paper.pdf#page=5), disjoint windows at a fixed scale yield independent centered errors. After weighting, the clipping costs are bounded by a constant times $\sqrt N\sum_j j^{-5/4}$. Summing norms avoids an independence assumption between scales. The coefficient comparison allows both boundary intervals, including the case where the window length equals the sample length.
5. **Order of limits.** [Section 5](paper/paper.pdf#page=6) first fixes the gap $h$ and uses two residues modulo $2h$. The common term has norm proportional to $\sqrt N\log\log N/h$ and the error is of order $\sqrt N$. At each sample length both normalized sums approximate the same unit vector in $L^2$, which varies with the sample length. The supremum of correlations is one at each fixed gap, without requiring equality for any finite pair of sums.
6. **Event dependence.** The limiting Gaussian pair lies on the diagonal and has no mass on either coordinate axis. Positive-sum events thus have limiting covariance $1/4$. The final variance and central limit statements concern this example only.

## Lean verification

[Theorem A](Interlaced.lean#L32) is proved in Lean 4 for one explicit stationary process. The proof includes the uniform mixing estimate, both maximal dependence coefficients and the four limits for every positive spacing. It also establishes the [consecutive-sum variance and central limit theorem](Interlaced.lean#L56) and a [positive lower bound for every finite sign pattern](Interlaced/Support.lean#L19).

[Paper-to-Lean guide](LEAN.md) · [Forward mixing argument](LEAN-CUT.md) · [Axiom audit](Audit.lean)

## Finite checks

[windows.py](checks/windows.py) tests 130,560 conditional-law comparisons in a three-scale truncation, 35,904 exact integer calculations of progression coefficients and boundary losses, and fourth moments and clipping estimates at nine scales. The probability comparisons use tolerance $10^{-12}$.

[conditioning.py](checks/conditioning.py) separately checks the mixture inequality in a two-window analogue with rational biases and integer clipping thresholds. It conditions on all 15 nonempty events on a two-sign past at five separations, using exact fractions. This calculation isolates the conditioning step. The proof for the infinite series is in the manuscript.

## Rebuild and compare

Use Python 3.10 or newer and pdfLaTeX with the recommended fonts, Latin Modern, LaTeX extras and TikZ. All diagrams are part of the TeX source. The Python scripts use only the standard library.

```sh
python3 verify.py
```

This verifies [SHA256SUMS](SHA256SUMS), runs the finite checks, compares their [recorded output](checks/expected.txt), and compiles the paper three times in a clean directory with shell escape disabled. It checks references, citation coverage and overfull boxes, then compares the PDF byte for byte. The reference build used pdfTeX 1.40.26 (TeX Live 2025/dev on Debian). Other TeX distributions can produce different bytes.

- `python3 verify.py --checks-only` checks the files and finite computations without TeX.
- `python3 verify.py --build local.pdf` builds a separate PDF at a new path for comparison.

See [the Lean guide](LEAN.md) for the separate proof build and dependency checks.
