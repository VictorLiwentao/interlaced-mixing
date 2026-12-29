# The forward bound and the noise estimate in Lean

The declarations below are in `Interlaced.Cut`. They formalize the construction in [Section 2](paper/paper.pdf#page=3), the forward bound in [Section 3](paper/paper.pdf#page=3), and the estimate for output noise used in [Section 4](paper/paper.tex).

## One probability space for every cut

[Hellinger.lean](Interlaced/Hellinger.lean) takes the product of uniform probability measures on $[0,1]$ indexed by $\{0,1\}\times\mathbb Z$. The first channel supplies the hidden signs by thresholding at $1/2$. The second supplies the uniforms in the output rule. The law is `fresh Source`. The function `observed` encodes $+1$ by `true` and $-1$ by `false`. Its real-valued version is `observedReal`.

The theorem `strict_stationarity` proves equality of the full path laws after any integer shift. For each integer $k$ and gap $n$, the past tuple enumerates $k,k-1,\ldots$ and the future tuple enumerates $k+n,k+n+1,\ldots$. The definition `phi` uses both tuple-generated σ-fields and the supremum over all integer cuts. The theorem `path_comap` identifies each tuple-generated σ-field with the supremum of its coordinate σ-fields.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Lemma 3.1 | `movingMean_energy_tsum` | For inputs agreeing strictly after the cut, the series of squared differences converges and is at most $4(\log n)^{-1/2}$ for $n\ge2$. |
| Lemma 3.2 | `product_tv_sq_le` | For any finite index type and means of absolute value at most $1/2$, the squared supremum over events is at most half the sum of squared mean differences. |
| Proposition 3.3 | `observed_mixing`, `phi_log`, `phi_tendsto_zero` | Every positive-probability past event and every measurable future event satisfy the bound. The supremum obeys $\phi(n)\le\sqrt 2(\log n)^{-1/4}$ for $n\ge2$ and tends to zero. |

The proof of Lemma 3.1 groups times by the least dyadic scale covering them. The bound `series_step` telescopes the remaining sum. For Proposition 3.3, `splitAt_law` proves that the required input coordinates have a product law. The lemma `cylinder_probability` computes all finite output probabilities from the threshold rule. To extend the estimate, `cylinder_extension` approximates the event by a cylinder in the sum of the two measures, using mathlib's [density theorem](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/MeasureTheory/Measure/SeparableMeasure.lean). The proof of `condition_on_past` uses integration over the conditioning event. Its probability cancels when the integral is normalized.

## Connecting the two observation patterns

[Source.lean](Interlaced/Source.lean) proves `hidden_signs` and `hidden_innovations` for the actual hidden inputs. The identity `signal_eq` matches the scale series used in [Scales.lean](Interlaced/Scales.lean) to `movingMean`. The former starts its indexing at paper scale 1. The latter adds a zero term at scale 0.

The theorem `observedReal_mean` proves centering by sign symmetry and integration over the output uniforms. For every finite $D\subset\mathbb Z$, `observedReal_noise` proves

$$
\operatorname{Var}\left(\sum_{t\in D}(X_t-M_t)\right)\le |D|.
$$

The proof first fixes the hidden inputs, uses independence and centering of the residuals, then integrates the resulting second-moment bound. These theorems supply the concrete input and output hypotheses in [Approximation.lean](Interlaced/Approximation.lean).

## Rechecking the modules

Use the repository's pinned Lean and mathlib versions from the repository root.

```sh
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) includes `#print axioms` checks for the principal results. Lean 4.35.0 reported only `propext`, `Classical.choice` and `Quot.sound`.
