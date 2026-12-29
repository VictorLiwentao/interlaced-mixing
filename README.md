# A uniformly mixing binary sequence with maximal interlaced correlation

Wentao Li · December 29, 2026

[**Paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof guide and checks](VERIFICATION.md) · [BibTeX](citation.bib) · [Versions](#versions)

**Does $\phi$-mixing imply $\rho^*$-mixing?** Theorem A gives a counterexample to [Bradley’s Question 2](https://arxiv.org/pdf/math/0511078#page=8). A strictly stationary sequence of fair signs satisfies

$$
\phi(n)=O\big((\log n)^{-1/4}\big),\qquad
\rho^*(n)=1,\qquad \alpha^*(n)=\tfrac14
\quad(n\ge1).
$$

Across a single time gap, even a rare event in the past has little effect on the distant future. Yet two observers who take turns sampling at any fixed spacing can agree on an almost fair bit with probability approaching one. Each reports whether the sum of the signs they observe is positive.

## Reading the paper

| Question | Argument |
| :--- | :--- |
| How do the observation patterns differ? | [Figure 1](paper/paper.pdf#page=2) contrasts a single gap with many alternating observations. |
| How is a sign generated? | [Section 2](paper/paper.pdf#page=2) uses a fresh coin whose bias depends on clipped averages of hidden signs. |
| Why are rare events covered? | [Section 3](paper/paper.pdf#page=3) first compares every pair of possible past inputs, then averages over the pasts consistent with an event. |
| What can both observers recover? | [Lemma 4.1](paper/paper.pdf#page=5) isolates the same leading random term in both sums. |
| Why is the supremum one? | [Section 5](paper/paper.pdf#page=6) fixes the spacing before sending the sample length to infinity. |

**Scope.** The example concerns general stationary sequences and forward uniform mixing. Bradley’s [Question 5](https://arxiv.org/abs/math/0511078) asks about Markov chains, where [Okechukwu’s Theorem 1.1](https://hexagonmath.org/2612.08917v1) gives a positive implication. The paper discusses the related work of He, Liu and Shmalo.

## Reproduce

```sh
python3 verify.py
```

The verifier checks file hashes, runs finite tests and rebuilds the PDF in a temporary directory. The infinite-process argument is a written proof. This repository contains no Lean formalization.

## Versions

| Manuscript | Contents |
| :--- | :--- |
| [December 26 draft, archived December 29](https://github.com/VictorLiwentao/math/blob/804a07995a7abb056bd653d0f52bec2808c969b2/docs/research-notes/interlaced-mixing/paper.pdf) | Construction, common-term estimate and event dependence |
| [December 29 standalone revision](paper/paper.pdf) | Observation diagram, explicit comparison of conditional laws, correlation estimate and updated references |

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the construction and wrote the proof. OpenAI Codex revised the exposition and checked finite instances of the estimates.
