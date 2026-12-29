# A uniformly mixing binary sequence with maximal interlaced correlation

Wentao Li · December 29, 2026

[**Paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [**Lean proof**](Interlaced.lean#L32) · [Proof guide and checks](VERIFICATION.md) · [BibTeX](citation.bib) · [Versions](#versions)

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
| How is a sign generated? | [Section 2](paper/paper.pdf#page=3) uses a fresh coin whose bias depends on clipped averages of hidden signs. |
| Why are rare events covered? | [Section 3](paper/paper.pdf#page=3) first compares every pair of possible past inputs, then averages over the pasts consistent with an event. |
| What can both observers recover? | [Lemma 4.1](paper/paper.pdf#page=5) isolates the same leading random term in both sums. |
| Why is the supremum one? | [Section 5](paper/paper.pdf#page=6) fixes the spacing before sending the sample length to infinity. |

**Scope.** The example concerns general stationary sequences and forward uniform mixing. Bradley’s [Question 5](https://arxiv.org/abs/math/0511078) asks about Markov chains, where [Okechukwu’s Theorem 1.1](https://hexagonmath.org/2612.08917v1) gives a positive implication. The paper discusses the related work of He, Liu and Shmalo.

## Lean verification

[Theorem A](Interlaced.lean#L32) is proved in Lean 4 for one explicit stationary process. The proof includes the uniform mixing estimate, both maximal dependence coefficients and the four limits for every positive spacing. It also establishes the [consecutive-sum variance and central limit theorem](Interlaced.lean#L56) and a [positive lower bound for every finite sign pattern](Interlaced/Support.lean#L19).

[Paper-to-Lean guide](LEAN.md) · [Forward mixing argument](LEAN-CUT.md) · [Axiom audit](Audit.lean)

## Reproduce

```sh
python3 verify.py
lake exe cache get
lake build
lake env lean Audit.lean
```

The Python script checks the file hashes, finite calculations and PDF rebuild. The Lake commands use the pinned Lean 4.35.0 and mathlib dependencies to build the formalization and print the axiom report.

## Versions

| Manuscript | Contents |
| :--- | :--- |
| [December 26 draft, archived December 29](https://github.com/VictorLiwentao/math/blob/804a07995a7abb056bd653d0f52bec2808c969b2/docs/research-notes/interlaced-mixing/paper.pdf) | Construction, common-term estimate and event dependence |
| [December 29 standalone revision](https://github.com/VictorLiwentao/interlaced-mixing/blob/17708d9dff00b9d605ce87a56c3554baf3bb57e7/paper/paper.pdf) | Observation diagram, explicit comparison of conditional laws, correlation estimate and updated references |
| [December 29 edition with Lean links](https://github.com/VictorLiwentao/interlaced-mixing/blob/4c517403f6f3157f99fb8253e53f471f233ea0c0/paper/paper.pdf) | Theorem A and additional declarations |
| [December 29 manuscript with proof map](paper/paper.pdf) | Why the two observations differ, equivalence of the observed fields and a linked Lean proof map |

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the construction and wrote the proof. OpenAI Codex revised the exposition and checked finite instances of the estimates. OpenAI Codex agents developed the Lean formalization.
