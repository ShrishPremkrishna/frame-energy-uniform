# The exact transition of the p-frame energy for large multiplicities

Shrish Premkrishna · December 23, 2026

[Paper (PDF, 17 pages)](paper/uniform.pdf) · [LaTeX source](paper/uniform.tex) · [Lean proof](lean/README.md)

How should one place N unit vectors in d dimensions so that the sum of |⟨xᵢ, xⱼ⟩|^p over all i ≠ j is as small as possible?

Let N = kd + m with 1 ≤ m < d. One candidate is an orthonormal basis that is repeated as evenly as possible: m of its vectors are taken k + 1 times and the others k times. The sum is then d(k² − k) + 2km, for every p. For p = 2 this is not optimal. Park, and Glazyrin and Park, conjectured that it is optimal exactly up to an exponent p₀(k) < 2 that depends only on k.

**Theorem.** This is true for enormous k, namely if log k ≥ 10^100, so that k has at least 4 · 10^99 decimal digits. It holds for real and for complex vectors. The exponent is the one number p in (1, 2) for which

> the minimum over 0 ≤ s ≤ 1 of k s^p + 2((1 − s)/2)^(p/2) is equal to 1.

For smaller p there are no other minimizers, up to factors of absolute value one.

The formula has a simple meaning. In a plane, replace k + 1 copies of e₁ and k copies of e₂ by one copy of e₁ and two groups of k equal vectors on both sides of it, almost at a right angle to each other. At this exponent the replacement costs nothing, and above it the sum becomes smaller. So 2k + 1 vectors in a plane decide what happens in all dimensions. By a theorem of Eriksson (see below) the exponent is 2 − (0.7213… + o(1))/k.

**How large is large?** Nobody could ever write out the digits of such a k, so the theorem says nothing about any k that one would compute with. We made no attempt to lower the bound.

**What is open.** For k = 1 the conjecture was first proved by Lluis Eriksson ([December 20, 2026](https://airr.science/papers/ARR-2026-7QCCAGWWGY8PFT5E/versions/v1/)), and a Lean proof is in the [second paper](https://github.com/ShrishPremkrishna/frame-energy-transition). For all k ≥ 2 below the bound we know of no proof. For k = 2 the formula gives about 1.77777. Numerically this is not the right exponent: Park found five vectors in the plane that seem to be better from 1.77766… on.

**What was known.**
- *All dimensions.* Park ([arXiv:1902.09443](https://arxiv.org/abs/1902.09443)), and then Glazyrin and Park ([arXiv:1901.06096](https://arxiv.org/abs/1901.06096), Conjecture 5.1), stated the conjecture. Vázquez Velasco proved that evenly repeated bases are optimal for p ≤ 2k/(k + 1), and that the exponent is at most 2 − (0.7213… − o(1))/k, with the two groups of k above ([note of December 12, 2026](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/a0afc4cb6/results/analysis-probability-and-optimization/r045-balanced-repetitions-and-frame-energies/PROOF.md)). The first of these is also in our [first paper](https://github.com/ShrishPremkrishna/frame-energy-orthonormal-bases). Eriksson proved, in the same paper as the case k = 1, that the exponent is 2 − 1/(2k log 2) + O(k^(−5/4)), uniformly in d and m. Whether the exact exponent is independent of d and m for k ≥ 2 is left open there. For m = 0 evenly repeated bases are optimal for all p < 2 (Ehler and Okoudjou, [arXiv:1101.0140](https://arxiv.org/abs/1101.0140)), and N = d + 1 was settled by Xu and Xu ([arXiv:1907.10861](https://arxiv.org/abs/1907.10861)). For small p depending on N and d, optimality follows with the methods of Lim and McCann ([arXiv:2007.08698](https://arxiv.org/abs/2007.08698), [arXiv:2007.13052](https://arxiv.org/abs/2007.13052)), and mxym has an [explicit bound](https://github.com/mxym/math/blob/a883a03d70/research/shifted-small-power-simplex-etf/PROOF.md).
- *2k + 1 vectors in the plane.* The exact exponent was known only for k = 1 (Ehler and Okoudjou). Ben-Av, Chen, Goldberger, Kang and Okoudjou ([arXiv:2212.04444](https://arxiv.org/abs/2212.04444)) showed that it is at least log 3 / log 2, and mikkolaaks0 that it is at least 2 − 8/(2k + 1) ([in Lean](https://github.com/lefttosolve2/open-math-agents/pull/247596)), so that it tends to 2. MattGaiser had submitted a [Lean file](https://github.com/lefttosolve2/open-math-agents/pull/166239) for this limit on December 1, not yet seen to compile as a whole. Two groups of k were first seen by Chen, Gonzales, Goodman, Kang and Okoudjou ([arXiv:1902.03505](https://arxiv.org/abs/1902.03505)), in experiments with five vectors. The paper gives the full account.

**The proof.** It compares what can be saved at p = 2 with the cost of all inner products that are neither 0 nor 1. Most vectors are copies of nearly orthogonal lines. Every other vector pays at least the entropy of its squared coordinates and saves at most their variance. The two balance only for vectors halfway between two lines. Planes in which this happens are taken out at the start and treated exactly. Section 2 of the paper explains this on one page.

**What is formal.** Lean proves the theorem: existence, uniqueness and size of the exponent, optimality up to and including it, no other minimizers below it, and failure for every larger p, for real and for complex vectors. The statements are in [Statement.lean](lean/FrameUniform/Statement.lean), without proofs.

| Result in the paper | Lean theorem |
|---|---|
| Theorem 1.1, without (ii) | `transitionTheorem` |
| Theorem 1.1 (ii) | `uniquenessTheorem` |

The paper claims nothing beyond this theorem. More on the Lean proof and how to check it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
