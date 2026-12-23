# Lean proof: the exact transition of the `p`-frame energy for large multiplicity

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](FrameUniform/Statement.lean) is proved.

The `p`-frame energy of `N` unit vectors is the sum of `|⟨v i, v j⟩| ^ p` over all ordered pairs with `i ≠ j`. Let `N = k d + m` with `1 ≤ m < d`. One candidate is an orthonormal basis of `d` vectors with `m` of them taken `k + 1` times and the others `k` times. Its energy is `d (k ^ 2 - k) + 2 k m` for every `p > 0`.

| Lean theorem | Says |
| --- | --- |
| `transitionTheorem` | Let `log k ≥ 10 ^ 100`. There is exactly one `p` in `(1, 2)` for which the minimum over `0 ≤ s ≤ 1` of `k s ^ p + 2 ((1 - s) / 2) ^ (p / 2)` is one. Call it `p₀`. It depends on `k` only, and `2 - 2 / k ≤ p₀ < 2`. For all `d`, all `1 ≤ m < d` and `N = k d + m`, the repeated basis exists and minimizes the energy of `N` unit vectors for `0 < p ≤ p₀`. For every `p > p₀` there are `N` unit vectors with smaller energy. All this holds over the real and over the complex numbers |
| `uniquenessTheorem` | For the same `k`, `p₀`, `d`, `m`, `N` and every `0 < p < p₀`, unit vectors attain the minimum if and only if they are a repeated basis: an orthonormal basis with each vector taken `k` or `k + 1` times, up to factors of absolute value one |

This is Conjecture 5.1 of Glazyrin and Park ([arXiv:1901.06096](https://arxiv.org/abs/1901.06096)) for these `k`.

**Not covered.** The cases of equality at `p = p₀` itself are not formal. Multiplicities with `log k < 10 ^ 100` are not covered either.

## What to read

`FrameUniform/Statement.lean` and the definition `IsRepeatedBasisOver` in `FrameEnergy/Statement.lean` have no proofs. `TransitionTheorem` was written before its proof and has not changed since. `UniquenessTheorem` was added afterwards.

## What is trusted

The definitions in these two files, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## The proof

`FrameUniform/Interface` states twelve parts and derives the transition theorem from them. Each part is proved in the files below. Numbers in parentheses in the comments, such as (7), label the main estimates. The [table below](#numbers-in-the-comments) gives their numbers in the paper.

| File | Contents |
| --- | --- |
| `Config`, `Interface` | The configuration in aligned coordinates, the twelve parts, and the theorem from them |
| `Repeated` | Part 1: the repeated basis, the better vectors above `p₀`, and monotonicity in `p` |
| `Crossing` | Part 2: existence, uniqueness and size of `p₀` |
| `Rowbounds` | Part 3: a minimizer exists, and bounds for its rows |
| `Gradient`, `Concentration`, `Comparison`, `Closepair`, `Separation` | Part 4: a position of small cost is far from every other line |
| `Taylor`, `Leakage`, `Inside`, `Blocks` | Part 5: planar blocks of two lines and one more vector |
| `Costs`, `Groups`, `Planes`, `Select`, `Coordinates`, `Aligned` | Part 6: selection of blocks and lines, and the change of coordinates |
| `Polar` | Part 7: a polar decomposition |
| `Frobenius`, `Align`, `Extra`, `Quadratic` | Part 8: the quadratic part of the energy in these coordinates |
| `Polynomial` | Part 9: a polynomial below the entropy |
| `Contacts`, `Missing`, `Entropy` | Part 10: the entropy pays for all coordinates and missing dimensions |
| `Rows`, `Extraction` | Part 11: some vector and two lines form a block that was not selected |
| `Eligibility` | Part 12: such a block contradicts the selection |
| `Main` | The transition theorem |
| `Unique` | Uniqueness below `p₀`, from the transition theorem and the equality case at exponent one in `FrameEnergy/` |
| `Audit` | Statements and axioms |
| `FrameEnergy/` | Lemmas on repeated bases, and the theorem for `p ≤ 2 k / (k + 1)` with its cases of equality, copied without changes from the proof of the first theorem on frame energies |

## Numbers in the comments

The [paper](../paper/uniform.pdf) has its own numbers. Constants may differ slightly.

| Comments | Paper | Content |
| --- | --- | --- |
| (3), (4) | (4.1), (4.2) | equations for `p₀`, and its size |
| (5) | (4.3), (5.1) | lower bound for the cost of a pair, and the trace identity |
| (6) | (5.2) | bounds for the rows |
| (7) | Lemma 5.1 | separation of lines |
| (8) | (5.4) | the first-order conditions at two close lines |
| (9), (10) | (6.3), (6.4) | contacts of the blocks with the outside, distance of the extra vectors from their planes |
| (11), (12), (13) | (7.1), (7.2), (7.3) | core lines, their Gram matrix, number of remaining positions |
| (14) | (7.4) | the change of coordinates |
| (15) | (8.2) | diagonal errors |
| (16) | (8.3), (8.5) | the saving is at most the variance |
| (17), (18), (19) | (8.6), (8.7), (8.9) | the errors are small |
| (20), (21) | Lemma 9.1 (ii), (iv) | the polynomial in place of the logarithm |
| (22) | (9.1), (9.2) | contacts with the unselected lines |
| (23) | (9.3) | the remaining vectors on the axes |
| (24) | (9.4) | the missing dimensions |
| (25) | (9.5) to (9.7) | the trace estimate behind (24). In `Config`: the number ω_b before (9.8) |
| (26), (27) | (9.8), (9.9) | comparison of both bounds |

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
