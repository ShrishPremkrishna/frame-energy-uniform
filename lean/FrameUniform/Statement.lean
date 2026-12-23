import FrameEnergy.Statement

/-!
# The transition of the `p`-frame energy for every large multiplicity, statements only

For `N = k d + m` unit vectors in dimension `d`, with `1 ≤ m < d`, an orthonormal basis repeated as evenly as
possible minimizes the `p`-frame energy up to an exponent `p₀` that depends on `k` only, and fails to minimize it
for every larger exponent. This is Conjecture 5.1 of Glazyrin and Park (arXiv:1901.06096), here for all `k` with
`log k ≥ 10 ^ 100`, over the real and the complex numbers. `UniquenessTheorem` adds that there are no other minimizers
below `p₀`.

The energy of the repeated basis over ordered pairs `i ≠ j` is `d (k ^ 2 - k) + 2 k m`.
-/

namespace FrameUniform

open Finset FrameEnergy

/-- The `p`-frame energy: the sum of `|⟨v i, v j⟩| ^ p` over all ordered pairs `(i, j)` with `i ≠ j`. -/
noncomputable def offEnergy {𝕜 : Type} [RCLike 𝕜] {d N : ℕ} (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p

/-- The energy of an orthonormal basis of `d` vectors when `m` of them are taken `k + 1` times and the others `k`
times. -/
def repeatedEnergy (k d m : ℕ) : ℝ := d * ((k : ℝ) ^ 2 - k) + 2 * k * m

/-- Take `k` copies each of two unit vectors with inner product `-s`, and one unit vector in their plane
that makes equal angles with them. Up to a constant, this is the energy of these `2 k + 1` vectors divided by
`2 k`. The value is one for two orthogonal lines of multiplicities `k` and `k + 1`. -/
noncomputable def profile (k : ℕ) (p s : ℝ) : ℝ := k * s ^ p + 2 * ((1 - s) / 2) ^ (p / 2)

/-- The exponent `p` in `(1, 2)` at which the smallest value of `profile k p` on `[0, 1]` is one. -/
def IsCrossing (k : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ p < 2 ∧ IsLeast (profile k p '' Set.Icc 0 1) 1

/-- For `log k ≥ 10 ^ 100` there is exactly one crossing exponent `p₀`, and `2 - 2 / k ≤ p₀ < 2`. For all `d` and
`1 ≤ m < d`, every repeated basis of `k d + m` vectors minimizes the energy for `0 < p ≤ p₀`. For every `p > p₀`
there are unit vectors with smaller energy. -/
def TransitionTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ k : ℕ, (10 : ℝ) ^ 100 ≤ Real.log k → ∃ p₀ : ℝ,
    IsCrossing k p₀ ∧ (∀ p, IsCrossing k p → p = p₀) ∧ 2 - 2 / k ≤ p₀ ∧
    ∀ d m N : ℕ, 1 ≤ m → m < d → N = k * d + m →
      (∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k v) ∧
      (∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k v →
        ∀ p : ℝ, 0 < p → offEnergy p v = repeatedEnergy k d m) ∧
      (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
        repeatedEnergy k d m ≤ offEnergy p v) ∧
      (∀ p : ℝ, p₀ < p → ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
        offEnergy p v < repeatedEnergy k d m)

/-- For `log k ≥ 10 ^ 100`, let `p₀` be the crossing exponent, which is unique by `TransitionTheorem`. For all `d` and
`1 ≤ m < d` and every exponent `0 < p < p₀`, a family of `k d + m` unit vectors has the smallest energy if and only if it
is a repeated basis. -/
def UniquenessTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ k : ℕ, (10 : ℝ) ^ 100 ≤ Real.log k → ∀ p₀ : ℝ, IsCrossing k p₀ →
    ∀ d m N : ℕ, 1 ≤ m → m < d → N = k * d + m → ∀ p : ℝ, 0 < p → p < p₀ →
      ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
        (offEnergy p v = repeatedEnergy k d m ↔ IsRepeatedBasisOver 𝕜 k v)

end FrameUniform
