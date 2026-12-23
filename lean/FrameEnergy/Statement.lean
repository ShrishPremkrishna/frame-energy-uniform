import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The `p`-frame energy of unit vectors

Definitions and statements only. For unit vectors `v 1, …, v N` in a space of dimension `d` and `N = k d + m`
with `0 ≤ m < d` and `k ≥ 1`, the sum of `|⟨v i, v j⟩| ^ p` over all ordered pairs `(i, j)`, the pairs with
`i = j` included, is smallest for an orthonormal basis repeated as evenly as possible, when
`0 < p ≤ 2 k / (k + 1)`.
-/

namespace FrameEnergy

open Finset
open scoped ComplexOrder

/-- The energy of an orthonormal basis of `d` vectors when `m` of them are taken `k + 1` times and the others
`k` times. -/
def basisEnergy (d k m : ℕ) : ℝ := m * (k + 1) ^ 2 + (d - m) * k ^ 2

/-- Every `v i` is plus or minus a vector of an orthonormal basis, and every basis vector is taken `k` or
`k + 1` times. -/
def IsRepeatedBasis {d N : ℕ} (k : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (f : Fin N → Fin d),
    (∀ i, v i = b (f i) ∨ v i = -b (f i)) ∧
    ∀ a, (univ.filter fun i => f i = a).card = k ∨ (univ.filter fun i => f i = a).card = k + 1

/-- The theorem for real vectors, with all cases of equality. -/
def RealTheorem : Prop :=
  ∀ d k m N : ℕ, m < d → 1 ≤ k → N = k * d + m → ∀ p : ℝ, 0 < p → p ≤ 2 * k / (k + 1) →
    (∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
      basisEnergy d k m ≤ ∑ i, ∑ j, |inner ℝ (v i) (v j)| ^ p ∧
      (∑ i, ∑ j, |inner ℝ (v i) (v j)| ^ p = basisEnergy d k m ↔ IsRepeatedBasis k v)) ∧
    ∃ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) ∧
      ∑ i, ∑ j, |inner ℝ (v i) (v j)| ^ p = basisEnergy d k m

/-- The case `p = 1`, for all `N ≥ d`. -/
def FirstPowerTheorem : Prop :=
  ∀ d N : ℕ, 0 < d → d ≤ N → ∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
    basisEnergy d (N / d) (N % d) ≤ ∑ i, ∑ j, |inner ℝ (v i) (v j)|

/-- The same for vectors over `𝕜`, the real or the complex numbers: every `v i` is a vector of an
orthonormal basis times a number of absolute value one. -/
def IsRepeatedBasisOver (𝕜 : Type) [RCLike 𝕜] {d N : ℕ} (k : ℕ)
    (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∃ (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) (f : Fin N → Fin d) (c : Fin N → 𝕜),
    (∀ i, ‖c i‖ = 1 ∧ v i = c i • b (f i)) ∧
    ∀ a, (univ.filter fun i => f i = a).card = k ∨ (univ.filter fun i => f i = a).card = k + 1

/-- The theorem for vectors over the real or the complex numbers. -/
def VectorTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d k m N : ℕ, m < d → 1 ≤ k → N = k * d + m → ∀ p : ℝ, 0 < p → p ≤ 2 * k / (k + 1) →
    (∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
      basisEnergy d k m ≤ ∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ∧
      (∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = basisEnergy d k m ↔ IsRepeatedBasisOver 𝕜 k v)) ∧
    ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      ∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = basisEnergy d k m

/-- The bound for matrices of rank at most `d` with ones on the diagonal and entries of absolute value at
most one. The matrix need not be Hermitian. -/
def MatrixTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d k m N : ℕ, m < d → 1 ≤ k → N = k * d + m → ∀ p : ℝ, 0 < p → p ≤ 2 * k / (k + 1) →
    ∀ A : Matrix (Fin N) (Fin N) 𝕜, (∀ i, A i i = 1) → (∀ i j, ‖A i j‖ ≤ 1) → A.rank ≤ d →
      basisEnergy d k m ≤ ∑ i, ∑ j, ‖A i j‖ ^ p

/-- The bound for positive semidefinite matrices of rank at most `d` with ones on the diagonal. -/
def PosSemidefTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d k m N : ℕ, m < d → 1 ≤ k → N = k * d + m → ∀ p : ℝ, 0 < p → p ≤ 2 * k / (k + 1) →
    ∀ A : Matrix (Fin N) (Fin N) 𝕜, A.PosSemidef → (∀ i, A i i = 1) → A.rank ≤ d →
      basisEnergy d k m ≤ ∑ i, ∑ j, ‖A i j‖ ^ p

end FrameEnergy
