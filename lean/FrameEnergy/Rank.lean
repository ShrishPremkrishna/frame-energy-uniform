import FrameEnergy.Statement

/-!
# The reciprocals of the row norms
-/

namespace FrameEnergy

open Finset Module

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

/-- If `y i` lies in `U` and has `i`-th coordinate one, the sum of `1 / ‖y i‖ ^ 2` is at most the dimension
of `U`. -/
theorem sum_inv_le (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (y : ι → EuclideanSpace 𝕜 ι) (hy : ∀ i, y i ∈ U)
    (h1 : ∀ i, y i i = 1) : ∑ i, 1 / ‖y i‖ ^ 2 ≤ (finrank 𝕜 U : ℝ) := by
  let b := stdOrthonormalBasis 𝕜 U
  have key : ∀ i, 1 / ‖y i‖ ^ 2 ≤ ∑ a, ‖(b a : EuclideanSpace 𝕜 ι) i‖ ^ 2 := by
    intro i
    have hne : y i ≠ 0 := fun h => by
      have := h1 i
      rw [h] at this
      simp at this
    have hpos : 0 < ‖y i‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    let z : U := ⟨y i, hy i⟩
    have h2 : (1 : 𝕜) = ∑ a, inner 𝕜 (b a) z * (b a : EuclideanSpace 𝕜 ι) i := by
      have h3 := congrArg (fun u : U => (u : EuclideanSpace 𝕜 ι) i) (b.sum_repr z)
      simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] at h3
      rw [← h1 i]
      change _ = _ at h3
      rw [show y i i = (z : EuclideanSpace 𝕜 ι) i from rfl, ← h3]
      simp
    have h3 : ∑ a, ‖(inner 𝕜 (b a) z : 𝕜)‖ ^ 2 = ‖y i‖ ^ 2 := b.sum_sq_norm_inner_right z
    have h4 : (1 : ℝ) ≤ ∑ a, ‖(inner 𝕜 (b a) z : 𝕜)‖ * ‖(b a : EuclideanSpace 𝕜 ι) i‖ := by
      calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
        _ = ‖∑ a, inner 𝕜 (b a) z * (b a : EuclideanSpace 𝕜 ι) i‖ := by rw [← h2]
        _ ≤ _ := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => norm_mul _ _))
    have h5 := sum_mul_sq_le_sq_mul_sq univ (fun a => ‖(inner 𝕜 (b a) z : 𝕜)‖)
      fun a => ‖(b a : EuclideanSpace 𝕜 ι) i‖
    rw [h3] at h5
    have h6 : (1 : ℝ) ≤ (∑ a, ‖(inner 𝕜 (b a) z : 𝕜)‖ * ‖(b a : EuclideanSpace 𝕜 ι) i‖) ^ 2 :=
      one_le_pow₀ h4
    linarith
  calc ∑ i, 1 / ‖y i‖ ^ 2 ≤ ∑ i, ∑ a, ‖(b a : EuclideanSpace 𝕜 ι) i‖ ^ 2 := sum_le_sum fun i _ => key i
    _ = ∑ a, ‖(b a : EuclideanSpace 𝕜 ι)‖ ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => (EuclideanSpace.norm_sq_eq _).symm
    _ = _ := by
        have : ∀ a, ‖(b a : EuclideanSpace 𝕜 ι)‖ = 1 := fun a => b.orthonormal.1 a
        simp [this]

end FrameEnergy
