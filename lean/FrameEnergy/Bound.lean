import FrameEnergy.Rank
import FrameEnergy.Rows
import Mathlib.Analysis.Matrix.PosDef

/-!
# The bound for the energy
-/

namespace FrameEnergy

open Finset Module

variable {𝕜 : Type} [RCLike 𝕜]

/-- The bound for vectors in a subspace of dimension at most `d`, and what equality means. -/
theorem core {d k m N : ℕ} (hk : 1 ≤ k) (hN : N = k * d + m) {p : ℝ} (hp : 0 < p) (hpk : p ≤ 2 * k / (k + 1))
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))) (hU : finrank 𝕜 U ≤ d)
    (y : Fin N → EuclideanSpace 𝕜 (Fin N)) (hy : ∀ i, y i ∈ U) (h1 : ∀ i, y i i = 1)
    (hle : ∀ i j, ‖y i j‖ ≤ 1) :
    basisEnergy d k m ≤ ∑ i, ∑ j, ‖y i j‖ ^ p ∧
    (∑ i, ∑ j, ‖y i j‖ ^ p = basisEnergy d k m → ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2 = (d : ℝ) ∧
      ∀ i, (∑ j, ‖y i j‖ ^ 2 = k ∨ ∑ j, ‖y i j‖ ^ 2 = k + 1) ∧ ∀ j, ‖y i j‖ = 0 ∨ ‖y i j‖ = 1) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : ∀ i, 0 < ∑ j, ‖y i j‖ ^ 2 := fun i =>
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by rw [h1 i]; simp⟩
  have hrow := fun i => row_bound hk hp hpk (fun j => ‖y i j‖) (fun j => norm_nonneg _) (hle i) (ht i)
  have hinv : ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2 ≤ (d : ℝ) := by
    have h2 := sum_inv_le U y hy h1
    have h3 : ∀ i, ‖y i‖ ^ 2 = ∑ j, ‖y i j‖ ^ 2 := fun i => EuclideanSpace.norm_sq_eq _
    simp only [h3] at h2
    exact h2.trans (by exact_mod_cast hU)
  have hsum : ∑ i, (2 * (k : ℝ) + 1 - k * (k + 1) / ∑ j, ‖y i j‖ ^ 2) =
      basisEnergy d k m + k * (k + 1) * (d - ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2) := by
    have h2 : ∀ i, (k : ℝ) * (k + 1) / ∑ j, ‖y i j‖ ^ 2 = k * (k + 1) * (1 / ∑ j, ‖y i j‖ ^ 2) := fun i => by
      ring
    simp only [h2]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (N : ℝ) = k * d + m := by exact_mod_cast hN
    rw [h3]; unfold basisEnergy; ring
  have hle' := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => (hrow i).1
  rw [hsum] at hle'
  have hkk : 0 < (k : ℝ) * (k + 1) := by positivity
  have hnn : 0 ≤ (k : ℝ) * (k + 1) * (d - ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2) :=
    mul_nonneg hkk.le (by linarith)
  refine ⟨by linarith, fun heq => ?_⟩
  have h2 : (k : ℝ) * (k + 1) * (d - ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2) = 0 := by linarith
  have h3 : ∑ i, 1 / ∑ j, ‖y i j‖ ^ 2 = (d : ℝ) := by
    have := (mul_eq_zero.1 h2).resolve_left hkk.ne'
    linarith
  refine ⟨h3, fun i => ?_⟩
  have h4 := (sum_eq_sum_iff_of_le fun i (_ : i ∈ (univ : Finset (Fin N))) => (hrow i).1).1
    (by rw [hsum, h2, add_zero, heq]) i (mem_univ i)
  exact (hrow i).2 h4.symm

theorem matrixTheorem : MatrixTheorem 𝕜 := by
  intro d k m N _ hk hN p hp hpk A h1 hle hrank
  let E := (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  let U := (Submodule.span 𝕜 (Set.range A.col)).map (E : (Fin N → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
  have hU : finrank 𝕜 U ≤ d := by
    rw [LinearEquiv.finrank_map_eq E, Matrix.finrank_span_range_col]; exact hrank
  have h := (core hk hN hp hpk U hU (fun j => E (A.col j))
    (fun j => Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)) (fun i => h1 i) fun j i => hle i j).1
  rw [sum_comm]; exact h

open scoped ComplexOrder in
theorem posSemidefTheorem : PosSemidefTheorem 𝕜 := by
  intro d k m N hm hk hN p hp hpk A hA h1 hrank
  refine matrixTheorem d k m N hm hk hN p hp hpk A h1 (fun i j => ?_) hrank
  -- the determinant of a two by two minor
  have h2 := (hA.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h2
  have h3 : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h3, mul_one] at h2
  have h4 : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  rw [h4, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg] at h2
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

end FrameEnergy
