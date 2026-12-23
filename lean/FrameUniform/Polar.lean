import FrameUniform.Interface
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Part 7: a polar decomposition

At most `d` vectors in dimension `d` are a positive semidefinite matrix, the square root of their Gram matrix,
applied to the first members of an orthonormal basis.
-/

namespace FrameUniform

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {𝕜 : Type} [RCLike 𝕜]

/-- Two families with the same inner products differ by a linear isometry. -/
lemma exists_isometry {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype κ]
    (a w : κ → E) (h : ∀ i j, inner 𝕜 (a i) (a j) = (inner 𝕜 (w i) (w j) : 𝕜)) :
    ∃ L : E →ₗᵢ[𝕜] E, ∀ j, L (a j) = w j := by
  classical
  let A := Fintype.linearCombination 𝕜 a
  let T := Fintype.linearCombination 𝕜 w
  have hn : ∀ x, ‖A x‖ = ‖T x‖ := fun x => by
    have : (inner 𝕜 (A x) (A x) : 𝕜) = inner 𝕜 (T x) (T x) := by
      simp only [A, T, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖A x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hker : LinearMap.ker A ≤ LinearMap.ker T := fun x hx => by
    rw [LinearMap.mem_ker, ← norm_eq_zero] at hx ⊢
    rw [← hn, hx]
  let L₀ : LinearMap.range A →ₗ[𝕜] E := ((LinearMap.ker A).liftQ T hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ x, L₀ ⟨A x, x, rfl⟩ = T x := fun x => by
    have : A.quotKerEquivRange.symm ⟨A x, x, rfl⟩ = (LinearMap.ker A).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
    rfl
  let L : LinearMap.range A →ₗᵢ[𝕜] E := ⟨L₀, by
    rintro ⟨_, x, rfl⟩
    rw [hL, ← hn]; rfl⟩
  refine ⟨L.extend, fun j => ?_⟩
  have e1 : a j = ((⟨A (Pi.single j 1), Pi.single j 1, rfl⟩ : LinearMap.range A) : E) := by
    simp [A, Fintype.linearCombination_apply_single]
  rw [e1, LinearIsometry.extend_apply]
  refine (hL _).trans ?_
  simp [T, Fintype.linearCombination_apply_single]

theorem part7 : Part7 𝕜 := by
  intro d κ _ _ w hκ
  let G := gram 𝕜 w
  have hG : (0 : Matrix κ κ 𝕜) ≤ G := (posSemidef_gram 𝕜 w).nonneg
  let H := CFC.sqrt G
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)
  have hHH : H * H = G := CFC.sqrt_mul_sqrt_self G hG
  let ι := κ ⊕ Fin (d - Fintype.card κ)
  have hι : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) = Fintype.card ι := by
    simp [ι]; omega
  obtain ⟨b₀⟩ : Nonempty (OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin d))) :=
    ⟨(stdOrthonormalBasis 𝕜 _).reindex (Fintype.equivOfCardEq (by simp [hι]))⟩
  obtain ⟨L, hL⟩ := exists_isometry (fun j => ∑ i, H i j • b₀ (Sum.inl i)) w fun i j => by
    have h1 : (H * H) i j = gram 𝕜 w i j := by rw [hHH]
    rw [gram_apply] at h1
    rw [← h1]
    have ho : Orthonormal 𝕜 fun i : κ => b₀ (Sum.inl i) := b₀.orthonormal.comp _ Sum.inl_injective
    rw [ho.inner_sum]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    have h2 : star (H l i) = H i l := hH.1.apply i l
    rw [← h2]; rfl
  have ho : Orthonormal 𝕜 fun i => L (b₀ i) := b₀.orthonormal.comp_linearIsometry L
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hι (v := fun i => L (b₀ i)) (s := Set.univ)
    (ho.comp _ Subtype.val_injective)
  refine ⟨_, b, H, hH, fun j => ?_⟩
  rw [← hL j, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, hb _ (Set.mem_univ _)]

end FrameUniform
