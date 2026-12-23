import FrameUniform.Gradient

/-!
# Two close unit vectors: the gradient identities and the difference
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-- The sum of the powers of all inner products with `z`. -/
noncomputable def rowSum (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (z : EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ j, ‖(inner 𝕜 (v j) z : 𝕜)‖ ^ p

lemma row_symm (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (z : EuclideanSpace 𝕜 (Fin d)) :
    ∑ j, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p = rowSum p v z := sum_congr rfl fun j _ => by rw [norm_inner_symm]

/-- A phase that makes an inner product real and nonnegative. -/
lemma exists_phase (x y : EuclideanSpace 𝕜 (Fin d)) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ (inner 𝕜 x (c • y) : 𝕜) = (‖(inner 𝕜 x y : 𝕜)‖ : 𝕜) := by
  obtain ⟨c, hc, e⟩ := RCLike.exists_norm_eq_mul_self (inner 𝕜 x y : 𝕜)
  exact ⟨c, hc, by rw [inner_smul_right, e]⟩

section row

variable {k : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hr : RowFacts k p v) (hv : ∀ i, ‖v i‖ = 1)
include hr hv

lemma row_phase {i : Fin N} {c : 𝕜} (hc : ‖c‖ = 1) : rowSum p v (c • v i) = rowSum p v (v i) :=
  sum_congr rfl fun j _ => by rw [inner_smul_right, norm_mul, hc, one_mul]

lemma row_erase {i : Fin N} {c : 𝕜} (hc : ‖c‖ = 1) :
    rowSum p v (c • v i) = 1 + ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v j) (c • v i) : 𝕜)‖ ^ p := by
  rw [rowSum, ← add_sum_erase _ _ (mem_univ i), inner_smul_right, norm_mul, hc, one_mul,
    inner_self_eq_norm_sq_to_K, hv]
  simp

lemma row_move {i : Fin N} {c : 𝕜} (hc : ‖c‖ = 1) {z : EuclideanSpace 𝕜 (Fin d)} (hz : ‖z‖ = 1) :
    ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v j) (c • v i) : 𝕜)‖ ^ p ≤
      ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v j) z : 𝕜)‖ ^ p := by
  have h1 := hr.move i z hz
  simpa only [inner_smul_right, norm_mul, hc, one_mul, norm_inner_symm] using h1

lemma row_ge' {i : Fin N} {z : EuclideanSpace 𝕜 (Fin d)} (hz : ‖z‖ = 1) :
    rowSum p v (v i) - 1 ≤ rowSum p v z := by
  have h1 := row_move hr hv (i := i) (c := (1 : 𝕜)) norm_one hz
  have h2 := row_erase hr hv (i := i) (c := (1 : 𝕜)) norm_one
  rw [one_smul] at h1 h2
  have h3 : ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v j) z : 𝕜)‖ ^ p ≤ rowSum p v z :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
  linarith

/-- The gradient identity of the full row. The own term contributes no tangential derivative. -/
lemma row_gradient (hp : 1 < p) {i : Fin N} {c : 𝕜} (hc : ‖c‖ = 1) (h : EuclideanSpace 𝕜 (Fin d)) :
    ∑ j, ‖(inner 𝕜 (v j) (c • v i) : 𝕜)‖ ^ (p - 2) *
        RCLike.re (inner 𝕜 (inner 𝕜 (v j) (c • v i) : 𝕜) (inner 𝕜 (v j) h : 𝕜) : 𝕜) =
      rowSum p v (v i) * RCLike.re (inner 𝕜 (c • v i) h : 𝕜) := by
  have h1 := first_order (univ.erase i) v hp (x := c • v i) (by rw [norm_smul, hc, hv, one_mul])
    (fun z hz => row_move hr hv hc hz) h
  have e : (inner 𝕜 (v i) (c • v i) : 𝕜) = c := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  rw [← row_phase hr hv (i := i) hc, row_erase hr hv hc, ← add_sum_erase _ _ (mem_univ i), h1, e, hc, Real.one_rpow,
    one_mul, add_mul, one_mul, inner_smul_left, RCLike.inner_apply, mul_comm]

/-- Inequality (8), before division by the squared distance. -/
lemma gradient_pair (hp1 : 1 < p) (hp2 : p < 2) {i l : Fin N} {c : 𝕜} (hc : ‖c‖ = 1)
    {t : ℝ} (ht : (inner 𝕜 (v i) (c • v l) : 𝕜) = (t : 𝕜)) :
    (p - 1) * ∑ j, max ‖(inner 𝕜 (v j) (v i) : 𝕜)‖ ‖(inner 𝕜 (v j) (c • v l) : 𝕜)‖ ^ (p - 2) *
      ‖(inner 𝕜 (v j) (v i - c • v l) : 𝕜)‖ ^ 2 ≤ (rowSum p v (v i) + rowSum p v (v l)) * (1 - t) := by
  have h1 := row_gradient hr hv hp1 (i := i) (c := (1 : 𝕜)) norm_one (v i - c • v l)
  have h2 := row_gradient hr hv hp1 (i := l) hc (v i - c • v l)
  rw [one_smul] at h1
  have e1 : RCLike.re (inner 𝕜 (v i) (v i - c • v l) : 𝕜) = 1 - t := by
    rw [inner_sub_right, ht, inner_self_eq_norm_sq_to_K, hv]; simp
  have e2 : RCLike.re (inner 𝕜 (c • v l) (v i - c • v l) : 𝕜) = -(1 - t) := by
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_smul, hc, hv, ← inner_conj_symm, ht]; simp
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (rowSum p v (v i) + rowSum p v (v l)) * (1 - t) =
      rowSum p v (v i) * (1 - t) - rowSum p v (v l) * -(1 - t) := by ring
  rw [h3, ← h1, ← h2, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [inner_sub_right (v j) (v i) (c • v l)]
  exact grad_mono hp1 hp2 _ _

end row

/-- The contact with the normalized difference `u` of two close unit vectors is small for vectors near one of
them. -/
lemma diff_contact {w x u : EuclideanSpace 𝕜 (Fin d)} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖(inner 𝕜 w u : 𝕜)‖ ^ 2 ≤ 2 * ‖(inner 𝕜 x u : 𝕜)‖ ^ 2 + 2 * (1 - ‖(inner 𝕜 w x : 𝕜)‖ ^ 2) := by
  set a : 𝕜 := inner 𝕜 x w with ha
  have hna : ‖(inner 𝕜 w x : 𝕜)‖ = ‖a‖ := norm_inner_symm _ _
  have hr : ‖w - a • x‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h0 : (inner 𝕜 (a • x) (w - a • x) : 𝕜) = 0 := by
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, ← ha]
      simp
    have h1 := _root_.norm_add_sq (𝕜 := 𝕜) (a • x : EuclideanSpace 𝕜 (Fin d)) (w - a • x)
    rw [h0, add_sub_cancel, hw, norm_smul, hx] at h1
    simp only [map_zero, mul_zero, mul_one] at h1
    linarith
  have h1 : ‖(inner 𝕜 w u : 𝕜)‖ ≤ ‖a‖ * ‖(inner 𝕜 x u : 𝕜)‖ + ‖w - a • x‖ := by
    have e : (inner 𝕜 w u : 𝕜) = inner 𝕜 (a • x) u + inner 𝕜 (w - a • x) u := by
      rw [← inner_add_left, add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [inner_smul_left, norm_mul, RCLike.norm_conj]
    · simpa [hu] using norm_inner_le_norm (𝕜 := 𝕜) (w - a • x) u
  have ha1 : ‖a‖ ≤ 1 := by simpa [hw, hx] using norm_inner_le_norm (𝕜 := 𝕜) x w
  have h2 : ‖(inner 𝕜 w u : 𝕜)‖ ≤ ‖(inner 𝕜 x u : 𝕜)‖ + ‖w - a • x‖ :=
    h1.trans (by linarith [mul_le_mul_of_nonneg_right ha1 (norm_nonneg (inner 𝕜 x u : 𝕜))])
  rw [hna, ← hr]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖(inner 𝕜 x u : 𝕜)‖ - ‖w - a • x‖)]

end FrameUniform
