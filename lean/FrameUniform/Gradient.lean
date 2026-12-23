import FrameUniform.Costs
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities

/-!
# The derivative along a line, and two scalar inequalities

Used for the separation bound (7): the gradient identity at a position, the monotonicity of `|z| ^ (p - 2) z`, and
the comparison of one term of (8) with a power.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

lemma hasDerivAt_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {p : ℝ} (hp : 1 < p) (x h : E) :
    HasDerivAt (fun t : ℝ => ‖x + (t : 𝕜) • h‖ ^ p) (p * (‖x‖ ^ (p - 2) * RCLike.re (inner 𝕜 x h : 𝕜))) 0 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  have h1 : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h2 : HasFDerivAt (fun y : E => ‖y‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) (x + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_norm_rpow x hp
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) h = p * (‖x‖ ^ (p - 2) * RCLike.re (inner 𝕜 x h : 𝕜)) := by
    rw [← mul_assoc]; rfl
  rw [h4] at h3
  convert h3 using 2 with t
  simp only [Function.comp]
  congr 2

/-- The gradient identity: at a unit vector that minimizes a sum of powers, the derivative along `h` is that of the
norm. -/
lemma first_order {ι : Type} (s : Finset ι) (w : ι → EuclideanSpace 𝕜 (Fin d)) {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1)
    (hmin : ∀ z, ‖z‖ = 1 → ∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜)‖ ^ p ≤ ∑ j ∈ s, ‖(inner 𝕜 (w j) z : 𝕜)‖ ^ p)
    (h : EuclideanSpace 𝕜 (Fin d)) :
    ∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜)‖ ^ (p - 2) *
        RCLike.re (inner 𝕜 (inner 𝕜 (w j) x : 𝕜) (inner 𝕜 (w j) h : 𝕜) : 𝕜) =
      (∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜)‖ ^ p) * RCLike.re (inner 𝕜 x h : 𝕜) := by
  set G := ∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜)‖ ^ p with hG
  have hp0 : p ≠ 0 := by linarith
  have hhom : ∀ z : EuclideanSpace 𝕜 (Fin d), G * ‖z‖ ^ p ≤ ∑ j ∈ s, ‖(inner 𝕜 (w j) z : 𝕜)‖ ^ p := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Real.zero_rpow hp0]
    · have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h1 := hmin (((‖z‖⁻¹ : ℝ) : 𝕜) • z) (by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hz'), inv_mul_cancel₀ hz'.ne'])
      have h2 : ∀ j, ‖(inner 𝕜 (w j) (((‖z‖⁻¹ : ℝ) : 𝕜) • z) : 𝕜)‖ ^ p =
          (‖z‖ ^ p)⁻¹ * ‖(inner 𝕜 (w j) z : 𝕜)‖ ^ p := fun j => by
        rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hz'),
          Real.mul_rpow (inv_pos.2 hz').le (norm_nonneg _), Real.inv_rpow hz'.le]
      simp only [h2, ← mul_sum] at h1
      rwa [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hz' p)] at h1
  let g : ℝ → ℝ := fun t => ∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜) + (t : 𝕜) • (inner 𝕜 (w j) h : 𝕜)‖ ^ p -
    G * ‖x + (t : 𝕜) • h‖ ^ p
  have hg : HasDerivAt g (∑ j ∈ s, p * (‖(inner 𝕜 (w j) x : 𝕜)‖ ^ (p - 2) *
      RCLike.re (inner 𝕜 (inner 𝕜 (w j) x : 𝕜) (inner 𝕜 (w j) h : 𝕜) : 𝕜)) -
      G * (p * (‖x‖ ^ (p - 2) * RCLike.re (inner 𝕜 x h : 𝕜)))) 0 :=
    (HasDerivAt.fun_sum fun j _ => hasDerivAt_line hp _ _).sub ((hasDerivAt_line hp x h).const_mul G)
  have h0 : IsLocalMin g 0 := Filter.Eventually.of_forall fun t => by
    have h1 := hhom (x + (t : 𝕜) • h)
    simp only [inner_add_right, inner_smul_right] at h1
    simp only [g, smul_eq_mul, map_zero, zero_mul, add_zero, zero_smul, hx, Real.one_rpow, mul_one]
    rw [← hG]; linarith
  have h1 := h0.hasDerivAt_eq_zero hg
  rw [← mul_sum, hx, Real.one_rpow, one_mul] at h1
  have h2 : p * (∑ j ∈ s, ‖(inner 𝕜 (w j) x : 𝕜)‖ ^ (p - 2) *
      RCLike.re (inner 𝕜 (inner 𝕜 (w j) x : 𝕜) (inner 𝕜 (w j) h : 𝕜) : 𝕜)) = p * (G * RCLike.re (inner 𝕜 x h : 𝕜)) := by
    linarith
  exact mul_left_cancel₀ hp0 h2

/-- Monotonicity of `|z| ^ (p - 2) z`, for the larger number first. -/
lemma grad_mono_aux {p : ℝ} (h1 : 1 < p) (h2 : p < 2) {z w : 𝕜} (hzw : ‖w‖ ≤ ‖z‖) :
    (p - 1) * (‖z‖ ^ (p - 2) * ‖z - w‖ ^ 2) ≤
      ‖z‖ ^ (p - 2) * RCLike.re (inner 𝕜 z (z - w) : 𝕜) - ‖w‖ ^ (p - 2) * RCLike.re (inner 𝕜 w (z - w) : 𝕜) := by
  rcases (norm_nonneg z).eq_or_lt with h0 | hz
  · rw [← h0, Real.zero_rpow (by linarith)]
    have : w = 0 := norm_le_zero_iff.1 (h0 ▸ hzw)
    simp [this]
  have hP : 0 < ‖z‖ ^ (p - 2) := Real.rpow_pos_of_pos hz _
  have e1 : RCLike.re (inner 𝕜 z (z - w) : 𝕜) = ‖z - w‖ ^ 2 + RCLike.re (inner 𝕜 w (z - w) : 𝕜) := by
    have h3 : (inner 𝕜 z (z - w) : 𝕜) = inner 𝕜 (z - w) (z - w) + inner 𝕜 w (z - w) := by
      rw [← inner_add_left, sub_add_cancel]
    rw [h3, map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hr : RCLike.re (inner 𝕜 w (z - w) : 𝕜) ≤ ‖w‖ * ‖z - w‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hn : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
  rcases (norm_nonneg w).eq_or_lt with h0 | hw
  · have : w = 0 := norm_eq_zero.1 h0.symm
    subst this
    have h3 := mul_nonneg hP.le (sq_nonneg ‖z - 0‖)
    rw [e1]; simp only [inner_zero_left, map_zero, mul_zero, sub_zero, add_zero] at h3 ⊢
    nlinarith
  have hQ : ‖z‖ ^ (p - 2) ≤ ‖w‖ ^ (p - 2) := Real.rpow_le_rpow_of_nonpos hw hzw (by linarith)
  have hA : ‖w‖ ^ (p - 2) * ‖w‖ ≤ ‖z‖ ^ (p - 2) * ((p - 1) * ‖w‖ + (2 - p) * ‖z‖) := by
    have h3 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ p - 1) (by linarith : 0 ≤ 2 - p)
      hw.le hz.le (by ring)
    have h4 := mul_le_mul_of_nonneg_left h3 hP.le
    refine le_trans (le_of_eq ?_) h4
    have h5 : ‖z‖ ^ (p - 2) * ‖z‖ ^ (2 - p) = 1 := by
      rw [← Real.rpow_add hz]; simp
    have h6 : ‖w‖ ^ (p - 2) * ‖w‖ = ‖w‖ ^ (p - 1) := by
      rw [← Real.rpow_add_one hw.ne']; congr 1; ring
    rw [h6]
    calc _ = ‖w‖ ^ (p - 1) * (‖z‖ ^ (p - 2) * ‖z‖ ^ (2 - p)) := by rw [h5, mul_one]
      _ = _ := by ring
  have h7 : (‖w‖ ^ (p - 2) - ‖z‖ ^ (p - 2)) * RCLike.re (inner 𝕜 w (z - w) : 𝕜) ≤
      (2 - p) * (‖z‖ ^ (p - 2) * ‖z - w‖ ^ 2) := by
    calc _ ≤ (‖w‖ ^ (p - 2) - ‖z‖ ^ (p - 2)) * (‖w‖ * ‖z - w‖) := mul_le_mul_of_nonneg_left hr (by linarith)
      _ = (‖w‖ ^ (p - 2) * ‖w‖ - ‖z‖ ^ (p - 2) * ‖w‖) * ‖z - w‖ := by ring
      _ ≤ ((2 - p) * ‖z‖ ^ (p - 2) * (‖z‖ - ‖w‖)) * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ((2 - p) * ‖z‖ ^ (p - 2) * ‖z - w‖) * ‖z - w‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn ?_) (norm_nonneg _)
        exact mul_nonneg (by linarith) hP.le
      _ = _ := by ring
  rw [e1]; linarith

/-- Monotonicity of `|z| ^ (p - 2) z`. -/
lemma grad_mono {p : ℝ} (h1 : 1 < p) (h2 : p < 2) (z w : 𝕜) :
    (p - 1) * (max ‖z‖ ‖w‖ ^ (p - 2) * ‖z - w‖ ^ 2) ≤
      ‖z‖ ^ (p - 2) * RCLike.re (inner 𝕜 z (z - w) : 𝕜) - ‖w‖ ^ (p - 2) * RCLike.re (inner 𝕜 w (z - w) : 𝕜) := by
  rcases le_total ‖w‖ ‖z‖ with h | h
  · rw [max_eq_left h]; exact grad_mono_aux h1 h2 h
  · rw [max_eq_right h, norm_sub_rev]
    refine (grad_mono_aux h1 h2 h).trans (le_of_eq ?_)
    have e : w - z = -(z - w) := (neg_sub z w).symm
    rw [e, inner_neg_right, inner_neg_right, map_neg, map_neg]; ring

/-- One term of (8) against the power, with a parameter `τ`. -/
lemma term_ge {p α : ℝ} (h1 : 1 < p) (h2 : p < 2) (hα : p * α = 2 - p) (τ : ℝ) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (h0 : M = 0 → s = 0) :
    s ^ p + α * ((1 + τ) * s ^ p - Real.exp τ * M ^ p) ≤ M ^ (p - 2) * s ^ 2 := by
  have hα0 : 0 ≤ α := by
    by_contra h; push Not at h; nlinarith
  rcases hs.eq_or_lt with h | hs
  · subst h
    rw [Real.zero_rpow (by linarith)]
    have := mul_nonneg hα0 (mul_nonneg (Real.exp_pos τ).le (Real.rpow_nonneg hM p))
    norm_num; linarith
  have hM' : 0 < M := lt_of_le_of_ne hM fun h => hs.ne' (h0 h.symm)
  have e1 : M ^ (p - 2) * s ^ 2 = s ^ p * Real.exp ((2 - p) * (Real.log s - Real.log M)) := by
    rw [Real.rpow_def_of_pos hM', Real.rpow_def_of_pos hs, ← Real.exp_log (pow_pos hs 2), Real.log_pow, ← Real.exp_add,
      ← Real.exp_add]
    congr 1; push_cast; ring
  have e2 : Real.exp τ * M ^ p = s ^ p * Real.exp (τ - p * (Real.log s - Real.log M)) := by
    rw [Real.rpow_def_of_pos hM', Real.rpow_def_of_pos hs, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h3 := Real.add_one_le_exp ((2 - p) * (Real.log s - Real.log M))
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (τ - p * (Real.log s - Real.log M))) hα0
  have hS : 0 < s ^ p := Real.rpow_pos_of_pos hs p
  rw [e1, e2]
  have h5 : α * (p * (Real.log s - Real.log M)) = (2 - p) * (Real.log s - Real.log M) := by rw [← hα]; ring
  have h6 : 1 + α * ((1 + τ) - Real.exp (τ - p * (Real.log s - Real.log M))) ≤
      Real.exp ((2 - p) * (Real.log s - Real.log M)) := by linarith
  have := mul_le_mul_of_nonneg_left h6 hS.le
  linarith

end FrameUniform
