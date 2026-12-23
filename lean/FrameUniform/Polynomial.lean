import FrameUniform.Interface
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part 9: the polynomial below the logarithm, (20) and (21)
-/

namespace FrameUniform

open Finset

lemma ell_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ ell x := by
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  refine mul_nonneg (by linarith) ?_
  nlinarith [sq_nonneg (1 - 2 * x)]

lemma ell_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ell x ≤ 3 := by
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  have h2 : 2 * Real.log 2 + (2 - 2 * Real.log 2) * (1 - 2 * x) + (1 - 2 * x) ^ 2 / 6 ≤ 3 := by nlinarith
  have h3 : 0 ≤ 2 * Real.log 2 + (2 - 2 * Real.log 2) * (1 - 2 * x) + (1 - 2 * x) ^ 2 / 6 := by
    nlinarith [sq_nonneg (1 - 2 * x)]
  exact (mul_le_of_le_one_left h3 (by linarith)).trans h2

lemma ell_log {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : ell x ≤ -Real.log x := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set L := Real.log 2 with hL
  let F : ℝ → ℝ := fun x => -Real.log x - ell x
  let B : ℝ → ℝ := fun x => -x⁻¹ + 2 * (2 - 2 * L) + (5 - 6 * x) / 6
  have hF : ∀ x, 0 < x → HasDerivAt F ((1 - 2 * x) * B x) x := by
    intro x hx
    have e1 := (Real.hasDerivAt_log hx.ne').neg
    have e2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have e3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
    have e4 := e2.mul (((e3.const_mul (2 - 2 * L)).const_add (2 * L)).add ((e3.pow 2).div_const 6))
    refine (e1.sub e4).congr_deriv ?_
    simp only [B, Pi.add_apply, Pi.pow_apply]
    field_simp
    ring
  have hc : ∀ a b : ℝ, 0 < a → ContinuousOn F (Set.Icc a b) := fun a b ha x hx =>
    (hF x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hB : ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ 1 → B y ≤ B z := by
    intro y z hy hyz hz
    have hz0 := hy.trans_le hyz
    have : y⁻¹ - z⁻¹ = (z - y) * (y⁻¹ * z⁻¹) := by field_simp
    have h2 : 1 ≤ y⁻¹ * z⁻¹ := one_le_mul_of_one_le_of_one_le (one_le_inv₀ hy |>.2 (hyz.trans hz)) (one_le_inv₀ hz0 |>.2 hz)
    simp only [B]; nlinarith
  have half : F (1 / 2) = 0 := by
    simp only [F, ell, one_div, Real.log_inv]; ring
  have one : F 1 = 0 := by simp [F, ell]
  suffices 0 ≤ F x by simp only [F] at this; linarith
  by_contra hneg
  rw [not_le] at hneg
  rcases lt_trichotomy x (1 / 2) with hx | hx | hx
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F _ hx (hc _ _ h0) fun y hy => hF y (h0.trans hy.1)
    have h3 : 0 < (F (1 / 2) - F x) / (1 / 2 - x) := div_pos (by linarith) (by linarith)
    rw [← hc2] at h3
    have h4 := hB c (1 / 2) (h0.trans hc1.1) hc1.2.le (by norm_num)
    have h5 : B (1 / 2) < 0 := by simp only [B]; norm_num; linarith
    nlinarith [hc1.2]
  · rw [hx, half] at hneg; exact lt_irrefl _ hneg
  · have hx1 : x < 1 := lt_of_le_of_ne h1 fun e => by rw [e, one] at hneg; exact lt_irrefl _ hneg
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F _ hx (hc _ _ (by norm_num)) fun y hy =>
      hF y (lt_trans (by norm_num) hy.1)
    obtain ⟨c', hc1', hc2'⟩ := exists_hasDerivAt_eq_slope F _ hx1 (hc _ _ h0) fun y hy => hF y (h0.trans hy.1)
    have h3 : (F x - F (1 / 2)) / (x - 1 / 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have h3' : 0 < (F 1 - F x) / (1 - x) := div_pos (by linarith) (by linarith)
    rw [← hc2] at h3
    rw [← hc2'] at h3'
    have h4 := hB c c' (lt_trans (by norm_num) hc1.1) (hc1.2.trans hc1'.1).le hc1'.2.le
    have h5 : 0 < B c := by nlinarith [hc1.1]
    have h6 : B c' < 0 := by nlinarith [hc1'.1]
    linarith

/-- The sum of `x (1 - x) (1 - 2 x)` over a probability vector is nonnegative. -/
lemma cubic_nonneg {ι : Type} [Fintype ι] (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    0 ≤ ∑ i, x i * (1 - x i) * (1 - 2 * x i) := by
  classical
  have hle : ∀ i, x i ≤ 1 := fun i => h1 ▸ single_le_sum (fun j _ => h0 j) (mem_univ i)
  by_cases h : ∀ i, x i ≤ 1 / 2
  · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (h0 i) (by linarith [hle i])) (by linarith [h i])
  push Not at h
  obtain ⟨i, hi⟩ := h
  have h2 := add_sum_erase univ x (mem_univ i)
  rw [h1] at h2
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h3 : ∀ j ∈ univ.erase i, x j * (x i * (2 * x i - 1)) ≤ x j * (1 - x j) * (1 - 2 * x j) := fun j hj => by
    have h4 : x j ≤ 1 - x i := by linarith [single_le_sum (fun l _ => h0 l) hj]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h0 j)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hle j])
  have h5 := sum_le_sum h3
  rw [← sum_mul, show ∑ j ∈ univ.erase i, x j = 1 - x i by linarith] at h5
  linarith

lemma pointGap_eq (x : ℝ) : pointGap x =
    1 / 6 * (x * (1 - x) * (1 - 2 * x) ^ 2) + (2 - 2 * Real.log 2) * (x * (1 - x) * (1 - 2 * x)) := by
  rw [pointGap, ell]; ring

theorem part9 : Part9 where
  ell_nonneg _ := ell_nonneg
  ell_le _ := ell_le
  ell_log _ := ell_log
  vector ι _ x h0 h1 := by
    have h2 := mul_nonneg (by linarith [Real.log_two_lt_d9] : (0 : ℝ) ≤ 2 - 2 * Real.log 2) (cubic_nonneg x h0 h1)
    simp only [pointGap_eq, sum_add_distrib, ← mul_sum]
    linarith
  point x h0 h1 := by
    have h2 := Real.log_two_lt_d9
    have h3 : 0.3 ≤ 1 / 6 * (1 - 2 * x) ^ 2 + (2 - 2 * Real.log 2) * (1 - 2 * x) := by nlinarith
    have h4 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
    rw [pointGap_eq]
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  transfer w M r t hw hM h1 hr hr1 ht ht1 := by
    rw [Real.negMulLog]
    rcases le_total t r with h | h
    · rw [abs_of_nonpos (by linarith)]
      have h2 : w * t ≤ -t * Real.log t := by
        rcases ht.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have := Real.log_le_log h0 (h.trans hr1)
          rw [Real.log_exp] at this
          nlinarith
      nlinarith
    · rw [abs_of_nonneg (by linarith)]
      rcases hr.eq_or_lt with h0 | h0
      · rw [← h0]
        have := Real.negMulLog_nonneg ht ht1
        rw [Real.negMulLog] at this
        nlinarith
      · have ht0 := h0.trans_le h
        have h2 := Real.log_le_log h0 hr1
        rw [Real.log_exp] at h2
        have h3 := Real.log_le_sub_one_of_pos (div_pos ht0 h0)
        rw [Real.log_div ht0.ne' h0.ne'] at h3
        have h4 : r * (Real.log t - Real.log r) ≤ t - r := by
          refine (mul_le_mul_of_nonneg_left h3 hr).trans (le_of_eq ?_)
          field_simp
        have h5 := Real.log_nonpos ht ht1
        nlinarith

end FrameUniform
