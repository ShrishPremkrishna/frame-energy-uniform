import FrameUniform.Gradient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two close lines: comparison of (8) with one row
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

lemma exp_six : Real.exp 6 ≤ 404 := by
  have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h1]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6).trans ?_
  norm_num

/-- The numerical contradiction, for the moduli `a`, `b`, `s` of the inner products with two close unit vectors and
with their normalized difference. -/
lemma comparison {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {p : ℝ} (h : Scale k p) (a b s : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1)
    (h0 : ∀ j, max (a j) (b j) = 0 → s j = 0) (gs : (k : ℝ) - 1 ≤ ∑ j, s j ^ p)
    {F : ℝ} (lF : F ≤ k + 2) (hm : F - 1 ≤ ∑ j, s j ^ p)
    (h8 : (p - 1) * ∑ j, max (a j) (b j) ^ (p - 2) * s j ^ 2 ≤ F) (I : Finset ι)
    (hcard : (#I : ℝ) ≤ 1.00001 * k) (s2 : ∑ j ∈ I, s j ^ p ≤ 0.012 * k)
    (a1 : ∑ j ∈ Iᶜ, max (a j) (b j) ^ p ≤ 0.001 * k) : False := by
  have hp1 := h.crossing.1
  have hp2 := h.crossing.2.1
  have hk : (10 : ℝ) ^ 6 ≤ k := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h.k_ge
  have split : ∀ f : ι → ℝ, ∑ j ∈ I, f j + ∑ j ∈ Iᶜ, f j = ∑ j, f j := fun f => sum_add_sum_compl I f
  -- comparison of (8) with the row at the difference
  obtain ⟨α, hα⟩ : ∃ α, α = (2 - p) / p := ⟨_, rfl⟩
  have hα1 : p * α = 2 - p := by rw [hα]; field_simp
  have hα0 : 1 - p / 2 ≤ α := by
    rw [hα, le_div_iff₀ (by linarith)]; nlinarith
  have hM : ∀ j, 0 ≤ max (a j) (b j) := fun j => le_max_of_le_left (ha j).1
  have c1 : ∑ j ∈ I, s j ^ p - α * #I ≤ ∑ j ∈ I, max (a j) (b j) ^ (p - 2) * s j ^ 2 := by
    have e1 : ∑ j ∈ I, (s j ^ p - α) ≤ ∑ j ∈ I, max (a j) (b j) ^ (p - 2) * s j ^ 2 := sum_le_sum fun j _ => by
      refine le_trans ?_ (term_ge hp1 hp2 hα1 0 (hM j) (hs j).1 (h0 j))
      have h1 : max (a j) (b j) ^ p ≤ 1 := Real.rpow_le_one (hM j) (max_le (ha j).2 (hb j).2) (by linarith)
      have h2 := Real.rpow_nonneg (hs j).1 p
      have h3 := mul_nonneg (by linarith : 0 ≤ α) (by linarith : 0 ≤ s j ^ p + (1 - max (a j) (b j) ^ p))
      rw [Real.exp_zero]; linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at e1
    linarith
  have c2 : ∑ j ∈ Iᶜ, s j ^ p + α * (7 * ∑ j ∈ Iᶜ, s j ^ p - Real.exp 6 * ∑ j ∈ Iᶜ, max (a j) (b j) ^ p) ≤
      ∑ j ∈ Iᶜ, max (a j) (b j) ^ (p - 2) * s j ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := term_ge hp1 hp2 hα1 6 (hM j) (hs j).1 (h0 j)
    norm_num at this ⊢; linarith
  have c3 := split fun j => max (a j) (b j) ^ (p - 2) * s j ^ 2
  have c4 := split fun j => s j ^ p
  have c5 : Real.exp 6 * ∑ j ∈ Iᶜ, max (a j) (b j) ^ p ≤ 404 * (0.001 * k) :=
    mul_le_mul exp_six a1 (sum_nonneg fun j _ => Real.rpow_nonneg (hM j) p) (by norm_num)
  have c6 : 5.5 * k ≤ 7 * ∑ j ∈ Iᶜ, s j ^ p - Real.exp 6 * ∑ j ∈ Iᶜ, max (a j) (b j) ^ p - #I := by linarith
  have c7 : 1.98 ≤ α * (7 * ∑ j ∈ Iᶜ, s j ^ p - Real.exp 6 * ∑ j ∈ Iᶜ, max (a j) (b j) ^ p - #I) := by
    refine le_trans ?_ (mul_le_mul hα0 c6 (by linarith) (by linarith [h.one_sub_pos]))
    linarith [h.γ_lower]
  have c8 : F - 1 + 1.98 ≤ ∑ j, max (a j) (b j) ^ (p - 2) * s j ^ 2 := by linarith
  have c9 := (mul_le_mul_of_nonneg_left c8 (by linarith : 0 ≤ p - 1)).trans h8
  have d1 : (2 - p) * F ≤ (2 - p) * (k + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have d2 : 1 - p / 2 ≤ 0.001 := by
    have := h.γ_upper
    by_contra hn
    push Not at hn
    nlinarith
  linarith [h.γ_upper]

end FrameUniform
