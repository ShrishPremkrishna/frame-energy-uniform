import FrameUniform.Closepair
import FrameUniform.Comparison
import FrameUniform.Concentration

/-!
# Part 4: separation

A position of small cost has no other line at distance below `0.01`, inequality (7). The first-order conditions at two
close lines give (8), and the comparison with the row at the difference of the two unit vectors contradicts it.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

lemma separated {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hs : Scale k p)
    (h : Minimizer k d m p v) (hr : RowFacts k p v) : Separated p v := by
  intro i hi l
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  have hv := h.unit
  have hp1 := hs.crossing.1
  have hp2 := hs.crossing.2.1
  obtain ⟨c, hc, ht⟩ := exists_phase (v i) (v l)
  set t := ‖(inner 𝕜 (v i) (v l) : 𝕜)‖ with htdef
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := lt_of_le_of_ne (inner_le hv i l) fun e => n1 (by rw [sq, ← htdef, e, one_pow])
  have ht2 : 1 - 1 / 10 ^ 4 < t ^ 2 := n2
  have ht3 : 1 - t ≤ 1 / 10 ^ 4 := by nlinarith
  set y := c • v l with hy
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, hc, hv, one_mul]
  set D := ‖v i - y‖ with hD
  have hD2 : D ^ 2 = 2 * (1 - t) := by
    rw [hD, norm_sub_sq (𝕜 := 𝕜), ht, hv, hy1, RCLike.ofReal_re]; ring
  have hD0 : 0 < D := lt_of_le_of_ne (norm_nonneg _) fun e => by rw [← e] at hD2; linarith
  set u := ((D⁻¹ : ℝ) : 𝕜) • (v i - y) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hD0), ← hD, inv_mul_cancel₀ hD0.ne']
  have hsu : ∀ w, ‖(inner 𝕜 w (v i - y) : 𝕜)‖ = D * ‖(inner 𝕜 w u : 𝕜)‖ := fun w => by
    rw [hu, inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hD0), mul_inv_cancel_left₀ hD0.ne']
  have hxu : ‖(inner 𝕜 (v i) u : 𝕜)‖ ^ 2 ≤ 1 / 2 / 10 ^ 4 := by
    have e1 : (inner 𝕜 (v i) (v i - y) : 𝕜) = ((1 - t : ℝ) : 𝕜) := by
      rw [inner_sub_right, ht, inner_self_eq_norm_sq_to_K, hv]; simp
    have e2 := hsu (v i)
    rw [e1, RCLike.norm_ofReal, abs_of_pos (by linarith)] at e2
    have e3 : (1 - t) * (1 - t) = (1 - t) * (2 * ‖(inner 𝕜 (v i) u : 𝕜)‖ ^ 2) := by
      calc _ = D ^ 2 * ‖(inner 𝕜 (v i) u : 𝕜)‖ ^ 2 := by rw [← mul_pow, ← e2]; ring
        _ = _ := by rw [hD2]; ring
    have e4 := mul_left_cancel₀ (by linarith : (1 - t : ℝ) ≠ 0) e3
    linarith
  have hk := hs.k_pos
  let a : Fin N → ℝ := fun j => ‖(inner 𝕜 (v j) (v i) : 𝕜)‖
  let b : Fin N → ℝ := fun j => ‖(inner 𝕜 (v j) y : 𝕜)‖
  let s : Fin N → ℝ := fun j => ‖(inner 𝕜 (v j) u : 𝕜)‖
  have le1 : ∀ z, ‖z‖ = 1 → ∀ j, 0 ≤ ‖(inner 𝕜 (v j) z : 𝕜)‖ ∧ ‖(inner 𝕜 (v j) z : 𝕜)‖ ≤ 1 := fun z hz j =>
    ⟨norm_nonneg _, by simpa [hv, hz] using norm_inner_le_norm (𝕜 := 𝕜) (v j) z⟩
  have ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := le1 _ (hv i)
  have hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := le1 _ hy1
  have hs' : ∀ j, 0 ≤ s j ∧ s j ≤ 1 := le1 _ hu1
  have hdiff : ∀ j, (inner 𝕜 (v j) (v i) : 𝕜) = inner 𝕜 (v j) y + inner 𝕜 (v j) (v i - y) := fun j => by
    rw [← inner_add_right, add_sub_cancel]
  have hab : ∀ j, a j ≤ b j + D * s j := fun j => by
    change ‖(inner 𝕜 (v j) (v i) : 𝕜)‖ ≤ _
    rw [hdiff j]
    exact (norm_add_le _ _).trans (by rw [hsu])
  have h0 : ∀ j, max (a j) (b j) = 0 → s j = 0 := fun j hj => by
    have h1 : a j = 0 := le_antisymm (hj ▸ le_max_left _ _) (ha j).1
    have h2 : b j = 0 := le_antisymm (hj ▸ le_max_right _ _) (hb j).1
    have h3 := hdiff j
    rw [norm_eq_zero.1 h1, norm_eq_zero.1 h2, zero_add] at h3
    have h4 := hsu (v j)
    rw [← h3, norm_zero] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hD0.ne'
  have ea : ∑ j, a j ^ p = rowSum p v (v i) := rfl
  have eb : ∑ j, b j ^ p = rowSum p v (v l) := row_phase hr hv hc
  have es : ∑ j, s j ^ p = rowSum p v u := rfl
  have sa : ∀ j, a j ^ 2 = sq v i j := fun j => sq_symm j i
  have ca : ∀ j, a j ^ p - a j ^ 2 = cost p v i j := fun j => cost_symm j i
  have ge : ∀ z, ‖z‖ = 1 → (k : ℝ) - 1 ≤ rowSum p v z := fun z hz => by rw [← row_symm]; exact hr.row_ge z hz
  have le : ∀ j, rowSum p v (v j) ≤ k + 2 := fun j => by rw [← row_symm]; exact hr.row_le j
  have hq : ∑ j, a j ^ 2 * (1 - a j ^ 2) ≤ 2.8 / 10 ^ 6 * (k : ℝ) := by
    have h1 := (sum_le_sum fun j (_ : j ∈ univ) => cost_ge' hv hs i j).trans hi
    rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ hk] at h1
    simp only [sa]
    linarith
  obtain ⟨I, i1, i2, i3⟩ := concentration hs a b s ha hb hs' (by rw [hD2]; linarith) hD0.le hab
    (fun j => by have := diff_contact (𝕜 := 𝕜) (hv j) (hv i) hu1; simp only [a, s]; linarith)
    (by rw [ea]; exact ge _ (hv i)) (by rw [ea]; exact le i) (by rw [eb]; exact le l)
    (by simp only [ca]; exact hi) hq
  refine comparison hs a b s ha hb hs' h0 (by rw [es]; exact ge u hu1)
    (F := (rowSum p v (v i) + rowSum p v (v l)) / 2) (by linarith [le i, le l]) ?_ ?_ I i1 i2 i3
  · rw [es]; linarith [row_ge' hr hv (i := i) hu1, row_ge' hr hv (i := l) hu1]
  · have h1 := gradient_pair hr hv hp1 hp2 hc ht
    have h2 : ∑ j, max (a j) (b j) ^ (p - 2) * ‖(inner 𝕜 (v j) (v i - y) : 𝕜)‖ ^ 2 =
        D ^ 2 * ∑ j, max (a j) (b j) ^ (p - 2) * s j ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hsu]; ring
    have h3 := (mul_le_mul_of_nonneg_left h2.symm.le (by linarith : 0 ≤ p - 1)).trans h1
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * (1 - t))
    rw [hD2] at h3
    linarith

/-- Part 4. -/
theorem part4 : Part4 𝕜 := fun _ _ _ _ _ _ hs h hr => separated hs h hr

end FrameUniform
