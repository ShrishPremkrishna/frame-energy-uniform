import FrameUniform.Costs

/-!
# Two close lines: where the contacts are

The contacts of a position of small cost are near one on a set of about `k` positions and small in total elsewhere.
A close line has the same set.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

lemma sq_le_rpow {p x : ℝ} (h2 : p < 2) (h1 : 1 < p) (h0 : 0 ≤ x) (hx : x ≤ 1) : x ^ 2 ≤ x ^ p := by
  rcases h0.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith)]; norm_num
  · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge h hx h2.le

lemma rpow_le_self' {p x : ℝ} (h1 : 1 < p) (h0 : 0 ≤ x) (hx : x ≤ 1) : x ^ p ≤ x := by
  rcases h0.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith)]
  · conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge h hx h1.le

/-- For the moduli `a`, `b`, `s` of the inner products with two close unit vectors and with their normalized
difference, and the distance `D` of the two: a set of at most about `k` positions that has almost nothing of `s`, and
almost all of `a` and `b`. -/
lemma concentration {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {p : ℝ} (h : Scale k p) (a b s : ι → ℝ) {D : ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1)
    (hD : D ^ 2 ≤ 2 / 10 ^ 4) (hD0 : 0 ≤ D) (hab : ∀ j, a j ≤ b j + D * s j)
    (hs2 : ∀ j, s j ^ 2 ≤ 1 / 10 ^ 4 + 2 * (1 - a j ^ 2)) (ga : (k : ℝ) - 1 ≤ ∑ j, a j ^ p)
    (la : ∑ j, a j ^ p ≤ k + 2) (lb : ∑ j, b j ^ p ≤ k + 2)
    (hc : ∑ j, (a j ^ p - a j ^ 2) ≤ 1 / 10 ^ 6) (hq : ∑ j, a j ^ 2 * (1 - a j ^ 2) ≤ 2.8 / 10 ^ 6 * (k : ℝ)) :
    ∃ I : Finset ι, (#I : ℝ) ≤ 1.00001 * k ∧ ∑ j ∈ I, s j ^ p ≤ 0.012 * k ∧
      ∑ j ∈ Iᶜ, max (a j) (b j) ^ p ≤ 0.001 * k := by
  have hp1 := h.crossing.1
  have hp2 := h.crossing.2.1
  have hk : (10 : ℝ) ^ 6 ≤ k := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h.k_ge
  let I : Finset ι := univ.filter fun j => 1 / 2 < a j ^ 2
  have split : ∀ f : ι → ℝ, ∑ j ∈ I, f j + ∑ j ∈ Iᶜ, f j = ∑ j, f j := fun f =>
    sum_add_sum_compl I f
  have hI : ∀ j ∈ I, 1 / 2 < a j ^ 2 := fun j hj => (mem_filter.1 hj).2
  have hJ : ∀ j ∈ Iᶜ, a j ^ 2 ≤ 1 / 2 := fun j hj => not_lt.1 fun h => mem_compl.1 hj (mem_filter.2 ⟨mem_univ j, h⟩)
  have a2 : ∀ j, a j ^ 2 ≤ 1 := fun j => pow_le_one₀ (ha j).1 (ha j).2
  have hac : ∀ j, a j ^ 2 ≤ a j ^ p := fun j => sq_le_rpow hp2 hp1 (ha j).1 (ha j).2
  -- the squares away from zero and one
  have q1 : ∑ j ∈ I, (1 - a j ^ 2) + ∑ j ∈ Iᶜ, a j ^ 2 ≤ 5.6 / 10 ^ 6 * k := by
    have e1 : ∑ j ∈ I, (1 - a j ^ 2) ≤ ∑ j ∈ I, 2 * (a j ^ 2 * (1 - a j ^ 2)) := sum_le_sum fun j hj => by
      nlinarith [hI j hj, a2 j]
    have e2 : ∑ j ∈ Iᶜ, a j ^ 2 ≤ ∑ j ∈ Iᶜ, 2 * (a j ^ 2 * (1 - a j ^ 2)) := sum_le_sum fun j hj => by
      nlinarith [hJ j hj, sq_nonneg (a j)]
    have e3 := split fun j => 2 * (a j ^ 2 * (1 - a j ^ 2))
    rw [← mul_sum, ← mul_sum, ← mul_sum] at e3
    rw [← mul_sum] at e1 e2
    linarith
  have q2 : 0 ≤ ∑ j ∈ I, (1 - a j ^ 2) := sum_nonneg fun j _ => by linarith [a2 j]
  have q3 : 0 ≤ ∑ j ∈ Iᶜ, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have q4 : ∑ j ∈ I, (1 - a j ^ 2) = #I - ∑ j ∈ I, a j ^ 2 := by rw [sum_sub_distrib]; simp
  have q5 : ∑ j, a j ^ p - ∑ j, a j ^ 2 ≤ 1 / 10 ^ 6 := by rw [← sum_sub_distrib]; exact hc
  have q6 : ∑ j, a j ^ 2 ≤ ∑ j, a j ^ p := sum_le_sum fun j _ => hac j
  have q7 := split fun j => a j ^ 2
  have hcard : (#I : ℝ) ≤ 1.00001 * k := by linarith
  -- the squares and the powers of `s` on `I`
  have s1 : ∑ j ∈ I, s j ^ 2 ≤ 0.00012 * k := by
    have e1 := sum_le_sum fun j (_ : j ∈ I) => hs2 j
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at e1
    linarith
  have s2 : ∑ j ∈ I, s j ^ p ≤ 0.012 * k := by
    have e1 : ∑ j ∈ I, s j ^ p ≤ ∑ j ∈ I, (50 * s j ^ 2 + 0.005) := sum_le_sum fun j _ => by
      have := rpow_le_self' hp1 (hs j).1 (hs j).2
      nlinarith [sq_nonneg (s j - 0.01)]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at e1
    linarith
  -- the powers off `I`
  have b1 : ∑ j ∈ I, a j ^ 2 - 2 / 10 ^ 4 * #I - 0.00012 * k ≤ ∑ j ∈ I, b j ^ p := by
    have e1 : ∑ j ∈ I, (a j ^ 2 - 2 / 10 ^ 4 - s j ^ 2) ≤ ∑ j ∈ I, b j ^ p := sum_le_sum fun j _ => by
      refine le_trans ?_ (sq_le_rpow hp2 hp1 (hb j).1 (hb j).2)
      have h1 := hab j
      have h2 : 2 * (D * s j) ≤ D ^ 2 + s j ^ 2 := by nlinarith [sq_nonneg (D - s j)]
      rcases le_total (a j) (b j) with h3 | h3
      · nlinarith [pow_le_pow_left₀ (ha j).1 h3 2, sq_nonneg (s j)]
      · have h4 : (a j - b j) * (a j + b j) ≤ (D * s j) * 2 :=
          mul_le_mul (by linarith) (by linarith [(ha j).2, (hb j).2]) (by linarith [(ha j).1, (hb j).1])
            (mul_nonneg hD0 (hs j).1)
        nlinarith
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at e1
    linarith
  have a1 : ∑ j ∈ Iᶜ, max (a j) (b j) ^ p ≤ 0.001 * k := by
    have e1 : ∑ j ∈ Iᶜ, max (a j) (b j) ^ p ≤ ∑ j ∈ Iᶜ, (a j ^ p + b j ^ p) := sum_le_sum fun j _ => by
      have h1 := Real.rpow_nonneg (ha j).1 p
      have h2 := Real.rpow_nonneg (hb j).1 p
      rcases le_total (a j) (b j) with h3 | h3
      · rw [max_eq_right h3]; linarith
      · rw [max_eq_left h3]; linarith
    have e2 : ∑ j ∈ I, a j ^ 2 ≤ ∑ j ∈ I, a j ^ p := sum_le_sum fun j _ => hac j
    have e3 := split fun j => a j ^ p
    have e4 := split fun j => b j ^ p
    rw [sum_add_distrib] at e1
    linarith
  exact ⟨I, hcard, s2, a1⟩

end FrameUniform
