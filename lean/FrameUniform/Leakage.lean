import FrameUniform.Groups
import FrameUniform.Taylor
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Outside contacts of a block, and disjointness of blocks
-/

namespace FrameUniform

open Finset
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N k : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {a b y : Fin N}

/-- Positions with a contact that is not small are in the same block. -/
lemma Eligible.connected (h : Eligible k v a b y) {i j : Fin N} (hi : i ∈ block v a b y)
    (hij : 1 / 10 ^ 14 < sq v i j) : j ∈ block v a b y := by
  by_contra hn
  exact absurd (h.isolated i hi j hn) (not_le.2 hij)

lemma Eligible.y_edge (hv : ∀ i, ‖v i‖ = 1) (h : Eligible k v a b y) {j : Fin N} (hj : j ∈ line v a ∪ line v b) :
    1 / 10 ^ 14 < sq v j y := by
  rcases mem_union.1 hj with hj | hj
  · rw [line_sq hv hj]; exact lt_of_lt_of_le (by norm_num) h.con_a.1
  · rw [line_sq hv hj]; exact lt_of_lt_of_le (by norm_num) h.con_b.1

lemma block_sub (hv : ∀ i, ‖v i‖ = 1) {a' b' y' : Fin N} (h : Eligible k v a b y) (h' : Eligible k v a' b' y')
    {x : Fin N} (hx : x ∈ block v a b y) (hx' : x ∈ block v a' b' y') : block v a b y ⊆ block v a' b' y' := by
  have hy : y ∈ block v a' b' y' := by
    rcases mem_insert.1 hx with rfl | hl
    · exact hx'
    · exact h'.connected hx' (h.y_edge hv hl)
  intro j hj
  rcases mem_insert.1 hj with rfl | hl
  · exact hy
  · exact h'.connected hy (by rw [sq_symm]; exact h.y_edge hv hl)

lemma block_eq_or_disjoint (hv : ∀ i, ‖v i‖ = 1) {a' b' y' : Fin N} (h : Eligible k v a b y)
    (h' : Eligible k v a' b' y') : block v a b y = block v a' b' y' ∨ Disjoint (block v a b y) (block v a' b' y') := by
  by_cases hd : Disjoint (block v a b y) (block v a' b' y')
  · exact Or.inr hd
  · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 hd
    exact Or.inl (subset_antisymm (block_sub hv h h' h1 h2) (block_sub hv h' h h2 h1))

/-- The second bound of (9), for one block. -/
lemma Eligible.outside_cost (hs : Scale k p) (h : Eligible k v a b y) :
    11 / k * ∑ i ∈ block v a b y, ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ≤
      ∑ i ∈ block v a b y, ∑ j ∈ (block v a b y)ᶜ, cost p v i j := by
  simp only [mul_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    small_cost hs (norm_nonneg _) (h.isolated i hi j (mem_compl.1 hj))

/-- A power of a sum of three squares. -/
lemma three_pow {q A B C K : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (1.01 * A + K * (B + C)) ^ q ≤ 1.01 * A ^ q + K * (B ^ q + C ^ q) := by
  have hK0 : 0 ≤ K := by linarith
  have e1 : ∀ {c x : ℝ}, 1 ≤ c → 0 ≤ x → (c * x) ^ q ≤ c * x ^ q := fun {c x} hc hx => by
    rw [Real.mul_rpow (by linarith) hx]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    conv_rhs => rw [← Real.rpow_one c]
    exact Real.rpow_le_rpow_of_exponent_le hc h1
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) h0 h1).trans (add_le_add (e1 (by norm_num) hA) ?_)
  refine (e1 hK (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
  exact Real.rpow_add_le_add_rpow hB hC h0 h1

/-- The contact of the part of a vector perpendicular to a plane. -/
lemma perp_contact {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a b y x : E} {s t : 𝕜} (hp0 : 0 ≤ p)
    (hp2 : p ≤ 2) (hst : ‖s‖ ^ 2 + ‖t‖ ^ 2 ≤ 1.9) :
    ‖(inner 𝕜 (y - (s • a + t • b)) x : 𝕜)‖ ^ p ≤ 1.01 * ‖(inner 𝕜 y x : 𝕜)‖ ^ p +
      202 * (‖(inner 𝕜 a x : 𝕜)‖ ^ p + ‖(inner 𝕜 b x : 𝕜)‖ ^ p) := by
  have e : ∀ z : ℝ, 0 ≤ z → z ^ p = (z ^ 2) ^ (p / 2) := fun z hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; congr 1; push_cast; ring
  rw [e _ (norm_nonneg _), e _ (norm_nonneg (inner 𝕜 y x : 𝕜)), e _ (norm_nonneg (inner 𝕜 a x : 𝕜)),
    e _ (norm_nonneg (inner 𝕜 b x : 𝕜))]
  refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
    (three_pow (by linarith) (by linarith) (by norm_num) (by positivity) (by positivity) (by positivity))
  have h1 : ‖(inner 𝕜 (y - (s • a + t • b)) x : 𝕜)‖ ≤
      ‖(inner 𝕜 y x : 𝕜)‖ + (‖s‖ * ‖(inner 𝕜 a x : 𝕜)‖ + ‖t‖ * ‖(inner 𝕜 b x : 𝕜)‖) := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (le_of_eq ?_)) _)
    simp only [norm_mul, RCLike.norm_conj]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  generalize ‖(inner 𝕜 y x : 𝕜)‖ = Y
  generalize ‖(inner 𝕜 a x : 𝕜)‖ = P
  generalize ‖(inner 𝕜 b x : 𝕜)‖ = Q
  have h2 : (‖s‖ * P + ‖t‖ * Q) ^ 2 ≤ (‖s‖ ^ 2 + ‖t‖ ^ 2) * (P ^ 2 + Q ^ 2) := by
    nlinarith [sq_nonneg (‖s‖ * Q - ‖t‖ * P)]
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hst (by positivity))
  nlinarith [sq_nonneg (Y - 100 * (‖s‖ * P + ‖t‖ * Q))]

/-- The bound (10), for one block. The part of the extra vector in the plane is `s • v a + t • v b`. -/
lemma Eligible.leak (hs : Scale k p) (hv : ∀ i, ‖v i‖ = 1) (hr : RowFacts k p v) (h : Eligible k v a b y) {s t : 𝕜}
    (hst : ‖s‖ ^ 2 + ‖t‖ ^ 2 ≤ 1.9) (ha : inner 𝕜 (v a) (v y - (s • v a + t • v b)) = (0 : 𝕜))
    (hb : inner 𝕜 (v b) (v y - (s • v a + t • v b)) = (0 : 𝕜)) :
    (k - 2) * ‖v y - (s • v a + t • v b)‖ ^ 2 ≤
      1.01 * ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v y) (v j) : 𝕜)‖ ^ p +
      202 / k * ∑ i ∈ line v a ∪ line v b, ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p := by
  have hk := hs.k_pos
  have hp0 : 0 < p := by linarith [hs.crossing.1]
  have hp2 : p ≤ 2 := hs.crossing.2.1.le
  set w := v y - (s • v a + t • v b) with hw
  set B := block v a b y
  -- the right side
  have r1 : ∑ i ∈ line v a ∪ line v b, ∑ j ∈ Bᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p =
      k * ∑ j ∈ Bᶜ, (‖(inner 𝕜 (v a) (v j) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v b) (v j) : 𝕜)‖ ^ p) := by
    rw [sum_union (line_disj hv (h.b_notin hs.k_ge)), sum_congr rfl fun i hi => sum_congr rfl fun j _ => by
      rw [line_inner hv hi], sum_congr (s₁ := line v b) rfl fun i hi => sum_congr rfl fun j _ => by
      rw [line_inner hv hi]]
    simp only [sum_const, h.card_a, h.card_b, nsmul_eq_mul, sum_add_distrib]; ring
  have r2 : 1.01 * ∑ j ∈ Bᶜ, ‖(inner 𝕜 (v y) (v j) : 𝕜)‖ ^ p +
      202 / k * ∑ i ∈ line v a ∪ line v b, ∑ j ∈ Bᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p =
      ∑ j ∈ Bᶜ, (1.01 * ‖(inner 𝕜 (v y) (v j) : 𝕜)‖ ^ p +
        202 * (‖(inner 𝕜 (v a) (v j) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v b) (v j) : 𝕜)‖ ^ p)) := by
    rw [r1, sum_add_distrib (g := fun j => 202 * _), ← mul_sum, ← mul_sum]; field_simp
  rw [r2]
  refine le_trans ?_ (sum_le_sum fun j _ => perp_contact hp0.le hp2 hst)
  rw [← hw]
  -- the row of the perpendicular part
  have hyw : (inner 𝕜 w (v y) : 𝕜) = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
    have ha' : inner 𝕜 w (v a) = (0 : 𝕜) := by rw [← inner_conj_symm, ha, map_zero]
    have hb' : inner 𝕜 w (v b) = (0 : 𝕜) := by rw [← inner_conj_symm, hb, map_zero]
    have : v y = w + (s • v a + t • v b) := by rw [hw]; abel
    rw [this, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, ha', hb',
      inner_self_eq_norm_sq_to_K]; simp
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    have : 0 ≤ ∑ j ∈ Bᶜ, ‖(inner 𝕜 w (v j) : 𝕜)‖ ^ p := by positivity
    simpa using this
  have hw1 : ‖w‖ ≤ 1 := by
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) w (v y)
    rw [hyw, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hv, mul_one] at h1
    nlinarith
  have h1 := hr.row_ge (((‖w‖⁻¹ : ℝ) : 𝕜) • w) (by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), inv_mul_cancel₀ h0.ne'])
  have h2 : ∀ j, ‖(inner 𝕜 (((‖w‖⁻¹ : ℝ) : 𝕜) • w) (v j) : 𝕜)‖ ^ p = (‖w‖ ^ p)⁻¹ * ‖(inner 𝕜 w (v j) : 𝕜)‖ ^ p := by
    intro j
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow h0.le]
  have hwp : 0 < ‖w‖ ^ p := by positivity
  rw [sum_congr rfl fun j _ => h2 j, ← mul_sum, inv_mul_eq_div, le_div_iff₀ hwp, ← sum_add_sum_compl B,
    h.sum_block hv hs.k_ge] at h1
  have h3 : ∀ {i}, inner 𝕜 (v i) w = (0 : 𝕜) → ∑ j ∈ line v i, ‖(inner 𝕜 w (v j) : 𝕜)‖ ^ p = 0 := fun {i} hi =>
    sum_eq_zero fun j hj => by rw [norm_inner_symm, line_inner hv hj, hi, norm_zero, Real.zero_rpow hp0.ne']
  rw [h3 ha, h3 hb, hyw, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at h1
  have h4 : (‖w‖ ^ 2) ^ p ≤ ‖w‖ ^ p :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) hp0.le
  have h5 : ‖w‖ ^ 2 ≤ ‖w‖ ^ p := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge h0 hw1 hp2
  have h6 : 0 ≤ (k : ℝ) - 2 := by have := hs.k_ge; have : (2 : ℝ) ≤ 10 ^ 100 := by norm_num
                                  linarith
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  linarith

end FrameUniform
