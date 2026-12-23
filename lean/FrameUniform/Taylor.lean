import FrameUniform.Costs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Scalar inequalities for one block
-/

namespace FrameUniform

/-- An upper bound of second order for `y log y`, by fourth roots. -/
lemma mul_log_le {y : ℝ} (h1 : 0.95 ≤ y) (h2 : y ≤ 1.05) :
    y * Real.log y ≤ (y - 1) + 0.65 * (y - 1) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 4 = y := by
    refine ⟨√√y, by positivity, ?_⟩
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have s1 : 0.98 ≤ s := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) hs.le (n := 4) (by norm_num)
    norm_num at this h1; linarith
  have s2 : s ≤ 1.02 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (n := 4) (by norm_num)
    norm_num at this h2; linarith
  have h3 := Real.log_le_sub_one_of_pos hs
  have h4 : s ^ 4 * Real.log (s ^ 4) ≤ s ^ 4 * (4 * (s - 1)) := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
  have h5 : 0 ≤ 0.65 * ((s + 1) * (s ^ 2 + 1)) ^ 2 - (4 * s ^ 3 + 3 * s ^ 2 + 2 * s + 1) := by
    obtain ⟨x, rfl⟩ : ∃ x, s = 1 + x := ⟨s - 1, by ring⟩
    have x1 : -0.02 ≤ x := by linarith
    have x2 : x ≤ 0.02 := by linarith
    have e : 0.65 * ((1 + x + 1) * ((1 + x) ^ 2 + 1)) ^ 2 - (4 * (1 + x) ^ 3 + 3 * (1 + x) ^ 2 + 2 * (1 + x) + 1) =
        (0.4 + 11.2 * x) + x ^ 2 * (29.2 + 32.4 * x) + x ^ 4 * (18.2 + 5.2 * x) + 0.65 * x ^ 6 := by ring
    have p1 : 0 ≤ 29.2 + 32.4 * x := by linarith
    have p2 : 0 ≤ 18.2 + 5.2 * x := by linarith
    have p3 : 0 ≤ 0.4 + 11.2 * x := by linarith
    rw [e]; positivity
  nlinarith [mul_nonneg (sq_nonneg (s - 1)) h5]

/-- A power slightly below one, compared with its expansion of second order. -/
lemma pow_ge {y u : ℝ} (h1 : 0.95 ≤ y) (h2 : y ≤ 1.05) (hu : 0 ≤ u) :
    y - u * ((y - 1) + 0.65 * (y - 1) ^ 2) ≤ y ^ (1 - u) := by
  have hy : 0 < y := by linarith
  have h3 : y ^ (1 - u) = y * Real.exp (Real.log y * -u) := by
    rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one, Real.rpow_def_of_pos hy (-u)]
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log y * -u)) hy.le
  have h5 := mul_le_mul_of_nonneg_left (mul_log_le h1 h2) hu
  rw [h3]; linarith

/-- The local comparison: the extra vector of the ideal block has the smallest cost. -/
lemma local_cmp {k : ℕ} {p σ α β ν : ℝ} (h : Scale k p) (l1 : 0.48 ≤ k * σ) (l2 : k * σ ≤ 0.52)
    (hα : 0.48 ≤ α ∧ α ≤ 0.52) (hβ : 0.48 ≤ β ∧ β ≤ 0.52) (h0 : 0 ≤ ν) (h1 : ν ≤ 1)
    (hs : α + β = 1 - σ + 2 * σ * ν) (hd : (α - β) ^ 2 ≤ 4 * ν) :
    2 * ((1 - σ) / 2) ^ (p / 2) ≤ α ^ (p / 2) + β ^ (p / 2) := by
  have hk := h.k_pos
  have hk6 : (10 : ℝ) ^ 6 ≤ k := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h.k_ge
  have hσ0 : 0 < σ := by by_contra hn; nlinarith
  have hσ : σ ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right hk6 hσ0.le
    norm_num at this ⊢; linarith
  set u := 1 - p / 2 with hu
  have hu0 : 0 < u := h.one_sub_pos
  have hγ : k * u ≤ 0.361 := h.γ_upper
  have hu1 : u ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right hk6 hu0.le
    norm_num at this ⊢; linarith
  rw [show p / 2 = 1 - u by rw [hu]; ring]
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - σ) / 2 := ⟨_, rfl⟩
  rw [← hr]
  norm_num at hσ hu1
  have r1 : 0.49999 ≤ r := by rw [hr]; linarith
  have r2 : r ≤ 0.5 := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have key : ∀ x, 0.48 ≤ x ∧ x ≤ 0.52 → r ^ (1 - u) * (x / r - u * ((x / r - 1) + 0.65 * (x / r - 1) ^ 2)) ≤
      x ^ (1 - u) := fun x hx => by
    have e : x ^ (1 - u) = r ^ (1 - u) * (x / r) ^ (1 - u) := by
      rw [← Real.mul_rpow hr0.le (by have := hx.1; positivity), mul_div_cancel₀ _ hr0.ne']
    rw [e]
    refine mul_le_mul_of_nonneg_left (pow_ge ?_ ?_ hu0.le) (by positivity)
    · rw [le_div_iff₀ hr0]; linarith [hx.1]
    · rw [div_le_iff₀ hr0]; linarith [hx.2]
  have hrp : 0 < r ^ (1 - u) := by positivity
  refine le_trans ?_ (add_le_add (key α hα) (key β hβ))
  rw [← mul_add, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hrp.le
  have s1 : α / r + β / r = 2 + 2 * σ * ν / r := by
    rw [← add_div, hs]; field_simp; rw [hr]; ring
  have s2 : (α / r - 1) ^ 2 + (β / r - 1) ^ 2 ≤ (2 * σ ^ 2 * ν + 2) * ν / r ^ 2 := by
    have : (α / r - 1) ^ 2 + (β / r - 1) ^ 2 = ((α + β - 2 * r) ^ 2 + (α - β) ^ 2) / 2 / r ^ 2 := by
      field_simp; ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hs, hr]; nlinarith
  -- the comparison of the two small terms
  have s3 : 0.65 * u * (2 * σ ^ 2 * ν + 2) ≤ (1 - u) * (2 * σ) * r := by
    refine le_of_mul_le_mul_left ?_ hk
    have t1 : 2 * σ ^ 2 * ν + 2 ≤ 2.0001 := by
      have : σ ^ 2 * ν ≤ 1 / 100000 * 1 := mul_le_mul (by nlinarith) h1 h0 (by norm_num)
      linarith
    have t2 : 0.4999 ≤ (1 - u) * r := by nlinarith
    calc k * (0.65 * u * (2 * σ ^ 2 * ν + 2)) = 0.65 * (k * u) * (2 * σ ^ 2 * ν + 2) := by ring
      _ ≤ 0.65 * 0.361 * 2.0001 := by gcongr
      _ ≤ 2 * 0.48 * 0.4999 := by norm_num
      _ ≤ 2 * (k * σ) * ((1 - u) * r) := by gcongr
      _ = _ := by ring
  have s4 : 0.65 * u * ((2 * σ ^ 2 * ν + 2) * ν / r ^ 2) ≤ (1 - u) * (2 * σ * ν / r) := by
    have := mul_le_mul_of_nonneg_right s3 (show 0 ≤ ν / r ^ 2 by positivity)
    calc _ = 0.65 * u * (2 * σ ^ 2 * ν + 2) * (ν / r ^ 2) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  have s5 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 0.65 * u by positivity)
  have s6 : α / r + β / r - u * (α / r + β / r - 2) = 2 + (1 - u) * (2 * σ * ν / r) := by rw [s1]; ring
  linarith

/-- The cost decreases above `0.4`. -/
lemma cost_anti {u x x' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h0 : 0.4 ≤ x) (h1 : x ≤ x') :
    x' ^ (1 - u) - x' ≤ x ^ (1 - u) - x := by
  have hx : 0 < x := by linarith
  have h2 : (x' / x) ^ (1 - u) ≤ 1 + (1 - u) * (x' / x - 1) := by
    have h3 : 0 ≤ x' / x := by have : 0 ≤ x' := by linarith
                               positivity
    have := rpow_one_add_le_one_add_mul_self (s := x' / x - 1) (p := 1 - u) (by linarith) (by linarith) (by linarith)
    simpa using this
  have h3 : x' ^ (1 - u) = x ^ (1 - u) * (x' / x) ^ (1 - u) := by
    rw [← Real.mul_rpow hx.le (by have : 0 ≤ x' := by linarith
                                  positivity), mul_div_cancel₀ _ hx.ne']
  have h4 : x ^ (1 - u) = x * Real.exp (Real.log x * -u) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx (-u)]
  have h5 : (1 - u) * Real.exp (Real.log x * -u) ≤ 1 := by
    have h6 : -1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx]; linarith [Real.exp_neg_one_lt_d9]
    have h7 : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
    calc _ ≤ Real.exp (-u) * Real.exp u := by gcongr; nlinarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h6 : x' ^ (1 - u) ≤ x ^ (1 - u) + (1 - u) * Real.exp (Real.log x * -u) * (x' - x) := by
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [h4]; field_simp
  have h7 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 h1)
  linarith

/-- Small contacts have a cost of at least `11 / k` times their power. -/
lemma small_cost {k : ℕ} {p t : ℝ} (h : Scale k p) (h0 : 0 ≤ t) (h1 : t ^ 2 ≤ 1 / 10 ^ 14) :
    11 / k * t ^ p ≤ t ^ p - t ^ 2 := by
  have hk := h.k_pos
  have hk6 : (10 : ℝ) ^ 6 ≤ k := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h.k_ge
  rcases h0.eq_or_lt with e | h0
  · rw [← e, Real.zero_rpow (by linarith [h.crossing.1])]; simp
  have hl : Real.log (t ^ 2) ≤ -31.8 := by
    have h2 : t ^ 2 ≤ (2 ^ 46)⁻¹ := h1.trans (by norm_num)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_inv, Real.log_pow 2 46] at h3
    have := Real.log_two_gt_d9
    push_cast at h3; linarith
  have h2 : t ^ 2 = t ^ p * Real.exp ((1 - p / 2) * Real.log (t ^ 2)) := by
    rw [Real.rpow_def_of_pos h0, ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log (pow_pos h0 2)]
    rw [Real.log_pow]; congr 1; push_cast; ring
  have h3 : Real.exp ((1 - p / 2) * Real.log (t ^ 2)) ≤ 1 - 11 / k := by
    have h4 : 11.4 / k ≤ -((1 - p / 2) * Real.log (t ^ 2)) := by
      rw [div_le_iff₀ hk]
      have h5 := h.γ_lower
      nlinarith
    have h5 := Real.add_one_le_exp (11.4 / (k : ℝ))
    have h6 : Real.exp ((1 - p / 2) * Real.log (t ^ 2)) ≤ Real.exp (-(11.4 / k)) := Real.exp_le_exp.2 (by linarith)
    refine h6.trans ?_
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h5).trans ?_
    rw [← one_div, div_le_iff₀ (by positivity)]
    have : (1 - 11 / (k : ℝ)) * (11.4 / k + 1) = 1 + (0.4 * k - 125.4) / k ^ 2 := by field_simp; ring
    rw [this]
    have : 0 ≤ (0.4 * (k : ℝ) - 125.4) / k ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t ^ p by positivity)
  rw [← h2] at h4
  linarith

end FrameUniform
