import FrameUniform.Inside
import FrameUniform.Leakage

/-!
# Part 5: the data of each eligible block
-/

namespace FrameUniform

open Finset Matrix
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N k : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {a b y : Fin N}

/-- A combination of two unit vectors is not much shorter than its coefficients. -/
lemma norm_two_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (x w : 𝕜) : (1 - ‖(inner 𝕜 a b : 𝕜)‖) * (‖x‖ ^ 2 + ‖w‖ ^ 2) ≤ ‖x • a + w • b‖ ^ 2 := by
  rw [_root_.norm_add_sq (𝕜 := 𝕜), norm_smul, norm_smul, ha, hb, inner_smul_left, inner_smul_right]
  have h1 : -(‖x‖ * (‖w‖ * ‖(inner 𝕜 a b : 𝕜)‖)) ≤ RCLike.re ((starRingEnd 𝕜) x * (w * inner 𝕜 a b)) := by
    refine le_trans (neg_le_neg (le_of_eq ?_)) (neg_le_of_abs_le (RCLike.abs_re_le_norm _))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  nlinarith [mul_nonneg (norm_nonneg (inner 𝕜 a b : 𝕜)) (sq_nonneg (‖x‖ - ‖w‖))]

/-- The cost of an actual contact against the normalized one. -/
lemma cost_normal (hs : Scale k p) {i j : Fin N} {c α : ℝ} (h0 : 0.4 ≤ sq v i j) (hc : c ^ 2 ≤ 1) (hα : 0 ≤ α)
    (he : sq v i j = c ^ 2 * α) : α ^ (p / 2) - α ≤ cost p v i j := by
  have hu := hs.one_sub_pos
  have h1 := cost_anti (u := 1 - p / 2) (x := sq v i j) (x' := α) hu.le (by linarith [hs.crossing.1]) h0 (by nlinarith)
  rw [show 1 - (1 - p / 2) = p / 2 by ring] at h1
  have h2 : ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = sq v i j ^ (p / 2) := by
    rw [sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  rw [cost, h2]; exact h1

lemma blockData (hs : Scale k p) (hv : ∀ i, ‖v i‖ = 1) (hr : RowFacts k p v) (h : Eligible k v a b y) :
    BlockData k p v a b y := by
  have hk := hs.k_pos
  have hk6 : (10 : ℝ) ^ 6 ≤ k := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hs.k_ge
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ := ⟨_, rfl⟩
  have l1 := h.lower
  have l2 := h.upper
  rw [← hσ] at l1 l2
  have hσ0 : 0 < σ := by by_contra hn; nlinarith
  have hσ1 : σ ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right hk6 hσ0.le
    norm_num at this ⊢; linarith
  norm_num at hσ1
  obtain ⟨w, e, hw, he, wa, wb⟩ := exists_bisectors (𝕜 := 𝕜) (hv a) (hv b) (hσ ▸ hσ0) (by rw [← hσ]; linarith)
  rw [← hσ] at wa wb
  obtain ⟨z, hz, za, zb, a1, a2, b1, b2⟩ := h.plane
  obtain ⟨s, t', rfl⟩ := Submodule.mem_span_pair.1 hz
  set z := s • v a + t' • v b with hzdef
  -- the length of the projection
  have hz0 : 0 < ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0] at a2; have := h.con_a.1; norm_num at a2 this; linarith
    · exact h0
  have hzy : inner 𝕜 z (v y - z) = (0 : 𝕜) := by
    conv_lhs => rw [hzdef, inner_add_left, inner_smul_left, inner_smul_left, ← hzdef]
    rw [za, zb]; simp
  have hpyth : ‖z‖ ^ 2 + ‖v y - z‖ ^ 2 = 1 := by
    have h1 := _root_.norm_add_sq (𝕜 := 𝕜) z (v y - z)
    rw [hzy, add_sub_cancel, hv] at h1
    simp at h1; linarith
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v y - z‖]
  have hst : ‖s‖ ^ 2 + ‖t'‖ ^ 2 ≤ 1.9 := by
    have h1 := (norm_two_ge (𝕜 := 𝕜) (hv a) (hv b) s t').trans hz1
    rw [← hσ] at h1
    nlinarith [sq_nonneg ‖s‖, sq_nonneg ‖t'‖]
  -- the coordinates of the projection
  set n := two ((1 - σ) / 2) e with hn
  have hcz : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hz0.ne'
  let q : Fin 2 → 𝕜 := fun l => s * n l 0 + t' * n l 1
  have hzq : z = ∑ l, q l • w l := by
    rw [hzdef, wa, wb]
    simp only [Fin.sum_univ_two, q, smul_add, smul_smul, add_smul]; abel
  have hqz : ∀ l, inner 𝕜 (w l) z = q l := fun l => by rw [hzq, hw.inner_right_fintype]
  have hq : ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 = ‖z‖ ^ 2 := by
    have h1 : (inner 𝕜 z z : 𝕜) = ((‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 : ℝ) : 𝕜) := by
      conv_lhs => rw [hzq, hw.inner_sum]
      rw [Fin.sum_univ_two, RCLike.conj_mul, RCLike.conj_mul]; push_cast; rfl
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1.symm
  have hwz : ∀ l, inner 𝕜 (w l) (v y) = q l := fun l => by
    have h1 : inner 𝕜 (v a) (v y - z) = ∑ l, star (n l 0) * inner 𝕜 (w l) (v y - z) := by
      conv_lhs => rw [wa, sum_inner]
      exact sum_congr rfl fun l _ => inner_smul_left _ _ _
    have h2 : inner 𝕜 (v b) (v y - z) = ∑ l, star (n l 1) * inner 𝕜 (w l) (v y - z) := by
      conv_lhs => rw [wb, sum_inner]
      exact sum_congr rfl fun l _ => inner_smul_left _ _ _
    rw [za] at h1
    rw [zb] at h2
    have h3 : (n * nᴴ) *ᵥ (fun l => inner 𝕜 (w l) (v y - z)) = 0 := by
      rw [← mulVec_mulVec]
      have : nᴴ *ᵥ (fun l => inner 𝕜 (w l) (v y - z)) = 0 := by
        ext j
        fin_cases j
        · exact h1.symm
        · exact h2.symm
      rw [this, mulVec_zero]
    rw [hn, two_mul_star he hσ0.le (by linarith)] at h3
    have h4 := congrFun h3 l
    rw [mulVec_diagonal, Pi.zero_apply] at h4
    have h5 : inner 𝕜 (w l) (v y - z) = (0 : 𝕜) := by
      refine (mul_eq_zero.1 h4).resolve_left ?_
      fin_cases l
      · change ((1 - σ : ℝ) : 𝕜) ≠ 0
        exact_mod_cast (by linarith : 1 - σ ≠ 0)
      · change ((1 + σ : ℝ) : 𝕜) ≠ 0
        exact_mod_cast (by linarith : 1 + σ ≠ 0)
    rw [inner_sub_right, sub_eq_zero] at h5
    rw [h5, hqz]
  let t : Fin 2 → 𝕜 := fun l => q l / (‖z‖ : 𝕜)
  have hqt : ∀ l, q l = (‖z‖ : 𝕜) * t l := fun l => by simp only [t]; field_simp
  have ht : ‖t 0‖ ^ 2 + ‖t 1‖ ^ 2 = 1 := by
    simp only [t, norm_div, RCLike.norm_ofReal, abs_norm, div_pow]
    rw [← add_div, hq, div_self (by positivity)]
  -- the contacts
  obtain ⟨α, hα⟩ : ∃ α, α = ‖star (n 0 0) * t 0 + star (n 1 0) * t 1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖star (n 0 1) * t 0 + star (n 1 1) * t 1‖ ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have sa : sq v a y = ‖z‖ ^ 2 * α := by
    have : inner 𝕜 (v a) (v y) = (‖z‖ : 𝕜) * (star (n 0 0) * t 0 + star (n 1 0) * t 1) := by
      conv_lhs => rw [wa, sum_inner]
      simp only [Fin.sum_univ_two, inner_smul_left, hwz, hqt, RCLike.star_def]; ring
    rw [sq, this, norm_mul, mul_pow, RCLike.norm_ofReal, abs_norm, hα]
  have sb : sq v b y = ‖z‖ ^ 2 * β := by
    have : inner 𝕜 (v b) (v y) = (‖z‖ : 𝕜) * (star (n 0 1) * t 0 + star (n 1 1) * t 1) := by
      conv_lhs => rw [wb, sum_inner]
      simp only [Fin.sum_univ_two, inner_smul_left, hwz, hqt, RCLike.star_def]; ring
    rw [sq, this, norm_mul, mul_pow, RCLike.norm_ofReal, abs_norm, hβ]
  have hzz : 0 < ‖z‖ ^ 2 := by positivity
  obtain ⟨c1, c2⟩ := contacts e (t 0) (t 1) he hσ0.le (by linarith) ht hα hβ
  have hcmp := local_cmp hs l1 l2 (α := α) (β := β)
    ⟨le_of_mul_le_mul_left (by linarith) hzz, le_of_mul_le_mul_left (by linarith) hzz⟩
    ⟨le_of_mul_le_mul_left (by linarith) hzz, le_of_mul_le_mul_left (by linarith) hzz⟩
    (sq_nonneg ‖t 1‖) (by nlinarith [sq_nonneg ‖t 0‖]) c1 c2
  have hprof : 1 ≤ k * σ ^ p + 2 * ((1 - σ) / 2) ^ (p / 2) :=
    hs.crossing.2.2.2 ⟨σ, ⟨hσ0.le, by linarith⟩, rfl⟩
  refine ⟨w, n, t, ‖z‖, hw, wa, wb, ?_, ?_, norm_nonneg _, ?_, fun l => by rw [hwz, hqt], ?_, h.outside_cost hs, ?_⟩
  · rw [hn, two_mul_star he hσ0.le (by linarith)]
    have e1 : (diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] - 1 : Matrix (Fin 2) (Fin 2) 𝕜) =
        diagonal ![((-σ : ℝ) : 𝕜), ((σ : ℝ) : 𝕜)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply]
    have e2 : frobSq (diagonal ![((-σ : ℝ) : 𝕜), ((σ : ℝ) : 𝕜)] : Matrix (Fin 2) (Fin 2) 𝕜) = 2 * σ ^ 2 := by
      simp [frobSq, Fin.sum_univ_two, two_mul]
    rw [e1, e2]
    have : σ ≤ 0.52 / k := by rw [le_div_iff₀ hk]; linarith
    gcongr
  · rw [Fin.sum_univ_two]; exact ht
  · nlinarith
  · have h1 := h.leak hs hv hr hst za zb
    rw [show 1 - ‖z‖ ^ 2 = ‖v y - z‖ ^ 2 by linarith]
    exact h1
  · rw [hn, two_mul_star he hσ0.le (by linarith), quadTr_ideal k σ t ht, h.inside_cost hv hs.k_ge]
    have h1 := cost_normal hs h.con_a.1 hz1 hα0 sa
    have h2 := cost_normal hs h.con_b.1 hz1 hβ0 sb
    have h3 : cost p v a b = σ ^ p - σ ^ 2 := by rw [cost, sq, ← hσ]
    rw [h3, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

theorem part5 : Part5 𝕜 := fun _ _ _ _ _ _ hs hm hr =>
  ⟨fun _ _ _ h => blockData hs hm.unit hr h, fun _ _ _ _ _ _ h h' => block_eq_or_disjoint hm.unit h h'⟩

end FrameUniform
