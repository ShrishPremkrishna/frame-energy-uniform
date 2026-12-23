import FrameUniform.Align
import FrameUniform.Costs

/-!
# Part 12: a missed pair is an eligible block of the original vectors
-/

namespace FrameUniform

open Finset Matrix
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

section two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a b : E}

/-- A combination of two unit vectors. -/
lemma norm_two_le (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x w : 𝕜) :
    ‖x • a + w • b‖ ^ 2 ≤ (1 + ‖(inner 𝕜 a b : 𝕜)‖) * (‖x‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [_root_.norm_add_sq (𝕜 := 𝕜), norm_smul, norm_smul, ha, hb, inner_smul_left, inner_smul_right]
  have h1 : RCLike.re ((starRingEnd 𝕜) x * (w * inner 𝕜 a b)) ≤ ‖x‖ * (‖w‖ * ‖(inner 𝕜 a b : 𝕜)‖) := by
    refine (RCLike.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  nlinarith [mul_nonneg (norm_nonneg (inner 𝕜 a b : 𝕜)) (sq_nonneg (‖x‖ - ‖w‖))]

lemma re_inner_two (z : E) : (inner 𝕜 ((inner 𝕜 a z : 𝕜) • a + (inner 𝕜 b z : 𝕜) • b) z : 𝕜) =
    ((‖(inner 𝕜 a z : 𝕜)‖ ^ 2 + ‖(inner 𝕜 b z : 𝕜)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_mul, RCLike.conj_mul]; push_cast; rfl

/-- Bessel's inequality for two nearly orthogonal unit vectors. -/
lemma bessel_two (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : E) :
    ‖(inner 𝕜 a z : 𝕜)‖ ^ 2 + ‖(inner 𝕜 b z : 𝕜)‖ ^ 2 ≤ (1 + ‖(inner 𝕜 a b : 𝕜)‖) * ‖z‖ ^ 2 := by
  set A := ‖(inner 𝕜 a z : 𝕜)‖ ^ 2 + ‖(inner 𝕜 b z : 𝕜)‖ ^ 2
  have hA : 0 ≤ A := by positivity
  have h1 := norm_inner_le_norm (𝕜 := 𝕜) ((inner 𝕜 a z : 𝕜) • a + (inner 𝕜 b z : 𝕜) • b) z
  rw [re_inner_two, RCLike.norm_ofReal, abs_of_nonneg hA] at h1
  have h2 := norm_two_le (𝕜 := 𝕜) ha hb (inner 𝕜 a z) (inner 𝕜 b z)
  have h3 : A ^ 2 ≤ ((1 + ‖(inner 𝕜 a b : 𝕜)‖) * A) * ‖z‖ ^ 2 :=
    (pow_le_pow_left₀ hA h1 2).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- A unit vector near the plane of two nearly orthogonal lines sees little of a vector that is nearly orthogonal
to both. -/
lemma plane_far (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {y x : E} (hy : ‖y‖ = 1) (hx : ‖x‖ = 1)
    (hab : ‖(inner 𝕜 a b : 𝕜)‖ ≤ 1 / 10 ^ 22)
    (h1 : 1 - 1 / 10 ^ 21 ≤ ‖(inner 𝕜 a y : 𝕜)‖ ^ 2 + ‖(inner 𝕜 b y : 𝕜)‖ ^ 2)
    (h2 : ‖(inner 𝕜 a x : 𝕜)‖ ^ 2 ≤ 1 / 10 ^ 18) (h3 : ‖(inner 𝕜 b x : 𝕜)‖ ^ 2 ≤ 1 / 10 ^ 18) :
    ‖(inner 𝕜 y x : 𝕜)‖ ^ 2 ≤ 1 / 10 ^ 14 := by
  set u := (inner 𝕜 a y : 𝕜) • a + (inner 𝕜 b y : 𝕜) • b
  set A := ‖(inner 𝕜 a y : 𝕜)‖ ^ 2 + ‖(inner 𝕜 b y : 𝕜)‖ ^ 2
  have hy1 : ‖(inner 𝕜 a y : 𝕜)‖ ≤ 1 := by simpa [ha, hy] using norm_inner_le_norm (𝕜 := 𝕜) a y
  have hy2 : ‖(inner 𝕜 b y : 𝕜)‖ ≤ 1 := by simpa [hb, hy] using norm_inner_le_norm (𝕜 := 𝕜) b y
  have hA : A ≤ 2 := by simp only [A]; nlinarith [norm_nonneg (inner 𝕜 a y : 𝕜), norm_nonneg (inner 𝕜 b y : 𝕜)]
  have e1 : ‖u - y‖ ^ 2 ≤ 1 / 10 ^ 20 := by
    have h4 := norm_two_le (𝕜 := 𝕜) ha hb (inner 𝕜 a y) (inner 𝕜 b y)
    rw [norm_sub_sq (𝕜 := 𝕜), re_inner_two, RCLike.ofReal_re, hy]
    have h5 : ‖(inner 𝕜 a b : 𝕜)‖ * A ≤ 1 / 10 ^ 22 * 2 := mul_le_mul hab hA (by positivity) (by positivity)
    change ‖u‖ ^ 2 ≤ (1 + ‖(inner 𝕜 a b : 𝕜)‖) * A at h4
    change ‖u‖ ^ 2 - 2 * A + 1 ^ 2 ≤ _
    norm_num at h1 h5 ⊢
    linarith
  have e2 : ‖u - y‖ ≤ 1 / 10 ^ 10 := le_of_sq_le_sq (e1.trans (by norm_num)) (by positivity)
  have e3 : ‖(inner 𝕜 a x : 𝕜)‖ ≤ 1 / 10 ^ 9 := le_of_sq_le_sq (h2.trans (by norm_num)) (by positivity)
  have e4 : ‖(inner 𝕜 b x : 𝕜)‖ ≤ 1 / 10 ^ 9 := le_of_sq_le_sq (h3.trans (by norm_num)) (by positivity)
  have e5 : (inner 𝕜 y x : 𝕜) = inner 𝕜 u x - inner 𝕜 (u - y) x := by rw [inner_sub_left]; ring
  have e6 : ‖(inner 𝕜 u x : 𝕜)‖ ≤ 1 / 10 ^ 9 + 1 / 10 ^ 9 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj]; exact (mul_le_of_le_one_left (norm_nonneg _) hy1).trans e3
    · rw [norm_mul, RCLike.norm_conj]; exact (mul_le_of_le_one_left (norm_nonneg _) hy2).trans e4
  have e7 : ‖(inner 𝕜 (u - y) x : 𝕜)‖ ≤ 1 / 10 ^ 10 := by
    have := norm_inner_le_norm (𝕜 := 𝕜) (u - y) x
    rw [hx, mul_one] at this; exact this.trans e2
  have e8 : ‖(inner 𝕜 y x : 𝕜)‖ ≤ 1 / 10 ^ 8 := by
    rw [e5]; refine (norm_sub_le _ _).trans ((add_le_add e6 e7).trans (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) e8 2).trans (by norm_num)

end two

theorem part12 : Part12 𝕜 := by
  intro k d N s u r n v c hv h R hM
  obtain ⟨b, i, j, hij, hni, hnj, l1, l2, ci, cj, cs, hb, hy⟩ := hM
  have hH : ∀ j (x : EuclideanSpace 𝕜 (Fin d)), ∑ l, c.H (Sum.inr j) l * inner 𝕜 (R.e (Sum.inl l)) x =
      inner 𝕜 (v (R.pu j)) x := fun j x => by
    rw [R.hu, sum_inner]
    refine sum_congr rfl fun l _ => ?_
    rw [inner_smul_left, ← h.H_pos.1.apply (Sum.inr j) l]; rfl
  have hcon : ∀ j b, c.con j b = sq v (R.pu j) (R.pb b) := fun j b => by
    rw [Cfg.con, Matrix.mul_apply, sq, ← hH]
    congr 3
    exact funext fun l => by rw [Cfg.xa, Matrix.submatrix_apply, R.hb]; rfl
  have hcy : ∀ j J, ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2 = sq v (R.pu j) (R.py J) := fun j J => by
    rw [Matrix.mul_apply, sq, ← hH]
    congr 3
    exact funext fun l => by rw [Cfg.ya, Matrix.submatrix_apply, R.hy]; rfl
  have hHH : (c.H * c.H) (Sum.inr i) (Sum.inr j) = inner 𝕜 (v (R.pu i)) (v (R.pu j)) := by
    rw [Matrix.mul_apply, ← hH]
    refine sum_congr rfl fun l _ => ?_
    rw [R.hu j, inner_sum]
    simp [inner_smul_right, orthonormal_iff_ite.1 R.e.orthonormal]
  rw [hHH, R.k_eq] at l1 l2
  rw [hcon] at ci cj
  rw [hcon, hcon] at cs
  rw [abs_le] at ci cj
  have hk : (10 : ℝ) ^ 400 ≤ k := R.k_eq ▸ h.k_ge
  have hk2 : (10 : ℝ) ^ 22 ≤ k := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk2
  have hs : ‖(inner 𝕜 (v (R.pu i)) (v (R.pu j)) : 𝕜)‖ ≤ 1 / 10 ^ 22 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk2 (norm_nonneg (inner 𝕜 (v (R.pu i)) (v (R.pu j)) : 𝕜))
    linarith
  -- positions outside the block
  have hout : ∀ x ∉ block v (R.pu i) (R.pu j) (R.pb b), sq v (R.pu i) x ≤ 1 / 10 ^ 18 ∧ sq v (R.pu j) x ≤ 1 / 10 ^ 18 := by
    intro x hx
    rw [block, mem_insert, mem_union, not_or, not_or] at hx
    have h60 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 18 := by norm_num
    rcases R.cover x with ⟨j', hj⟩ | ⟨b', rfl⟩ | ⟨J, rfl⟩ | hall
    · have key : ∀ i', x ∉ line v (R.pu i') → sq v (R.pu i') x ≤ 1 / 10 ^ 18 := fun i' hi => by
        rw [sq_symm, line_sq hv hj]
        exact (R.far j' i' fun e => hi (by rw [← e]; exact hj)).trans h60
      exact ⟨key i hx.2.1, key j hx.2.2⟩
    · rw [← hcon, ← hcon]; exact hb b' fun e => hx.1 (by rw [e])
    · rw [← hcy, ← hcy]; exact hy J
    · exact ⟨(hall i).trans h60, (hall j).trans h60⟩
  refine ⟨i, R.pu j, R.pb b, ?_⟩
  constructor
  · rw [← R.hn, hni, R.k_eq]
  · rw [← R.hn, hnj, R.k_eq]
  · linarith
  · linarith
  · constructor <;> [skip; skip] <;> norm_num at ci ⊢ <;> linarith
  · constructor <;> [skip; skip] <;> norm_num at cj ⊢ <;> linarith
  · let K := Submodule.span 𝕜 {v (R.pu i), v (R.pu j)}
    let z : EuclideanSpace 𝕜 (Fin d) := K.starProjection (v (R.pb b))
    have hz : ∀ w ∈ K, inner 𝕜 w (v (R.pb b) - z) = (0 : 𝕜) := fun w hw =>
      Submodule.inner_right_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal _)
    have ha := hz _ (Submodule.subset_span (Set.mem_insert _ _))
    have hb' := hz _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hz1 : ‖z‖ ^ 2 ≤ 1 := by
      refine pow_le_one₀ (norm_nonneg _) ?_
      exact (Submodule.norm_starProjection_apply_le K _).trans (hv _).le
    have e1 : ‖(inner 𝕜 (v (R.pu i)) z : 𝕜)‖ ^ 2 = sq v (R.pu i) (R.pb b) := by
      rw [inner_sub_right, sub_eq_zero] at ha; rw [sq, ha]
    have e2 : ‖(inner 𝕜 (v (R.pu j)) z : 𝕜)‖ ^ 2 = sq v (R.pu j) (R.pb b) := by
      rw [inner_sub_right, sub_eq_zero] at hb'; rw [sq, hb']
    have h3 := bessel_two (𝕜 := 𝕜) (hv (R.pu i)) (hv (R.pu j)) z
    rw [e1, e2] at h3
    have h4 : ‖(inner 𝕜 (v (R.pu i)) (v (R.pu j)) : 𝕜)‖ * ‖z‖ ^ 2 ≤ 1 / 10 ^ 22 * 1 :=
      mul_le_mul hs hz1 (by positivity) (by positivity)
    refine ⟨z, Submodule.starProjection_apply_mem _ _, ha, hb', ?_, ?_, ?_, ?_⟩ <;> norm_num at ci cj cs h4 ⊢ <;>
      linarith
  · intro i' hi j' hj
    obtain ⟨o1, o2⟩ := hout j' hj
    have h14 : (1 : ℝ) / 10 ^ 18 ≤ 1 / 10 ^ 14 := by norm_num
    rw [block, mem_insert, mem_union] at hi
    rcases hi with rfl | hi | hi
    · exact plane_far (hv _) (hv _) (hv _) (hv _) hs cs o1 o2
    · rw [line_sq hv hi]; exact o1.trans h14
    · rw [line_sq hv hi]; exact o2.trans h14

end FrameUniform
