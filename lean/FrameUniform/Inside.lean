import FrameUniform.Groups
import FrameUniform.Taylor

/-!
# Coordinates in the plane of a block, and the cost of its internal pairs
-/

namespace FrameUniform

open Finset Matrix
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N k : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {a b y : Fin N}

section plane

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The coordinates of the two lines, in the basis of their bisectors. -/
noncomputable def two (r : ℝ) (e : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![((√r : ℝ) : 𝕜), e * ((√r : ℝ) : 𝕜); ((√(1 - r) : ℝ) : 𝕜), -(e * ((√(1 - r) : ℝ) : 𝕜))]

/-- Two lines in the basis of their bisectors. -/
lemma exists_bisectors {A B : E} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (h0 : 0 < ‖(inner 𝕜 A B : 𝕜)‖)
    (h1 : ‖(inner 𝕜 A B : 𝕜)‖ < 1) : ∃ (w : Fin 2 → E) (e : 𝕜), Orthonormal 𝕜 w ∧ ‖e‖ = 1 ∧
      A = ∑ l, two ((1 - ‖(inner 𝕜 A B : 𝕜)‖) / 2) e l 0 • w l ∧
      B = ∑ l, two ((1 - ‖(inner 𝕜 A B : 𝕜)‖) / 2) e l 1 • w l := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖(inner 𝕜 A B : 𝕜)‖ := ⟨_, rfl⟩
  rw [← hσ] at h0 h1 ⊢
  obtain ⟨e, he, hg⟩ : ∃ e : 𝕜, ‖e‖ = 1 ∧ inner 𝕜 A B = -(e * (σ : 𝕜)) := by
    have hσ' : (σ : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
    refine ⟨-(inner 𝕜 A B / (σ : 𝕜)), ?_, by field_simp⟩
    rw [norm_neg, norm_div, ← hσ, RCLike.norm_ofReal, abs_of_pos h0, div_self h0.ne']
  have hee : star e * e = 1 := by rw [RCLike.star_def, RCLike.conj_mul, he]; simp
  obtain ⟨C, hC, hAC, hBC⟩ : ∃ C : E, ‖C‖ = 1 ∧ inner 𝕜 A C = -(σ : 𝕜) ∧ B = e • C := by
    refine ⟨star e • B, by rw [norm_smul, norm_star, he, hB, one_mul], ?_, ?_⟩
    · rw [inner_smul_right, hg, mul_neg, ← mul_assoc, hee, one_mul]
    · rw [smul_smul, mul_comm, hee, one_smul]
  have hCA : inner 𝕜 C A = -(σ : 𝕜) := by rw [← inner_conj_symm, hAC]; simp
  have hAA : inner 𝕜 A A = (1 : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, hA]; simp
  have hCC : inner 𝕜 C C = (1 : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, hC]; simp
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - σ) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have r0 : 0 < √r := Real.sqrt_pos.2 (by rw [hr]; linarith)
  have r1 : 0 < √(1 - r) := Real.sqrt_pos.2 (by rw [hr]; linarith)
  have r0' : ((√r : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast r0.ne'
  have r1' : ((√(1 - r) : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast r1.ne'
  have q0 : ((√r : ℝ) : 𝕜) * ((√r : ℝ) : 𝕜) = (1 - (σ : 𝕜)) / 2 := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by rw [hr]; linarith), hr]; push_cast; rfl
  have q1 : ((√(1 - r) : ℝ) : 𝕜) * ((√(1 - r) : ℝ) : 𝕜) = (1 + (σ : 𝕜)) / 2 := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by rw [hr]; linarith), hr]; push_cast; ring
  have c0 : (starRingEnd 𝕜) ((√r : ℝ) : 𝕜) = ((√r : ℝ) : 𝕜) := RCLike.conj_ofReal _
  have c1 : (starRingEnd 𝕜) ((√(1 - r) : ℝ) : 𝕜) = ((√(1 - r) : ℝ) : 𝕜) := RCLike.conj_ofReal _
  unfold two
  generalize ((√r : ℝ) : 𝕜) = x at *
  generalize ((√(1 - r) : ℝ) : 𝕜) = y at *
  refine ⟨![(x⁻¹ / 2) • (A + C), (y⁻¹ / 2) • (A - C)], e, ?_, he, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    have t2 : (starRingEnd 𝕜) 2 = 2 := map_ofNat _ 2
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hAA, hCC, hAC, hCA, map_div₀, map_inv₀, c0, c1,
      t2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [ite_true]; field_simp; linear_combination -4 * q0
    · simp only [zero_ne_one, ite_false]; ring
    · simp only [one_ne_zero, ite_false]; ring
    · simp only [ite_true]; field_simp; linear_combination -4 * q1
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, smul_smul]
    rw [show x * (x⁻¹ / 2) = 1 / 2 by field_simp, show y * (y⁻¹ / 2) = 1 / 2 by field_simp]
    module
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, smul_smul]
    rw [show e * x * (x⁻¹ / 2) = e / 2 by field_simp, show -(e * y) * (y⁻¹ / 2) = -(e / 2) by field_simp, hBC]
    module

/-- The sum of the projections to the two lines. -/
lemma two_mul_star {σ : ℝ} {e : 𝕜} (he : ‖e‖ = 1) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    two ((1 - σ) / 2) e * (two ((1 - σ) / 2) e)ᴴ = diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] := by
  have hee : e * star e = 1 := by rw [RCLike.star_def, RCLike.mul_conj, he]; simp
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - σ) / 2 := ⟨_, rfl⟩
  have q0 : ((√r : ℝ) : 𝕜) * ((√r : ℝ) : 𝕜) = (r : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by rw [hr]; linarith)]
  have q1 : ((√(1 - r) : ℝ) : 𝕜) * ((√(1 - r) : ℝ) : 𝕜) = ((1 - r : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by rw [hr]; linarith)]
  have c0 : star ((√r : ℝ) : 𝕜) = ((√r : ℝ) : 𝕜) := RCLike.conj_ofReal _
  have c1 : star ((√(1 - r) : ℝ) : 𝕜) = ((√(1 - r) : ℝ) : 𝕜) := RCLike.conj_ofReal _
  rw [← hr, show 1 - σ = r + r by rw [hr]; ring, show 1 + σ = (1 - r) + (1 - r) by rw [hr]; ring,
    RCLike.ofReal_add, RCLike.ofReal_add, ← q0, ← q1]
  unfold two
  generalize ((√r : ℝ) : 𝕜) = x at *
  generalize ((√(1 - r) : ℝ) : 𝕜) = y at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_mul', star_neg, c0, c1, Fin.zero_eta,
      Fin.mk_one, diagonal_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, diagonal_apply_ne]
  · linear_combination x * x * hee
  · linear_combination -(x * y) * hee
  · linear_combination -(x * y) * hee
  · linear_combination y * y * hee

/-- The contacts of a vector with the two lines, from its coordinates. -/
lemma contacts {σ : ℝ} (e t0 t1 : 𝕜) (he : ‖e‖ = 1) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : ‖t0‖ ^ 2 + ‖t1‖ ^ 2 = 1)
    {α β : ℝ} (hα : α = ‖star (two ((1 - σ) / 2) e 0 0) * t0 + star (two ((1 - σ) / 2) e 1 0) * t1‖ ^ 2)
    (hβ : β = ‖star (two ((1 - σ) / 2) e 0 1) * t0 + star (two ((1 - σ) / 2) e 1 1) * t1‖ ^ 2) :
    α + β = 1 - σ + 2 * σ * ‖t1‖ ^ 2 ∧ (α - β) ^ 2 ≤ 4 * ‖t1‖ ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - σ) / 2 := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have r1 : 0 ≤ 1 - r := by rw [hr]; linarith
  have c0 : star ((√r : ℝ) : 𝕜) = ((√r : ℝ) : 𝕜) := RCLike.conj_ofReal _
  have c1 : star ((√(1 - r) : ℝ) : 𝕜) = ((√(1 - r) : ℝ) : 𝕜) := RCLike.conj_ofReal _
  rw [← hr] at hα hβ
  set X := ((√r : ℝ) : 𝕜) * t0 with hX
  set Y := ((√(1 - r) : ℝ) : 𝕜) * t1 with hY
  have a1 : α = ‖X + Y‖ ^ 2 := by
    rw [hα]; simp only [two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, c0, c1]; rfl
  have b1 : β = ‖X - Y‖ ^ 2 := by
    have : ‖star e * (X - Y)‖ = ‖X - Y‖ := by rw [norm_mul, norm_star, he, one_mul]
    rw [hβ, ← this]
    simp only [two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_mul', star_neg, c0, c1]
    congr 2; rw [hX, hY]; ring
  have n0 : ‖X‖ ^ 2 = r * ‖t0‖ ^ 2 := by
    rw [hX, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt r0]
  have n1 : ‖Y‖ ^ 2 = (1 - r) * ‖t1‖ ^ 2 := by
    rw [hY, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt r1]
  have p1 := _root_.norm_add_sq (𝕜 := 𝕜) X Y
  have p2 := _root_.norm_sub_sq (𝕜 := 𝕜) X Y
  have p3 : (RCLike.re (inner 𝕜 X Y : 𝕜)) ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖X‖ * ‖Y‖)]
      exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  constructor
  · rw [a1, b1, p1, p2, n0, n1]
    have : ‖t0‖ ^ 2 = 1 - ‖t1‖ ^ 2 := by linarith
    rw [this, hr]; ring
  · have e1 : α - β = 4 * RCLike.re (inner 𝕜 X Y : 𝕜) := by rw [a1, b1, p1, p2]; ring
    have e2 : ‖t0‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖t1‖]
    have e3 : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
    rw [e1, mul_pow]
    rw [n0, n1] at p3
    have e4 : r * ‖t0‖ ^ 2 * ((1 - r) * ‖t1‖ ^ 2) ≤ 1 / 4 * ‖t1‖ ^ 2 := by
      calc _ = r * (1 - r) * ‖t0‖ ^ 2 * ‖t1‖ ^ 2 := by ring
        _ ≤ 1 / 4 * 1 * ‖t1‖ ^ 2 := by gcongr
        _ = _ := by ring
    linarith

/-- The trace of the ideal block. -/
lemma quadTr_ideal (k : ℕ) (σ : ℝ) (t : Fin 2 → 𝕜) (ht : ‖t 0‖ ^ 2 + ‖t 1‖ ^ 2 = 1) :
    quadTr k ((k : 𝕜) • diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] + vecMulVec t (star t)) =
      -(2 * k * (k * σ ^ 2 + σ * (2 * ‖t 1‖ ^ 2 - 1))) := by
  have e : ∀ x : 𝕜, x * star x = ((‖x‖ ^ 2 : ℝ) : 𝕜) := fun x => by
    rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  have g0 : ((k : 𝕜) • diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] + vecMulVec t (star t)) 0 0 =
      ((k * (1 - σ) + ‖t 0‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, vecMulVec_apply, Pi.star_apply, e, smul_eq_mul,
      Matrix.cons_val_zero]
    push_cast; rfl
  have g1 : ((k : 𝕜) • diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] + vecMulVec t (star t)) 1 1 =
      ((k * (1 + σ) + ‖t 1‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, vecMulVec_apply, Pi.star_apply, e, smul_eq_mul,
      Matrix.cons_val_one]
    push_cast; rfl
  have g2 : ∀ i j : Fin 2, i ≠ j → ‖((k : 𝕜) • diagonal ![((1 - σ : ℝ) : 𝕜), ((1 + σ : ℝ) : 𝕜)] +
      vecMulVec t (star t)) i j‖ ^ 2 = ‖t i‖ ^ 2 * ‖t j‖ ^ 2 := fun i j hij => by
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hij, vecMulVec_apply, Pi.star_apply,
      smul_zero, zero_add, norm_mul, norm_star, mul_pow]
  rw [quadTr, frobSq, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply]
  rw [g2 0 1 (by decide), g2 1 0 (by decide), g0, g1, map_add, RCLike.ofReal_re, RCLike.ofReal_re, RCLike.norm_ofReal,
    RCLike.norm_ofReal, sq_abs, sq_abs, Fintype.card_fin]
  have : ‖t 0‖ ^ 2 = 1 - ‖t 1‖ ^ 2 := by linarith
  rw [this]; push_cast; ring

end plane

/-- The cost of the internal pairs of a block. -/
lemma Eligible.inside_cost (hv : ∀ i, ‖v i‖ = 1) (hk : (10 : ℝ) ^ 100 ≤ k) (h : Eligible k v a b y) :
    ∑ i ∈ block v a b y, ∑ j ∈ block v a b y, cost p v i j =
      2 * k * (k * cost p v a b + cost p v a y + cost p v b y) := by
  have h0 : ∀ i, cost p v i i = 0 := fun i => by rw [cost_eq, pw_self hv, sq_self hv, sub_self]
  have e1 : ∀ i l, ∑ j ∈ line v l, cost p v i j = (line v l).card * cost p v i l := fun i l => by
    rw [sum_congr rfl fun j hj => by rw [cost_symm, line_cost hv hj, cost_symm], sum_const, nsmul_eq_mul]
  have e2 : ∀ i, ∑ j ∈ block v a b y, cost p v i j = cost p v i y + (k * cost p v i a + k * cost p v i b) := fun i => by
    rw [h.sum_block hv hk, e1, e1, h.card_a, h.card_b]
  have e3 : ∀ l j, ∑ i ∈ line v l, cost p v i j = (line v l).card * cost p v l j := fun l j => by
    rw [sum_congr rfl fun i hi => line_cost hv hi j, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun i _ => e2 i, h.sum_block hv hk]
  simp only [sum_add_distrib, ← mul_sum, e3, h.card_a, h.card_b, h0]
  rw [cost_symm b a, cost_symm y a, cost_symm y b]; ring

end FrameUniform
