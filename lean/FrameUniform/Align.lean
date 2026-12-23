import FrameUniform.Interface
import FrameUniform.Frobenius

/-!
# The errors of the alignment: (14) and (15)

`Z = H - 1` is small of second order on the diagonal blocks, so the sum of the errors over all groups is small
whatever their number.
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜]

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

lemma re_trace_posSemidef {H : Matrix m m 𝕜} (hH : H.PosSemidef) (B : Matrix m n 𝕜) :
    0 ≤ RCLike.re (Bᴴ * (H * B)).trace := by
  rw [← Matrix.mul_assoc]
  exact (RCLike.nonneg_iff.1 (hH.conjTranspose_mul_mul_same B).trace_nonneg).1

lemma posSemidef_add_one {H : Matrix m m 𝕜} (hH : H.PosSemidef) (B : Matrix m n 𝕜) :
    ‖B‖ ^ 2 ≤ ‖(H + 1) * B‖ ^ 2 ∧ ‖(H - 1) * B‖ ^ 2 ≤ ‖(H + 1) * B‖ ^ 2 := by
  have h0 := re_trace_posSemidef hH B
  have h1 : ‖(H + 1) * B‖ ^ 2 = ‖B‖ ^ 2 + 2 * RCLike.re (Bᴴ * (H * B)).trace + ‖H * B‖ ^ 2 := by
    rw [← norm_add_sq, Matrix.add_mul, Matrix.one_mul, add_comm]
  have h2 : ‖(H - 1) * B‖ ^ 2 = ‖B‖ ^ 2 - 2 * RCLike.re (Bᴴ * (H * B)).trace + ‖H * B‖ ^ 2 := by
    have := norm_add_sq (-B) (H * B)
    rw [norm_neg] at this
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_neg_add, this, conjTranspose_neg, Matrix.neg_mul, trace_neg, map_neg]
    ring
  exact ⟨by rw [h1]; nlinarith [sq_nonneg ‖H * B‖], by rw [h1, h2]; linarith⟩

end

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- The error of the alignment. -/
def Z : Matrix (Col S U) (Col S U) 𝕜 := c.H - 1

/-- The indices of block `J`. -/
def ix (J : S) (l : Fin 2) : Col S U := Sum.inl (l, J)

/-- A diagonal block. -/
def blk (B : Matrix (Col S U) (Col S U) 𝕜) (J : S) : Matrix (Fin 2) (Fin 2) 𝕜 := B.submatrix (ix J) (ix J)

/-- The columns of `Z` that belong to block `J`. -/
def colZ (J : S) : Matrix (Col S U) (Fin 2) 𝕜 := c.Z.submatrix id (ix J)

/-- The column of `Z` that belongs to a line. -/
def lineZ (j : U) : Matrix (Col S U) Unit 𝕜 := c.Z.submatrix id fun _ => Sum.inr j

variable {c}

namespace Valid

variable (h : c.Valid)
include h

lemma s_pos : 0 < √(c.k : ℝ) := lt_of_lt_of_le (by positivity) h.k_large

lemma k_eq : (c.k : ℝ) = √c.k * √c.k := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm

lemma k_ge : (10 : ℝ) ^ 400 ≤ c.k := by
  rw [h.k_eq]
  calc (10 : ℝ) ^ 400 = 10 ^ 200 * 10 ^ 200 := by rw [← pow_add]
    _ ≤ _ := mul_le_mul h.k_large h.k_large (by positivity) h.s_pos.le

lemma k_pos : (0 : ℝ) < c.k := lt_of_lt_of_le (by positivity) h.k_ge

lemma s_le : 10 ^ 200 * √(c.k : ℝ) ≤ c.k := by
  conv_rhs => rw [h.k_eq]
  exact mul_le_mul_of_nonneg_right h.k_large h.s_pos.le

lemma Z_herm : c.Zᴴ = c.Z := by
  rw [Z, conjTranspose_sub, h.H_pos.1.eq, conjTranspose_one]

lemma Z_star (i j : Col S U) : star (c.Z i j) = c.Z j i := by
  rw [← conjTranspose_apply, h.Z_herm]

lemma Z_sq : (c.k : ℝ) * ‖c.Z‖ ^ 2 ≤ 1 / 10 ^ 96 * c.R := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.k_pos.le) h.gram
  rw [frobSq_eq]
  refine (posSemidef_add_one h.H_pos c.Z).1.trans (le_of_eq ?_)
  congr 2
  rw [Z]; noncomm_ring

lemma ZZ_sq : (c.k : ℝ) * ‖c.Z * c.Z‖ ^ 2 ≤ 1 / 10 ^ 96 * c.R := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.k_pos.le) h.gram
  rw [frobSq_eq]
  refine (posSemidef_add_one h.H_pos c.Z).2.trans (le_of_eq ?_)
  congr 2
  rw [Z]; noncomm_ring

omit h in
lemma sum_colZ : ∑ J, ‖c.colZ J‖ ^ 2 + ∑ j, ‖c.lineZ j‖ ^ 2 = ‖c.Z‖ ^ 2 := by
  rw [← frobSq_eq c.Z, frobSq_cols]
  congr 1
  · exact sum_congr rfl fun J _ => (frobSq_eq _).symm
  · refine sum_congr rfl fun j _ => ?_
    rw [← frobSq_eq]; simp [frobSq, lineZ]

lemma HH_eq : c.H * c.H = 1 + (2 : 𝕜) • c.Z + c.Z * c.Z := by
  rw [Z, ofNat_smul_eq_nsmul 𝕜 2]; noncomm_ring

/-- The second half of (14) for blocks. -/
lemma blk_Z (J : S) : ‖blk c.Z J‖ ≤ 1 / 2 * ‖c.colZ J‖ ^ 2 := by
  have h1 : (2 : 𝕜) • blk c.Z J = -((c.colZ J)ᴴ * c.colZ J) := by
    ext l l'
    have h2 := h.H_block J l l'
    rw [h.HH_eq] at h2
    have h3 : ((c.colZ J)ᴴ * c.colZ J) l l' = (c.Z * c.Z) (Sum.inl (l, J)) (Sum.inl (l', J)) := by
      simp only [Matrix.mul_apply, colZ, ix, conjTranspose_apply, submatrix_apply, id]
      exact sum_congr rfl fun i _ => by rw [h.Z_star]
    rw [Matrix.neg_apply, h3]
    simp only [Matrix.add_apply, Matrix.smul_apply, blk, ix, submatrix_apply, smul_eq_mul] at h2 ⊢
    have h4 : (1 : Matrix (Col S U) (Col S U) 𝕜) (Sum.inl (l, J)) (Sum.inl (l', J)) = if l = l' then 1 else 0 := by
      simp [Matrix.one_apply]
    rw [h4] at h2
    linear_combination h2
  have h2 := norm_self_mul_le (c.colZ J)
  have h3 : ‖(2 : 𝕜) • blk c.Z J‖ = 2 * ‖blk c.Z J‖ := by rw [norm_smul]; simp
  rw [h1, norm_neg] at h3
  linarith

/-- The second half of (14) for lines. -/
lemma line_Z (j : U) : ‖c.Z (Sum.inr j) (Sum.inr j)‖ ≤ 1 / 2 * ‖c.lineZ j‖ ^ 2 := by
  have h2 := h.H_line j
  rw [h.HH_eq] at h2
  have h3 : ((c.lineZ j)ᴴ * c.lineZ j) () () = (c.Z * c.Z) (Sum.inr j) (Sum.inr j) := by
    simp only [Matrix.mul_apply, lineZ, conjTranspose_apply, submatrix_apply, id]
    exact sum_congr rfl fun i _ => by rw [h.Z_star]
  have h4 : 2 * c.Z (Sum.inr j) (Sum.inr j) = -((c.lineZ j)ᴴ * c.lineZ j) () () := by
    rw [h3]
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul] at h2
    linear_combination h2
  have h5 := (norm_apply_le_frobenius_norm ((c.lineZ j)ᴴ * c.lineZ j) () ()).trans (norm_self_mul_le (c.lineZ j))
  have h6 : ‖2 * c.Z (Sum.inr j) (Sum.inr j)‖ = 2 * ‖c.Z (Sum.inr j) (Sum.inr j)‖ := by rw [norm_mul]; simp
  rw [h4, norm_neg] at h6
  linarith

/-! ### The core operator -/

lemma M_near' (J : S) : ‖(c.k : 𝕜) • (c.M J - 1)‖ ≤ 3 / 4 := by
  have h1 := h.M_near J
  rw [frobSq_eq] at h1
  have hk := h.k_pos
  rw [norm_smul, RCLike.norm_natCast]
  refine le_of_sq_le_sq ?_ (by norm_num)
  calc ((c.k : ℝ) * ‖c.M J - 1‖) ^ 2 = (c.k : ℝ) ^ 2 * ‖c.M J - 1‖ ^ 2 := by ring
    _ ≤ (c.k : ℝ) ^ 2 * (2 * (0.52 / (c.k : ℝ)) ^ 2) := by gcongr
    _ = (2 : ℝ) * 0.52 ^ 2 := by field_simp
    _ ≤ _ := by norm_num

omit h in
/-- The difference between the core operator and `k`. -/
lemma core_eq : c.core = (c.k : 𝕜) • 1 + fromBlocks (blockDiagonal fun J => (c.k : 𝕜) • (c.M J - 1)) 0 0
    (diagonal fun j => (c.n j : 𝕜) - c.k) := by
  rw [core, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext ⟨i, J⟩ ⟨i', J'⟩
    by_cases hJ : J = J'
    · subst hJ; by_cases hi : i = i' <;> simp [blockDiagonal_apply, hi, mul_sub]
    · simp [blockDiagonal_apply, hJ]
  · simp
  · simp
  · ext j j'
    by_cases hj : j = j' <;> simp [hj]

lemma core_rest {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) :
    ‖fromBlocks (blockDiagonal fun J => (c.k : 𝕜) • (c.M J - 1)) 0 0 (diagonal fun j => (c.n j : 𝕜) - c.k) * B‖ ≤
      3 * 10 ^ 4 * √c.k * ‖B‖ := by
  have hs : (1 : ℝ) ≤ √c.k := le_trans (one_le_pow₀ (by norm_num)) h.k_large
  refine norm_block_mul_le (by positivity) (fun J => (h.M_near' J).trans ?_) (fun j => ?_) B
  · linarith
  · have h1 := h.n_lower j
    have h2 := h.n_upper j
    have h3 : ((c.n j : 𝕜) - c.k) = (((c.n j : ℝ) - c.k : ℝ) : 𝕜) := by push_cast; rfl
    rw [h3, RCLike.norm_ofReal, abs_le]
    constructor <;> linarith

lemma core_mul_le {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) : ‖c.core * B‖ ≤ 1.01 * c.k * ‖B‖ := by
  rw [core_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, RCLike.norm_natCast]
  have h1 := h.core_rest B
  have h2 := mul_le_mul_of_nonneg_right h.s_le (norm_nonneg B)
  have h3 : 0 ≤ √(c.k : ℝ) * ‖B‖ := by positivity
  have h4 : (10 : ℝ) ^ 7 ≤ 10 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  linarith

/-- The core operator is at least `k - 3 * 10 ^ 4 * √k`. -/
lemma core_ge {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) :
    (c.k - 3 * 10 ^ 4 * √c.k) * ‖B‖ ^ 2 ≤ RCLike.re (Bᴴ * (c.core * B)).trace := by
  have h0 : ∀ z : 𝕜, RCLike.re ((c.k : 𝕜) * z) = c.k * RCLike.re z := fun z => by
    rw [← RCLike.ofReal_natCast, RCLike.re_ofReal_mul]
  rw [core_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
    trace_smul, map_add, smul_eq_mul, h0, re_trace_self]
  have h1 := (abs_le.1 (re_trace_le B (fromBlocks (blockDiagonal fun J => (c.k : 𝕜) • (c.M J - 1)) 0 0
    (diagonal fun j => (c.n j : 𝕜) - c.k) * B))).1
  nlinarith [mul_le_mul_of_nonneg_left (h.core_rest B) (norm_nonneg B)]

lemma core_nonneg {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) : 0 ≤ RCLike.re (Bᴴ * (c.core * B)).trace := by
  refine le_trans (mul_nonneg ?_ (by positivity)) (h.core_ge B)
  have h1 := h.s_le
  have h4 : (10 : ℝ) ^ 7 ≤ 10 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h4 h.s_pos.le
  linarith [h.s_pos]

omit h in
/-- The change of the core operator under the alignment. -/
lemma HCH_eq : c.H * c.core * c.H = c.core + (c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) := by
  rw [Z]; noncomm_ring

lemma core_herm : c.coreᴴ = c.core := by
  rw [core, fromBlocks_conjTranspose, blockDiagonal_conjTranspose, diagonal_conjTranspose]
  congr 1
  · congr 1
    funext J
    rw [conjTranspose_smul, (h.M_herm J).eq]; simp
  · simp
  · simp
  · congr 1; funext j; simp

lemma blk_err (J : S) : ‖blk (c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) J‖ ≤ 2.1 * c.k * ‖c.colZ J‖ ^ 2 := by
  have hk := h.k_pos
  have hM : ‖(c.k : 𝕜) • c.M J * blk c.Z J‖ ≤ 1.01 * c.k * ‖blk c.Z J‖ := by
    have h0 : (c.k : 𝕜) • c.M J = (c.k : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + (c.k : 𝕜) • (c.M J - 1) := by
      rw [smul_sub]; abel
    rw [h0, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, RCLike.norm_natCast]
    have h1 := (frobenius_norm_mul ((c.k : 𝕜) • (c.M J - 1)) (blk c.Z J)).trans
      (mul_le_mul_of_nonneg_right (h.M_near' J) (norm_nonneg _))
    have h2 : (100 : ℝ) ≤ c.k := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)) h.k_ge
    nlinarith [norm_nonneg (blk c.Z J)]
  have e1 : blk (c.core * c.Z) J = (c.k : 𝕜) • c.M J * blk c.Z J := by
    ext l l'
    simp [blk, ix, core, Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type_right, ite_mul, mul_assoc]
  have e2 : blk (c.Z * c.core) J = (blk (c.core * c.Z) J)ᴴ := by
    rw [blk, blk, conjTranspose_submatrix, conjTranspose_mul, h.Z_herm, h.core_herm]
  have e3 : blk (c.Z * c.core * c.Z) J = (c.colZ J)ᴴ * c.core * c.colZ J := by
    rw [colZ, conjTranspose_submatrix, h.Z_herm]
    ext l l'
    simp [blk, Matrix.mul_apply]
  have h3 := norm_conj_le (fun B => h.core_mul_le (n := Fin 2) B) (c.colZ J)
  have h4 := h.blk_Z J
  have h5 : blk (c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) J =
      blk (c.Z * c.core) J + blk (c.core * c.Z) J + blk (c.Z * c.core * c.Z) J := rfl
  rw [h5]
  refine (norm_add₃_le).trans ?_
  rw [e2, frobenius_norm_conjTranspose, e1, e3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hk.le, sq_nonneg ‖c.colZ J‖]

lemma line_err (j : U) : ‖(c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) (Sum.inr j) (Sum.inr j)‖ ≤
    2.1 * c.k * ‖c.lineZ j‖ ^ 2 := by
  have hk := h.k_pos
  have e1 : (c.core * c.Z) (Sum.inr j) (Sum.inr j) = c.n j * c.Z (Sum.inr j) (Sum.inr j) := by
    simp [core, Matrix.mul_apply, diagonal_apply]
  have e2 : (c.Z * c.core) (Sum.inr j) (Sum.inr j) = c.Z (Sum.inr j) (Sum.inr j) * c.n j := by
    simp [core, Matrix.mul_apply, diagonal_apply]
  have e3 : (c.Z * c.core * c.Z) (Sum.inr j) (Sum.inr j) = ((c.lineZ j)ᴴ * c.core * c.lineZ j) () () := by
    rw [lineZ, conjTranspose_submatrix, h.Z_herm]
    simp [Matrix.mul_apply]
  have h3 := (norm_apply_le_frobenius_norm _ () ()).trans
    (norm_conj_le (fun B => h.core_mul_le (n := Unit) B) (c.lineZ j))
  have h4 := h.line_Z j
  have hn : (c.n j : ℝ) ≤ 1.01 * c.k := by
    have h2 : (200 : ℝ) ≤ c.k := le_trans (by
      calc (200 : ℝ) ≤ 10 ^ 3 := by norm_num
        _ ≤ 10 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)) h.k_ge
    linarith [h.n_upper j]
  rw [Matrix.add_apply, Matrix.add_apply]
  refine (norm_add₃_le).trans ?_
  rw [e1, e2, e3, norm_mul, norm_mul, RCLike.norm_natCast]
  have h5 := mul_le_mul hn h4 (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg ‖c.lineZ j‖]

end Valid

end Cfg

end FrameUniform
