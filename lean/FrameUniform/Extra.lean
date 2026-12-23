import FrameUniform.Align

/-!
# The extra vectors of the blocks: (15)
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜]

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- The extra vector of a block in the coordinates of its block. -/
def ownY (J : S) : Matrix (Fin 2) Unit 𝕜 := Matrix.of fun l _ => c.y (Sum.inl (ix J l)) J

/-- The ideal direction, as a column. -/
def dirT (J : S) : Matrix (Fin 2) Unit 𝕜 := Matrix.of fun l _ => c.t J l

/-- The extra vector of a block in the aligned coordinates of the other groups. -/
def offY (J : S) : Matrix (Col S U) Unit 𝕜 := Matrix.of fun i _ =>
  Sum.elim (fun q : Fin 2 × S => if q.2 = J then 0 else c.y (Sum.inl (Sum.inl q)) J)
    (fun j => c.y (Sum.inl (Sum.inr j)) J) i

/-- All extra vectors in the coordinates of one block. -/
def rowY (J : S) : Matrix (Fin 2) S 𝕜 := Matrix.of fun l J' => c.y (Sum.inl (ix J l)) J'

/-- The extra vectors of the other blocks in the coordinates of one block. -/
def rowO (J : S) : Matrix (Fin 2) S 𝕜 := Matrix.of fun l J' => if J' = J then 0 else c.y (Sum.inl (ix J l)) J'

/-- The remaining vectors in the coordinates of one block. -/
def rowX (J : S) : Matrix (Fin 2) β 𝕜 := Matrix.of fun l b => c.x (Sum.inl (ix J l)) b

/-- The sum of the squared distances of the extra vectors from the planes of their blocks. -/
noncomputable def σ : ℝ := ∑ J, (1 - c.c J ^ 2)

/-- The sum of the errors of the diagonal blocks. -/
noncomputable def Δ : ℝ := ∑ J, ‖blk c.A J - c.ideal J‖ + ∑ j, c.e j

lemma sum_rowX : ∑ J, ‖c.rowX J‖ ^ 2 = c.Ps := by
  rw [Ps, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun J _ => by rw [← frobSq_eq]; rfl

lemma Ystar_eq : c.Ystar = ∑ J, (1 - ‖c.ownY J‖ ^ 2) := by
  refine sum_congr rfl fun J _ => ?_
  rw [← frobSq_eq]; simp [frobSq, ownY, ix]

/-- The other blocks and the lines together see only what the extra vectors lack on their own blocks. -/
lemma sum_rowO : ∑ J, ‖c.rowO J‖ ^ 2 + ∑ j, ∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 = ∑ J, ‖c.offY J‖ ^ 2 := by
  simp only [← frobSq_eq, frobSq, rowO, offY, of_apply, univ_unique, sum_singleton, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  congr 1
  · conv_rhs => rw [sum_congr rfl fun J _ => Fintype.sum_prod_type_right _]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun J' _ => sum_congr rfl fun l _ => ?_
    by_cases hJ : J' = J
    · simp [hJ]
    · simp [hJ, Ne.symm hJ, ix]
  · exact sum_comm

lemma ownY_add_offY (J : S) : ‖c.ownY J‖ ^ 2 + ‖c.offY J‖ ^ 2 = ∑ i, ‖c.y (Sum.inl i) J‖ ^ 2 := by
  simp only [← frobSq_eq, frobSq, ownY, offY, of_apply, univ_unique, sum_singleton, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type_right]
  rw [← add_assoc]
  congr 1
  rw [← add_sum_erase univ (fun J' => ∑ l, ‖c.y (Sum.inl (Sum.inl (l, J'))) J‖ ^ 2) (mem_univ J),
    ← add_sum_erase univ _ (mem_univ J)]
  have h1 : ∑ J' ∈ univ.erase J, ∑ l : Fin 2, ‖(if J' = J then 0 else c.y (Sum.inl (Sum.inl (l, J'))) J)‖ ^ 2 =
      ∑ J' ∈ univ.erase J, ∑ l, ‖c.y (Sum.inl (Sum.inl (l, J'))) J‖ ^ 2 :=
    sum_congr rfl fun J' hJ' => by simp [ne_of_mem_erase hJ']
  rw [h1]; simp [ix]

lemma A_eq : c.A = c.H * c.core * c.H + c.xa * c.xaᴴ + c.ya * c.yaᴴ := by
  ext i i'
  simp [A, total, Matrix.mul_apply, xa, ya]

variable {c}

namespace Valid

variable (h : c.Valid)
include h

lemma k_ge' : (10 : ℝ) ^ 200 ≤ c.k := by
  have h1 : (1 : ℝ) ≤ 10 ^ 200 := one_le_pow₀ (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 h.s_pos.le
  linarith [h.k_large, h.s_le]

lemma Z_le : 10 ^ 200 * ‖c.Z‖ ^ 2 ≤ c.R := by
  have h1 := h.Z_sq
  have h2 := mul_le_mul_of_nonneg_right h.k_ge' (sq_nonneg ‖c.Z‖)
  have h3 : 1 / 10 ^ 96 * c.R ≤ c.R :=
    mul_le_of_le_one_left h.R_pos.le (by norm_num)
  linarith

lemma own_le (J : S) : ‖c.ownY J‖ ^ 2 + ‖c.offY J‖ ^ 2 ≤ 1 := by
  have h1 := h.y_unit J
  rw [Fintype.sum_sum_type, ← ownY_add_offY] at h1
  have h2 : 0 ≤ ∑ r, ‖c.y (Sum.inr r) J‖ ^ 2 := by positivity
  linarith

lemma Ystar_nonneg : 0 ≤ c.Ystar := by
  rw [Ystar_eq]
  exact sum_nonneg fun J _ => by nlinarith [h.own_le J, sq_nonneg ‖c.offY J‖]

lemma norm_dirT (J : S) : ‖c.dirT J‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, ← frobSq_eq, one_pow, ← h.t_unit J]
  simp [frobSq, dirT]

/-- The error of the extra vector on its own block. -/
lemma own_err (J : S) : ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ ≤
    10 ^ 100 * ‖c.colZ J‖ ^ 2 + (1 - ‖c.ownY J‖ ^ 2) / 10 ^ 100 := by
  have h1 : c.ownY J - (c.c J : 𝕜) • c.dirT J = -(blk c.Z J * c.ownY J + (c.colZ J)ᴴ * c.offY J) := by
    ext l u
    have h2 := h.y_plane J l
    have h3 : c.H = 1 + c.Z := by rw [Z]; abel
    rw [h3, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply] at h2
    have h4 : (c.Z * c.ya) (Sum.inl (l, J)) J = (blk c.Z J * c.ownY J + (c.colZ J)ᴴ * c.offY J) l u := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, blk, colZ, conjTranspose_apply,
        submatrix_apply, id, h.Z_star, offY, of_apply, Sum.elim_inl, Sum.elim_inr, ownY, ya]
      rw [← add_assoc]
      congr 1
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← add_sum_erase univ _ (mem_univ J),
        ← add_sum_erase univ (fun J' => ∑ l' : Fin 2, c.Z (ix J l) (Sum.inl (l', J')) *
          (if J' = J then 0 else c.y (Sum.inl (Sum.inl (l', J'))) J)) (mem_univ J)]
      have h5 : ∑ J' ∈ univ.erase J, ∑ l' : Fin 2, c.Z (ix J l) (Sum.inl (l', J')) *
          (if J' = J then 0 else c.y (Sum.inl (Sum.inl (l', J'))) J) =
          ∑ J' ∈ univ.erase J, ∑ l' : Fin 2, c.Z (ix J l) (Sum.inl (l', J')) * c.y (Sum.inl (Sum.inl (l', J'))) J :=
        sum_congr rfl fun J' hJ' => by simp [ne_of_mem_erase hJ']
      rw [h5]; simp [ix]
    rw [Matrix.neg_apply, ← h4]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ownY, dirT, of_apply, ix]
    simp only [ya, submatrix_apply, id] at h2 ⊢
    linear_combination h2
  rw [h1, norm_neg]
  have h2 := frobenius_norm_mul (blk c.Z J) (c.ownY J)
  have h3 := frobenius_norm_mul (c.colZ J)ᴴ (c.offY J)
  rw [frobenius_norm_conjTranspose] at h3
  have h4 := h.blk_Z J
  have h5 := h.own_le J
  have h6 : ‖c.ownY J‖ ≤ 1 := by nlinarith [norm_nonneg (c.ownY J), sq_nonneg ‖c.offY J‖]
  have h7 : ‖blk c.Z J‖ * ‖c.ownY J‖ ≤ 1 / 2 * ‖c.colZ J‖ ^ 2 :=
    (mul_le_of_le_one_right (norm_nonneg _) h6).trans h4
  have h8 : ‖c.colZ J‖ * ‖c.offY J‖ ≤ 1 / 2 * (10 ^ 100 * ‖c.colZ J‖ ^ 2) + 1 / 2 * (‖c.offY J‖ ^ 2 / 10 ^ 100) := by
    have h9 := sq_nonneg ((10 : ℝ) ^ 50 * ‖c.colZ J‖ - ‖c.offY J‖ / 10 ^ 50)
    have h10 : ((10 : ℝ) ^ 50 * ‖c.colZ J‖ - ‖c.offY J‖ / 10 ^ 50) ^ 2 = 10 ^ 100 * ‖c.colZ J‖ ^ 2 -
        2 * (‖c.colZ J‖ * ‖c.offY J‖) + ‖c.offY J‖ ^ 2 / 10 ^ 100 := by
      field_simp; ring
    linarith
  have h9 : ‖c.offY J‖ ^ 2 / 10 ^ 100 ≤ (1 - ‖c.ownY J‖ ^ 2) / 10 ^ 100 := by gcongr; linarith
  have h10 : 0 ≤ ‖c.offY J‖ ^ 2 / 10 ^ 100 := by positivity
  have h11 : 1 / 2 * ‖c.colZ J‖ ^ 2 ≤ 1 / 2 * (10 ^ 100 * ‖c.colZ J‖ ^ 2) := by
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  linarith [norm_add_le (blk c.Z J * c.ownY J) ((c.colZ J)ᴴ * c.offY J)]

lemma sum_own_err : ∑ J, ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ ≤ (c.R + c.Ystar) / 10 ^ 100 := by
  refine (sum_le_sum fun J _ => h.own_err J).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_div, ← Ystar_eq, add_div]
  gcongr
  have h1 : ∑ J, ‖c.colZ J‖ ^ 2 ≤ ‖c.Z‖ ^ 2 := by
    rw [← sum_colZ]; exact le_add_of_nonneg_right (by positivity)
  have h3 := h.R_pos
  rw [le_div_iff₀ (by positivity)]
  have h4 := h.Z_le
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 200 by positivity)
  norm_num at h4 h5 ⊢
  linarith

lemma own_sq_ge (J : S) : 1 - ‖c.ownY J‖ ^ 2 ≤ (1 - c.c J ^ 2) + 2 * ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ := by
  have h1 : c.c J ≤ ‖c.ownY J‖ + ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ := by
    have h2 : ‖(c.c J : 𝕜) • c.dirT J‖ = c.c J := by
      rw [norm_smul, h.norm_dirT, RCLike.norm_ofReal, abs_of_nonneg (h.c_nonneg J), mul_one]
    calc c.c J = ‖(c.c J : 𝕜) • c.dirT J‖ := h2.symm
      _ = ‖c.ownY J - (c.ownY J - (c.c J : 𝕜) • c.dirT J)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have h3 := h.c_le J
  have h4 := h.c_nonneg J
  have h5 := norm_nonneg (c.ownY J)
  have h6 := norm_nonneg (c.ownY J - (c.c J : 𝕜) • c.dirT J)
  by_cases h7 : c.c J ≤ ‖c.ownY J‖
  · nlinarith
  · nlinarith

lemma σ_nonneg : 0 ≤ c.σ := sum_nonneg fun J _ => by nlinarith [h.c_le J, h.c_nonneg J]

lemma σ_le : c.σ ≤ 1.02 * c.Ly + 1 / 10 ^ 96 * c.R := h.leak

lemma σ_le_R : c.σ ≤ c.R := by
  have h1 := h.σ_le
  have h2 := h.L_le
  have h3 := h.R_pos
  have h4 := h.Lc_nonneg
  have h5 := h.Ly_nonneg
  norm_num at h1 ⊢
  linarith

lemma Ystar_le_R : c.Ystar ≤ 2 * c.R := by
  have h1 : c.Ystar ≤ c.σ + 2 * ((c.R + c.Ystar) / 10 ^ 100) := by
    rw [Ystar_eq]
    refine (sum_le_sum fun J _ => h.own_sq_ge J).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← Ystar_eq]
    have := h.sum_own_err
    gcongr
    exact le_refl _
  have h2 := h.σ_le_R
  have h3 := h.R_pos
  norm_num at h1
  linarith

lemma sum_own_err' : ∑ J, ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ ≤ 1 / 10 ^ 99 * c.R := by
  have h1 := h.sum_own_err
  have h2 := h.Ystar_le_R
  have h3 := h.R_pos
  norm_num at h1 ⊢
  linarith

/-- The second bound of (15). -/
lemma Ystar_le : c.Ystar ≤ c.σ + 2 / 10 ^ 99 * c.R := by
  rw [Ystar_eq]
  refine (sum_le_sum fun J _ => h.own_sq_ge J).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h1 := h.sum_own_err'
  have h2 : ∑ J, (1 - c.c J ^ 2) = c.σ := rfl
  rw [h2]
  have h3 : 2 / 10 ^ 99 * c.R = 2 * (1 / 10 ^ 99 * c.R) := by ring
  rw [h3]
  linarith

lemma outer_err (J : S) : ‖c.ownY J * (c.ownY J)ᴴ - c.dirT J * (c.dirT J)ᴴ‖ ≤
    2 * ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ + (1 - c.c J ^ 2) := by
  set E := c.ownY J - (c.c J : 𝕜) • c.dirT J with hE
  have h1 : c.ownY J * (c.ownY J)ᴴ - c.dirT J * (c.dirT J)ᴴ = c.ownY J * Eᴴ + (c.c J : 𝕜) • (E * (c.dirT J)ᴴ) +
      (((c.c J ^ 2 - 1 : ℝ)) : 𝕜) • (c.dirT J * (c.dirT J)ᴴ) := by
    rw [hE, conjTranspose_sub, conjTranspose_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      RCLike.star_def, RCLike.conj_ofReal, smul_sub, smul_smul]
    push_cast
    rw [sub_smul, one_smul, pow_two]
    abel
  have h2 : ‖c.ownY J‖ ≤ 1 := by nlinarith [h.own_le J, norm_nonneg (c.ownY J), sq_nonneg ‖c.offY J‖]
  have h3 := frobenius_norm_mul (c.ownY J) Eᴴ
  have h4 := frobenius_norm_mul E (c.dirT J)ᴴ
  have h5 := norm_mul_self_le (c.dirT J)
  rw [frobenius_norm_conjTranspose] at h3 h4
  rw [h.norm_dirT] at h4 h5
  have h6 := norm_nonneg E
  have h7 : ‖(c.c J : 𝕜) • (E * (c.dirT J)ᴴ)‖ ≤ ‖E‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h.c_nonneg J)]
    nlinarith [h.c_le J, h.c_nonneg J, norm_nonneg (E * (c.dirT J)ᴴ)]
  have h8 : ‖(((c.c J ^ 2 - 1 : ℝ)) : 𝕜) • (c.dirT J * (c.dirT J)ᴴ)‖ ≤ 1 - c.c J ^ 2 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonpos (by nlinarith [h.c_le J, h.c_nonneg J])]
    rw [neg_sub]
    exact mul_le_of_le_one_right (by nlinarith [h.c_le J, h.c_nonneg J]) (by simpa using h5)
  rw [h1]
  refine norm_add₃_le.trans ?_
  nlinarith

/-- The error of a diagonal block. -/
lemma blk_A (J : S) : ‖blk c.A J - c.ideal J‖ ≤ 2.1 * c.k * ‖c.colZ J‖ ^ 2 + ‖c.rowX J‖ ^ 2 +
    (2 * ‖c.ownY J - (c.c J : 𝕜) • c.dirT J‖ + (1 - c.c J ^ 2)) + ‖c.rowO J‖ ^ 2 := by
  have h1 : blk c.A J - c.ideal J = blk (c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) J +
      c.rowX J * (c.rowX J)ᴴ + (c.ownY J * (c.ownY J)ᴴ - c.dirT J * (c.dirT J)ᴴ) + c.rowO J * (c.rowO J)ᴴ := by
    rw [A_eq, HCH_eq]
    ext l l'
    have h2 : (c.ya * c.yaᴴ) (ix J l) (ix J l') =
        (c.ownY J * (c.ownY J)ᴴ) l l' + (c.rowO J * (c.rowO J)ᴴ) l l' := by
      simp only [Matrix.mul_apply, conjTranspose_apply, ya, submatrix_apply, id, ownY, rowO, of_apply, univ_unique,
        sum_singleton]
      rw [← add_sum_erase univ _ (mem_univ J), ← add_sum_erase univ (fun J' =>
        (if J' = J then 0 else c.y (Sum.inl (ix J l)) J') * star (if J' = J then 0 else c.y (Sum.inl (ix J l')) J'))
        (mem_univ J)]
      have h5 : ∑ J' ∈ univ.erase J, (if J' = J then 0 else c.y (Sum.inl (ix J l)) J') *
          star (if J' = J then 0 else c.y (Sum.inl (ix J l')) J') =
          ∑ J' ∈ univ.erase J, c.y (Sum.inl (ix J l)) J' * star (c.y (Sum.inl (ix J l')) J') :=
        sum_congr rfl fun J' hJ' => by simp [ne_of_mem_erase hJ']
      rw [h5]; simp
    have h3 : c.core (ix J l) (ix J l') = ((c.k : 𝕜) • c.M J) l l' := by simp [core, ix, blockDiagonal_apply]
    have h4 : (c.dirT J * (c.dirT J)ᴴ) l l' = vecMulVec (c.t J) (star (c.t J)) l l' := by
      simp [Matrix.mul_apply, dirT, vecMulVec_apply]
    have h6 : (c.xa * c.xaᴴ) (ix J l) (ix J l') = (c.rowX J * (c.rowX J)ᴴ) l l' := by
      simp [Matrix.mul_apply, xa, rowX]
    simp only [blk, ideal, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, h2, h3, h4, h6]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.blk_err J) (norm_mul_self_le _))) (h.outer_err J))) (norm_mul_self_le _))

/-- The error on a line. -/
lemma e_le_line (j : U) : c.e j ≤ 2.1 * c.k * ‖c.lineZ j‖ ^ 2 + ∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 := by
  have h1 : c.A (Sum.inr j) (Sum.inr j) = c.n j +
      (c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z) (Sum.inr j) (Sum.inr j) +
      ((∑ b, c.p j b : ℝ) : 𝕜) + ((∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 : ℝ) : 𝕜) := by
    rw [A_eq, HCH_eq]
    have h2 : c.core (Sum.inr j) (Sum.inr j) = c.n j := by simp [core]
    have h3 : (c.xa * c.xaᴴ) (Sum.inr j) (Sum.inr j) = ((∑ b, c.p j b : ℝ) : 𝕜) := by
      simp [Matrix.mul_apply, xa, p, RCLike.mul_conj]
    have h4 : (c.ya * c.yaᴴ) (Sum.inr j) (Sum.inr j) = ((∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 : ℝ) : 𝕜) := by
      simp [Matrix.mul_apply, ya, RCLike.mul_conj]
    simp only [Matrix.add_apply _ _ (Sum.inr j), h2, h3, h4]
  have h2 : c.a j - c.n j - ∑ b, c.p j b = RCLike.re ((c.Z * c.core + c.core * c.Z + c.Z * c.core * c.Z)
      (Sum.inr j) (Sum.inr j)) + ∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 := by
    rw [a, h1]
    simp only [map_add, RCLike.ofReal_re, RCLike.natCast_re]
    ring
  rw [e, h2]
  refine (abs_add_le _ _).trans (add_le_add ((RCLike.abs_re_le_norm _).trans (h.line_err j)) (le_of_eq ?_))
  exact abs_of_nonneg (by positivity)

/-- The first bound of (15). -/
lemma Δ_le : c.Δ ≤ c.Ps + 2 * c.σ + 3 / 10 ^ 96 * c.R := by
  have h1 := add_le_add (sum_le_sum fun J (_ : J ∈ univ) => h.blk_A J) (sum_le_sum fun j (_ : j ∈ univ) => h.e_le_line j)
  simp only [sum_add_distrib, ← mul_sum, sum_rowX] at h1
  have h2 := sum_colZ (c := c)
  have h3 := c.sum_rowO
  have h4 : ∑ J, ‖c.offY J‖ ^ 2 ≤ c.Ystar := by
    rw [Ystar_eq]; exact sum_le_sum fun J _ => by linarith [h.own_le J]
  have h5 := h.Z_sq
  have h6 := h.sum_own_err'
  have h7 := h.Ystar_le
  have h8 : ∑ J, (1 - c.c J ^ 2) = c.σ := rfl
  have h9 := h.R_pos
  have h10 : 2.1 * (c.k : ℝ) * ∑ J, ‖c.colZ J‖ ^ 2 + 2.1 * c.k * ∑ j, ‖c.lineZ j‖ ^ 2 =
      2.1 * (c.k * ‖c.Z‖ ^ 2) := by rw [← h2]; ring
  rw [h8] at h1
  unfold Δ
  norm_num at h5 h6 h7 h10 h1 ⊢
  linarith

end Valid

end Cfg

end FrameUniform
