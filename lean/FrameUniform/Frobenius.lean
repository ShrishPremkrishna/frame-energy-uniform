import FrameUniform.Config
import Mathlib.Analysis.Matrix.Normed

/-!
# Sums of squares of matrix entries
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {l m n o : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype o]

lemma frobSq_eq (A : Matrix m n 𝕜) : frobSq A = ‖A‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [frobSq]

lemma frobSq_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobSq A := by unfold frobSq; positivity

/-- The real part of the trace of `Aᴴ * B`. -/
lemma re_trace_mul (A B : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * B).trace = ∑ i, ∑ j, RCLike.re (star (A i j) * B i j) := by
  rw [sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

lemma re_trace_self (A : Matrix m n 𝕜) : RCLike.re (Aᴴ * A).trace = ‖A‖ ^ 2 := by
  rw [re_trace_mul, ← frobSq_eq, frobSq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul]; norm_cast

/-- Cauchy–Schwarz for the entries. -/
lemma re_trace_le (A B : Matrix m n 𝕜) : |RCLike.re (Aᴴ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have key : ∀ C : Matrix m n 𝕜, ‖C‖ = √(∑ i : m × n, ‖C i.1 i.2‖ ^ 2) := fun C => by
    rw [← Real.sqrt_sq (norm_nonneg C), ← frobSq_eq, frobSq, Fintype.sum_prod_type]
  rw [re_trace_mul, key A, key B,
    show ∑ i, ∑ j, RCLike.re (star (A i j) * B i j) = ∑ i : m × n, RCLike.re (star (A i.1 i.2) * B i.1 i.2) by
      rw [Fintype.sum_prod_type]]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun i _ => ?_)
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i : m × n => ‖A i.1 i.2‖) fun i => ‖B i.1 i.2‖))
  refine (RCLike.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]

lemma norm_add_sq (A B : Matrix m n 𝕜) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * RCLike.re (Aᴴ * B).trace + ‖B‖ ^ 2 := by
  rw [re_trace_mul]
  simp only [← frobSq_eq, frobSq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply, ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', RCLike.normSq_add]
  have : RCLike.re (star (A i j) * B i j) = RCLike.re (A i j * star (B i j)) := by
    simp [RCLike.mul_re]
  rw [this]; simp only [RCLike.star_def]; ring

/-- A block of `Bᴴ * F * B`. -/
lemma norm_conj_le {F : Matrix m m 𝕜} {c : ℝ} (hF : ∀ B : Matrix m n 𝕜, ‖F * B‖ ≤ c * ‖B‖) (B : Matrix m n 𝕜) :
    ‖Bᴴ * F * B‖ ≤ c * ‖B‖ ^ 2 := by
  rw [Matrix.mul_assoc]
  refine (frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_conjTranspose]
  nlinarith [mul_le_mul_of_nonneg_left (hF B) (norm_nonneg B)]

lemma norm_self_mul_le (B : Matrix m n 𝕜) : ‖Bᴴ * B‖ ≤ ‖B‖ ^ 2 := by
  refine (frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_conjTranspose, sq]

lemma norm_mul_self_le (B : Matrix m n 𝕜) : ‖B * Bᴴ‖ ≤ ‖B‖ ^ 2 := by
  refine (frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_conjTranspose, sq]

/-- A block diagonal matrix with small blocks. -/
lemma norm_block_mul_le {S U : Type} [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    {g : S → Matrix l l 𝕜} {h : U → 𝕜} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ J, ‖g J‖ ≤ c) (hh : ∀ j, ‖h j‖ ≤ c)
    (B : Matrix ((l × S) ⊕ U) n 𝕜) : ‖fromBlocks (blockDiagonal g) 0 0 (diagonal h) * B‖ ≤ c * ‖B‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← frobSq_eq, ← frobSq_eq, frobSq, frobSq, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
    refine sum_le_sum fun J _ => ?_
    have h1 : ∀ i j, (fromBlocks (blockDiagonal g) 0 0 (diagonal h) * B) (Sum.inl (i, J)) j =
        (g J * B.submatrix (fun i => Sum.inl (i, J)) id) i j := by
      intro i j
      simp [Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type_right, ite_mul, sum_ite_eq]
    simp only [h1]
    have h2 := (frobenius_norm_mul (g J) (B.submatrix (fun i => Sum.inl (i, J)) id)).trans
      (mul_le_mul_of_nonneg_right (hg J) (norm_nonneg _))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, ← frobSq_eq, ← frobSq_eq] at h3
    exact h3
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : (fromBlocks (blockDiagonal g) 0 0 (diagonal h) * B) (Sum.inr j) i = h j * B (Sum.inr j) i := by
      simp [Matrix.mul_apply, diagonal_apply, ite_mul]
    rw [h1, norm_mul, mul_pow]
    gcongr
    exact hh j

/-- The square of the norm, split by a sum type of rows. -/
lemma frobSq_sum_rows (A : Matrix (l ⊕ m) n 𝕜) :
    frobSq A = frobSq (A.submatrix Sum.inl id) + frobSq (A.submatrix Sum.inr id) := by
  simp [frobSq, Fintype.sum_sum_type]

/-- The square of the norm, split by columns. -/
lemma frobSq_cols {S U : Type} [Fintype S] [Fintype U] (A : Matrix m ((l × S) ⊕ U) 𝕜) :
    frobSq A = ∑ J, frobSq (A.submatrix id fun i => Sum.inl (i, J)) + ∑ j, ∑ i, ‖A i (Sum.inr j)‖ ^ 2 := by
  simp only [frobSq, Matrix.submatrix_apply, id]
  rw [sum_comm (s := (univ : Finset U)), sum_comm (s := (univ : Finset S)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]

lemma frobSq_submatrix_le (A : Matrix m n 𝕜) {f : l → m} {g : o → n} (hf : f.Injective) (hg : g.Injective) :
    frobSq (A.submatrix f g) ≤ frobSq A := by
  classical
  unfold frobSq
  simp only [Matrix.submatrix_apply]
  calc _ ≤ ∑ i, ∑ j, ‖A (f i) j‖ ^ 2 := sum_le_sum fun i _ => by
        rw [← sum_image (s := univ) (g := g) (f := fun j => ‖A (f i) j‖ ^ 2) (fun a _ b _ h => hg h)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← sum_image (s := univ) (g := f) (f := fun i => ∑ j, ‖A i j‖ ^ 2) (fun a _ b _ h => hf h)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

end FrameUniform
