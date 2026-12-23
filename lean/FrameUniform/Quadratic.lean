import FrameUniform.Extra

/-!
# Part 8: the bounds (16) to (19) for the quadratic saving
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

/-! ### The parabola `(x - k) (k + 1 - x)` -/

lemma quad_int (k : ℕ) (n : ℤ) : quad k n ≤ 0 := by
  have h : (n - k) * (k + 1 - n) ≤ 0 := by
    rcases le_or_gt n k with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  unfold quad; exact_mod_cast h

/-- Adding numbers in `[0, 1]` to an integer raises the parabola above zero by at most the sum of `p (1 - p)`. -/
lemma quad_sum_le {β : Type} (k : ℕ) (s : Finset β) (p : β → ℝ) (h0 : ∀ b, 0 ≤ p b) (h1 : ∀ b, p b ≤ 1) :
    ∀ n : ℤ, quad k (n + ∑ b ∈ s, p b) ≤ ∑ b ∈ s, p b * (1 - p b) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simpa using quad_int k n
  | insert b s hb ih =>
    intro n
    rw [sum_insert hb, sum_insert hb]
    have e : quad k (n + (p b + ∑ b ∈ s, p b)) = (1 - p b) * quad k (n + ∑ b ∈ s, p b) +
        p b * quad k (((n + 1 : ℤ) : ℝ) + ∑ b ∈ s, p b) + p b * (1 - p b) := by
      unfold quad; push_cast; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (ih n) (sub_nonneg.2 (h1 b)), mul_le_mul_of_nonneg_left (ih (n + 1)) (h0 b)]

lemma quad_clip_le (k : ℕ) {A s V : ℝ} (hs : quad k s ≤ V) (hV : 0 ≤ V) :
    quad k A + (A - max (k : ℝ) (min (k + 1) A)) ^ 2 ≤ V + |A - s| := by
  unfold quad at *
  rcases le_total A k with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1]
    nlinarith [abs_nonneg (A - s)]
  rcases le_total (k + 1 : ℝ) A with h2 | h2
  · rw [min_eq_left h2, max_eq_right (by linarith)]
    nlinarith [abs_nonneg (A - s)]
  rw [min_eq_right h2, max_eq_right h1]
  rcases le_total s k with h3 | h3
  · have := le_abs_self (A - s); nlinarith
  rcases le_total (k + 1 : ℝ) s with h4 | h4
  · have := neg_abs_le (A - s); nlinarith
  rcases le_total A s with h5 | h5
  · have := neg_abs_le (A - s); nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3)]
  · have := le_abs_self (A - s); nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3)]

variable {𝕜 : Type} [RCLike 𝕜]

lemma sq_le_of_add {x z : 𝕜} : ‖x‖ ^ 2 ≤ 2 * ‖x + z‖ ^ 2 + 2 * ‖z‖ ^ 2 ∧
    ‖x‖ ^ 2 ≤ 1.01 * ‖x + z‖ ^ 2 + 101 * ‖z‖ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by simpa using norm_sub_le (x + z) z
  have h2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
  constructor
  · nlinarith [sq_nonneg (‖x + z‖ - ‖z‖)]
  · nlinarith [sq_nonneg (‖x + z‖ - 100 * ‖z‖)]

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- The aligned part of the reference operator. -/
noncomputable def refA : Matrix (Col S U) (Col S U) 𝕜 :=
  fromBlocks (blockDiagonal c.ideal) 0 0 (diagonal fun j => ((c.clip j : ℝ) : 𝕜))

lemma refA_eq : c.refA = (c.k : 𝕜) • 1 + fromBlocks (blockDiagonal fun J => c.ideal J - (c.k : 𝕜) • 1) 0 0
    (diagonal fun j => ((c.clip j - c.k : ℝ) : 𝕜)) := by
  rw [refA, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext ⟨i, J⟩ ⟨i', J'⟩
    by_cases hJ : J = J'
    · subst hJ; by_cases hi : i = i' <;> simp [blockDiagonal_apply, hi]
    · simp [blockDiagonal_apply, hJ]
  · simp
  · simp
  · ext j j'
    by_cases hj : j = j' <;> simp [hj]

lemma clip_ge (j : U) : (c.k : ℝ) ≤ c.clip j := le_max_left _ _

lemma clip_le_add (j : U) : c.clip j ≤ c.k + 1 := max_le (by linarith) (min_le_left _ _)

lemma sub_refA : frobSq (c.A - c.refA) ≤ frobSq (c.total - c.ref) := by
  have h1 : c.A - c.refA = (c.total - c.ref).submatrix Sum.inl Sum.inl := by
    ext i j; simp [A, refA, ref]
  rw [h1]
  exact frobSq_submatrix_le _ Sum.inl_injective Sum.inl_injective

variable {c}

namespace Valid

variable (h : c.Valid)
include h

lemma x_le (i : Ax S U ρ) (b : β) : ‖c.x i b‖ ^ 2 ≤ 1 := by
  rw [← h.x_unit b]
  exact single_le_sum (f := fun i => ‖c.x i b‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)

lemma V_nonneg (j : U) : 0 ≤ c.V j :=
  sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.x_le _ b))

/-- (16), the last remark before it: every summand of `Q` is nonnegative. -/
lemma clip_sq_le (j : U) : (c.a j - c.clip j) ^ 2 ≤ c.g j := by
  have h1 := quad_sum_le c.k univ (c.p j) (fun b => sq_nonneg _) (fun b => h.x_le _ b) (c.n j)
  have h2 := quad_clip_le c.k (A := c.a j) h1 (h.V_nonneg j)
  have h3 : |c.a j - (((c.n j : ℤ) : ℝ) + ∑ b, c.p j b)| = c.e j := by rw [e]; congr 1; push_cast; ring
  rw [h3] at h2
  have h4 : ∑ b, c.p j b * (1 - c.p j b) = c.V j := rfl
  rw [h4] at h2
  unfold g clip
  linarith

lemma total_sub_le : frobSq (c.total - c.ref) ≤ c.Q :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => sub_nonneg.2 (h.clip_sq_le j))

lemma Q_nonneg : 0 ≤ c.Q := (frobSq_nonneg _).trans h.total_sub_le

lemma ideal_near (J : S) : ‖c.ideal J - (c.k : 𝕜) • 1‖ ≤ 2 := by
  have h1 : c.ideal J - (c.k : 𝕜) • 1 = (c.k : 𝕜) • (c.M J - 1) + c.dirT J * (c.dirT J)ᴴ := by
    have h4 : c.dirT J * (c.dirT J)ᴴ = vecMulVec (c.t J) (star (c.t J)) := by
      ext l l'; simp [Matrix.mul_apply, dirT, vecMulVec_apply]
    rw [h4, ideal, smul_sub]; abel
  have h2 := norm_mul_self_le (c.dirT J)
  rw [h.norm_dirT] at h2
  rw [h1]
  linarith [norm_add_le ((c.k : 𝕜) • (c.M J - 1)) (c.dirT J * (c.dirT J)ᴴ), h.M_near' J]

/-- The reference operator is at most `k + 2`. -/
lemma refA_le {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) :
    RCLike.re (Bᴴ * (c.refA * B)).trace ≤ (c.k + 2) * ‖B‖ ^ 2 := by
  have h0 : ∀ z : 𝕜, RCLike.re ((c.k : 𝕜) * z) = c.k * RCLike.re z := fun z => by
    rw [← RCLike.ofReal_natCast, RCLike.re_ofReal_mul]
  rw [refA_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
    trace_smul, map_add, smul_eq_mul, h0, re_trace_self]
  have h1 := (abs_le.1 (re_trace_le B (fromBlocks (blockDiagonal fun J => c.ideal J - (c.k : 𝕜) • 1) 0 0
    (diagonal fun j => ((c.clip j - c.k : ℝ) : 𝕜)) * B))).2
  have h2 := norm_block_mul_le (c := 2) (by norm_num) (fun J => h.ideal_near J)
    (h := fun j => ((c.clip j - c.k : ℝ) : 𝕜)) (fun j => by
      rw [RCLike.norm_ofReal, abs_le]; constructor <;> linarith [c.clip_ge j, c.clip_le_add j]) B
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg B)]

/-- The part of the remaining vectors is at most the frame operator. -/
lemma xa_le {n : Type} [Fintype n] (B : Matrix (Col S U) n 𝕜) :
    ‖(c.xa)ᴴ * B‖ ^ 2 + RCLike.re ((c.H * B)ᴴ * (c.core * (c.H * B))).trace ≤ RCLike.re (Bᴴ * (c.A * B)).trace := by
  have h1 : Bᴴ * (c.A * B) = (c.H * B)ᴴ * (c.core * (c.H * B)) + ((c.xa)ᴴ * B)ᴴ * ((c.xa)ᴴ * B) +
      ((c.ya)ᴴ * B)ᴴ * ((c.ya)ᴴ * B) := by
    rw [A_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, h.H_pos.1.eq, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
  rw [h1, trace_add, trace_add, map_add, map_add, re_trace_self, re_trace_self]
  linarith [sq_nonneg ‖(c.ya)ᴴ * B‖]

/-- (17). -/
lemma Θ_le' : c.Θ ≤ 2 / 10 ^ 96 * c.R + c.Q / 10 ^ 200 := by
  have h1 : c.Θ = ‖(c.xa)ᴴ * c.Z‖ ^ 2 := by
    have h2 : c.Θ = ‖c.Z * c.xa‖ ^ 2 := by rw [Θ, frobSq_eq]; rfl
    rw [h2, ← frobenius_norm_conjTranspose, conjTranspose_mul, h.Z_herm]
  have h2 := h.xa_le c.Z
  have h3 := h.core_nonneg (c.H * c.Z)
  have h4 := h.refA_le c.Z
  have h5 : (c.Zᴴ * (c.A * c.Z)).trace = (c.Zᴴ * (c.refA * c.Z)).trace +
      (((c.A - c.refA)ᴴ)ᴴ * (c.Z * c.Z)).trace := by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc (c.A - c.refA), trace_mul_comm ((c.A - c.refA) * c.Z), ← trace_add,
      h.Z_herm, ← Matrix.mul_add, ← Matrix.add_mul]
    congr 3; abel
  have h6 := (abs_le.1 (re_trace_le ((c.A - c.refA)ᴴ) (c.Z * c.Z))).2
  rw [frobenius_norm_conjTranspose] at h6
  rw [h5, map_add] at h2
  have h7 : ‖c.A - c.refA‖ ^ 2 ≤ c.Q := by rw [← frobSq_eq]; exact c.sub_refA.trans h.total_sub_le
  have hk := h.k_pos
  have h8 : ‖c.A - c.refA‖ * ‖c.Z * c.Z‖ ≤ 1 / 2 * (c.Q / c.k) + 1 / 2 * (c.k * ‖c.Z * c.Z‖ ^ 2) := by
    have h9 : ‖c.A - c.refA‖ ^ 2 / c.k ≤ c.Q / c.k := by gcongr
    have h10 : 0 ≤ (‖c.A - c.refA‖ - c.k * ‖c.Z * c.Z‖) ^ 2 / c.k := by positivity
    have h11 : (‖c.A - c.refA‖ - c.k * ‖c.Z * c.Z‖) ^ 2 / c.k = ‖c.A - c.refA‖ ^ 2 / c.k -
        2 * (‖c.A - c.refA‖ * ‖c.Z * c.Z‖) + c.k * ‖c.Z * c.Z‖ ^ 2 := by field_simp; ring
    linarith
  have h9 : c.Q / c.k ≤ c.Q / 10 ^ 200 := div_le_div_of_nonneg_left h.Q_nonneg (by positivity) h.k_ge'
  have h10 := h.Z_sq
  have h11 := h.ZZ_sq
  have h12 := h.Z_le
  have h13 := h.R_pos
  have h14 : 0 ≤ c.Q / 10 ^ 200 := div_nonneg h.Q_nonneg (by positivity)
  rw [h1]
  norm_num at h9 h10 h11 h12 h14 ⊢
  linarith

/-- (18), the second bound. -/
lemma P_le' : c.P ≤ 6 * 10 ^ 4 * c.R + 2 * c.Θ := by
  have h1 : c.P ≤ 2 * ∑ j, ∑ b, c.con j b + 2 * ∑ j, ∑ b, ‖(c.Z * c.xa) (Sum.inr j) b‖ ^ 2 := by
    simp only [P, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
    have h2 : (c.H * c.xa) (Sum.inr j) b = c.x (Sum.inl (Sum.inr j)) b + (c.Z * c.xa) (Sum.inr j) b := by
      have : c.H = 1 + c.Z := by rw [Z]; abel
      rw [this, Matrix.add_mul, Matrix.one_mul]; rfl
    rw [con, h2]; exact sq_le_of_add.1
  have h2 : ∑ j, ∑ b, ‖(c.Z * c.xa) (Sum.inr j) b‖ ^ 2 ≤ c.Θ := by
    rw [Θ, frobSq, Fintype.sum_sum_type]; exact le_add_of_nonneg_left (by positivity)
  linarith [h.con_sum]

/-- (18), the third bound. -/
lemma Ps_le' : c.Ps ≤ 1.02 * c.Lc + 101 * c.Θ := by
  have h1 : c.Ps ≤ 1.01 * ∑ i : Fin 2 × S, ∑ b, ‖(c.H * c.xa) (Sum.inl i) b‖ ^ 2 +
      101 * ∑ i : Fin 2 × S, ∑ b, ‖(c.Z * c.xa) (Sum.inl i) b‖ ^ 2 := by
    simp only [Ps, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
    have h2 : (c.H * c.xa) (Sum.inl i) b = c.x (Sum.inl (Sum.inl i)) b + (c.Z * c.xa) (Sum.inl i) b := by
      have : c.H = 1 + c.Z := by rw [Z]; abel
      rw [this, Matrix.add_mul, Matrix.one_mul]; rfl
    rw [h2]; exact sq_le_of_add.2
  have h2 : ∑ i : Fin 2 × S, ∑ b, ‖(c.Z * c.xa) (Sum.inl i) b‖ ^ 2 ≤ c.Θ := by
    rw [Θ, frobSq, Fintype.sum_sum_type]; exact le_add_of_nonneg_right (by positivity)
  linarith [h.plane_sum, h.Lc_nonneg]

/-- The number of missing dimensions. -/
lemma rank_le : (Fintype.card ρ : ℝ) ≤ c.R / 10 ^ 199 + c.Q / 10 ^ 199 := by
  have hk := h.k_pos
  set u : ρ → ℝ := fun r => ∑ b, ‖c.x (Sum.inr r) b‖ ^ 2 + ∑ J, ‖c.y (Sum.inr r) J‖ ^ 2 with hu
  have h1 : ∑ r, u r ≤ Fintype.card β + c.Ystar := by
    rw [hu, sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [sum_comm]
      refine (sum_le_sum fun b _ => ?_).trans (le_of_eq (by simp : ∑ _b : β, (1 : ℝ) = _))
      rw [← h.x_unit b, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (by positivity)
    · rw [sum_comm, Ystar_eq]
      refine sum_le_sum fun J _ => ?_
      have h2 := h.y_unit J
      rw [Fintype.sum_sum_type, ← ownY_add_offY] at h2
      linarith [sq_nonneg ‖c.offY J‖]
  have h2 : ∑ r, (u r - (c.k + 1 / 2)) ^ 2 ≤ c.Q := by
    refine le_trans ?_ h.total_sub_le
    rw [frobSq, Fintype.sum_sum_type]
    refine le_trans (sum_le_sum fun r _ => ?_) (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (single_le_sum (f := fun i => ‖(c.total - c.ref) (Sum.inr r) i‖ ^ 2)
      (fun _ _ => by positivity) (mem_univ (Sum.inr r)))
    have h3 : (c.total - c.ref) (Sum.inr r) (Sum.inr r) = ((u r - (c.k + 1 / 2) : ℝ) : 𝕜) := by
      simp [total, ref, Matrix.mul_apply, RCLike.mul_conj, hu]
    simp only [h3, RCLike.norm_ofReal, sq_abs, le_refl]
  have h3 : ∀ r, 3 / 4 * (c.k : ℝ) - (u r - (c.k + 1 / 2)) ^ 2 / c.k ≤ u r := fun r => by
    have h4 : 0 ≤ (u r - (c.k + 1 / 2) + c.k / 2) ^ 2 / c.k := by positivity
    have h5 : (u r - (c.k + 1 / 2) + c.k / 2) ^ 2 / c.k = (u r - (c.k + 1 / 2)) ^ 2 / c.k +
        (u r - (c.k + 1 / 2)) + c.k / 4 := by field_simp; ring
    linarith
  have h4 := sum_le_sum fun r (_ : r ∈ univ) => h3 r
  rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at h4
  have h5 : (∑ r, (u r - (c.k + 1 / 2)) ^ 2) / c.k ≤ c.Q / c.k := by gcongr
  have h6 : 3 / 4 * (Fintype.card ρ : ℝ) * c.k ≤ 2 * √c.k * c.R + 2 * c.R + c.Q / c.k := by
    linarith [h.card, h.Ystar_le_R]
  have h7 : 10 ^ 200 * (2 * √c.k * c.R + 2 * c.R + c.Q / c.k) ≤ (4 * c.R + c.Q) * c.k := by
    have e1 := mul_le_mul_of_nonneg_right h.s_le h.R_pos.le
    have e2 := mul_le_mul_of_nonneg_right h.k_ge' h.R_pos.le
    have e3 : 10 ^ 200 * (c.Q / c.k) ≤ c.Q * c.k := by
      have e4 : (1 : ℝ) ≤ c.k := le_trans (one_le_pow₀ (by norm_num)) h.k_ge'
      rw [mul_comm c.Q]
      exact mul_le_mul h.k_ge' (div_le_self h.Q_nonneg e4) (div_nonneg h.Q_nonneg hk.le) hk.le
    linarith
  have h8 : 10 ^ 200 * (3 / 4 * (Fintype.card ρ : ℝ)) ≤ 4 * c.R + c.Q := by
    refine le_of_mul_le_mul_right ?_ hk
    have e1 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 10 ^ 200 by positivity)
    linarith
  have h9 := h.Q_nonneg
  have h10 := h.R_pos
  rw [← add_div, le_div_iff₀ (by positivity)]
  norm_num at h8 ⊢
  linarith

/-- The derivative of the parabola at an ideal block. -/
lemma lin_le (J : S) (B : Matrix (Fin 2) (Fin 2) 𝕜) :
    (2 * c.k + 1) * RCLike.re B.trace - 2 * RCLike.re ((c.ideal J)ᴴ * B).trace ≤ 3 * ‖B‖ := by
  set G : Matrix (Fin 2) (Fin 2) 𝕜 := (((2 * c.k + 1 : ℝ)) : 𝕜) • 1 - (2 : 𝕜) • c.ideal J with hG
  have h1 : (2 * c.k + 1) * RCLike.re B.trace - 2 * RCLike.re ((c.ideal J)ᴴ * B).trace =
      RCLike.re (Gᴴ * B).trace := by
    rw [hG, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, trace_smul, map_sub, smul_eq_mul,
      smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    congr 1
    have : (starRingEnd 𝕜) 2 = ((2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_ofNat, map_ofNat]
    rw [this, RCLike.re_ofReal_mul]
  have h2 : G = (1 + (-2 : 𝕜) • (c.dirT J * (c.dirT J)ᴴ)) + (-2 : 𝕜) • ((c.k : 𝕜) • (c.M J - 1)) := by
    have h4 : c.dirT J * (c.dirT J)ᴴ = vecMulVec (c.t J) (star (c.t J)) := by
      ext l l'; simp [Matrix.mul_apply, dirT, vecMulVec_apply]
    rw [h4, hG, ideal]
    push_cast
    module
  have h3 : ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜) + (-2 : 𝕜) • (c.dirT J * (c.dirT J)ᴴ)‖ ≤ 3 / 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have h5 := norm_mul_self_le (c.dirT J)
    rw [h.norm_dirT, one_pow] at h5
    have h6 : RCLike.re (c.dirT J * (c.dirT J)ᴴ).trace = 1 := by
      rw [trace_mul_comm, re_trace_self, h.norm_dirT, one_pow]
    have h7 : ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜)‖ ^ 2 = 2 := by
      rw [← frobSq_eq]; simp [frobSq, Fin.sum_univ_two]; norm_num
    have h8 : (-2 : 𝕜) = ((-2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_neg, RCLike.ofReal_ofNat]
    rw [norm_add_sq, conjTranspose_one, Matrix.one_mul, trace_smul, smul_eq_mul, h8, RCLike.re_ofReal_mul, h6, h7,
      norm_smul, RCLike.norm_ofReal]
    norm_num
    nlinarith [norm_nonneg (c.dirT J * (c.dirT J)ᴴ)]
  have h4 : ‖G‖ ≤ 3 := by
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖(-2 : 𝕜) • ((c.k : 𝕜) • (c.M J - 1))‖ = 2 * ‖(c.k : 𝕜) • (c.M J - 1)‖ := by
      rw [norm_smul]; simp
    rw [h5]; linarith [h.M_near' J]
  rw [h1]
  refine ((abs_le.1 (re_trace_le G B)).2).trans ?_
  gcongr

/-- (16). -/
lemma main_le : c.R + c.Q ≤ ∑ j, c.V j + 3 * c.Δ + 1 / 4 * Fintype.card ρ := by
  set W := c.total - c.ref with hW
  have h0 := h.main
  have h1 : c.total = c.ref + W := by rw [hW]; abel
  have hd : ∀ j, c.total (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr j)) = c.A (Sum.inr j) (Sum.inr j) := fun j => rfl
  -- the trace of the difference
  have t1 : RCLike.re W.trace = ∑ J, RCLike.re (blk c.A J - c.ideal J).trace + ∑ j, (c.a j - c.clip j) +
      ∑ r, RCLike.re (W (Sum.inr r) (Sum.inr r)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, map_add, map_sum, Fintype.sum_prod_type_right]
    congr 2
    · refine sum_congr rfl fun J _ => sum_congr rfl fun l _ => ?_
      simp [hW, blk, ix, A, ref, blockDiagonal_apply]
    · refine sum_congr rfl fun j _ => ?_
      rw [hW, Matrix.sub_apply, hd, map_sub]
      simp [ref, a]
  -- the inner product with the reference
  have t2 : RCLike.re (c.refᴴ * W).trace = ∑ J, RCLike.re ((c.ideal J)ᴴ * (blk c.A J - c.ideal J)).trace +
      ∑ j, c.clip j * (c.a j - c.clip j) + ∑ r, (c.k + 1 / 2) * RCLike.re (W (Sum.inr r) (Sum.inr r)) := by
    rw [re_trace_mul, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun J _ => ?_
      rw [re_trace_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_eq_single J]
      · simp [hW, blk, ix, A, ref, blockDiagonal_apply]
      · intro J' _ hJ
        simp [ref, blockDiagonal_apply, Ne.symm hJ]
      · simp
    · refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_eq_single j]
      · rw [hW, Matrix.sub_apply, hd]
        simp [ref, a]
      · intro j' _ hj
        simp [ref, Ne.symm hj]
      · simp
    · refine sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_sum_type, sum_eq_single r]
      · have : c.ref (Sum.inr r) (Sum.inr r) = (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜) := by simp [ref]
        rw [this, RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
        simp [ref]
      · intro r' _ hr
        simp [ref, Ne.symm hr]
      · simp
  -- the reference itself
  have t3 : quadTr c.k c.ref = ∑ J, quadTr c.k (c.ideal J) + ∑ j, quad c.k (c.clip j) + 1 / 4 * Fintype.card ρ := by
    have e1 : RCLike.re c.ref.trace = ∑ J, RCLike.re (c.ideal J).trace + ∑ j, c.clip j +
        (c.k + 1 / 2) * Fintype.card ρ := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, map_add, map_sum, Fintype.sum_prod_type_right]
      congr 2
      · refine sum_congr rfl fun J _ => sum_congr rfl fun l _ => ?_
        simp [ref, blockDiagonal_apply]
      · simp [ref]
      · have : ∀ r, c.ref (Sum.inr r) (Sum.inr r) = (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜) := fun r => by simp [ref]
        simp only [this, RCLike.ofReal_re, sum_const, card_univ, nsmul_eq_mul]; ring
    have e2 : frobSq c.ref = ∑ J, frobSq (c.ideal J) + ∑ j, c.clip j ^ 2 + (c.k + 1 / 2) ^ 2 * Fintype.card ρ := by
      rw [frobSq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 2
      · rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun J _ => ?_
        rw [frobSq]
        refine sum_congr rfl fun l _ => ?_
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_eq_single J]
        · simp [ref, blockDiagonal_apply]
        · intro J' _ hJ
          simp [ref, blockDiagonal_apply, Ne.symm hJ]
        · simp
      · refine sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_eq_single j]
        · simp [ref]
        · intro j' _ hj
          simp [ref, Ne.symm hj]
        · simp
      · have : ∀ r, ∑ i, ‖c.ref (Sum.inr r) i‖ ^ 2 = ((c.k : ℝ) + 1 / 2) ^ 2 := fun r => by
          rw [Fintype.sum_sum_type, sum_eq_single r]
          · have : c.ref (Sum.inr r) (Sum.inr r) = (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜) := by simp [ref]
            rw [this, RCLike.norm_ofReal, sq_abs]; simp [ref]
          · intro r' _ hr
            simp [ref, Ne.symm hr]
          · simp
        simp only [this, sum_const, card_univ, nsmul_eq_mul]; ring
    simp only [quadTr, quad, e1, e2, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have e3 : ∑ j, (c.clip j - c.k) * (c.k + 1 - c.clip j) =
        (2 * c.k + 1) * ∑ j, c.clip j - ∑ j, c.clip j ^ 2 - c.k * (c.k + 1) * Fintype.card U := by
      rw [mul_sum, ← sum_sub_distrib, mul_comm (_ * _ : ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const,
        ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e3]
    push_cast
    ring
  have t4 : quadTr c.k c.total = quadTr c.k c.ref + (2 * c.k + 1) * RCLike.re W.trace -
      2 * RCLike.re (c.refᴴ * W).trace - frobSq W := by
    have : frobSq c.total = frobSq c.ref + 2 * RCLike.re (c.refᴴ * W).trace + frobSq W := by
      rw [frobSq_eq, frobSq_eq, frobSq_eq, h1, norm_add_sq]
    rw [quadTr, quadTr, this]
    conv_lhs => rw [h1, trace_add, map_add]
    ring
  have t5 : (2 * c.k + 1) * RCLike.re W.trace - 2 * RCLike.re (c.refᴴ * W).trace ≤
      3 * ∑ J, ‖blk c.A J - c.ideal J‖ + ∑ j, (2 * c.k + 1 - 2 * c.clip j) * (c.a j - c.clip j) := by
    have e1 := sum_le_sum fun J (_ : J ∈ univ) => h.lin_le J (blk c.A J - c.ideal J)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at e1
    have e2 : ∑ j, (2 * c.k + 1 - 2 * c.clip j) * (c.a j - c.clip j) =
        (2 * c.k + 1) * ∑ j, (c.a j - c.clip j) - 2 * ∑ j, c.clip j * (c.a j - c.clip j) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [t1, t2, e2, ← mul_sum]
    linarith
  have t6 : c.Q = frobSq W + ∑ j, c.V j + ∑ j, c.e j - (∑ j, quad c.k (c.clip j) +
      ∑ j, (2 * c.k + 1 - 2 * c.clip j) * (c.a j - c.clip j)) := by
    rw [Q, ← sum_add_distrib, add_assoc, ← sum_add_distrib, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold g quad; ring
  have t7 : 0 ≤ ∑ j, c.e j := sum_nonneg fun j _ => abs_nonneg _
  rw [t4, t3] at h0
  unfold Δ
  linarith

/-- Part 8. -/
theorem quadBounds : c.QuadBounds := by
  have a1 := h.main_le
  have a2 := h.rank_le
  have a3 := h.Θ_le'
  have a4 := h.P_le'
  have a5 := h.Ps_le'
  have a6 := h.Δ_le
  have a7 := h.Ystar_le
  have a8 := h.σ_le
  have a9 := h.L_le
  have b1 := h.R_pos
  have b2 := h.Lc_nonneg
  have b3 := h.Ly_nonneg
  have b4 := h.Q_nonneg
  have b5 : ∑ j, c.V j ≤ c.P := sum_le_sum fun j _ => sum_le_sum fun b _ =>
    mul_le_of_le_one_right (sq_nonneg _) (by linarith [show 0 ≤ c.p j b from sq_nonneg _])
  have b6 : ∑ j, c.e j ≤ c.Δ := le_add_of_nonneg_left (by positivity)
  have q : c.Q ≤ 10 ^ 5 * c.R := by
    norm_num at a2 a3 a4 a5 a6 a7 a8 ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_, q, ?_, fun j => (sq_nonneg _).trans (h.clip_sq_le j), h.clip_sq_le, ?_, h.total_sub_le⟩
  · norm_num at a3 q ⊢; linarith
  · norm_num at a3 a4 q ⊢; linarith
  · norm_num at a3 a5 a7 a8 q ⊢; linarith
  · norm_num at a3 a5 a6 a8 q ⊢; linarith
  · norm_num at a2 a3 a5 a6 a8 q ⊢; linarith
  · have e2 : ∑ j, (c.a j - c.clip j) ^ 2 ≤ frobSq (c.total - c.ref) := by
      rw [frobSq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      refine le_trans (sum_le_sum fun j _ => ?_) (le_trans (le_add_of_nonneg_left (by positivity))
        (le_add_of_nonneg_right (by positivity)))
      refine le_trans ?_ (single_le_sum (f := fun i => ‖(c.total - c.ref) (Sum.inl (Sum.inr j)) i‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ (Sum.inl (Sum.inr j))))
      have e3 := RCLike.abs_re_le_norm ((c.total - c.ref) (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr j)))
      have e4 : RCLike.re ((c.total - c.ref) (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr j))) = c.a j - c.clip j := by
        rw [Matrix.sub_apply, map_sub]
        congr 1
        simp [ref]
      rw [e4] at e3
      calc (c.a j - c.clip j) ^ 2 = |c.a j - c.clip j| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) e3 2
    rw [Q, sum_sub_distrib]
    linarith

end Valid

end Cfg

/-- Part 8. -/
theorem part8 : Part8 𝕜 := fun _ _ _ _ _ h => h.quadBounds

end FrameUniform
