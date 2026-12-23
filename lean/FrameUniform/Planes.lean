import FrameUniform.Groups
import FrameUniform.Polar
import Mathlib.Algebra.Order.Chebyshev

/-!
# Planes of the blocks

Orthonormal bases of the planes, the bound (12) for all columns, and the number of columns in excess.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

namespace Groups

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {S U : Type}

/-- The data of all selected blocks. -/
structure Planes (g : Groups k p v S U) where
  w : S → Fin 2 → EuclideanSpace 𝕜 (Fin d)
  n : S → Matrix (Fin 2) (Fin 2) 𝕜
  t : S → Fin 2 → 𝕜
  c : S → ℝ
  ortho : ∀ J, Orthonormal 𝕜 (w J)
  va : ∀ J, v (g.a J) = ∑ l, n J l 0 • w J l
  vb : ∀ J, v (g.b J) = ∑ l, n J l 1 • w J l
  near : ∀ J, frobSq (n J * (n J)ᴴ - 1) ≤ 2 * (0.52 / k) ^ 2
  t_unit : ∀ J, ∑ l, ‖t J l‖ ^ 2 = 1
  c_nonneg : ∀ J, 0 ≤ c J
  c_le : ∀ J, c J ≤ 1
  hy : ∀ J l, inner 𝕜 (w J l) (v (g.y J)) = (c J : 𝕜) * t J l
  leak : ∀ J, (k - 2) * (1 - c J ^ 2) ≤ 1.01 * ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j +
      202 / k * ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j
  out : ∀ J, 11 / k * ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, pw p v i j ≤ ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, cost p v i j
  inside : ∀ J, quadTr k ((k : 𝕜) • (n J * (n J)ᴴ) + vecMulVec (t J) (star (t J))) ≤
      ∑ i ∈ g.blk J, ∑ j ∈ g.blk J, cost p v i j

lemma exists_planes (g : Groups k p v S U) (h : Ctx k m p v) : Nonempty g.Planes := by
  choose w n t c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 using fun J => h.data _ _ _ (g.elig J)
  exact ⟨⟨w, n, t, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

namespace Planes

variable {g : Groups k p v S U} (f : g.Planes)

/-- The unit vectors of the columns. -/
def col : Col S U → EuclideanSpace 𝕜 (Fin d)
  | Sum.inl (l, J) => f.w J l
  | Sum.inr j => v (g.u j)

lemma inner_a (J : S) (x : EuclideanSpace 𝕜 (Fin d)) (l : Fin 2) :
    inner 𝕜 (v (g.pl (Sum.inl (l, J)))) x = ((f.n J)ᴴ * (Matrix.of fun i _ => inner 𝕜 (f.w J i) x : Matrix (Fin 2) Unit 𝕜)) l () := by
  rw [Matrix.mul_apply]
  fin_cases l
  · change inner 𝕜 (v (g.a J)) x = _
    rw [f.va, sum_inner]
    exact sum_congr rfl fun i _ => by rw [inner_smul_left]; rfl
  · change inner 𝕜 (v (g.b J)) x = _
    rw [f.vb, sum_inner]
    exact sum_congr rfl fun i _ => by rw [inner_smul_left]; rfl

open scoped Matrix.Norms.Frobenius in
/-- The lines of a block see every vector as well as an orthonormal basis of the plane does. -/
lemma plane_le (h : Ctx k m p v) (J : S) (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ l, ‖(inner 𝕜 (f.w J l) x : 𝕜)‖ ^ 2 ≤
      1.0001 * ∑ l, ‖(inner 𝕜 (v (g.pl (Sum.inl (l, J)))) x : 𝕜)‖ ^ 2 := by
  set z : Matrix (Fin 2) Unit 𝕜 := Matrix.of fun i _ => inner 𝕜 (f.w J i) x
  have e : ∀ A : Matrix (Fin 2) Unit 𝕜, ∑ l, ‖A l ()‖ ^ 2 = ‖A‖ ^ 2 := fun A => by
    rw [← frobSq_eq]; simp [frobSq]
  have e1 : ∑ l, ‖(inner 𝕜 (v (g.pl (Sum.inl (l, J)))) x : 𝕜)‖ ^ 2 = ‖(f.n J)ᴴ * z‖ ^ 2 := by
    rw [← e]; exact sum_congr rfl fun l _ => by rw [f.inner_a]
  rw [e1, show ∑ l, ‖(inner 𝕜 (f.w J l) x : 𝕜)‖ ^ 2 = ‖z‖ ^ 2 from e z]
  have h1 : ‖(f.n J)ᴴ * z‖ ^ 2 = ‖z‖ ^ 2 + RCLike.re (zᴴ * ((f.n J * (f.n J)ᴴ - 1) * z)).trace := by
    rw [← re_trace_self, ← re_trace_self, ← map_add, ← Matrix.trace_add]
    congr 2
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, add_sub_cancel]
    simp only [Matrix.mul_assoc]
  have h2 : ‖f.n J * (f.n J)ᴴ - 1‖ ≤ 1 / 10 ^ 5 := by
    have h3 := f.near J
    rw [frobSq_eq] at h3
    refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
    have h4 : 0.52 / (k : ℝ) ≤ 1 / 10 ^ 6 := by
      rw [div_le_iff₀ h.scale.k_pos]
      have := h.scale.k_ge
      have : (10 : ℝ) ^ 6 ≤ k := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) this
      linarith
    have h5 : (0 : ℝ) ≤ 0.52 / k := div_nonneg (by norm_num) h.scale.k_pos.le
    calc 2 * (0.52 / (k : ℝ)) ^ 2 ≤ 2 * (1 / 10 ^ 6) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have h3 := (abs_le.1 (re_trace_le z ((f.n J * (f.n J)ᴴ - 1) * z))).1
  have h4 := frobenius_norm_mul (f.n J * (f.n J)ᴴ - 1) z
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))) (norm_nonneg z)
  rw [h1]
  have h6 : ‖z‖ * (1 / 10 ^ 5 * ‖z‖) = 1 / 10 ^ 5 * ‖z‖ ^ 2 := by ring
  norm_num at h5 h6 h3 ⊢
  nlinarith [sq_nonneg ‖z‖]

variable [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]

lemma trade (h : Ctx k m p v) (x : EuclideanSpace 𝕜 (Fin d)) (r : S ⊕ U) :
    ∑ c, (if grp c = r then 0 else ‖(inner 𝕜 (f.col c) x : 𝕜)‖ ^ 2) ≤
      1.0001 * ∑ c, (if grp c = r then 0 else ‖(inner 𝕜 (v (g.pl c)) x : 𝕜)‖ ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun J _ => ?_
    by_cases e : (Sum.inl J : S ⊕ U) = r
    · simp [grp, e]
    · simp only [grp, e, ite_false]
      exact f.plane_le h J x
  · refine le_mul_of_one_le_left (sum_nonneg fun j _ => ?_) (by norm_num)
    split_ifs <;> positivity

/-- (12) for all columns. -/
lemma gram_le (h : Ctx k m p v) : k * frobSq (gram 𝕜 f.col - 1) ≤ 11 / 10 ^ 100 * g.R m := by
  have h0 : frobSq (gram 𝕜 f.col - 1) =
      ∑ c, ∑ c', (if grp c = grp c' then 0 else ‖(inner 𝕜 (f.col c) (f.col c') : 𝕜)‖ ^ 2) := by
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
    rw [Matrix.sub_apply, gram_apply]
    match c, c' with
    | Sum.inl (l, J), Sum.inl (l', J') =>
      by_cases e : J = J'
      · subst e
        have := orthonormal_iff_ite.1 (f.ortho J) l l'
        simp [grp, col, this, Matrix.one_apply]
      · simp [grp, e]
    | Sum.inl (l, J), Sum.inr j => simp [grp]
    | Sum.inr j, Sum.inl (l, J) => simp [grp]
    | Sum.inr j, Sum.inr j' =>
      by_cases e : j = j'
      · subst e; simp [grp, col, inner_self_eq_norm_sq_to_K, h.min.unit]
      · simp [grp, e]
  have h1 : ∑ c, ∑ c', (if grp c = grp c' then 0 else ‖(inner 𝕜 (f.col c) (f.col c') : 𝕜)‖ ^ 2) ≤
      1.0001 * (1.0001 * ∑ c, ∑ c', (if grp c = grp c' then 0 else sq v (g.pl c) (g.pl c'))) := by
    rw [sum_comm]
    refine (sum_le_sum fun c' _ => f.trade h (f.col c') (grp c')).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    have := f.trade h (v (g.pl c)) (grp c)
    simp only [eq_comm (b := grp c)] at this
    simpa only [norm_inner_symm, sq] using this
  have h2 := g.pairs_le h
  have h3 := mul_le_mul_of_nonneg_left h1 h.scale.k_pos.le
  have h4 := g.R_pos h
  rw [h0]
  refine h3.trans ?_
  norm_num at h2 ⊢
  linarith

/-- The number of columns in excess of the dimension. -/
lemma excess (h : Ctx k m p v) : (Fintype.card (Col S U) : ℝ) - d ≤ frobSq (gram 𝕜 f.col - 1) := by
  let W : Matrix (Fin d) (Col S U) 𝕜 := fun i c => f.col c i
  have hW : gram 𝕜 f.col = Wᴴ * W := by
    ext c c'
    rw [gram_apply, Matrix.mul_apply, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_apply, RCLike.inner_apply, mul_comm]; rfl
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt h.min.m_lt
  have hone : ∀ c, ‖f.col c‖ = 1 := fun c => by
    match c with
    | Sum.inl (l, J) => exact (f.ortho J).1 l
    | Sum.inr j => exact h.min.unit _
  set n : ℝ := (Fintype.card (Col S U) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h1 : ∑ i, RCLike.re ((W * Wᴴ) i i) = n := by
    have : RCLike.re (W * Wᴴ).trace = n := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.trace_mul_comm, re_trace_self, ← frobSq_eq, frobSq, sum_comm]
      have : ∀ c, ∑ i, ‖W i c‖ ^ 2 = 1 := fun c => by
        rw [← EuclideanSpace.norm_sq_eq, hone, one_pow]
      simp [this, n]
    rw [← this, Matrix.trace, map_sum]; rfl
  have h2 : n ^ 2 ≤ d * frobSq (gram 𝕜 f.col) := by
    have e1 : frobSq (gram 𝕜 f.col) = frobSq (W * Wᴴ) := by
      open scoped Matrix.Norms.Frobenius in
      rw [hW, frobSq_eq, frobSq_eq, ← re_trace_self, ← re_trace_self, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => RCLike.re ((W * Wᴴ) i i))
    rw [h1, card_univ, Fintype.card_fin] at e2
    refine e2.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    rw [e1]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (single_le_sum (f := fun j => ‖(W * Wᴴ) i j‖ ^ 2) (fun j _ => by positivity) (mem_univ i))
    exact sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg _)]; exact RCLike.abs_re_le_norm _)
  have h3 : frobSq (gram 𝕜 f.col - 1) = frobSq (gram 𝕜 f.col) - n := by
    open scoped Matrix.Norms.Frobenius in
    have e1 := norm_add_sq (gram 𝕜 f.col - 1) (1 : Matrix (Col S U) (Col S U) 𝕜)
    have e2 : RCLike.re ((gram 𝕜 f.col - 1)ᴴ * (1 : Matrix (Col S U) (Col S U) 𝕜)).trace = 0 := by
      rw [Matrix.mul_one, conjTranspose_sub, conjTranspose_one, (isHermitian_gram 𝕜 f.col).eq, Matrix.trace_sub]
      have : (gram 𝕜 f.col).trace = (1 : Matrix (Col S U) (Col S U) 𝕜).trace := by
        refine sum_congr rfl fun c _ => ?_
        simp [inner_self_eq_norm_sq_to_K, hone]
      rw [this, sub_self, map_zero]
    have e3 : ‖(1 : Matrix (Col S U) (Col S U) 𝕜)‖ ^ 2 = n := by
      rw [← re_trace_self]; simp [n]
    rw [sub_add_cancel, e2, e3] at e1
    rw [frobSq_eq, frobSq_eq, e1]; ring
  rw [h3]
  by_cases hnd : n ≤ d
  · nlinarith
  · have : (d : ℝ) * (2 * n - d) ≤ d * frobSq (gram 𝕜 f.col) := by nlinarith [sq_nonneg (n - d)]
    have := le_of_mul_le_mul_left this hd
    linarith

end Planes

end Groups

end FrameUniform
