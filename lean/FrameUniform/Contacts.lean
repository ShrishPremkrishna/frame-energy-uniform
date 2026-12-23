import FrameUniform.Quadratic

/-!
# Part 10, first half: the contacts with the unselected lines (22), and the aligned part of the operator (23)
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜]

/-- The two contacts of `x + z` and `x` differ by little. The number `l` balances the two terms. -/
lemma abs_sq_sub_le {l : ℝ} (hl : 0 < l) (x z : 𝕜) :
    |‖x + z‖ ^ 2 - ‖x‖ ^ 2| ≤ l * ‖z‖ ^ 2 + (‖x + z‖ ^ 2 + ‖x‖ ^ 2) / (2 * l) := by
  have h1 : |‖x + z‖ - ‖x‖| ≤ ‖z‖ := by simpa using abs_norm_sub_norm_le (x + z) x
  have h2 : ‖x + z‖ ^ 2 - ‖x‖ ^ 2 = (‖x + z‖ - ‖x‖) * (‖x + z‖ + ‖x‖) := by ring
  have h3 : 0 ≤ ‖x + z‖ + ‖x‖ := by positivity
  rw [h2, abs_mul, abs_of_nonneg h3]
  refine (mul_le_mul_of_nonneg_right h1 h3).trans ?_
  have h4 : 0 ≤ (l * ‖z‖ - (‖x + z‖ + ‖x‖) / 2) ^ 2 / l := by positivity
  have h5 : (l * ‖z‖ - (‖x + z‖ + ‖x‖) / 2) ^ 2 / l =
      l * ‖z‖ ^ 2 - ‖z‖ * (‖x + z‖ + ‖x‖) + ((‖x + z‖ + ‖x‖) / 2) ^ 2 / l := by field_simp; ring
  have h6 : ((‖x + z‖ + ‖x‖) / 2) ^ 2 / l ≤ (‖x + z‖ ^ 2 + ‖x‖ ^ 2) / (2 * l) := by
    rw [div_le_div_iff₀ hl (by positivity)]
    nlinarith [mul_nonneg hl.le (sq_nonneg (‖x + z‖ - ‖x‖))]
  linarith

/-- Entropy against the polynomial, one contact at a time. -/
lemma Part9.entropy_ge (h9 : Part9) {r t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    r * ell r - 3 * |t - r| ≤ Real.negMulLog t := by
  have h2 : r ≤ Real.exp (-ell r) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [← Real.log_le_iff_le_exp h]; linarith [h9.ell_log r h h1]
  have := h9.transfer (ell r) 3 r t (h9.ell_nonneg r h0 h1) (h9.ell_le r h0 h1) (by norm_num) h0 h2 t0 t1
  linarith

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] {c : Cfg 𝕜 S U ρ β}

lemma norm_xa_sq : ‖c.xa‖ ^ 2 = c.P + c.Ps := by
  rw [← frobSq_eq, frobSq, Fintype.sum_sum_type, add_comm]; rfl

namespace Valid

variable (h : c.Valid)
include h

lemma p_nonneg (j : U) (b : β) : 0 ≤ c.p j b := sq_nonneg _

lemma p_le_one (j : U) (b : β) : c.p j b ≤ 1 := h.x_le _ b

lemma con_nonneg (j : U) (b : β) : 0 ≤ c.con j b := sq_nonneg _

lemma con_le_one (j : U) (b : β) : c.con j b ≤ 1 := (h.sep j b).trans (by norm_num)

/-- The first bound in (22). -/
lemma con_near (q : c.QuadBounds) : ∑ j, ∑ b, |c.con j b - c.p j b| ≤ 1 / 10 ^ 45 * c.R := by
  have h1 : ∑ j, ∑ b, |c.con j b - c.p j b| ≤ 10 ^ 50 * ∑ j, ∑ b, ‖(c.Z * c.xa) (Sum.inr j) b‖ ^ 2 +
      (∑ j, ∑ b, c.con j b + c.P) / (2 * 10 ^ 50) := by
    simp only [P, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
    have h2 : (c.H * c.xa) (Sum.inr j) b = c.x (Sum.inl (Sum.inr j)) b + (c.Z * c.xa) (Sum.inr j) b := by
      have : c.H = 1 + c.Z := by rw [Z]; abel
      rw [this, Matrix.add_mul, Matrix.one_mul]; rfl
    rw [con, h2]; exact abs_sq_sub_le (by positivity) _ _
  have h2 : ∑ j, ∑ b, ‖(c.Z * c.xa) (Sum.inr j) b‖ ^ 2 ≤ c.Θ := by
    rw [Θ, frobSq, Fintype.sum_sum_type]; exact le_add_of_nonneg_left (by positivity)
  have h3 := q.Θ_le
  have h4 := q.P_le
  have h5 := h.con_sum
  have h6 := h.R_pos
  norm_num at h1 h3 h4 h5 ⊢
  linarith

/-- The second bound in (22). -/
lemma line_entropy (h9 : Part9) (q : c.QuadBounds) :
    c.k * (∑ j, ∑ b, c.p j b * ell (c.p j b) - 1 / 10 ^ 44 * c.R) ≤
      ∑ j, ∑ b, c.n j * Real.negMulLog (c.con j b) := by
  have h1 : ∑ j, ∑ b, c.p j b * ell (c.p j b) - 3 * ∑ j, ∑ b, |c.con j b - c.p j b| ≤
      ∑ j, ∑ b, Real.negMulLog (c.con j b) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun j _ => sum_le_sum fun b _ =>
      h9.entropy_ge (h.p_nonneg j b) (h.p_le_one j b) (h.con_nonneg j b) (h.con_le_one j b)
  have h2 : (c.k - 3 * 10 ^ 4 * √c.k) * ∑ j, ∑ b, Real.negMulLog (c.con j b) ≤
      ∑ j, ∑ b, c.n j * Real.negMulLog (c.con j b) := by
    simp only [mul_sum]
    exact sum_le_sum fun j _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h.n_lower j)
      (Real.negMulLog_nonneg (h.con_nonneg j b) (h.con_le_one j b))
  have h3 : ∑ j, ∑ b, c.p j b * ell (c.p j b) ≤ 3 * c.P := by
    simp only [P, mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
    nlinarith [h9.ell_le _ (h.p_nonneg j b) (h.p_le_one j b), h.p_nonneg j b]
  have h4 := h.con_near q
  have h5 := q.P_le
  have hs := h.s_le
  have h6 : 0 ≤ (c.k : ℝ) - 3 * 10 ^ 4 * √c.k := by
    have := h.s_pos
    norm_num at hs ⊢; linarith
  refine le_trans ?_ h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 h6)
  set E := ∑ j, ∑ b, c.p j b * ell (c.p j b)
  have h7 : √c.k * E ≤ √c.k * (10 ^ 6 * c.R) := by
    refine mul_le_mul_of_nonneg_left ?_ h.s_pos.le
    have := h.R_pos
    norm_num at h5 ⊢; linarith
  have h8 := mul_le_mul_of_nonneg_right hs h.R_pos.le
  have h9 := mul_le_mul_of_nonneg_left h4 h.k_pos.le
  have h10 : 0 ≤ √c.k * ∑ j, ∑ b, |c.con j b - c.p j b| := by have := h.s_pos; positivity
  have h11 : 0 ≤ c.k * c.R := mul_nonneg h.k_pos.le h.R_pos.le
  norm_num at h7 h8 h9 ⊢
  linarith

lemma sub_refA_sq : ‖c.A - c.refA‖ ^ 2 ≤ c.Q := by
  rw [← frobSq_eq]; exact c.sub_refA.trans h.total_sub_le

/-- (23). -/
lemma X_le (q : c.QuadBounds) : ‖(c.xa)ᴴ * c.xa‖ ^ 2 ≤ 1 / 10 ^ 94 * (c.k * c.R) := by
  set X := (c.xa)ᴴ * c.xa with hX
  have hXX : ‖c.xa * (c.xa)ᴴ‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← re_trace_self, ← re_trace_self, hX]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hXX' : ‖c.xa * (c.xa)ᴴ‖ = ‖X‖ := by
    rwa [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at hXX
  have h1 := h.xa_le c.xa
  have h2 := h.core_ge (c.H * c.xa)
  have h3 := h.refA_le c.xa
  -- a small operator against `X`
  have hs : ∀ F : Matrix (Col S U) (Col S U) 𝕜, |RCLike.re ((c.xa)ᴴ * (F * c.xa)).trace| ≤ ‖F‖ * ‖X‖ := fun F => by
    have e1 : ((c.xa)ᴴ * (F * c.xa)).trace = ((Fᴴ)ᴴ * (c.xa * (c.xa)ᴴ)).trace := by
      rw [conjTranspose_conjTranspose, trace_mul_comm, Matrix.mul_assoc]
    have := re_trace_le Fᴴ (c.xa * (c.xa)ᴴ)
    rwa [frobenius_norm_conjTranspose, hXX', ← e1] at this
  have h4 := (abs_le.1 (hs (c.A - c.refA))).2
  have h5 := (abs_le.1 (hs c.Z)).1
  have h6 : RCLike.re ((c.xa)ᴴ * (c.A * c.xa)).trace = RCLike.re ((c.xa)ᴴ * (c.refA * c.xa)).trace +
      RCLike.re ((c.xa)ᴴ * ((c.A - c.refA) * c.xa)).trace := by
    rw [← map_add, ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul]; congr 4; abel
  have h7 : ‖c.H * c.xa‖ ^ 2 = ‖c.xa‖ ^ 2 + 2 * RCLike.re ((c.xa)ᴴ * (c.Z * c.xa)).trace + ‖c.Z * c.xa‖ ^ 2 := by
    rw [← norm_add_sq]
    have : c.H = 1 + c.Z := by rw [Z]; abel
    conv_lhs => rw [this, Matrix.add_mul, Matrix.one_mul]
  have hk := h.k_pos
  have hsp := h.s_pos
  have hR := h.R_pos
  have hsk := h.s_le
  have h8 : 0 ≤ (c.k : ℝ) - 3 * 10 ^ 4 * √c.k := by norm_num at hsk ⊢; linarith
  have h9 : (c.k - 3 * 10 ^ 4 * √c.k) * (‖c.xa‖ ^ 2 - 2 * (‖c.Z‖ * ‖X‖)) ≤
      (c.k - 3 * 10 ^ 4 * √c.k) * ‖c.H * c.xa‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ h8
    rw [h7]; nlinarith [sq_nonneg ‖c.Z * c.xa‖]
  have h10 : 0 ≤ ‖c.Z‖ * ‖X‖ := by positivity
  have h11 : ‖X‖ ^ 2 ≤ (2 + 3 * 10 ^ 4 * √c.k) * ‖c.xa‖ ^ 2 + ‖c.A - c.refA‖ * ‖X‖ + 2 * (c.k * (‖c.Z‖ * ‖X‖)) := by
    have := mul_nonneg hsp.le h10
    linarith
  have h12 : ‖X‖ ^ 2 ≤ 4 * ((2 + 3 * 10 ^ 4 * √c.k) * ‖c.xa‖ ^ 2) + 4 * ‖c.A - c.refA‖ ^ 2 +
      16 * (c.k * (c.k * ‖c.Z‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖X‖ - 2 * ‖c.A - c.refA‖), sq_nonneg (‖X‖ - 4 * (c.k * ‖c.Z‖)), sq_nonneg ‖X‖]
  have h13 : ‖c.xa‖ ^ 2 ≤ 10 ^ 5 * c.R := by
    have e1 := q.P_le
    have e2 := q.Ps_le
    have e3 := h.L_le
    have e4 := h.Ystar_nonneg
    rw [norm_xa_sq]; norm_num at e1 e2 ⊢; linarith
  have h14 := h.sub_refA_sq.trans q.Q_le
  have h15 := mul_le_mul_of_nonneg_left h.Z_sq hk.le
  have h16 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ 2 + 3 * 10 ^ 4 * √(c.k : ℝ) by positivity)
  have h17 := mul_le_mul_of_nonneg_right hsk hR.le
  have h18 := mul_le_mul_of_nonneg_right h.k_ge' hR.le
  have h19 : 0 ≤ c.k * c.R := by positivity
  norm_num at h12 h14 h15 h16 h17 h18 ⊢
  linarith

end Valid

end Cfg

end FrameUniform
