import FrameUniform.Rows
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part 11, second half: a remaining vector and two unselected lines that form a block
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type} [RCLike 𝕜]

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] {c : Cfg 𝕜 S U ρ β}

namespace Valid

variable (h : c.Valid)
include h

omit h in
/-- A sum of products against two sums of squares. -/
lemma norm_sum_mul_le {ι : Type} (s : Finset ι) (f g : ι → 𝕜) :
    ‖∑ i ∈ s, f i * star (g i)‖ ≤ 1 / 2 * (∑ i ∈ s, ‖f i‖ ^ 2 + ∑ i ∈ s, ‖g i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

/-- The inner product of two lines, from the entry of the frame operator. -/
lemma pair_contact (q : c.QuadBounds) {b : β} {i j : U} (hij : i ≠ j) (hi : |c.p i b - 1 / 2| ≤ 1 / 10 ^ 12)
    (hj : |c.p j b - 1 / 2| ≤ 1 / 10 ^ 12) (ai : c.axis i ≤ 1 / 10 ^ 24) (aj : c.axis j ≤ 1 / 10 ^ 24) :
    0.49 ≤ c.k * ‖(c.H * c.H) (Sum.inr i) (Sum.inr j)‖ ∧ c.k * ‖(c.H * c.H) (Sum.inr i) (Sum.inr j)‖ ≤ 0.51 := by
  classical
  have si := (h.line_facts q hi ai).2.1
  have sj := (h.line_facts q hj aj).2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.axis_terms q i
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.axis_terms q j
  unfold axis at ai aj
  have hk := h.k_pos
  -- the entry of the frame operator
  have w1 : ‖c.A (Sum.inr i) (Sum.inr j)‖ ≤ 1 / 10 ^ 12 := by
    have e1 := single_le_sum (f := fun l => ‖(c.total - c.ref) (Sum.inl (Sum.inr i)) l‖ ^ 2)
      (fun _ _ => by positivity) (mem_univ (Sum.inl (Sum.inr j)))
    have e2 : (c.total - c.ref) (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = c.A (Sum.inr i) (Sum.inr j) := by
      rw [Matrix.sub_apply]; simp [ref, hij, A]
    simp only [e2] at e1
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    norm_num only at ai e1 ⊢; linarith
  -- the part from the alignment
  set F : Matrix (Col S U) (Col S U) 𝕜 := fromBlocks (blockDiagonal fun J => (c.k : 𝕜) • (c.M J - 1)) 0 0
    (diagonal fun j => (c.n j : 𝕜) - c.k) with hF
  have w2 : ‖(c.Z * F * c.Z) (Sum.inr i) (Sum.inr j)‖ ≤ 1 / 10 ^ 24 := by
    have e1 : (c.Z * F * c.Z) (Sum.inr i) (Sum.inr j) = ((c.lineZ i)ᴴ * (F * c.lineZ j)) () () := by
      rw [lineZ, lineZ, conjTranspose_submatrix, h.Z_herm, Matrix.mul_assoc]
      simp [Matrix.mul_apply]
    have e2 := (norm_apply_le_frobenius_norm ((c.lineZ i)ᴴ * (F * c.lineZ j)) () ()).trans (frobenius_norm_mul _ _)
    rw [frobenius_norm_conjTranspose] at e2
    have e3 := h.core_rest (c.lineZ j)
    rw [← hF] at e3
    have e4 := mul_le_mul_of_nonneg_left e3 (norm_nonneg (c.lineZ i))
    have e5 : 3 * 10 ^ 4 * √c.k * (‖c.lineZ i‖ * ‖c.lineZ j‖) ≤ c.k * (‖c.lineZ i‖ * ‖c.lineZ j‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := h.s_le
      have := h.s_pos
      norm_num only at *; linarith
    have e6 : c.k * (‖c.lineZ i‖ * ‖c.lineZ j‖) ≤ 1 / 2 * (c.k * ‖c.lineZ i‖ ^ 2 + c.k * ‖c.lineZ j‖ ^ 2) := by
      nlinarith [mul_nonneg hk.le (sq_nonneg (‖c.lineZ i‖ - ‖c.lineZ j‖))]
    rw [e1]
    norm_num only at ai aj ⊢; linarith
  have w3 : (c.H * c.core * c.H) (Sum.inr i) (Sum.inr j) =
      c.k * (c.H * c.H) (Sum.inr i) (Sum.inr j) + (c.Z * F * c.Z) (Sum.inr i) (Sum.inr j) := by
    have e1 : c.H * c.core * c.H = (c.k : 𝕜) • (c.H * c.H) + (F + c.Z * F + F * c.Z + c.Z * F * c.Z) := by
      have : c.H = 1 + c.Z := by rw [Z]; abel
      rw [core_eq, ← hF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      congr 1
      rw [this]; noncomm_ring
    have e2 : F (Sum.inr i) (Sum.inr j) = 0 := by simp [hF, hij]
    have nj := (h.line_facts q hj (by unfold axis; exact aj)).1
    have ni := (h.line_facts q hi (by unfold axis; exact ai)).1
    have e3 : (c.Z * F) (Sum.inr i) (Sum.inr j) = 0 := by
      simp [hF, Matrix.mul_apply, diagonal_apply, nj]
    have e4 : (F * c.Z) (Sum.inr i) (Sum.inr j) = 0 := by
      simp [hF, Matrix.mul_apply, diagonal_apply, ni]
    rw [e1]
    simp only [Matrix.add_apply _ _ (Sum.inr i), Matrix.smul_apply _ _ (Sum.inr i), e2, e3, e4, smul_eq_mul]; ring
  -- the remaining vectors and the extra vectors
  set f : β → 𝕜 := fun b => c.x (Sum.inl (Sum.inr i)) b
  set g : β → 𝕜 := fun b => c.x (Sum.inl (Sum.inr j)) b
  have w4 : (c.xa * c.xaᴴ) (Sum.inr i) (Sum.inr j) = f b * star (g b) + ∑ b' ∈ univ.erase b, f b' * star (g b') := by
    rw [add_sum_erase univ (fun b' => f b' * star (g b')) (mem_univ b)]; rfl
  have w5 : ‖∑ b' ∈ univ.erase b, f b' * star (g b')‖ ≤ 1 / 10 ^ 19 := by
    refine (norm_sum_mul_le _ f g).trans ?_
    have e1 : ∑ b' ∈ univ.erase b, ‖f b'‖ ^ 2 = ∑ b' ∈ univ.erase b, c.p i b' := rfl
    have e2 : ∑ b' ∈ univ.erase b, ‖g b'‖ ^ 2 = ∑ b' ∈ univ.erase b, c.p j b' := rfl
    rw [e1, e2]; linarith
  have w6 : ‖(c.ya * c.yaᴴ) (Sum.inr i) (Sum.inr j)‖ ≤ 1 / 10 ^ 24 := by
    refine (norm_sum_mul_le univ (fun J => c.y (Sum.inl (Sum.inr i)) J) fun J => c.y (Sum.inl (Sum.inr j)) J).trans ?_
    linarith
  have w7 : |‖f b * star (g b)‖ - 1 / 2| ≤ 1 / 10 ^ 11 := by
    have e1 : ‖f b * star (g b)‖ ^ 2 = c.p i b * c.p j b := by rw [norm_mul, norm_star, mul_pow]; rfl
    have e2 := norm_nonneg (f b * star (g b))
    have e3 := abs_le.1 hi
    have e4 := abs_le.1 hj
    norm_num only at e3 e4
    have e5 : |‖f b * star (g b)‖ ^ 2 - 1 / 4| ≤ 1 / 10 ^ 11 / 2 := by
      rw [e1, abs_le]; norm_num; constructor <;> nlinarith [e3.1, e3.2, e4.1, e4.2]
    have e6 : ‖f b * star (g b)‖ ^ 2 - 1 / 4 = (‖f b * star (g b)‖ - 1 / 2) * (‖f b * star (g b)‖ + 1 / 2) := by ring
    rw [e6, abs_mul, abs_of_pos (show 0 < ‖f b * star (g b)‖ + 1 / 2 by linarith)] at e5
    nlinarith [abs_nonneg (‖f b * star (g b)‖ - 1 / 2)]
  have w8 : (c.k : 𝕜) * (c.H * c.H) (Sum.inr i) (Sum.inr j) = -(f b * star (g b)) + (c.A (Sum.inr i) (Sum.inr j) -
      (c.Z * F * c.Z) (Sum.inr i) (Sum.inr j) - (∑ b' ∈ univ.erase b, f b' * star (g b')) -
      (c.ya * c.yaᴴ) (Sum.inr i) (Sum.inr j)) := by
    have e1 : c.A (Sum.inr i) (Sum.inr j) = (c.H * c.core * c.H) (Sum.inr i) (Sum.inr j) +
        (c.xa * c.xaᴴ) (Sum.inr i) (Sum.inr j) + (c.ya * c.yaᴴ) (Sum.inr i) (Sum.inr j) := by rw [A_eq]; rfl
    rw [e1, w3, w4]; ring
  have w9 : c.k * ‖(c.H * c.H) (Sum.inr i) (Sum.inr j)‖ = ‖(c.k : 𝕜) * (c.H * c.H) (Sum.inr i) (Sum.inr j)‖ := by
    rw [norm_mul, RCLike.norm_natCast]
  rw [w9, w8]
  set E := c.A (Sum.inr i) (Sum.inr j) - (c.Z * F * c.Z) (Sum.inr i) (Sum.inr j) -
    (∑ b' ∈ univ.erase b, f b' * star (g b')) - (c.ya * c.yaᴴ) (Sum.inr i) (Sum.inr j) with hE
  have w10 : ‖E‖ ≤ 1 / 10 ^ 11 := by
    refine (norm_sub_le _ _).trans ?_
    have e1 := norm_sub_le (c.A (Sum.inr i) (Sum.inr j) - (c.Z * F * c.Z) (Sum.inr i) (Sum.inr j))
      (∑ b' ∈ univ.erase b, f b' * star (g b'))
    have e2 := norm_sub_le (c.A (Sum.inr i) (Sum.inr j)) ((c.Z * F * c.Z) (Sum.inr i) (Sum.inr j))
    norm_num only at w1 w2 w5 w6 ⊢; linarith
  have w11 := norm_add_le (-(f b * star (g b))) E
  have w12 : ‖f b * star (g b)‖ - ‖E‖ ≤ ‖-(f b * star (g b)) + E‖ := by
    have := norm_sub_norm_le (-(f b * star (g b))) (-E)
    rw [norm_neg, norm_neg, sub_neg_eq_add] at this
    exact this
  rw [norm_neg] at w11
  have w13 := abs_le.1 w7
  norm_num only at w10 w13 ⊢
  constructor <;> linarith [w13.1, w13.2]

/-- Part 11. -/
theorem missed (q : c.QuadBounds) (t : c.EntropyBounds) : c.Missed := by
  classical
  obtain ⟨b, hb, hg, hd, ha⟩ := h.exists_row q t
  have r0 := h.rest_nonneg b
  have r1 := h.rest_le_one b
  have p0 := fun j => h.p_nonneg j b
  have rs : c.rest b = 1 - ∑ j, c.p j b := rfl
  have t0 : 0 ≤ ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 := sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (p0 j) (sub_nonneg.2 (h.p_le_one j b))) (sq_nonneg _)
  have h1 := t.gap_large b hb
  have h2 : 1 / 4 < 1 - c.rest b := by
    obtain ⟨j, hj⟩ := hb
    have := single_le_sum (f := fun j => c.p j b) (fun j _ => p0 j) (mem_univ j)
    linarith
  have h3 : c.rest b / 4 ≤ 2 * Real.log 2 * (c.rest b * (1 - c.rest b)) := by
    have e1 := Real.log_two_gt_d9
    have e2 : 1 ≤ 2 * Real.log 2 := by linarith
    have e3 : c.rest b / 4 ≤ c.rest b * (1 - c.rest b) := by nlinarith
    nlinarith
  have hdj : ∀ j, |c.con j b - c.p j b| ≤ 1 / 10 ^ 30 := fun j =>
    (single_le_sum (f := fun j => |c.con j b - c.p j b|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans hd
  obtain ⟨i, j, hij, hi, hj, hs⟩ := row_pair (p := fun j => c.p j b) (δ := 6 / 10 ^ 30) (by positivity) (by norm_num) p0
    (by linarith) (by norm_num only at hg ⊢; linarith) (fun j => by
      have e1 := (abs_le.1 (hdj j)).1
      have e2 := h.sep j b
      norm_num only at e1 e2 ⊢; linarith) (by norm_num only at hg ⊢; linarith)
  have ai := ha i hi
  have aj := ha j hj
  obtain ⟨ni, -, ci⟩ := h.line_facts q hi ai
  obtain ⟨nj, -, cj⟩ := h.line_facts q hj aj
  obtain ⟨k1, k2⟩ := h.pair_contact q hij hi hj ai aj
  have ye : ∀ j, c.axis j ≤ 1 / 10 ^ 24 → ∀ J, ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2 ≤ 1 / 10 ^ 18 := fun j hj J => by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.axis_terms q j
    have e1 := single_le_sum (f := fun J => ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2) (fun _ _ => by positivity) (mem_univ J)
    unfold axis at hj
    norm_num only at hj e1 ⊢; linarith
  have di := abs_le.1 (hdj i)
  have dj := abs_le.1 (hdj j)
  have hi' := abs_le.1 hi
  have hj' := abs_le.1 hj
  refine ⟨b, i, j, hij, ni, nj, k1, k2, ?_, ?_, ?_, fun b' hb' => ⟨ci b' hb', cj b' hb'⟩, fun J => ⟨ye i ai J, ye j aj J⟩⟩
  · rw [abs_le]; norm_num only at di hi' ⊢; constructor <;> linarith [di.1, di.2, hi'.1, hi'.2]
  · rw [abs_le]; norm_num only at dj hj' ⊢; constructor <;> linarith [dj.1, dj.2, hj'.1, hj'.2]
  · norm_num only at di dj hs ⊢; linarith [di.1, dj.1]

end Valid

end Cfg

/-- Part 11. -/
theorem part11 : Part11 𝕜 := fun _ _ _ _ _ h q t => h.missed q t

end FrameUniform
