import FrameUniform.Contacts

/-!
# Part 10, second half: the missing dimensions (24) and (25)

All statements are about the coordinates outside the aligned ones. Remaining vectors enter with weights in `[0, 3]`.
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜]

lemma norm_mul_conj_eq {m n : Type} [Fintype m] [Fintype n] (B : Matrix m n 𝕜) : ‖B * Bᴴ‖ = ‖Bᴴ * B‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← re_trace_self, ← re_trace_self]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- The other coordinates of the remaining vectors. -/
def xr : Matrix ρ β 𝕜 := c.x.submatrix Sum.inr id

/-- The other coordinates of the extra vectors. -/
def yr : Matrix ρ S 𝕜 := c.y.submatrix Sum.inr id

/-- The squared inner product of the parts outside the aligned coordinates. -/
noncomputable def r (b b' : β) : ℝ := ‖((c.xr)ᴴ * c.xr) b b'‖ ^ 2

/-- The squared length of the part outside the aligned coordinates. -/
noncomputable def z (b : β) : ℝ := ∑ i, ‖c.x (Sum.inr i) b‖ ^ 2

/-- The part of a remaining vector in the planes of the blocks. -/
noncomputable def ps (b : β) : ℝ := ∑ i : Fin 2 × S, ‖c.x (Sum.inl (Sum.inl i)) b‖ ^ 2

variable {c}

lemma r_symm (b b' : β) : c.r b b' = c.r b' b := by
  have h1 : ((c.xr)ᴴ * c.xr) b b' = star (((c.xr)ᴴ * c.xr) b' b) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [r, r, h1, norm_star]

lemma sum_ps : ∑ b, c.ps b = c.Ps := sum_comm

namespace Valid

variable (h : c.Valid)
include h

lemma rest_eq (b : β) : c.rest b = c.z b + c.ps b := by
  have h1 := h.x_unit b
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  unfold rest z ps p; linarith

omit h in
lemma ps_nonneg (b : β) : 0 ≤ c.ps b := by unfold ps; positivity

omit h in
lemma z_nonneg (b : β) : 0 ≤ c.z b := by unfold z; positivity

lemma rest_nonneg (b : β) : 0 ≤ c.rest b := by rw [h.rest_eq]; exact add_nonneg (z_nonneg b) (ps_nonneg b)

lemma rest_le_one (b : β) : c.rest b ≤ 1 :=
  sub_le_self _ (sum_nonneg fun j _ => h.p_nonneg j b)

omit h in
lemma r_le (b b' : β) : c.r b b' ≤ c.z b * c.z b' := by
  have h1 := frobenius_norm_mul (c.xr.submatrix id fun _ : Unit => b)ᴴ (c.xr.submatrix id fun _ : Unit => b')
  rw [frobenius_norm_conjTranspose] at h1
  have h2 := (norm_apply_le_frobenius_norm _ () ()).trans h1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : ∀ b, ‖c.xr.submatrix id fun _ : Unit => b‖ ^ 2 = c.z b := fun b => by
    rw [← frobSq_eq]; simp [frobSq, xr, z]
  rw [mul_pow, h4, h4] at h3
  exact h3

/-- The operator outside the aligned coordinates is `k + 1 / 2` up to an error of norm at most `√Q`. -/
lemma comp_eq {n : Type} [Fintype n] (B : Matrix ρ n 𝕜) :
    |‖(c.xr)ᴴ * B‖ ^ 2 + ‖(c.yr)ᴴ * B‖ ^ 2 - (c.k + 1 / 2) * ‖B‖ ^ 2| ≤ √c.Q * ‖B * Bᴴ‖ := by
  set D : Matrix ρ ρ 𝕜 := (c.total - c.ref).submatrix Sum.inr Sum.inr with hD
  have h1 : c.xr * (c.xr)ᴴ + c.yr * (c.yr)ᴴ = (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜) • 1 + D := by
    have e1 : c.xr * (c.xr)ᴴ + c.yr * (c.yr)ᴴ = c.total.submatrix Sum.inr Sum.inr := by
      ext i j; simp [total, Matrix.mul_apply, xr, yr]
    have e2 : c.ref.submatrix Sum.inr Sum.inr = (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜) • (1 : Matrix ρ ρ 𝕜) := by
      ext i j
      by_cases hij : i = j <;> simp [ref, hij]
    rw [e1, hD, ← e2]; ext i j; simp
  have h2 : ‖(c.xr)ᴴ * B‖ ^ 2 + ‖(c.yr)ᴴ * B‖ ^ 2 - (c.k + 1 / 2) * ‖B‖ ^ 2 = RCLike.re (Bᴴ * (D * B)).trace := by
    have e1 : ((c.xr)ᴴ * B)ᴴ * ((c.xr)ᴴ * B) + ((c.yr)ᴴ * B)ᴴ * ((c.yr)ᴴ * B) =
        Bᴴ * ((c.xr * (c.xr)ᴴ + c.yr * (c.yr)ᴴ) * B) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have e2 := congrArg (fun M => RCLike.re (Matrix.trace M)) e1
    simp only [trace_add, map_add, re_trace_self] at e2
    rw [e2, h1, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, map_add, smul_eq_mul, RCLike.re_ofReal_mul, re_trace_self]
    ring
  have h3 : (Bᴴ * (D * B)).trace = ((Dᴴ)ᴴ * (B * Bᴴ)).trace := by
    rw [conjTranspose_conjTranspose, trace_mul_comm, Matrix.mul_assoc]
  have h4 := re_trace_le Dᴴ (B * Bᴴ)
  rw [frobenius_norm_conjTranspose, ← h3] at h4
  rw [h2]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine Real.le_sqrt_of_sq_le ?_
  rw [← frobSq_eq]
  exact (frobSq_submatrix_le _ Sum.inr_injective Sum.inr_injective).trans h.total_sub_le

/-- The extra vectors outside the aligned coordinates. -/
lemma xy_le : ‖(c.xr)ᴴ * c.yr‖ ^ 2 ≤ (c.k + 1 / 2) * c.Ystar + c.Q := by
  have h1 := (abs_le.1 (h.comp_eq c.yr)).2
  rw [norm_mul_conj_eq] at h1
  have h2 : ‖c.yr‖ ^ 2 ≤ c.Ystar := by
    rw [← frobSq_eq, frobSq, sum_comm, Ystar_eq]
    refine sum_le_sum fun J _ => ?_
    have h2 := h.y_unit J
    rw [Fintype.sum_sum_type, ← ownY_add_offY] at h2
    simp only [yr, submatrix_apply, id]
    linarith [sq_nonneg ‖c.offY J‖]
  have h3 := Real.sq_sqrt h.Q_nonneg
  have hk := h.k_pos
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (c.k : ℝ) + 1 / 2 by positivity)
  nlinarith [sq_nonneg (√c.Q - 2 * ‖(c.yr)ᴴ * c.yr‖), sq_nonneg ‖(c.yr)ᴴ * c.yr‖]

/-- (25) for remaining vectors with weights in `[0, 3]`. -/
lemma weighted {w : β → ℝ} (w0 : ∀ b, 0 ≤ w b) (w3 : ∀ b, w b ≤ 3) :
    (c.k + 1 / 2) * ∑ b, w b * c.z b - 3 * ((c.k + 1 / 2) * c.Ystar + c.Q) -
        √c.Q * √(3 * ∑ b, w b * ∑ b', c.r b b') ≤ ∑ b, w b * ∑ b', c.r b b' ∧
    ∑ b, w b * ∑ b', c.r b b' ≤ (c.k + 1 / 2) * ∑ b, w b * c.z b +
        √c.Q * √(3 * ∑ b, w b * ∑ b', c.r b b') := by
  classical
  set B : Matrix ρ β 𝕜 := c.xr * diagonal fun b => ((√(w b) : ℝ) : 𝕜) with hB
  have hn : ∀ b, ‖((√(w b) : ℝ) : 𝕜)‖ ^ 2 = w b := fun b => by
    rw [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (w0 b)]
  have h1 : ‖B‖ ^ 2 = ∑ b, w b * c.z b := by
    rw [← frobSq_eq, frobSq, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [z, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hB, mul_diagonal, norm_mul, mul_pow, hn, mul_comm]; rfl
  have h2 : ‖(c.xr)ᴴ * B‖ ^ 2 = ∑ b, w b * ∑ b', c.r b b' := by
    rw [← frobSq_eq, frobSq, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [hB, ← Matrix.mul_assoc, mul_diagonal, norm_mul, mul_pow, hn, mul_comm, r_symm]; rfl
  have h3 : ‖(c.yr)ᴴ * B‖ ^ 2 ≤ 3 * ((c.k + 1 / 2) * c.Ystar + c.Q) := by
    have e1 : ‖(c.yr)ᴴ * B‖ ^ 2 ≤ 3 * ‖(c.yr)ᴴ * c.xr‖ ^ 2 := by
      rw [← frobSq_eq, ← frobSq_eq, frobSq, frobSq, mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [hB, ← Matrix.mul_assoc, mul_diagonal, norm_mul, mul_pow, hn, mul_comm]
      exact mul_le_mul_of_nonneg_right (w3 b) (sq_nonneg _)
    have e2 : ‖(c.yr)ᴴ * c.xr‖ = ‖(c.xr)ᴴ * c.yr‖ := by
      rw [← frobenius_norm_conjTranspose]; simp
    rw [e2] at e1
    linarith [h.xy_le]
  have h4 : ‖B * Bᴴ‖ ≤ √(3 * ∑ b, w b * ∑ b', c.r b b') := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_mul_conj_eq, ← h2, ← frobSq_eq, ← frobSq_eq, frobSq, frobSq, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b' _ => ?_
    have e1 : (Bᴴ * B) b b' = star ((√(w b) : ℝ) : 𝕜) * ((c.xr)ᴴ * B) b b' := by
      conv_lhs => rw [hB, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc, diagonal_mul]
      rfl
    rw [e1, norm_mul, mul_pow, norm_star, hn]
    exact mul_le_mul_of_nonneg_right (w3 b) (sq_nonneg _)
  have h5 := abs_le.1 (h.comp_eq B)
  have h6 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg c.Q)
  rw [h1, h2] at h5
  constructor
  · linarith [h5.1]
  · linarith [h5.2, sq_nonneg ‖(c.yr)ᴴ * B‖]

/-- `√Q √(3 g)` is small against `g` and `Q`. -/
lemma sqrt_mul_le {g l : ℝ} (hg : 0 ≤ g) (hl : 0 < l) : √c.Q * √(3 * g) ≤ l * c.Q + g / l := by
  have h1 := Real.sq_sqrt h.Q_nonneg
  have h2 := Real.sq_sqrt (show 0 ≤ 3 * g by linarith)
  have h3 : 0 ≤ (l * √c.Q - √(3 * g) / 2) ^ 2 / l := by positivity
  have h4 : (l * √c.Q - √(3 * g) / 2) ^ 2 / l = l * √c.Q ^ 2 - √c.Q * √(3 * g) + √(3 * g) ^ 2 / 4 / l := by
    field_simp; ring
  rw [h4, h1, h2] at h3
  have h5 : 3 * g / 4 / l ≤ g / l := by gcongr; linarith
  linarith

/-- (25) with numbers, for weights with total at most `10 ^ 6 R`. -/
lemma weighted' (q : c.QuadBounds) {w : β → ℝ} (w0 : ∀ b, 0 ≤ w b) (w3 : ∀ b, w b ≤ 3)
    (hw : ∑ b, w b ≤ 10 ^ 6 * c.R) :
    c.k * ∑ b, w b * c.z b - 3 * (c.k * c.Ystar) - 1 / 10 ^ 60 * (c.k * c.R) ≤ ∑ b, w b * ∑ b', c.r b b' ∧
    ∑ b, w b * ∑ b', c.r b b' ≤ 3 * 10 ^ 6 * (c.k * c.R) := by
  obtain ⟨h1, h2⟩ := h.weighted w0 w3
  set g := ∑ b, w b * ∑ b', c.r b b' with hg
  set m := ∑ b, w b * c.z b with hm
  have g0 : 0 ≤ g := sum_nonneg fun b _ => mul_nonneg (w0 b) (sum_nonneg fun _ _ => sq_nonneg _)
  have m0 : 0 ≤ m := sum_nonneg fun b _ => mul_nonneg (w0 b) (z_nonneg b)
  have m1 : m ≤ 10 ^ 6 * c.R := by
    refine le_trans (sum_le_sum fun b _ => ?_) hw
    refine mul_le_of_le_one_right (w0 b) ?_
    linarith [h.rest_eq b, h.rest_le_one b, ps_nonneg (c := c) b]
  have h3 := h.sqrt_mul_le g0 (l := 2) (by norm_num)
  have h4 := h.sqrt_mul_le g0 (l := 10 ^ 70) (by positivity)
  generalize √c.Q * √(3 * g) = v at h1 h2 h3 h4
  have hk := h.k_pos
  have hR := h.R_pos
  have h5 := mul_le_mul_of_nonneg_right h.k_ge' hR.le
  have h6 := mul_le_mul_of_nonneg_left m1 hk.le
  have h7 := q.Q_le
  have h8 := h.Ystar_le_R
  have h9 := h.Ystar_nonneg
  have h10 : g ≤ 3 * 10 ^ 6 * (c.k * c.R) := by
    norm_num at h3 h5 h6 h7 m1 ⊢
    linarith
  refine ⟨?_, h10⟩
  norm_num at h4 h5 h6 h7 h10 ⊢
  linarith

lemma ell_large {w : β → ℝ} (h9 : Part9) {b : β} (hw : w b = ell (c.rest b)) : 0 ≤ w b ∧ w b ≤ 3 ∧
    c.z b ≤ Real.exp (-w b) := by
  refine ⟨hw ▸ h9.ell_nonneg _ (h.rest_nonneg b) (h.rest_le_one b), hw ▸ h9.ell_le _ (h.rest_nonneg b) (h.rest_le_one b), ?_⟩
  have h1 : c.z b ≤ c.rest b := by rw [h.rest_eq]; linarith [ps_nonneg (c := c) b]
  rcases (h.rest_nonneg b).eq_or_lt with h2 | h2
  · rw [← h2] at h1; exact h1.trans (Real.exp_pos _).le
  · refine h1.trans ?_
    rw [← Real.log_le_iff_le_exp h2, hw]
    linarith [h9.ell_log _ h2 (h.rest_le_one b)]

open Classical in
/-- The number of vectors with a large coordinate. -/
lemma card_large : ∑ b, (if c.Large b then (1 : ℝ) else 0) ≤ 4 * c.P := by
  rw [P, sum_comm, mul_sum]
  refine sum_le_sum fun b _ => ?_
  split_ifs with hb
  · obtain ⟨j, hj⟩ := hb
    have := single_le_sum (f := fun j => c.p j b) (fun j _ => h.p_nonneg j b) (mem_univ j)
    linarith
  · exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => h.p_nonneg j b)

/-- The inner products of two remaining vectors. -/
lemma pair_split (b b' : β) : (c.xᴴ * c.x) b b' = ((c.xr)ᴴ * c.xr) b b' + ((c.xa)ᴴ * c.xa) b b' := by
  simp [Matrix.mul_apply, xr, xa, Fintype.sum_sum_type]; ring

lemma pair_le_one (b b' : β) : ‖(c.xᴴ * c.x) b b'‖ ^ 2 ≤ 1 := by
  have h1 := frobenius_norm_mul (c.x.submatrix id fun _ : Unit => b)ᴴ (c.x.submatrix id fun _ : Unit => b')
  rw [frobenius_norm_conjTranspose] at h1
  have h2 := (norm_apply_le_frobenius_norm _ () ()).trans h1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : ∀ b, ‖c.x.submatrix id fun _ : Unit => b‖ ^ 2 = 1 := fun b => by
    rw [← frobSq_eq, ← h.x_unit b]; simp [frobSq]
  rw [mul_pow, h4, h4, one_mul] at h3
  exact h3

open Classical in
/-- (24). -/
lemma missing (h9 : Part9) (q : c.QuadBounds) :
    2 * (c.k * ∑ b, if c.Large b then c.rest b * ell (c.rest b) else 0) - 6 * (c.k * (c.Ps + c.Ystar)) -
      1 / 10 ^ 41 * (c.k * c.R) ≤ ∑ b, ∑ b', Real.negMulLog (‖(c.xᴴ * c.x) b b'‖ ^ 2) := by
  set w : β → ℝ := fun b => if c.Large b then ell (c.rest b) else 0 with hw
  set o : β → ℝ := fun b => if c.Large b then 1 else 0 with ho
  have hw' : ∀ b, 0 ≤ w b ∧ w b ≤ 3 * o b ∧ c.z b ≤ Real.exp (-w b) := fun b => by
    by_cases hb : c.Large b
    · have := h.ell_large h9 (w := w) (b := b) (by simp [hw, hb])
      simpa [ho, hb] using this
    · have : c.z b ≤ 1 := by linarith [h.rest_eq b, h.rest_le_one b, ps_nonneg (c := c) b]
      simpa [hw, ho, hb] using this
  have ho1 : ∀ b, 0 ≤ o b ∧ o b ≤ 1 := fun b => by simp only [ho]; split_ifs <;> norm_num
  have hoc : ∑ b, o b ≤ 3 * 10 ^ 5 * c.R := by
    have e1 : ∑ b, o b ≤ 4 * c.P := h.card_large
    have e2 := q.P_le
    have e3 := h.R_pos
    norm_num at e2 ⊢; linarith
  have hR := h.R_pos
  have hk := h.k_pos
  set t : β → β → ℝ := fun b b' => ‖(c.xᴴ * c.x) b b'‖ ^ 2 with ht
  set u : β → β → ℝ := fun b b' => ‖((c.xa)ᴴ * c.xa) b b'‖ ^ 2 with hu
  -- one pair
  have h1 : ∀ b b', (w b + w b') * c.r b b' - 6 * (10 ^ 52 * u b b' + (o b + o b') * c.r b b' / 10 ^ 50) ≤
      Real.negMulLog (t b b') := fun b b' => by
    have t0 : 0 ≤ t b b' := sq_nonneg _
    have t1 : t b b' ≤ 1 := h.pair_le_one b b'
    have r0 : 0 ≤ c.r b b' := sq_nonneg _
    have u0 : 0 ≤ u b b' := sq_nonneg _
    obtain ⟨a1, a2, a3⟩ := hw' b
    obtain ⟨b1, b2, b3⟩ := hw' b'
    by_cases hbb : c.Large b ∨ c.Large b'
    · have e1 : 1 ≤ o b + o b' := by
        rcases hbb with hb | hb
        · have : o b = 1 := by simp [ho, hb]
          linarith [(ho1 b').1]
        · have : o b' = 1 := by simp [ho, hb]
          linarith [(ho1 b).1]
      have e2 : c.r b b' ≤ Real.exp (-(w b + w b')) := by
        rw [neg_add, Real.exp_add]
        exact (r_le b b').trans (mul_le_mul a3 b3 (z_nonneg b') (Real.exp_pos _).le)
      have e3 := h9.transfer (w b + w b') 6 (c.r b b') (t b b') (by linarith)
        (by linarith [(ho1 b).2, (ho1 b').2]) (by norm_num) r0 e2 t0 t1
      have e4 : |t b b' - c.r b b'| ≤ 10 ^ 52 * u b b' + (o b + o b') * c.r b b' / 10 ^ 50 := by
        have f1 := abs_sq_sub_le (l := 10 ^ 51) (by positivity) (((c.xr)ᴴ * c.xr) b b') (((c.xa)ᴴ * c.xa) b b')
        rw [← h.pair_split] at f1
        change |t b b' - c.r b b'| ≤ 10 ^ 51 * u b b' + (t b b' + c.r b b') / (2 * 10 ^ 51) at f1
        have f2 := le_abs_self (t b b' - c.r b b')
        have f3 : c.r b b' ≤ (o b + o b') * c.r b b' := le_mul_of_one_le_left r0 e1
        norm_num at f1 ⊢
        linarith
      linarith
    · push Not at hbb
      have e1 : w b = 0 := by simp [hw, hbb.1]
      have e2 : w b' = 0 := by simp [hw, hbb.2]
      have e3 : o b = 0 := by simp [ho, hbb.1]
      have e4 : o b' = 0 := by simp [ho, hbb.2]
      rw [e1, e2, e3, e4]
      have := Real.negMulLog_nonneg t0 t1
      have : 0 ≤ 10 ^ 52 * u b b' := by positivity
      linarith
  have h2 := sum_le_sum fun b (_ : b ∈ univ) => sum_le_sum fun b' (_ : b' ∈ univ) => h1 b b'
  -- symmetric double sums
  have hs : ∀ v : β → ℝ, ∑ b, ∑ b', (v b + v b') * c.r b b' = 2 * ∑ b, v b * ∑ b', c.r b b' := fun v => by
    simp only [add_mul, sum_add_distrib, mul_sum, two_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by rw [r_symm]
  have h3 : ∑ b, ∑ b', ((w b + w b') * c.r b b' - 6 * (10 ^ 52 * u b b' + (o b + o b') * c.r b b' / 10 ^ 50)) =
      2 * ∑ b, w b * ∑ b', c.r b b' - 6 * (10 ^ 52 * ∑ b, ∑ b', u b b' +
        2 * (∑ b, o b * ∑ b', c.r b b') / 10 ^ 50) := by
    rw [← hs w, ← hs o]
    simp only [mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  rw [h3] at h2
  have h4 : ∑ b, ∑ b', u b b' = ‖(c.xa)ᴴ * c.xa‖ ^ 2 := (frobSq_eq _)
  have h5 := h.X_le q
  rw [← h4] at h5
  have h6 := (h.weighted' q (w := o) (fun b => (ho1 b).1) (fun b => by linarith [(ho1 b).2]) (by
    norm_num at hoc ⊢; linarith)).2
  have h7 := (h.weighted' q (w := w) (fun b => (hw' b).1) (fun b => by linarith [(hw' b).2.1, (ho1 b).2]) (by
    have := sum_le_sum fun b (_ : b ∈ univ) => (hw' b).2.1
    rw [← mul_sum] at this
    norm_num at hoc ⊢; linarith)).1
  have h8 : (∑ b, if c.Large b then c.rest b * ell (c.rest b) else 0) - 3 * c.Ps ≤ ∑ b, w b * c.z b := by
    rw [← sum_ps, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    have e0 := ps_nonneg (c := c) b
    by_cases hb : c.Large b
    · have e1 : w b = ell (c.rest b) := by simp [hw, hb]
      have e2 := (hw' b).2.1
      have e3 := (ho1 b).2
      rw [ite_eq_left hb, ← e1]
      have e4 := h.rest_eq b
      rw [e4]
      nlinarith
    · have e1 : w b = 0 := by simp [hw, hb]
      rw [ite_eq_right hb, e1]; linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hk.le
  have h10 : 0 ≤ c.k * c.R := by positivity
  norm_num at h2 h5 h6 h7 h9 ⊢
  linarith

end Valid

end Cfg

end FrameUniform
