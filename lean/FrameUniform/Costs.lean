import FrameUniform.Frobenius
import FrameUniform.Interface

/-!
# Costs of pairs, lines, and the total cost

Elementary facts about unit vectors at a scale `Scale k p`, used to select the groups of lines.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-- All that Part 6 may assume about the original vectors. -/
structure Ctx (k m : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop where
  scale : Scale k p
  min : Minimizer k d m p v
  row : RowFacts k p v
  sep : Separated p v
  data : ∀ a b y, Eligible k v a b y → BlockData k p v a b y
  apart : ∀ a b y a' b' y', Eligible k v a b y → Eligible k v a' b' y' →
      block v a b y = block v a' b' y' ∨ Disjoint (block v a b y) (block v a' b' y')

/-- The power of the inner product. -/
noncomputable def pw (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (i j : Fin N) : ℝ :=
  ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p

namespace Scale

variable {k : ℕ} {p : ℝ} (h : Scale k p)
include h

lemma sqrt_pos : 0 < √(k : ℝ) := lt_of_lt_of_le (by positivity) h.sqrt_ge

lemma k_pos : (0 : ℝ) < k := Real.sqrt_pos.1 h.sqrt_pos

lemma k_eq : (k : ℝ) = √k * √k := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm

lemma sqrt_le : 10 ^ 200 * √(k : ℝ) ≤ k := by
  conv_rhs => rw [h.k_eq]
  exact mul_le_mul_of_nonneg_right h.sqrt_ge h.sqrt_pos.le

lemma sqrt_ge' : (10 : ℝ) ^ 100 ≤ √k := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h.sqrt_ge

lemma sqrt_le' : 10 ^ 100 * √(k : ℝ) ≤ k := by
  conv_rhs => rw [h.k_eq]
  exact mul_le_mul_of_nonneg_right h.sqrt_ge' h.sqrt_pos.le

lemma k_ge : (10 : ℝ) ^ 100 ≤ k := by
  have h1 := h.sqrt_le'
  have h2 : (1 : ℝ) ≤ √k := le_trans (by norm_num) h.sqrt_ge'
  nlinarith

lemma one_sub : 1 - p / 2 = k * (1 - p / 2) / k := by field_simp [h.k_pos.ne']

lemma one_sub_pos : 0 < 1 - p / 2 := by linarith [h.crossing.2.1]

end Scale

section unit

variable {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)}

lemma sq_symm (i j : Fin N) : sq v i j = sq v j i := by unfold sq; rw [norm_inner_symm]

lemma pw_symm (i j : Fin N) : pw p v i j = pw p v j i := by unfold pw; rw [norm_inner_symm]

lemma cost_eq (i j : Fin N) : cost p v i j = pw p v i j - sq v i j := rfl

lemma cost_symm (i j : Fin N) : cost p v i j = cost p v j i := by rw [cost_eq, cost_eq, sq_symm, pw_symm]

lemma sq_nonneg' (i j : Fin N) : 0 ≤ sq v i j := by unfold sq; positivity

variable (hv : ∀ i, ‖v i‖ = 1)
include hv

lemma inner_le (i j : Fin N) : ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ≤ 1 := by
  simpa [hv] using norm_inner_le_norm (𝕜 := 𝕜) (v i) (v j)

lemma sq_le_one (i j : Fin N) : sq v i j ≤ 1 := pow_le_one₀ (norm_nonneg _) (inner_le hv i j)

lemma sq_self (i : Fin N) : sq v i i = 1 := by
  simp [sq, inner_self_eq_norm_sq_to_K, hv]

lemma pw_self (i : Fin N) : pw p v i i = 1 := by
  simp [pw, inner_self_eq_norm_sq_to_K, hv]

omit hv in
/-- The first line of (5). -/
lemma cost_ge {k : ℕ} (h : Scale k p) (i j : Fin N) :
    k * (1 - p / 2) / k * Real.negMulLog (sq v i j) ≤ cost p v i j := by
  have hp : p ≠ 0 := by linarith [h.crossing.1]
  rw [← h.one_sub, cost, sq]
  rcases (norm_nonneg (inner 𝕜 (v i) (v j) : 𝕜)).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hp]; simp
  · set r := ‖(inner 𝕜 (v i) (v j) : 𝕜)‖
    have h1 : r ^ p = r ^ 2 * Real.exp ((1 - p / 2) * -Real.log (r ^ 2)) := by
      rw [Real.log_pow, Real.rpow_def_of_pos h0, ← Real.exp_log (pow_pos h0 2), ← Real.exp_add,
        Real.log_pow]
      congr 1; push_cast; ring
    have h2 := Real.add_one_le_exp ((1 - p / 2) * -Real.log (r ^ 2))
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos h0 2).le
    rw [h1, Real.negMulLog]
    linarith

lemma nml_ge (i j : Fin N) : sq v i j * (1 - sq v i j) ≤ Real.negMulLog (sq v i j) := by
  rw [Real.negMulLog]
  rcases (sq_nonneg' (v := v) i j).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith [Real.log_le_sub_one_of_pos h0, sq_le_one hv i j]

lemma cost_ge' {k : ℕ} (h : Scale k p) (i j : Fin N) :
    0.36 / k * (sq v i j * (1 - sq v i j)) ≤ cost p v i j := by
  refine le_trans ?_ (cost_ge h i j)
  have h1 := nml_ge hv i j
  have h2 : 0 ≤ sq v i j * (1 - sq v i j) := mul_nonneg (sq_nonneg' i j) (by linarith [sq_le_one hv i j])
  exact mul_le_mul (div_le_div_of_nonneg_right h.γ_lower h.k_pos.le) h1 h2
    (div_nonneg (by linarith [h.γ_lower]) h.k_pos.le)

lemma cost_nonneg {k : ℕ} (h : Scale k p) (i j : Fin N) : 0 ≤ cost p v i j := by
  refine le_trans ?_ (cost_ge' hv h i j)
  have := h.k_pos
  have := sq_nonneg' (v := v) i j
  have : 0 ≤ 1 - sq v i j := by linarith [sq_le_one hv i j]
  positivity

lemma sq_le_pw {k : ℕ} (h : Scale k p) (i j : Fin N) : sq v i j ≤ pw p v i j := by
  linarith [cost_nonneg hv h i j, cost_eq (p := p) (v := v) i j]

omit hv in
lemma pw_nonneg (i j : Fin N) : 0 ≤ pw p v i j := by unfold pw; positivity

omit hv in
lemma mem_line (i j : Fin N) : j ∈ line v i ↔ sq v i j = 1 := by simp [line]

lemma self_mem_line (i : Fin N) : i ∈ line v i := (mem_line i i).2 (sq_self hv i)

/-- Positions on one line are multiples of one vector. -/
lemma line_smul {i j : Fin N} (h : j ∈ line v i) : ∃ c : 𝕜, ‖c‖ = 1 ∧ v j = c • v i := by
  rw [mem_line, sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
  have h0 : ∀ i, v i ≠ 0 := fun i hi => by simpa [hi] using hv i
  obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff (𝕜 := 𝕜) (h0 i) (h0 j)).1 (by rw [h, hv, hv, one_mul])
  refine ⟨c, ?_, hc⟩
  have := congrArg norm hc
  rwa [norm_smul, hv, hv, mul_one, eq_comm] at this

lemma line_inner {i j : Fin N} (h : j ∈ line v i) (x : EuclideanSpace 𝕜 (Fin d)) :
    ‖(inner 𝕜 (v j) x : 𝕜)‖ = ‖(inner 𝕜 (v i) x : 𝕜)‖ := by
  obtain ⟨c, hc, e⟩ := line_smul hv h
  rw [e, inner_smul_left, norm_mul, RCLike.norm_conj, hc, one_mul]

lemma line_sq {i j : Fin N} (h : j ∈ line v i) (l : Fin N) : sq v j l = sq v i l := by
  unfold sq; rw [line_inner hv h]

lemma line_pw {i j : Fin N} (h : j ∈ line v i) (l : Fin N) : pw p v j l = pw p v i l := by
  unfold pw; rw [line_inner hv h]

lemma line_cost {i j : Fin N} (h : j ∈ line v i) (l : Fin N) : cost p v j l = cost p v i l := by
  rw [cost_eq, cost_eq, line_sq hv h, line_pw hv h]

lemma line_eq {i j : Fin N} (h : j ∈ line v i) : line v j = line v i := by
  ext l; rw [mem_line, mem_line, line_sq hv h]

lemma line_symm {i j : Fin N} (h : j ∈ line v i) : i ∈ line v j := by
  rw [mem_line] at h ⊢; rw [sq_symm, h]

lemma line_disj {i j : Fin N} (h : j ∉ line v i) : Disjoint (line v i) (line v j) := by
  rw [disjoint_left]
  intro l h1 h2
  exact h (by rw [← line_eq hv h1]; exact line_symm hv h2)

end unit

/-- The sum of all squared contacts of the vectors in coordinates. -/
lemma sum_sq_eq {ι : Type} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (X : Matrix ι (Fin N) 𝕜) (hX : ∀ i a, X i a = inner 𝕜 (e i) (v a)) :
    frobSq (X * Xᴴ) = ∑ a, ∑ b, sq v a b := by
  have h1 : Xᴴ * X = fun a b => inner 𝕜 (v a) (v b) := by
    ext a b
    rw [← e.sum_inner_mul_inner, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, hX, hX, RCLike.star_def, inner_conj_symm]
  have h2 : frobSq (X * Xᴴ) = frobSq (Xᴴ * X) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobSq_eq, frobSq_eq, ← re_trace_self, ← re_trace_self, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h2, h1]; rfl

/-- The second line of (5), with the assumed gain. -/
lemma quadTr_total {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (h : Minimizer k d m p v) (e : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (X : Matrix ι (Fin N) 𝕜) (hX : ∀ i a, X i a = inner 𝕜 (e i) (v a)) :
    quadTr k (X * Xᴴ) = ∑ a, ∑ b, cost p v a b + (repeatedEnergy k d m - offEnergy p v) := by
  have h1 : RCLike.re (X * Xᴴ).trace = N := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.trace_mul_comm, re_trace_self, ← frobSq_eq, frobSq, sum_comm]
    have : ∀ a, ∑ i, ‖X i a‖ ^ 2 = 1 := fun a => by
      simp only [hX, e.sum_sq_norm_inner_right, h.unit, one_pow]
    simp [this]
  have h2 : (Fintype.card ι : ℝ) = d := by
    have := Module.finrank_eq_card_basis e.toBasis
    rw [finrank_euclideanSpace_fin] at this
    exact_mod_cast this.symm
  have h3 : ∑ a, ∑ b, cost p v a b = N + offEnergy p v - ∑ a, ∑ b, sq v a b := by
    have : ∀ a, ∑ b, cost p v a b = 1 + ∑ b ∈ univ.erase a, ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ^ p - ∑ b, sq v a b := by
      intro a
      simp only [cost, sum_sub_distrib]
      rw [← add_sum_erase _ _ (mem_univ a), show ‖(inner 𝕜 (v a) (v a) : 𝕜)‖ ^ p = 1 from pw_self h.unit a]
    simp only [this, sum_add_distrib, sum_sub_distrib, offEnergy]
    simp
  have h4 : (N : ℝ) = k * d + m := by rw [h.N_eq]; push_cast; ring
  rw [quadTr, h1, h2, h3, sum_sq_eq e v X hX, repeatedEnergy, h4]
  ring

end FrameUniform
