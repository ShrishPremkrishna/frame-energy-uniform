import FrameUniform.Entropy

/-!
# Part 11, first half: a remaining vector that passes all tests

Every test for a line is part of one number `axis j`. The sum of these numbers is small against `R`. If every row
failed a test, the sum of the variances would be small as well, but it is close to `R`.
-/

namespace FrameUniform

open Finset Matrix
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### One row and one line -/

/-- A row whose gap is small has exactly two large entries, both close to one half. -/
lemma row_pair {U : Type} [Fintype U] [DecidableEq U] {p : U → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10 ^ 29)
    (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j ≤ 1) (h2 : 1 - δ ≤ ∑ j, p j) (h3 : ∀ j, p j ≤ 1 - 9 / 10 ^ 5)
    (h4 : ∑ j, p j * (1 - p j) * (1 - 2 * p j) ^ 2 ≤ δ) :
    ∃ i j, i ≠ j ∧ |p i - 1 / 2| ≤ 1 / 10 ^ 12 ∧ |p j - 1 / 2| ≤ 1 / 10 ^ 12 ∧ 1 - 10 * δ ≤ p i + p j := by
  have t0 : ∀ j, 0 ≤ p j * (1 - p j) * (1 - 2 * p j) ^ 2 := fun j =>
    mul_nonneg (mul_nonneg (h0 j) (by linarith [h3 j])) (sq_nonneg _)
  have big : ∀ j, 1 / 4 < p j → |p j - 1 / 2| ≤ 1 / 10 ^ 12 := fun j hj => by
    have e1 := (single_le_sum (fun i _ => t0 i) (mem_univ j)).trans h4
    have e2 : 2 / 10 ^ 5 ≤ p j * (1 - p j) := by nlinarith [h3 j]
    have e3 := mul_le_mul_of_nonneg_right e2 (sq_nonneg (1 - 2 * p j))
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    norm_num only at e1 e3 hδ1 ⊢
    nlinarith
  have small : ∀ j, p j ≤ 1 / 4 → p j ≤ 8 * (p j * (1 - p j) * (1 - 2 * p j) ^ 2) := fun j hj => by
    have e1 : 1 / 8 ≤ (1 - p j) * (1 - 2 * p j) ^ 2 := by
      nlinarith [h0 j, mul_nonneg (h0 j) (h0 j), mul_nonneg (h0 j) (sub_nonneg.2 hj)]
    nlinarith [mul_le_mul_of_nonneg_left e1 (h0 j)]
  have rest : ∀ s : Finset U, (∀ j ∈ s, p j ≤ 1 / 4) → ∑ j ∈ s, p j ≤ 8 * δ := fun s hs => by
    calc ∑ j ∈ s, p j ≤ ∑ j ∈ s, 8 * (p j * (1 - p j) * (1 - 2 * p j) ^ 2) := sum_le_sum fun j hj => small j (hs j hj)
      _ ≤ 8 * δ := by
        rw [← mul_sum]
        have := (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ => t0 j).trans h4
        linarith
  norm_num only at hδ1
  obtain ⟨i, hi⟩ : ∃ i, 1 / 4 < p i := by
    by_contra hn
    push Not at hn
    have := rest univ fun j _ => hn j
    linarith
  have hi' := abs_le.1 (big i hi)
  norm_num only at hi'
  rw [← add_sum_erase univ p (mem_univ i)] at h1 h2
  obtain ⟨j, hj, hj4⟩ : ∃ j ∈ univ.erase i, 1 / 4 < p j := by
    by_contra hn
    push Not at hn
    have := rest (univ.erase i) hn
    linarith [hi'.2]
  have hj' := abs_le.1 (big j hj4)
  norm_num only at hj'
  rw [← add_sum_erase _ p hj] at h1 h2
  refine ⟨i, j, (ne_of_mem_erase hj).symm, big i hi, big j hj4, ?_⟩
  have := rest ((univ.erase i).erase j) fun l hl => by
    have := single_le_sum (f := p) (fun i _ => h0 i) hl
    linarith [hi'.1, hj'.1]
  linarith

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- Everything that can go wrong on a line. -/
noncomputable def axis (j : U) : ℝ :=
  c.g j + c.e j + ∑ b, |c.con j b - c.p j b| +
    (∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 + ∑ J, ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2) +
    ∑ i, ‖(c.total - c.ref) (Sum.inl (Sum.inr j)) i‖ ^ 2 + c.k * ‖c.lineZ j‖ ^ 2

variable {c}

namespace Valid

variable (h : c.Valid) (q : c.QuadBounds) (t : c.EntropyBounds)
include h

include q in
/-- Every term of `axis` is nonnegative, so each is at most the sum. -/
lemma axis_terms (j : U) : 0 ≤ c.g j ∧ 0 ≤ c.e j ∧ 0 ≤ ∑ b, |c.con j b - c.p j b| ∧
    0 ≤ ∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 ∧ 0 ≤ ∑ J, ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2 ∧
    0 ≤ ∑ i, ‖(c.total - c.ref) (Sum.inl (Sum.inr j)) i‖ ^ 2 ∧ 0 ≤ c.k * ‖c.lineZ j‖ ^ 2 := by
  have := h.k_pos
  exact ⟨q.g_nonneg j, abs_nonneg _, by positivity, by positivity, by positivity, by positivity, by positivity⟩

include q t in
lemma sum_axis : ∑ j, c.axis j ≤ 1 / 10 ^ 38 * c.R := by
  simp only [axis, sum_add_distrib, ← mul_sum]
  have h1 := q.g_sum
  have h2 := t.e_small
  have h3 := t.con_near
  have h4 : ∑ j, ∑ J, ‖c.y (Sum.inl (Sum.inr j)) J‖ ^ 2 ≤ c.Ystar := by
    have e1 := c.sum_rowO
    have e2 : ∑ J, ‖c.offY J‖ ^ 2 ≤ c.Ystar := by
      rw [Ystar_eq]; exact sum_le_sum fun J _ => by linarith [h.own_le J]
    have e3 : 0 ≤ ∑ J, ‖c.rowO J‖ ^ 2 := by positivity
    linarith
  have h5 := h.line_sum
  have h6 : ∑ j, ∑ i, ‖(c.total - c.ref) (Sum.inl (Sum.inr j)) i‖ ^ 2 ≤ c.Q := by
    refine le_trans ?_ q.total_le
    rw [frobSq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : 0 ≤ ∑ i : Fin 2 × S, ∑ j, ‖(c.total - c.ref) (Sum.inl (Sum.inl i)) j‖ ^ 2 := by positivity
    have e2 : 0 ≤ ∑ i, ∑ j, ‖(c.total - c.ref) (Sum.inr i) j‖ ^ 2 := by positivity
    linarith
  have h7 : c.k * ∑ j, ‖c.lineZ j‖ ^ 2 ≤ 1 / 10 ^ 96 * c.R := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h.k_pos.le) h.Z_sq
    rw [← sum_colZ]; exact le_add_of_nonneg_left (by positivity)
  have h8 := t.small
  have h9 : 0 ≤ ∑ b, c.gap b := sum_nonneg fun b _ => by
    have e0 : ∀ j, 0 ≤ c.p j b * (1 - c.p j b) := fun j =>
      mul_nonneg (h.p_nonneg j b) (sub_nonneg.2 (h.p_le_one j b))
    by_cases hb : c.Large b
    · refine le_trans ?_ (t.gap_large b hb)
      have e1 := h.rest_nonneg b
      have e2 := sub_nonneg.2 (h.rest_le_one b)
      have e3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      have e4 : 0 ≤ ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 :=
        sum_nonneg fun j _ => mul_nonneg (e0 j) (sq_nonneg _)
      positivity
    · exact le_trans (mul_nonneg (by norm_num) (sum_nonneg fun j _ => e0 j)) (t.gap_small b hb)
  have h10 := h.Q_nonneg
  have h11 := h.Lc_nonneg
  have h12 := h.Ly_nonneg
  have h13 := h.R_pos
  have h14 := h.Ystar_nonneg
  have h15 : 0 ≤ ∑ j, c.e j := sum_nonneg fun j _ => abs_nonneg _
  norm_num only at h2 h3 h7 h8 ⊢
  linarith

lemma V_le_axis (j : U) : c.V j ≤ c.g j + 1 / 4 := by
  have h1 : quad c.k (c.a j) ≤ 1 / 4 := by unfold quad; nlinarith [sq_nonneg (c.a j - c.k - 1 / 2)]
  have h2 : 0 ≤ c.e j := abs_nonneg _
  have h3 : c.g j = c.V j + c.e j - quad c.k (c.a j) := rfl
  linarith

include q t in
/-- Some row passes all tests. -/
lemma exists_row : ∃ b, c.Large b ∧ c.gap b ≤ 1 / 10 ^ 30 ∧ ∑ j, |c.con j b - c.p j b| ≤ 1 / 10 ^ 30 ∧
    ∀ j, |c.p j b - 1 / 2| ≤ 1 / 10 ^ 12 → c.axis j ≤ 1 / 10 ^ 24 := by
  classical
  by_contra hn
  push Not at hn
  have e0 : ∀ j b, 0 ≤ c.p j b * (1 - c.p j b) := fun j b =>
    mul_nonneg (h.p_nonneg j b) (sub_nonneg.2 (h.p_le_one j b))
  have d0 : ∀ b, 0 ≤ ∑ j, |c.con j b - c.p j b| := fun b => by positivity
  have g0 : ∀ b, 0 ≤ c.gap b := fun b => by
    by_cases hb : c.Large b
    · refine le_trans ?_ (t.gap_large b hb)
      have e1 := h.rest_nonneg b
      have e2 := sub_nonneg.2 (h.rest_le_one b)
      have e3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      have e4 : 0 ≤ ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 :=
        sum_nonneg fun j _ => mul_nonneg (e0 j b) (sq_nonneg _)
      positivity
    · exact le_trans (mul_nonneg (by norm_num) (sum_nonneg fun j _ => e0 j b)) (t.gap_small b hb)
  have x0 : ∀ j, 0 ≤ c.axis j := fun j => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.axis_terms q j
    unfold axis; linarith
  -- each row is charged to a failed test
  have h1 : ∀ b, ∑ j, c.p j b * (1 - c.p j b) ≤ 10 ^ 31 * (c.gap b + ∑ j, |c.con j b - c.p j b|) +
      5 * ∑ j, (if 1 / 10 ^ 24 < c.axis j then c.p j b * (1 - c.p j b) else 0) := fun b => by
    have i0 : ∀ j, 0 ≤ if 1 / 10 ^ 24 < c.axis j then c.p j b * (1 - c.p j b) else 0 := fun j => by
      split_ifs; exacts [e0 j b, le_rfl]
    have s0 := sum_nonneg fun j (_ : j ∈ univ) => i0 j
    have v1 : ∑ j, c.p j b * (1 - c.p j b) ≤ 1 := by
      have a1 : ∑ j, c.p j b * (1 - c.p j b) ≤ ∑ j, c.p j b :=
        sum_le_sum fun j _ => by nlinarith [h.p_nonneg j b]
      have a2 := h.rest_nonneg b
      unfold rest at a2; linarith
    have g1 := g0 b
    have d1 := d0 b
    by_cases hb : c.Large b
    · by_cases hg : c.gap b ≤ 1 / 10 ^ 30
      · by_cases hd : ∑ j, |c.con j b - c.p j b| ≤ 1 / 10 ^ 30
        · obtain ⟨j, hj, hja⟩ := hn b hb hg hd
          have a1 := single_le_sum (fun j _ => i0 j) (mem_univ j)
          rw [ite_eq_left hja] at a1
          have a2 := abs_le.1 hj
          norm_num only at a2
          have a3 : 1 / 5 ≤ c.p j b * (1 - c.p j b) := by nlinarith [a2.1, a2.2]
          norm_num; linarith
        · norm_num only at hd ⊢; linarith
      · norm_num only at hg ⊢; linarith
    · have a1 := t.gap_small b hb
      norm_num only at a1 ⊢; linarith
  have h2 := sum_le_sum fun b (_ : b ∈ univ) => h1 b
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_comm, sum_comm (s := (univ : Finset β)) (t := (univ : Finset U)),
    sum_comm (s := (univ : Finset β)) (t := (univ : Finset U))] at h2
  have h3 : ∑ j, ∑ b, (if 1 / 10 ^ 24 < c.axis j then c.p j b * (1 - c.p j b) else 0) ≤ 10 ^ 25 * ∑ j, c.axis j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : 1 / 10 ^ 24 < c.axis j
    · simp only [hj, ite_true]
      have a1 := h.V_le_axis j
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.axis_terms q j
      have a2 : c.g j ≤ c.axis j := by unfold axis; linarith
      have a3 : ∑ b, c.p j b * (1 - c.p j b) = c.V j := rfl
      rw [a3]
      norm_num only at hj ⊢; linarith
    · simp only [hj, ite_false, sum_const_zero]
      exact mul_nonneg (by positivity) (x0 j)
  have h4 : ∑ j, ∑ b, c.p j b * (1 - c.p j b) = ∑ j, c.V j := rfl
  rw [h4] at h2
  have h5 := h.sum_axis q t
  have h6 := (abs_le.1 t.V_near).1
  have h7 := t.con_near
  have h8 := t.small
  have h9 := h.Q_nonneg
  have h10 := h.Lc_nonneg
  have h11 := h.Ly_nonneg
  have h12 := h.R_pos
  norm_num only at h2 h3 h5 h6 h7 h8
  linarith

/-- A line that passes all tests and carries an entry close to one half. -/
lemma line_facts [DecidableEq β] (q : c.QuadBounds) {b : β} {j : U} (hj : |c.p j b - 1 / 2| ≤ 1 / 10 ^ 12) (ha : c.axis j ≤ 1 / 10 ^ 24) :
    c.n j = c.k ∧ ∑ b' ∈ univ.erase b, c.p j b' ≤ 1 / 10 ^ 19 ∧ ∀ b', b' ≠ b → c.con j b' ≤ 1 / 10 ^ 18 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.axis_terms q j
  unfold axis at ha
  have c1 : ∀ b', |c.con j b' - c.p j b'| ≤ 1 / 10 ^ 24 := fun b' => by
    have := single_le_sum (f := fun b' => |c.con j b' - c.p j b'|) (fun _ _ => abs_nonneg _) (mem_univ b')
    linarith
  have p1 : ∀ b', c.p j b' ≤ 1 - 9 / 10 ^ 5 := fun b' => by
    have e1 := (abs_le.1 (c1 b')).1
    have e2 := h.sep j b'
    norm_num only at e1 e2 ⊢; linarith
  have v1 := h.V_le_axis j
  have v2 : c.V j = c.p j b * (1 - c.p j b) + ∑ b' ∈ univ.erase b, c.p j b' * (1 - c.p j b') :=
    (add_sum_erase univ (fun b' => c.p j b' * (1 - c.p j b')) (mem_univ b)).symm
  have v3 : 1 / 4 - 1 / 10 ^ 24 ≤ c.p j b * (1 - c.p j b) := by
    have := sq_le_sq' (abs_le.1 hj).1 (abs_le.1 hj).2
    norm_num only at this ⊢; nlinarith
  have v4 : 9 / 10 ^ 5 * ∑ b' ∈ univ.erase b, c.p j b' ≤ ∑ b' ∈ univ.erase b, c.p j b' * (1 - c.p j b') := by
    rw [mul_sum]
    refine sum_le_sum fun b' _ => ?_
    have := mul_le_mul_of_nonneg_left (show 9 / 10 ^ 5 ≤ 1 - c.p j b' by linarith [p1 b']) (h.p_nonneg j b')
    linarith
  have s0 : 0 ≤ ∑ b' ∈ univ.erase b, c.p j b' := sum_nonneg fun b' _ => h.p_nonneg j b'
  have s1 : ∑ b' ∈ univ.erase b, c.p j b' ≤ 1 / 10 ^ 19 := by
    norm_num only at ha v3 v4 ⊢; linarith
  refine ⟨?_, s1, fun b' hb' => ?_⟩
  · have e1 : c.g j = c.V j + c.e j - quad c.k (c.a j) := rfl
    have e2 : (c.a j - c.k - 1 / 2) ^ 2 ≤ (1 / 10 ^ 11) ^ 2 := by
      have e3 : quad c.k (c.a j) = 1 / 4 - (c.a j - c.k - 1 / 2) ^ 2 := by unfold quad; ring
      have e4 : 0 ≤ ∑ b' ∈ univ.erase b, c.p j b' * (1 - c.p j b') :=
        sum_nonneg fun b' _ => mul_nonneg (h.p_nonneg j b') (sub_nonneg.2 (h.p_le_one j b'))
      norm_num only at ha v3 ⊢; linarith
    have e3 := abs_le.1 (abs_le_of_sq_le_sq e2 (by positivity))
    have e4 : |c.a j - c.n j - ∑ b, c.p j b| ≤ 1 / 10 ^ 24 := by
      have : c.e j = |c.a j - c.n j - ∑ b, c.p j b| := rfl
      rw [← this]; linarith
    have e5 := abs_le.1 e4
    rw [← add_sum_erase univ (c.p j) (mem_univ b)] at e5
    have e6 := abs_le.1 hj
    norm_num only at e3 e5 e6 s1
    have e7 : ((c.n j : ℤ) : ℝ) < ((c.k + 1 : ℤ) : ℝ) := by push_cast; linarith [e3.1, e3.2, e5.1, e5.2, e6.1, e6.2]
    have e8 : ((c.k : ℤ) : ℝ) < ((c.n j + 1 : ℤ) : ℝ) := by push_cast; linarith [e3.1, e3.2, e5.1, e5.2, e6.1, e6.2]
    have e9 := Int.cast_lt.1 e7
    have e10 := Int.cast_lt.1 e8
    omega
  · have e1 := (abs_le.1 (c1 b')).2
    have e2 := single_le_sum (f := c.p j) (fun b' _ => h.p_nonneg j b') (mem_erase.2 ⟨hb', mem_univ b'⟩)
    norm_num only at e1 s1 ⊢; linarith

end Valid

end Cfg

end FrameUniform
