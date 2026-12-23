import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-!
# One row

If the squares of numbers in `[0, 1]` have sum `t`, the sum of their `p`-th powers is at least
`2 k + 1 - k (k + 1) / t`.
-/

namespace FrameEnergy

open Finset Real

/-- Two numbers with sum at least one can be replaced by one and the rest. -/
lemma pow_add_pow_ge {q a b : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hab : 1 ≤ a + b) :
    1 + (a + b - 1) ^ q ≤ a ^ q + b ^ q := by
  set c := a + b - 1
  have hc : 0 ≤ c := by simp only [c]; linarith
  rcases eq_or_lt_of_le (show c ≤ 1 by simp only [c]; linarith) with h | h
  · have ha : a = 1 := by simp only [c] at h; linarith
    have hb : b = 1 := by simp only [c] at h; linarith
    rw [h, ha, hb, one_rpow]
  · have h1 : 0 < 1 - c := by linarith
    have hconc := (concaveOn_rpow hq.le hq1).2
    have key : ∀ u, c ≤ u → u ≤ 1 → (u - c) / (1 - c) + (1 - u) / (1 - c) * c ^ q ≤ u ^ q := by
      intro u hu hu1
      have h2 := hconc (x := 1) (y := c) (by simp) (by simpa using hc)
        (div_nonneg (show 0 ≤ u - c by linarith) h1.le) (div_nonneg (show 0 ≤ 1 - u by linarith) h1.le)
        (by rw [← add_div]; rw [show u - c + (1 - u) = 1 - c by ring, div_self h1.ne'])
      have h3 : (u - c) / (1 - c) * 1 + (1 - u) / (1 - c) * c = u := by field_simp; ring
      simp only [smul_eq_mul, one_rpow, h3] at h2
      linarith
    have h2 := key a (by simp only [c]; linarith) ha1
    have h3 := key b (by simp only [c]; linarith) hb1
    have h4 : (a - c) / (1 - c) + (b - c) / (1 - c) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h1.ne']; simp only [c]; ring
    have h5 : (1 - a) / (1 - c) + (1 - b) / (1 - c) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h1.ne']; simp only [c]; ring
    have h6 : (1 - a) / (1 - c) * c ^ q + (1 - b) / (1 - c) * c ^ q = c ^ q := by
      rw [← add_mul, h5, one_mul]
    linarith

/-- The sum of concave powers is least when all numbers but one are zero or one. -/
lemma sum_pow_ge {ι : Type*} {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hs : ∑ i ∈ s, u i = k + x) : k + x ^ q ≤ ∑ i ∈ s, u i ^ q := by
  classical
  induction s using Finset.induction_on generalizing k x with
  | empty =>
    simp only [sum_empty] at hs ⊢
    have hk := Nat.cast_nonneg (α := ℝ) k
    have h2 : x = 0 := by linarith
    have h3 : (k : ℝ) = 0 := by linarith
    rw [h2, h3, zero_rpow hq.ne', add_zero]
  | insert a s ha ih =>
    rw [sum_insert ha] at hs ⊢
    have ha0 := h0 a (mem_insert_self _ _)
    have ha1 := h1 a (mem_insert_self _ _)
    have h0' : ∀ i ∈ s, 0 ≤ u i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, u i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    rcases le_or_gt (u a) x with h | h
    · have h2 := ih h0' h1' k (x := x - u a) (by linarith) (by linarith) (by linarith)
      have h3 := rpow_add_le_add_rpow (show 0 ≤ x - u a by linarith) ha0 hq.le hq1
      rw [sub_add_cancel] at h3
      linarith
    · rcases k with _ | k
      · have : 0 ≤ ∑ i ∈ s, u i := sum_nonneg h0'
        push_cast at hs; linarith
      · push_cast at hs ⊢
        have h2 := ih h0' h1' k (x := 1 + x - u a) (by linarith) (by linarith) (by linarith)
        have h3 := pow_add_pow_ge hq hq1 (show 1 + x - u a ≤ 1 by linarith) ha1 (by linarith)
        rw [show 1 + x - u a + u a - 1 = x by ring] at h3
        linarith

/-- The inequality between the arithmetic and the geometric mean, in the form needed here. -/
lemma pow_gt {k : ℕ} (hk : 1 ≤ k) {q x : ℝ} (hq : q ≤ k / (k + 1)) (hx : 0 < x) (hx1 : x < 1) :
    (k + 1) * x / (k + x) < x ^ q := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set y := x ^ (1 / ((k : ℝ) + 1))
  have hy : 0 < y := rpow_pos_of_pos hx _
  have hy1 : y < 1 := rpow_lt_one hx.le hx1 (by positivity)
  have h1 : y ^ ((k : ℝ) + 1) = x := by
    simp only [y]; rw [← rpow_mul hx.le, one_div_mul_cancel (by positivity), rpow_one]
  have h2 := one_add_mul_self_lt_rpow_one_add (s := y - 1) (by linarith) (by linarith)
    (show (1 : ℝ) < k + 1 by linarith)
  rw [show 1 + (y - 1) = y by ring, h1] at h2
  have h3 : x ^ ((k : ℝ) / (k + 1)) = x / y := by
    simp only [y]
    rw [show (k : ℝ) / (k + 1) = 1 - 1 / (k + 1) by field_simp; ring, rpow_sub hx, rpow_one]
  refine lt_of_lt_of_le ?_ (rpow_le_rpow_of_exponent_ge hx hx1.le hq)
  rw [h3, div_lt_div_iff₀ (by positivity) hy]
  nlinarith

theorem row_bound {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hpk : p ≤ 2 * k / (k + 1)) (r : ι → ℝ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1)
    (ht : 0 < ∑ i, r i ^ 2) :
    2 * k + 1 - k * (k + 1) / ∑ i, r i ^ 2 ≤ ∑ i, r i ^ p ∧
    (∑ i, r i ^ p = 2 * k + 1 - k * (k + 1) / ∑ i, r i ^ 2 →
      (∑ i, r i ^ 2 = k ∨ ∑ i, r i ^ 2 = k + 1) ∧ ∀ i, r i = 0 ∨ r i = 1) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t := ∑ i, r i ^ 2
  set q := p / 2
  have hq : 0 < q := by positivity
  have hqk : q ≤ k / (k + 1) := by
    simp only [q]
    have : 2 * (k : ℝ) / (k + 1) = 2 * (k / (k + 1)) := by ring
    linarith
  have hq1 : q < 1 := hqk.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hrp : ∀ i, r i ^ p = (r i ^ 2) ^ q := by
    intro i
    rw [← rpow_natCast, ← rpow_mul (h0 i)]; congr 1; simp only [q]; push_cast; ring
  have hu0 : ∀ i, 0 ≤ r i ^ 2 := fun i => sq_nonneg _
  have hu1 : ∀ i, r i ^ 2 ≤ 1 := fun i => pow_le_one₀ (h0 i) (h1 i)
  -- termwise bound
  have hterm : ∀ i, r i ^ 2 ≤ r i ^ p := by
    intro i
    rw [hrp]
    conv_lhs => rw [← rpow_one (r i ^ 2)]
    exact rpow_le_rpow_of_exponent_ge' (hu0 i) (hu1 i) hq.le hq1.le
  have hSt : t ≤ ∑ i, r i ^ p := sum_le_sum fun i _ => hterm i
  -- the quadratic
  have hquad : t - (2 * k + 1 - k * (k + 1) / t) = (t - k) * (t - (k + 1)) / t := by
    field_simp; ring
  have hends : (t = k ∨ t = k + 1) → 2 * k + 1 - k * (k + 1) / t ≤ ∑ i, r i ^ p ∧
      (∑ i, r i ^ p = 2 * k + 1 - k * (k + 1) / t → (t = k ∨ t = k + 1) ∧ ∀ i, r i = 0 ∨ r i = 1) := by
    intro hor
    have h2 : 2 * k + 1 - k * (k + 1) / t = t := by
      have : (t - k) * (t - (k + 1)) / t = 0 := by rcases hor with h | h <;> rw [h] <;> simp
      linarith
    rw [h2]
    refine ⟨hSt, fun heq => ⟨hor, fun i => ?_⟩⟩
    have h3 := (sum_eq_sum_iff_of_le fun i _ => hterm i).1 heq.symm i (mem_univ i)
    by_contra hcon
    push Not at hcon
    have h4 : 0 < r i := lt_of_le_of_ne (h0 i) hcon.1.symm
    have h5 : r i < 1 := lt_of_le_of_ne (h1 i) hcon.2
    have h6 : r i ^ 2 < 1 := pow_lt_one₀ (h0 i) h5 two_ne_zero
    have h7 := rpow_lt_rpow_of_exponent_gt (show 0 < r i ^ 2 by positivity) h6 hq1
    rw [rpow_one, ← hrp] at h7
    linarith
  rcases lt_trichotomy t k with h | h | h
  · have : 0 < (t - k) * (t - (k + 1)) / t := div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) ht
    exact ⟨by linarith, fun heq => by linarith⟩
  · exact hends (Or.inl h)
  rcases lt_trichotomy t (k + 1) with h' | h' | h'
  · set x := t - k
    have hx : 0 < x := by simp only [x]; linarith
    have hx1 : x < 1 := by simp only [x]; linarith
    have h2 := sum_pow_ge hq hq1.le univ (fun i => r i ^ 2) (fun i _ => hu0 i) (fun i _ => hu1 i) k hx.le
      hx1.le (by simp only [x]; ring)
    have h3 := pow_gt hk hqk hx hx1
    have h4 : 2 * k + 1 - k * (k + 1) / t = k + (k + 1) * x / (k + x) := by
      have : t = k + x := by simp only [x]; ring
      rw [this]
      have : (k : ℝ) + x ≠ 0 := by positivity
      field_simp; ring
    have h5 : ∑ i, r i ^ p = ∑ i, (r i ^ 2) ^ q := sum_congr rfl fun i _ => hrp i
    exact ⟨by linarith, fun heq => by linarith⟩
  · exact hends (Or.inr h')
  · have : 0 < (t - k) * (t - (k + 1)) / t := div_pos (mul_pos (by linarith) (by linarith)) ht
    exact ⟨by linarith, fun heq => by linarith⟩

end FrameEnergy
