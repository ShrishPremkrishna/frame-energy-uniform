import FrameUniform.Costs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Part 3: a minimizer exists and has the row bounds (6)
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

lemma exists_min {k m : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : 1 ≤ m) (h2 : m < d) (hN : N = k * d + m)
    {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) (hlt : offEnergy p v < repeatedEnergy k d m) :
    ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), Minimizer k d m p v := by
  let K : Set (Fin N → EuclideanSpace 𝕜 (Fin d)) := Set.univ.pi fun _ => Metric.sphere 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hmem : ∀ w, w ∈ K ↔ ∀ i, ‖w i‖ = 1 := fun w => by simp [K]
  have hc : Continuous fun w : Fin N → EuclideanSpace 𝕜 (Fin d) => offEnergy p w := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.rpow_const ?_ fun _ => Or.inr hp
    exact ((continuous_apply i).inner (continuous_apply j)).norm
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨v, (hmem v).2 hv⟩ hc.continuousOn
  exact ⟨w, h1, h2, hN, (hmem w).1 hw, fun u hu => hmin ((hmem u).2 hu), (hmin ((hmem v).2 hv)).trans_lt hlt⟩

/-- The energy, split at one position. -/
lemma off_split (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (i : Fin N) :
    offEnergy p v = 2 * ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p +
      ∑ a ∈ univ.erase i, ∑ b ∈ (univ.erase a).erase i, ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ^ p := by
  rw [offEnergy, ← add_sum_erase _ _ (mem_univ i)]
  have : ∀ a ∈ univ.erase i, ∑ b ∈ univ.erase a, ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ^ p =
      ‖(inner 𝕜 (v i) (v a) : 𝕜)‖ ^ p + ∑ b ∈ (univ.erase a).erase i, ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ^ p := fun a ha => by
    rw [← add_sum_erase _ _ (mem_erase.2 ⟨(ne_of_mem_erase ha).symm, mem_univ i⟩), norm_inner_symm]
  rw [sum_congr rfl this, sum_add_distrib]; ring

lemma move_le {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (h : Minimizer k d m p v) (i : Fin N)
    (z : EuclideanSpace 𝕜 (Fin d)) (hz : ‖z‖ = 1) : ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ≤
      ∑ j ∈ univ.erase i, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p := by
  have h1 := h.min (Function.update v i z) fun j => by
    by_cases e : j = i
    · subst e; simpa using hz
    · simpa [e] using h.unit j
  rw [off_split p v i, off_split p _ i] at h1
  have e1 : ∑ j ∈ univ.erase i, ‖(inner 𝕜 (Function.update v i z i) (Function.update v i z j) : 𝕜)‖ ^ p =
      ∑ j ∈ univ.erase i, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p := sum_congr rfl fun j hj => by
    rw [Function.update_self, Function.update_of_ne (ne_of_mem_erase hj)]
  have e2 : ∑ a ∈ univ.erase i, ∑ b ∈ (univ.erase a).erase i,
      ‖(inner 𝕜 (Function.update v i z a) (Function.update v i z b) : 𝕜)‖ ^ p =
      ∑ a ∈ univ.erase i, ∑ b ∈ (univ.erase a).erase i, ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ^ p :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => by
      rw [Function.update_of_ne (ne_of_mem_erase ha), Function.update_of_ne (ne_of_mem_erase hb)]
  rw [e1, e2] at h1
  linarith

/-- The sum of all squared contacts is at least `N ^ 2 / d`. -/
lemma sum_sq_ge {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) :
    (N : ℝ) ^ 2 ≤ d * ∑ a, ∑ b, sq v a b := by
  let e := EuclideanSpace.basisFun (Fin d) 𝕜
  let X : Matrix (Fin d) (Fin N) 𝕜 := Matrix.of fun i a => inner 𝕜 (e i) (v a)
  have h1 : ∑ i, RCLike.re ((X * Xᴴ) i i) = N := by
    have : RCLike.re (X * Xᴴ).trace = N := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.trace_mul_comm, re_trace_self, ← frobSq_eq, frobSq, sum_comm]
      have : ∀ a, ∑ i, ‖X i a‖ ^ 2 = 1 := fun a => (e.sum_sq_norm_inner_right _).trans (by rw [hv, one_pow])
      simp [this]
    rw [← this, Matrix.trace, map_sum]; rfl
  have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => RCLike.re ((X * Xᴴ) i i))
  rw [h1, card_univ, Fintype.card_fin, ← sum_sq_eq e v X fun _ _ => rfl] at *
  refine h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  refine le_trans ?_ (single_le_sum (f := fun j => ‖(X * Xᴴ) i j‖ ^ 2) (fun j _ => by positivity) (mem_univ i))
  exact sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg _)]; exact RCLike.abs_re_le_norm _)

lemma rowFacts {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hs : Scale k p)
    (h : Minimizer k d m p v) : RowFacts k p v := by
  have hv := h.unit
  have hN : (N : ℝ) = k * d + m := by rw [h.N_eq]; push_cast; ring
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.m_pos
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast h.m_lt.le
  have hd : (0 : ℝ) < d := by linarith
  have hk := hs.k_pos
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  have hrow : ∀ i, ∑ j, pw p v i j = 1 + ∑ j ∈ univ.erase i, pw p v i j := fun i => by
    rw [← add_sum_erase _ _ (mem_univ i), pw_self hv]
  have hoff : offEnergy p v = ∑ i, ∑ j ∈ univ.erase i, pw p v i j := rfl
  refine ⟨move_le h, fun z hz => ?_, fun i => ?_⟩
  · have h1 : ∀ i, ∑ j ∈ univ.erase i, pw p v i j ≤ ∑ j, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p := fun i =>
      (move_le h i z hz).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
    have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    rw [← hoff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ∑ a, ∑ b, sq v a b ≤ N + offEnergy p v := by
      refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sq_le_pw hv hs a b).trans (le_of_eq ?_)
      rw [sum_congr rfl fun a _ => hrow a, sum_add_distrib, hoff]; simp
    have h4 : (N : ℝ) * k ≤ ∑ a, ∑ b, sq v a b := by
      refine le_of_mul_le_mul_left (le_trans ?_ (sum_sq_ge hv)) hd
      have : (d : ℝ) * k ≤ N := by rw [hN]; linarith
      nlinarith
    refine le_of_mul_le_mul_left ?_ hN0
    linarith
  · obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin N)), ∑ l ∈ univ.erase j, pw p v j l ≤ k := by
      by_contra hn
      push Not at hn
      have h1 := sum_le_sum fun j hj => (hn j hj).le
      rw [← hoff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := h.below
      rw [repeatedEnergy] at h2
      rw [hN] at h1
      nlinarith
    have h1 := move_le h i (v j) (hv j)
    have h2 : ∑ l ∈ univ.erase i, pw p v j l ≤ ∑ l, pw p v j l :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => pw_nonneg _ _
    have h3 := hrow i
    have h4 := hrow j
    change ∑ l, pw p v i l ≤ _
    change ∑ l ∈ univ.erase i, pw p v i l ≤ ∑ l ∈ univ.erase i, pw p v j l at h1
    linarith

theorem part3 : Part3 𝕜 := fun _ _ _ _ _ hs h1 h2 hN =>
  ⟨fun ⟨_, hv, hlt⟩ => exists_min (by linarith [hs.crossing.1]) h1 h2 hN hv hlt, fun _ h => rowFacts hs h⟩

end FrameUniform
