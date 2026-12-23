import FrameEnergy.Main
import FrameUniform.Crossing

/-!
# Part 1: repeated bases, the competitor above the crossing, monotonicity in the exponent
-/

namespace FrameUniform

open Finset FrameEnergy

variable {𝕜 : Type} [RCLike 𝕜] {d N k m : ℕ}

lemma off_eq (p : ℝ) {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) :
    offEnergy p v = ∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p - N := by
  have : ∀ i, ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p =
      ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p - 1 := fun i => by
    rw [← add_sum_erase _ _ (mem_univ i), inner_self_eq_norm_sq_to_K, hv]; simp
  rw [offEnergy, sum_congr rfl fun i _ => this i, sum_sub_distrib]; simp

lemma off_repeated (hN : N = k * d + m) {p : ℝ} (hp : 0 < p) {v : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (h : IsRepeatedBasisOver 𝕜 k v) : offEnergy p v = repeatedEnergy k d m := by
  have hv : ∀ i, ‖v i‖ = 1 := by
    obtain ⟨b, f, c, h1, -⟩ := h
    intro i
    rw [(h1 i).2, norm_smul, (h1 i).1, b.orthonormal.1, one_mul]
  have h1 := energy_repeated hN hp h
  rw [energy] at h1
  rw [off_eq p hv, h1, basisEnergy, repeatedEnergy, hN]
  push_cast; ring

variable (𝕜) in
/-- The vectors of the competitor: two basis vectors are replaced by two others in their plane. -/
noncomputable def bent (r : ℝ) (a b : Fin d) (i : Fin d) : EuclideanSpace 𝕜 (Fin d) :=
  if i = a then ((√r : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 a +
      ((√(1 - r) : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 b
  else if i = b then ((√r : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 a -
      ((√(1 - r) : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 b
  else EuclideanSpace.basisFun (Fin d) 𝕜 i

section bent

variable {r : ℝ} {a b : Fin d} (hab : a ≠ b)
include hab

lemma bent_basis (i j : Fin d) : (inner 𝕜 (bent 𝕜 r a b i) (EuclideanSpace.basisFun (Fin d) 𝕜 j) : 𝕜) =
    if i = a then (if j = a then ((√r : ℝ) : 𝕜) else if j = b then ((√(1 - r) : ℝ) : 𝕜) else 0)
    else if i = b then (if j = a then ((√r : ℝ) : 𝕜) else if j = b then -((√(1 - r) : ℝ) : 𝕜) else 0)
    else if i = j then 1 else 0 := by
  have ho := orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin d) 𝕜).orthonormal
  have hba := hab.symm
  unfold bent
  generalize EuclideanSpace.basisFun (Fin d) 𝕜 = e at ho ⊢
  by_cases ia : i = a
  · simp only [ia, ite_true, inner_add_left, inner_smul_left, RCLike.conj_ofReal, ho]
    by_cases ja : j = a
    · simp [ja, hba]
    · simp [ja, Ne.symm ja, eq_comm]
  · by_cases ib : i = b
    · simp only [ib, hba, ite_true, ite_false, inner_sub_left, inner_smul_left, RCLike.conj_ofReal, ho]
      by_cases ja : j = a
      · simp [ja, hba]
      · by_cases jb : j = b
        · simp [jb, hab, hba]
        · simp [ja, Ne.symm ja, jb, Ne.symm jb]
    · simp only [ia, ib, ite_false, ho]

lemma bent_bent (h0 : 0 ≤ r) (h1 : r ≤ 1) (i j : Fin d) :
    (inner 𝕜 (bent 𝕜 r a b i) (bent 𝕜 r a b j) : 𝕜) = if i = j then 1 else
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 * (r : 𝕜) - 1 else 0 := by
  have hr : ((√r : ℝ) : 𝕜) * ((√r : ℝ) : 𝕜) = (r : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt h0]
  have hr' : ((√(1 - r) : ℝ) : 𝕜) * ((√(1 - r) : ℝ) : 𝕜) = 1 - (r : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
  have hb := bent_basis (𝕜 := 𝕜) (r := r) hab i
  have hba := hab.symm
  have hj : (bent 𝕜 r a b j : EuclideanSpace 𝕜 (Fin d)) =
    if j = a then ((√r : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 a +
      ((√(1 - r) : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 b
    else if j = b then ((√r : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 a -
      ((√(1 - r) : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin d) 𝕜 b
    else EuclideanSpace.basisFun (Fin d) 𝕜 j := rfl
  rw [hj]
  by_cases ja : j = a
  · subst ja
    rw [ite_eq_left rfl, inner_add_right, inner_smul_right, inner_smul_right, hb, hb]
    by_cases ij : i = j
    · subst ij; simp [hba, hr, hr']
    · by_cases ib : i = b
      · subst ib; simp [hba, hr, hr']; ring
      · simp [ij, ib]
  · rw [ite_eq_right ja]
    by_cases jb : j = b
    · subst jb
      rw [ite_eq_left rfl, inner_sub_right, inner_smul_right, inner_smul_right, hb, hb]
      by_cases ia : i = a
      · subst ia; simp [hab, hba, hr, hr']; ring
      · by_cases ib : i = j
        · subst ib; simp [hba, hr, hr']
        · simp [ia, ib]
    · rw [ite_eq_right jb, hb]
      simp only [ja, jb, and_false, or_false, ite_false]
      split_ifs <;> simp_all

end bent

/-- A configuration whose energy differs from the bound by a multiple of `profile k p s - 1`. -/
lemma exists_bent (hm : 1 ≤ m) (hmd : m < d) (hN : N = k * d + m) {p s : ℝ} (hp : 0 < p) (h0 : 0 < s)
    (h1 : s < 1) : ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      offEnergy p v = repeatedEnergy k d m + 2 * k * (profile k p s - 1) := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) 𝕜
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨d - 1, by omega⟩
  have hab : a ≠ b := by simp only [a, b, ne_eq, Fin.mk.injEq]; omega
  let o : Fin m := ⟨0, by omega⟩
  let r := (1 - s) / 2
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r ≤ 1 := by simp only [r]; linarith
  let J := (Fin k × Fin d) ⊕ Fin m
  let g : Fin N ≃ J := (Fintype.equivFinOfCardEq (by simp [J, hN])).symm
  let u : J → EuclideanSpace 𝕜 (Fin d) := Sum.elim (fun q => bent 𝕜 r a b q.2) fun c => e (Fin.castLE hmd.le c)
  have hu : ∀ j, ‖u j‖ = 1 := by
    rintro (q | c)
    · have := bent_bent (𝕜 := 𝕜) hab hr0 hr1 q.2 q.2
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at this
      have h2 : ‖u (Sum.inl q)‖ ^ 2 = 1 := by exact_mod_cast this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    · exact e.orthonormal.1 _
  refine ⟨fun i => u (g i), fun i => hu _, ?_⟩
  rw [off_eq p fun i => hu _]
  have h2 : ∑ i, ∑ j, ‖(inner 𝕜 (u (g i)) (u (g j)) : 𝕜)‖ ^ p = ∑ i, ∑ j, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p := by
    rw [← g.sum_comp fun i => ∑ j, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p]
    exact sum_congr rfl fun i _ => g.sum_comp fun j => ‖(inner 𝕜 (u (g i)) (u j) : 𝕜)‖ ^ p
  -- the three kinds of pairs
  have t1 : ∑ i, ∑ j, ‖(inner 𝕜 (bent 𝕜 r a b i) (bent 𝕜 r a b j) : 𝕜)‖ ^ p = d + 2 * s ^ p := by
    have : ∀ i j, ‖(inner 𝕜 (bent 𝕜 r a b i) (bent 𝕜 r a b j) : 𝕜)‖ ^ p = (if i = j then 1 else 0) +
        ((if i = a then (if j = b then s ^ p else 0) else 0) +
          if i = b then (if j = a then s ^ p else 0) else 0) := fun i j => by
      rw [bent_bent hab hr0 hr1]
      have hs : ‖2 * (r : 𝕜) - 1‖ = s := by
        rw [show 2 * (r : 𝕜) - 1 = ((2 * r - 1 : ℝ) : 𝕜) by push_cast; ring, RCLike.norm_ofReal, show 2 * r - 1 = -s by simp only [r]; ring, abs_neg, abs_of_pos h0]
      by_cases ij : i = j
      · subst ij
        by_cases ia : i = a
        · simp [ia, hab]
        · simp [ia]
      · by_cases ia : i = a
        · subst ia
          by_cases jb : j = b
          · subst jb; rw [ite_eq_right ij, ite_eq_left (Or.inl ⟨rfl, rfl⟩), hs]; simp [hab]
          · simp [ij, jb, hab, hp.ne']
        · by_cases ib : i = b
          · subst ib
            by_cases ja : j = a
            · subst ja; rw [ite_eq_right ij, ite_eq_left (Or.inr ⟨rfl, rfl⟩), hs]; simp [hab.symm]
            · simp [ij, ja, hab.symm, hp.ne']
          · simp [ij, ia, ib, hp.ne']
    simp only [this, sum_add_distrib]
    simp; ring
  have t2 : ∑ i, ∑ c, ‖(inner 𝕜 (bent 𝕜 r a b i) (e (Fin.castLE hmd.le c)) : 𝕜)‖ ^ p =
      2 * r ^ (p / 2) + (m - 1) := by
    have hro : |√r| ^ p = r ^ (p / 2) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hr0]
      congr 1; ring
    have : ∀ i c, ‖(inner 𝕜 (bent 𝕜 r a b i) (e (Fin.castLE hmd.le c)) : 𝕜)‖ ^ p =
        if c = o then ((if i = a then r ^ (p / 2) else 0) + if i = b then r ^ (p / 2) else 0)
        else if i = Fin.castLE hmd.le c then 1 else 0 := fun i c => by
      rw [bent_basis hab]
      have hcb : Fin.castLE hmd.le c ≠ b := by
        simp only [b, ne_eq, Fin.ext_iff, Fin.val_castLE]; omega
      have hca : Fin.castLE hmd.le c = a ↔ c = o := by simp [a, o, Fin.ext_iff]
      by_cases co : c = o
      · rw [ite_eq_left co]
        have hc := hca.2 co
        by_cases ia : i = a
        · simp [ia, hc, hab, hro]
        · by_cases ib : i = b
          · simp [ib, hc, hab.symm, hro]
          · simp [ia, ib, hc, hp.ne']
      · have hc : Fin.castLE hmd.le c ≠ a := fun h => co (hca.1 h)
        by_cases ia : i = a
        · simp [ia, hc, hcb, co, hc.symm, hp.ne']
        · by_cases ib : i = b
          · simp [ib, hc, hcb, co, hcb.symm, hab.symm, hp.ne']
          · by_cases ic : i = Fin.castLE hmd.le c
            · simp [ia, ib, co, ← ic]
            · simp [ia, ib, co, ic, hp.ne']
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ o), sum_congr rfl fun i _ => this i o,
      sum_congr rfl fun c hc => sum_congr rfl fun i _ => (this i c).trans (ite_eq_right (ne_of_mem_erase hc))]
    simp [sum_add_distrib, card_erase_of_mem, Nat.cast_sub hm]; ring
  have t3 : ∑ c, ∑ c', ‖(inner 𝕜 (e (Fin.castLE hmd.le c)) (e (Fin.castLE hmd.le c')) : 𝕜)‖ ^ p = m := by
    have : ∀ c c', ‖(inner 𝕜 (e (Fin.castLE hmd.le c)) (e (Fin.castLE hmd.le c')) : 𝕜)‖ ^ p =
        if c = c' then 1 else 0 := fun c c' => by
      rw [orthonormal_iff_ite.1 e.orthonormal]
      by_cases h : c = c'
      · simp [h]
      · simp [h, hp.ne']
    simp [this]
  have t4 : ∑ c, ∑ i, ‖(inner 𝕜 (e (Fin.castLE hmd.le c)) (bent 𝕜 r a b i) : 𝕜)‖ ^ p = 2 * r ^ (p / 2) + (m - 1) := by
    rw [sum_comm, ← t2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by rw [norm_inner_symm]
  change ∑ i, ∑ j, ‖(inner 𝕜 (u (g i)) (u (g j)) : 𝕜)‖ ^ p - N = _
  have t5 : ∑ i, ∑ j, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p = k ^ 2 * (d + 2 * s ^ p) +
      2 * k * (2 * r ^ (p / 2) + (m - 1)) + m := by
    simp only [J, Fintype.sum_sum_type, Fintype.sum_prod_type, u, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, t1, t2, t3, t4]
    ring
  rw [h2, t5, repeatedEnergy, profile, hN]
  push_cast; ring

theorem part1 : Part1 𝕜 := by
  intro k p₀ hk hc d m N hm hmd hN
  refine ⟨?_, fun v hv p hp => off_repeated hN hp hv, fun p hp => ?_, fun p hp hpp v hv => ?_⟩
  · obtain ⟨v, -, hv⟩ := exists_repeated (𝕜 := 𝕜) (k := k) hmd hN
    exact ⟨v, hv⟩
  · obtain ⟨s, h0, h1, hs⟩ := crossing_point hk hc
    obtain ⟨v, hv, he⟩ := exists_bent (𝕜 := 𝕜) hm hmd hN (by linarith [hc.1] : 0 < p) h0 h1
    refine ⟨v, hv, ?_⟩
    have h2 := profile_lt hk hp h0 h1
    have h3 : (0 : ℝ) < 2 * k := by have : 0 < k := by omega
                                    positivity
    rw [he]; nlinarith
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) ?_ hp.le hpp
    simpa [hv] using norm_inner_le_norm (𝕜 := 𝕜) (v i) (v j)

end FrameUniform
