import FrameUniform.Main

/-!
# Uniqueness below the crossing

If the energy at some `p < p₀` is the smallest possible, then it cannot decrease between `p` and `p₀`. So every
absolute value of an inner product is zero or one, the energy is the same for all exponents, and the equality case for
the exponent one gives a repeated basis.
-/

namespace FrameUniform

open Finset FrameEnergy

variable {𝕜 : Type} [RCLike 𝕜]

/-- A power of a number in `[0, 1]` that is the same for two exponents belongs to zero or one. -/
lemma zero_or_one_of_rpow_le {x p q : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hpq : p < q) (h : x ^ p ≤ x ^ q) :
    x = 0 ∨ x = 1 := by
  by_contra! hx
  exact absurd h (not_le.2 (Real.rpow_lt_rpow_of_exponent_gt (h0.lt_of_ne' hx.1) (h1.lt_of_ne hx.2) hpq))

/-- Below the crossing the repeated bases are the only minimizers. -/
theorem uniquenessTheorem : UniquenessTheorem 𝕜 := by
  intro k hk p₀ hc d m N hm hmd hN p hp hpp v hv
  obtain ⟨p₁, -, hu, -, H⟩ := transitionTheorem (𝕜 := 𝕜) k hk
  obtain ⟨-, hrep, hmin, -⟩ := H d m N hm hmd hN
  refine ⟨fun he => ?_, fun h => hrep v h p hp⟩
  have hk1 : 1 ≤ k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    norm_num at hk
  have h1 : ∀ i j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ≤ 1 := fun i j => by
    simpa [hv] using norm_inner_le_norm (𝕜 := 𝕜) (v i) (v j)
  have hle : ∀ i, ∀ j ∈ univ.erase i,
      ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p₀ ≤ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p := fun i j _ =>
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (h1 i j) hp.le hpp.le
  have heq : offEnergy p₀ v = offEnergy p v :=
    le_antisymm (sum_le_sum fun i _ => sum_le_sum (hle i))
      (he.trans_le (hmin p₀ (hp.trans hpp) (hu p₀ hc).le v hv))
  have h01 : ∀ i, ∀ j ∈ univ.erase i,
      ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 0 ∨ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 1 := fun i j hj => by
    have h2 := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum (hle i)).1 heq i (mem_univ i)
    have h3 := (sum_eq_sum_iff_of_le (hle i)).1 h2 j hj
    exact zero_or_one_of_rpow_le (norm_nonneg _) (h1 i j) hpp h3.ge
  have hone : offEnergy 1 v = repeatedEnergy k d m := by
    rw [← he]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rcases h01 i j hj with h | h
    · rw [h, Real.zero_rpow one_ne_zero, Real.zero_rpow hp.ne']
    · rw [h, Real.one_rpow, Real.one_rpow]
  have hk2 : (1 : ℝ) ≤ 2 * k / (k + 1) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ((vectorTheorem (𝕜 := 𝕜) d k m N hmd hk1 hN 1 one_pos hk2).1 v hv).2.1 ?_
  rw [off_eq 1 hv] at hone
  rw [eq_add_of_sub_eq hone, repeatedEnergy, basisEnergy, hN]
  push_cast; ring

end FrameUniform
