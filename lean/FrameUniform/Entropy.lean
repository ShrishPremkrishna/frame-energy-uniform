import FrameUniform.Missing

/-!
# Part 10: the entropy pays for all coordinates, (26) and (27)
-/

namespace FrameUniform

open Finset Matrix

variable {𝕜 : Type} [RCLike 𝕜]

namespace Cfg

variable {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] {c : Cfg 𝕜 S U ρ β}

namespace Valid

variable (h : c.Valid)
include h

/-- (26). -/
lemma gap_large (h9 : Part9) (b : β) (hb : c.Large b) : 2 * Real.log 2 * (c.rest b * (1 - c.rest b)) +
    1 / 6 * ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 ≤ c.gap b := by
  classical
  have h1 := h9.vector (Option U) (fun o => o.elim (c.rest b) fun j => c.p j b)
    (fun o => by cases o with
      | none => exact h.rest_nonneg b
      | some j => exact h.p_nonneg j b)
    (by rw [Fintype.sum_option]; simp only [Option.elim]; unfold rest; ring)
  rw [Fintype.sum_option, Fintype.sum_option] at h1
  simp only [Option.elim] at h1
  have h2 : 0 ≤ c.rest b * (1 - c.rest b) * (1 - 2 * c.rest b) ^ 2 :=
    mul_nonneg (mul_nonneg (h.rest_nonneg b) (sub_nonneg.2 (h.rest_le_one b))) (sq_nonneg _)
  rw [gap, ite_eq_left hb]
  have h3 : pointGap (c.rest b) = c.rest b * ell (c.rest b) - 2 * Real.log 2 * (c.rest b * (1 - c.rest b)) := rfl
  rw [h3] at h1
  linarith

lemma gap_small (h9 : Part9) (b : β) (hb : ¬ c.Large b) : 0.3 * ∑ j, c.p j b * (1 - c.p j b) ≤ c.gap b := by
  rw [gap, ite_eq_right hb, add_zero, mul_sum]
  refine sum_le_sum fun j _ => h9.point _ (h.p_nonneg j b) ?_
  by_contra hj
  exact hb ⟨j, not_le.1 hj⟩

lemma gap_nonneg (h9 : Part9) (b : β) : 0 ≤ c.gap b := by
  have h2 : ∀ j, 0 ≤ c.p j b * (1 - c.p j b) := fun j => mul_nonneg (h.p_nonneg j b) (sub_nonneg.2 (h.p_le_one j b))
  by_cases hb : c.Large b
  · refine le_trans ?_ (h.gap_large h9 b hb)
    have h3 := h.rest_nonneg b
    have h4 := sub_nonneg.2 (h.rest_le_one b)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h6 : 0 ≤ ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (h2 j) (sq_nonneg _)
    positivity
  · exact le_trans (mul_nonneg (by norm_num) (sum_nonneg fun j _ => h2 j)) (h.gap_small h9 b hb)

/-- The inequality before (27). -/
lemma residual_ge (h9 : Part9) (q : c.QuadBounds) :
    ∑ j, c.V j + 8 * (c.Lc + c.Ly) + 0.7 * ∑ b, c.gap b - 1 / 10 ^ 41 * c.R ≤ c.R := by
  classical
  have h1 := h.entropy
  have h2 := h.line_entropy h9 q
  have h3 := h.missing h9 q
  have hk := h.k_pos
  have hR := h.R_pos
  set N1 := ∑ j, ∑ b, c.n j * Real.negMulLog (c.con j b)
  set N2 := ∑ b, ∑ b', Real.negMulLog (‖(c.xᴴ * c.x) b b'‖ ^ 2)
  set E1 := ∑ j, ∑ b, c.p j b * ell (c.p j b) with hE1
  set E2 := ∑ b, if c.Large b then c.rest b * ell (c.rest b) else 0 with hE2
  set V := ∑ j, c.V j with hV
  set G := ∑ b, c.gap b with hG
  have hγ : 0 ≤ c.γ := le_trans (by norm_num) h.γ_lower
  have h4 : 2 * E1 + 2 * E2 - 6 * (c.Ps + c.Ystar) - 2 / 10 ^ 41 * c.R ≤ (2 * N1 + N2) / c.k := by
    rw [le_div_iff₀ hk]
    have h10 : 0 ≤ c.k * c.R := by positivity
    norm_num at h2 h3 ⊢
    linarith
  have h5 : E1 + E2 = 2 * Real.log 2 * V + G := by
    have e1 : E1 = 2 * Real.log 2 * V + ∑ b, ∑ j, pointGap (c.p j b) := by
      rw [sum_comm (s := (univ : Finset β)), hE1, hV]
      simp only [Cfg.V, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by unfold pointGap; ring
    rw [e1, hE2, hG]
    simp only [gap, sum_add_distrib]
    ring
  have h6 : c.γ / c.k * (2 * N1 + N2) = c.γ * ((2 * N1 + N2) / c.k) := by ring
  rw [h6] at h1
  have h7 := mul_le_mul_of_nonneg_left h4 hγ
  have V0 : 0 ≤ V := sum_nonneg fun j _ => h.V_nonneg j
  have V1 : V ≤ 10 ^ 5 * c.R := by
    have e1 : V ≤ c.P := sum_le_sum fun j _ => sum_le_sum fun b _ =>
      mul_le_of_le_one_right (sq_nonneg _) (by linarith [h.p_nonneg j b])
    have := q.P_le
    norm_num at this ⊢; linarith
  have G0 : 0 ≤ G := sum_nonneg fun b _ => h.gap_nonneg h9 b
  have h8 : V - 1 / 10 ^ 100 * c.R ≤ 2 * (2 * Real.log 2) * c.γ * V := by
    have e1 := mul_le_mul_of_nonneg_right (abs_le.1 h.γ_near).1 V0
    norm_num at e1 V1 ⊢; linarith
  have h11 : 0.36 * G ≤ c.γ * G := mul_le_mul_of_nonneg_right h.γ_lower G0
  have W0 : 0 ≤ c.Ps + c.Ystar := add_nonneg (by rw [← sum_ps]; exact sum_nonneg fun b _ => ps_nonneg b) h.Ystar_nonneg
  have h12 : c.γ * (c.Ps + c.Ystar) ≤ 0.361 * (c.Ps + c.Ystar) := mul_le_mul_of_nonneg_right h.γ_upper W0
  have h13 : c.γ * c.R ≤ 0.361 * c.R := mul_le_mul_of_nonneg_right h.γ_upper hR.le
  have h14 := q.Ps_le
  have h15 : c.γ * (2 * E1 + 2 * E2 - 6 * (c.Ps + c.Ystar) - 2 / 10 ^ 41 * c.R) =
      2 * (2 * Real.log 2) * c.γ * V + 2 * (c.γ * G) - 6 * (c.γ * (c.Ps + c.Ystar)) - 2 / 10 ^ 41 * (c.γ * c.R) := by
    rw [show 2 * E1 + 2 * E2 = 2 * (E1 + E2) by ring, h5]; ring
  rw [h15] at h7
  have L1 := h.Lc_nonneg
  have L2 := h.Ly_nonneg
  norm_num at h7 h8 h11 h12 h13 h14 ⊢
  linarith

/-- Part 10. -/
theorem entropyBounds (h9 : Part9) (q : c.QuadBounds) : c.EntropyBounds := by
  have h1 := h.residual_ge h9 q
  have h2 := q.main
  have h3 := h.R_pos
  have G0 : 0 ≤ ∑ b, c.gap b := sum_nonneg fun b _ => h.gap_nonneg h9 b
  have Q0 := h.Q_nonneg
  have L1 := h.Lc_nonneg
  have L2 := h.Ly_nonneg
  have h4 : c.Q + (c.Lc + c.Ly) + ∑ b, c.gap b ≤ 1 / 10 ^ 40 * c.R := by
    norm_num at h1 h2 ⊢; linarith
  refine ⟨h.con_near q, h.gap_large h9, h.gap_small h9, h4, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · norm_num at h2 h4 ⊢; linarith
    · norm_num at h1 h4 ⊢; linarith
  · have h5 := q.e_le
    have h6 := q.Ps_le
    have h7 : 0 ≤ c.Ps := by rw [← sum_ps]; exact sum_nonneg fun b _ => ps_nonneg b
    norm_num at h4 h5 h6 ⊢; linarith

end Valid

end Cfg

/-- Part 10. -/
theorem part10 : Part10 𝕜 := fun _ _ _ _ _ h9 h q => h.entropyBounds h9 q

end FrameUniform
