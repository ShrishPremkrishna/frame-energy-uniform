import FrameUniform.Coordinates

/-!
# Part 6: the aligned configuration

Every field of `Cfg.Valid` for the configuration of a selection, and the theorem `part6`.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

namespace Groups

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ]
  [Fintype β] [DecidableEq S] [DecidableEq U] [DecidableEq ρ] {g : Groups k p v S U}

lemma mem_rem {i : Fin N} : i ∈ g.rem ↔ (∀ J, i ∉ g.blk J) ∧ ∀ j, i ∉ line v (g.u j) := by
  simp [rem]

lemma rem_sub (J : S) : g.rem ⊆ (g.blk J)ᶜ := fun _ hi => mem_compl.2 ((mem_rem.1 hi).1 J)

/-- The residual pays for the outside contacts of the blocks and for the pairs with a remaining position. -/
lemma R_ge (h : Ctx k m p v) :
    11 * (1 / k * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j +
      1 / k * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j) +
      (2 * ∑ j, ∑ i ∈ g.rem, (line v (g.u j)).card * cost p v (g.u j) i +
        ∑ i ∈ g.rem, ∑ l ∈ g.rem, cost p v i l) ≤ g.R m := by
  obtain ⟨f⟩ := g.exists_planes h
  have hv := h.min.unit
  have hc := fun i l => cost_nonneg (p := p) hv h.scale i l
  have h1 : 11 * (1 / k * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j +
      1 / k * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j) ≤ ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, cost p v i j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun J _ => f.out J)
    rw [← mul_add, ← sum_add_distrib, ← mul_sum, ← mul_assoc, mul_one_div]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    exact (add_comm _ _).trans (sum_insert (f := fun i => ∑ j ∈ (g.blk J)ᶜ, pw p v i j) (g.elig J).y_notin).symm
  have h2 : ∑ j, ∑ i ∈ g.rem, (line v (g.u j)).card * cost p v (g.u j) i ≤
      ∑ j, ∑ i ∈ line v (g.u j), ∑ l, cost p v i l := by
    refine sum_le_sum fun j _ => ?_
    rw [sum_congr rfl fun i hi => sum_congr rfl fun l _ => line_cost (p := p) hv hi l, sum_const, nsmul_eq_mul,
      ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hc _ _)
      (Nat.cast_nonneg _)
  have h3 : ∑ j, ∑ i ∈ g.rem, (line v (g.u j)).card * cost p v (g.u j) i + ∑ i ∈ g.rem, ∑ l ∈ g.rem, cost p v i l ≤
      ∑ i ∈ g.rem, ∑ l, cost p v i l := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [g.split h fun l => cost p v i l]
    have e1 : ∀ j, ∑ l ∈ line v (g.u j), cost p v i l = (line v (g.u j)).card * cost p v (g.u j) i := fun j => by
      rw [sum_congr rfl fun l hl => (cost_symm i l).trans (line_cost (p := p) hv hl i), sum_const, nsmul_eq_mul]
    simp only [e1]
    have e2 : 0 ≤ ∑ J, ∑ l ∈ g.blk J, cost p v i l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
    linarith
  have h4 := h.min.below
  rw [g.R_eq h]
  linarith

lemma Lc_eq (h : Ctx k m p v) : 1 / k * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j =
    ∑ J, ∑ l, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.pl (Sum.inl (l, J))) j := by
  have hv := h.min.unit
  have hk := h.scale.k_pos
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_union (line_disj hv ((g.elig J).b_notin h.scale.k_ge)),
    sum_congr rfl fun i hi => sum_congr rfl fun l _ => line_pw (p := p) hv hi l, sum_const,
    sum_congr rfl fun i hi => sum_congr rfl fun l _ => line_pw (p := p) hv hi l, sum_const, (g.elig J).card_a,
    (g.elig J).card_b, ← smul_add, nsmul_eq_mul, Fin.sum_univ_two, ← mul_assoc, one_div, inv_mul_cancel₀ hk.ne', one_mul]
  rfl

lemma con_sum_le (h : Ctx k m p v) : ∑ j, ∑ i ∈ g.rem, sq v (g.u j) i ≤ 3 * 10 ^ 4 * g.R m := by
  have hk := h.scale.k_pos
  have hc := fun i l => cost_nonneg (p := p) h.min.unit h.scale i l
  have h1 : 0.99 * k * ∑ j, ∑ i ∈ g.rem, cost p v (g.u j) i ≤ g.R m := by
    have e1 := g.R_ge h
    have e2 : 0.99 * k * ∑ j, ∑ i ∈ g.rem, cost p v (g.u j) i ≤
        ∑ j, ∑ i ∈ g.rem, (line v (g.u j)).card * cost p v (g.u j) i := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (g.card_ge' h (Sum.inr j)) (hc _ _)
    have e3 : 0 ≤ ∑ i ∈ g.rem, ∑ l ∈ g.rem, cost p v i l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
    have e4 : 0 ≤ 1 / (k : ℝ) * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _ _)
    have e5 : 0 ≤ 1 / (k : ℝ) * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _ _)
    have e6 : 0 ≤ ∑ j, ∑ i ∈ g.rem, ((line v (g.u j)).card : ℝ) * cost p v (g.u j) i :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hc _ _)
    linarith
  have h2 : ∑ j, ∑ i ∈ g.rem, sq v (g.u j) i ≤ 27778 * k * ∑ j, ∑ i ∈ g.rem, cost p v (g.u j) i := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun i hi => g.u_cost h j i ((mem_rem.1 hi).2 j)
  have := g.R_pos h
  linarith

lemma line_sum_le (h : Ctx k m p v) :
    ∑ j, ∑ J, sq v (g.u j) (g.y J) ≤ 2 * (1 / k * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j) := by
  have hk := h.scale.k_pos
  have hv := h.min.unit
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun J _ => ?_
  have h1 : ∑ j, ∑ i ∈ line v (g.u j), pw p v (g.y J) i ≤ ∑ i ∈ (g.blk J)ᶜ, pw p v (g.y J) i := by
    rw [← sum_biUnion fun j _ j' _ hn => line_disj hv (g.diff j j' hn)]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => pw_nonneg _ _
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
    exact mem_compl.2 fun hJ => g.off j J ((g.elig J).closed hJ (line_symm hv hj))
  have h2 : 0.99 * k * ∑ j, sq v (g.u j) (g.y J) ≤ ∑ j, ∑ i ∈ line v (g.u j), pw p v (g.y J) i := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_congr rfl fun i hi => (pw_symm (p := p) (g.y J) i).trans (line_pw hv hi _), sum_const, nsmul_eq_mul]
    exact mul_le_mul (g.card_ge' h (Sum.inr j)) (sq_le_pw hv h.scale _ _) (sq_nonneg' _ _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ ∑ j, sq v (g.u j) (g.y J) := sum_nonneg fun _ _ => sq_nonneg' _ _
  have h4 := h2.trans h1
  rw [one_div, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, le_inv_mul_iff₀ hk]
  have : 0 ≤ k * ∑ j, sq v (g.u j) (g.y J) := by positivity
  linarith

namespace Frame

variable (f : g.Frame ρ β)

lemma con_eq (j : U) (b : β) : (f.cfg m).con j b = sq v (g.u j) (f.z b) := by
  rw [Cfg.con, f.Hx]; rfl

lemma leak_le (h : Ctx k m p v) :
    ∑ J, (1 - f.c J ^ 2) ≤ 1.02 * (f.cfg m).Ly + 1 / 10 ^ 96 * g.R m := by
  have hk := h.scale.k_pos
  have hk1 := h.scale.k_ge
  have h1 := sum_le_sum fun J (_ : J ∈ univ) => f.leak J
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 := g.R_ge h
  have hc := fun i l => cost_nonneg (p := p) h.min.unit h.scale i l
  have e2 : 0 ≤ ∑ j, ∑ i ∈ g.rem, ((line v (g.u j)).card : ℝ) * cost p v (g.u j) i :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hc _ _)
  have e3 : 0 ≤ ∑ i ∈ g.rem, ∑ l ∈ g.rem, cost p v i l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
  have h3 : 0 ≤ (f.cfg m).Ly :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _ _)
  have h4 : 1.01 * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j = 1.01 * k * (f.cfg m).Ly := by
    simp only [cfg]; field_simp
  have h5 : 202 / (k : ℝ) * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j =
      202 * (f.cfg m).Lc := by simp only [cfg]; ring
  have h6 : 11 * ((f.cfg m).Lc + (f.cfg m).Ly) ≤ g.R m := by
    simp only [cfg]; linarith
  rw [h4, h5] at h1
  have h7 := g.R_pos h
  have h9 : (10 : ℝ) ^ 100 = 10 ^ 4 * 10 ^ 96 := by norm_num
  have h8 : (k - 2) * ∑ J, (1 - f.c J ^ 2) ≤ (k - 2) * (1.02 * (f.cfg m).Ly + 1 / 10 ^ 96 * g.R m) := by
    refine h1.trans ?_
    have e4 : 19 * g.R m ≤ (k - 2) * (1 / 10 ^ 96 * g.R m) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h7.le
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have e6 : (19 : ℝ) * 10 ^ 96 + 2 ≤ 10 ^ 100 := by norm_num
      linarith
    have e5 : 1.01 * k * (f.cfg m).Ly ≤ (k - 2) * (1.02 * (f.cfg m).Ly) := by
      have : (1000 : ℝ) ≤ k := le_trans (by norm_num) hk1
      nlinarith
    linarith
  exact le_of_mul_le_mul_left h8 (by linarith [(le_trans (by norm_num) hk1 : (1000 : ℝ) ≤ k)])

theorem valid (h : Ctx k m p v) (hr : (g.rem.card : ℝ) ≤ 2 * √k * g.R m) : (f.cfg m).Valid := by
  have hv := h.min.unit
  have hk := h.scale.k_pos
  have hR := g.R_pos h
  have hge := g.R_ge h
  have hc := fun i l => cost_nonneg (p := p) hv h.scale i l
  have hLc : 0 ≤ (f.cfg m).Lc :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _ _)
  have hLy : 0 ≤ (f.cfg m).Ly :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _ _)
  constructor
  · exact h.scale.sqrt_ge
  · exact hR
  · exact hLc
  · exact hLy
  · exact h.scale.γ_lower
  · exact h.scale.γ_upper
  · exact h.scale.γ_near
  · exact fun j => g.card_ge h (Sum.inr j)
  · exact fun j => card_le h _
  · exact fun J => isHermitian_mul_conjTranspose_self _
  · exact f.near
  · exact f.t_unit
  · exact f.c_nonneg
  · exact f.c_le
  · exact fun b => (f.e.sum_sq_norm_inner_right _).trans (by rw [hv, one_pow])
  · exact fun J => (f.e.sum_sq_norm_inner_right _).trans (by rw [hv, one_pow])
  · exact f.pos
  · exact fun J l l' => (f.HH _ _).trans (orthonormal_iff_ite.1 (f.ortho J) l l')
  · exact fun j => (f.HH _ _).trans (by simp [Planes.col, inner_self_eq_norm_sq_to_K, hv])
  · have h1 := f.gram_le h
    have h2 : f.H * f.H = gram 𝕜 f.col := by ext c c'; rw [f.HH, gram_apply]
    change k * frobSq (f.H * f.H - 1) ≤ 1 / 10 ^ 96 * g.R m
    rw [h2]
    norm_num at h1 ⊢
    linarith
  · exact fun J l => (f.Hy _ _).trans (f.hy J l)
  · exact f.leak_le h
  · rw [Fintype.card_congr f.z, Fintype.card_coe]; exact hr
  · refine le_trans (le_of_eq ?_) (g.con_sum_le h)
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_z f.z]
    exact sum_congr rfl fun b _ => f.con_eq j b
  · have h1 : ∑ i : Fin 2 × S, ∑ b, ‖((f.cfg m).H * (f.cfg m).xa) (Sum.inl i) b‖ ^ 2 =
        ∑ J, ∑ i ∈ g.rem, ∑ l, ‖(inner 𝕜 (f.w J l) (v i) : 𝕜)‖ ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_comm, ← sum_z f.z]
      exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by rw [f.Hx]; rfl
    rw [h1]
    have h2 : (f.cfg m).Lc = _ := Lc_eq h
    rw [h2, mul_sum]
    refine sum_le_sum fun J _ => ?_
    refine (sum_le_sum fun i _ => f.plane_le h J (v i)).trans ?_
    rw [← mul_sum, sum_comm]
    have h3 : ∀ l, ∑ i ∈ g.rem, ‖(inner 𝕜 (v (g.pl (Sum.inl (l, J)))) (v i) : 𝕜)‖ ^ 2 ≤
        ∑ i ∈ (g.blk J)ᶜ, pw p v (g.pl (Sum.inl (l, J))) i := fun l =>
      (sum_le_sum fun i _ => sq_le_pw hv h.scale _ i).trans
        (sum_le_sum_of_subset_of_nonneg (rem_sub J) fun _ _ _ => pw_nonneg _ _)
    have h4 := sum_le_sum fun l (_ : l ∈ univ) => h3 l
    exact mul_le_mul (by norm_num) h4 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by norm_num)
  · have h1 : ∀ j J, ‖((f.cfg m).H * (f.cfg m).ya) (Sum.inr j) J‖ ^ 2 = sq v (g.u j) (g.y J) := fun j J => by
      rw [f.Hy]; rfl
    simp only [h1]
    exact g.line_sum_le h
  · exact fun j b => by
      rw [f.con_eq]; exact g.u_sep h j _ ((mem_rem.1 (f.z b).2).2 j)
  · have e2 : 0 ≤ ∑ j, ∑ i ∈ g.rem, ((line v (g.u j)).card : ℝ) * cost p v (g.u j) i :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hc _ _)
    have e3 : 0 ≤ ∑ i ∈ g.rem, ∑ l ∈ g.rem, cost p v i l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
    simp only [cfg]; linarith
  · have h1 := quadTr_total h.min f.e f.X fun _ _ => rfl
    rw [f.total_eq h]
    change _ ≤ quadTr k (f.X * f.Xᴴ)
    rw [h1, g.total_eq h, add_comm]
    exact add_le_add le_rfl (sum_le_sum fun J _ => f.inside J)
  · refine le_trans ?_ hge
    refine add_le_add le_rfl ?_
    have h1 : ∑ b, ∑ b', Real.negMulLog (‖((f.cfg m).xᴴ * (f.cfg m).x) b b'‖ ^ 2) =
        ∑ i ∈ g.rem, ∑ l ∈ g.rem, Real.negMulLog (sq v i l) := by
      rw [← sum_z f.z]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_z f.z]
      refine sum_congr rfl fun b' _ => ?_
      congr 3
      rw [← f.e.sum_inner_mul_inner, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply]
      change star (inner 𝕜 (f.e i) (v (f.z b))) * _ = _
      rw [RCLike.star_def, inner_conj_symm]; rfl
    have h2 : ∀ j, ∑ b, ((f.cfg m).n j : ℝ) * Real.negMulLog ((f.cfg m).con j b) =
        ∑ i ∈ g.rem, (line v (g.u j)).card * Real.negMulLog (sq v (g.u j) i) := fun j => by
      rw [← sum_z f.z]; exact sum_congr rfl fun b _ => by rw [f.con_eq]; rfl
    rw [h1, sum_congr rfl fun j _ => h2 j]
    have h3 := fun i l => cost_ge (p := p) (v := v) h.scale i l
    change k * (1 - p / 2) / k * _ ≤ _
    rw [mul_add, mul_left_comm]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
    · rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h3 _ _) (Nat.cast_nonneg _)
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun l _ => h3 _ _

/-- The configuration is the original one in other coordinates. -/
noncomputable def realization (h : Ctx k m p v) (hu : ∀ j b y, ¬ Eligible k v (g.u j) b y) :
    Realization k v (f.cfg m) where
  e := f.e
  pu := g.u
  pb b := f.z b
  py := g.y
  k_eq := rfl
  hu j := f.hcol (Sum.inr j)
  hb _ _ := rfl
  hy _ _ := rfl
  hn _ := rfl
  far j j' hj := far_le h (c := Sum.inr j) (c' := Sum.inr j') (by simpa using hj)
  cover i := by
    by_cases h1 : i ∈ g.rem
    · exact Or.inr (Or.inl ⟨f.z.symm ⟨i, h1⟩, by simp⟩)
    rw [mem_rem, not_and_or] at h1
    push Not at h1
    rcases h1 with ⟨J, hJ⟩ | hj
    · rw [blk, block, mem_insert, mem_union] at hJ
      refine Or.inr (Or.inr ?_)
      rcases hJ with rfl | hJ | hJ
      · exact Or.inl ⟨J, rfl⟩
      · refine Or.inr fun j => ?_
        rw [sq_symm, line_sq h.min.unit hJ]
        exact far_le h (c := Sum.inl (0, J)) (c' := Sum.inr j) (by simp)
      · refine Or.inr fun j => ?_
        rw [sq_symm, line_sq h.min.unit hJ]
        exact far_le h (c := Sum.inl (1, J)) (c' := Sum.inr j) (by simp)
    · exact Or.inl hj
  unselected := hu
where
  far_le (h : Ctx k m p v) {c c' : Col S U} (hc : c ≠ c') : sq v (g.pl c) (g.pl c') ≤ 1 / 10 ^ 60 := by
    refine (g.pl_far h hc).trans ?_
    have := h.scale.sqrt_ge'
    rw [div_le_div_iff₀ h.scale.sqrt_pos (by positivity)]
    norm_num at this ⊢; linarith

end Frame

end Groups

theorem part6 : Part6 𝕜 := by
  intro h7 k d m N p v hs hm hr hsep hdata hapart
  have h : Ctx k m p v := ⟨hs, hm, hr, hsep, hdata, hapart⟩
  obtain ⟨s, u, g, h1, h2, h3⟩ := Groups.exists_groups h
  obtain ⟨r, ⟨f⟩⟩ := g.exists_frame h h7 (by simpa [Col, mul_comm] using h1)
  exact ⟨s, u, r, _, f.cfg m, f.valid h h2, ⟨f.realization h h3⟩⟩

end FrameUniform
