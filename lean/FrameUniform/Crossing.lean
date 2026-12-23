import FrameUniform.Interface
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Part 2: the crossing exists, is unique and satisfies (4)
-/

namespace FrameUniform

open Set

variable {k : ℕ}

/-- At a crossing the smallest value is taken inside. -/
lemma crossing_point (hk : 2 ≤ k) {p : ℝ} (h : IsCrossing k p) :
    ∃ s, 0 < s ∧ s < 1 ∧ profile k p s = 1 := by
  obtain ⟨h1, h2, ⟨s, ⟨hs0, hs1⟩, hs⟩, -⟩ := h
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨s, hs0.lt_of_ne ?_, hs1.lt_of_ne ?_, hs⟩
  · rintro rfl
    rw [profile, Real.zero_rpow (by linarith), mul_zero, zero_add, sub_zero, one_div,
      Real.inv_rpow (by norm_num)] at hs
    have h3 : (2 : ℝ) ^ (p / 2) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h4 : (0 : ℝ) < 2 ^ (p / 2) := by positivity
    rw [Real.rpow_one] at h3
    field_simp at hs
    linarith
  · rintro rfl
    rw [profile, sub_self, zero_div, Real.zero_rpow (by linarith), Real.one_rpow] at hs
    linarith

/-- The profile decreases strictly in the exponent. -/
lemma profile_lt (hk : 2 ≤ k) {p q s : ℝ} (hpq : p < q) (h0 : 0 < s) (h1 : s < 1) :
    profile k q s < profile k p s := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 := Real.rpow_lt_rpow_of_exponent_gt h0 h1 hpq
  have h3 : ((1 - s) / 2) ^ (q / 2) < ((1 - s) / 2) ^ (p / 2) :=
    Real.rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith) (by linarith)
  have h4 := mul_lt_mul_of_pos_left h2 hk0
  rw [profile, profile]; linarith

lemma crossing_unique (hk : 2 ≤ k) {p q : ℝ} (hp : IsCrossing k p) (hq : IsCrossing k q) : p = q := by
  have key : ∀ {p q : ℝ}, IsCrossing k p → IsCrossing k q → ¬ p < q := fun {p q} hp hq h => by
    obtain ⟨s, h0, h1, hs⟩ := crossing_point hk hp
    have h2 := profile_lt hk h h0 h1
    have h3 := hq.2.2.2 ⟨s, ⟨h0.le, h1.le⟩, rfl⟩
    linarith
  exact le_antisymm (not_lt.1 (key hq hp)) (not_lt.1 (key hp hq))

/-- The profile, extended to all real numbers. -/
noncomputable def profExt (k : ℕ) (p s : ℝ) : ℝ :=
  k * (max s 0) ^ (max p 1) + 2 * (max ((1 - s) / 2) 0) ^ (max p 1 / 2)

lemma profExt_cont (k : ℕ) : Continuous fun x : ℝ × ℝ => profExt k x.1 x.2 := by
  unfold profExt
  refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
  · refine Continuous.rpow (by fun_prop) (by fun_prop) fun x => Or.inr ?_
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  · refine Continuous.rpow (by fun_prop) (by fun_prop) fun x => Or.inr ?_
    exact half_pos (lt_of_lt_of_le one_pos (le_max_right _ _))

lemma profExt_inf (k : ℕ) : Continuous fun p => sInf (profExt k p '' Icc 0 1) :=
  (isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sInf (f := profExt k) (profExt_cont k)

lemma crossing_exists (hk : 2 ≤ k) : ∃ p, IsCrossing k p := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hfp : ∀ p s, 1 ≤ p → s ∈ Icc (0 : ℝ) 1 → profExt k p s = profile k p s := fun p s hp hs => by
    simp only [profExt, profile]
    rw [max_eq_left hp, max_eq_left hs.1, max_eq_left (by linarith [hs.2])]
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hc : Continuous fun p => sInf (profExt k p '' Icc 0 1) := profExt_inf k
  have hleast : ∀ p, 1 ≤ p → IsLeast (profile k p '' Icc 0 1) (sInf (profExt k p '' Icc 0 1)) := fun p hp => by
    have : profExt k p '' Icc 0 1 = profile k p '' Icc 0 1 := image_congr fun s hs => hfp p s hp hs
    have h1 : Continuous (profExt k p) :=
      Continuous.comp (g := fun x : ℝ × ℝ => profExt k x.1 x.2) (f := fun s => (p, s)) (profExt_cont k) (by fun_prop)
    have h0 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
    have h2 : IsCompact (profExt k p '' Icc 0 1) := hK.image h1
    obtain ⟨y, hy⟩ := h2.exists_isLeast (h0.image _)
    rw [hy.csInf_eq, ← this]
    exact hy
  have h1 : 1 < sInf (profExt k 1 '' Icc 0 1) := by
    obtain ⟨s, hs, he⟩ := (hleast 1 le_rfl).1
    rw [← he, profile, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h2 : (1 - s) * (1 / √2) ≤ √((1 - s) / 2) := by
      rw [Real.sqrt_div (by linarith [hs.2]), mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.le_sqrt_of_sq_le (by nlinarith [hs.1, hs.2])
    have h3 : 0.7 ≤ 1 / √2 := by
      rw [le_div_iff₀ (by positivity)]
      have : √2 ≤ 1.42 := Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith [hs.2] : 0 ≤ 1 - s)
    have h5 := mul_le_mul_of_nonneg_right hk2 hs.1
    linarith [hs.1]
  have h2 : sInf (profExt k 2 '' Icc 0 1) < 1 := by
    have h3 : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 : 0 < 1 / (2 * (k : ℝ)) := by positivity
    refine lt_of_le_of_lt ((hleast 2 one_le_two).2 ⟨1 / (2 * k), ⟨h4.le, h3⟩, rfl⟩) ?_
    rw [profile, div_self two_ne_zero, Real.rpow_one, Real.rpow_two]
    have h5 : (k : ℝ) * (1 / (2 * k)) ^ 2 = 1 / 2 * (1 / (2 * k)) := by field_simp
    rw [h5]; linarith
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' one_le_two hc.continuousOn ⟨h2.le, h1.le⟩
  have he' : sInf (profExt k p '' Icc 0 1) = 1 := he
  refine ⟨p, hp.1.lt_of_ne ?_, hp.2.lt_of_ne ?_, (by have := hleast p hp.1; rwa [he'] at this)⟩
  · rintro rfl; exact h1.ne' he'
  · rintro rfl; exact h2.ne he'

/-- The equations (3), solved for the smaller exponent. -/
lemma crossing_eqs (hk : 2 ≤ k) {p : ℝ} (h : IsCrossing k p) : ∃ s, 0 < s ∧ s < 1 ∧
    ((1 - s) / 2) ^ (1 - p / 2) = 1 - s / 2 ∧ (k : ℝ) * s ^ (p - 1) * (2 - s) = 1 := by
  obtain ⟨s, h0, h1, hs⟩ := crossing_point hk h
  refine ⟨s, h0, h1, ?_⟩
  have hr : 0 < (1 - s) / 2 := by linarith
  have hmin : IsLocalMin (profile k p) s := by
    filter_upwards [Icc_mem_nhds h0 h1] with t ht
    rw [hs]; exact h.2.2.2 ⟨t, ht, rfl⟩
  have hd : HasDerivAt (profile k p) (k * (p * s ^ (p - 1)) +
      2 * (-1 / 2 * (p / 2) * ((1 - s) / 2) ^ (p / 2 - 1))) s := by
    have e1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl h0.ne')).const_mul (k : ℝ)
    have e2 : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) s := ((hasDerivAt_id s).const_sub 1).div_const 2
    exact e1.add ((e2.rpow_const (Or.inl hr.ne')).const_mul 2)
  have h2 := hmin.hasDerivAt_eq_zero hd
  have hp : 0 < p := by linarith [h.1]
  set A := s ^ (p - 1)
  set B := ((1 - s) / 2) ^ (p / 2 - 1)
  have h3 : 2 * k * A = B := by
    have : p * (2 * k * A - B) = 0 := by linear_combination 2 * h2
    linarith [(mul_eq_zero.1 this).resolve_left hp.ne']
  have h4 : s ^ p = s * A := by
    rw [← Real.rpow_one_add' h0.le (by linarith)]; congr 1; ring
  have h5 : ((1 - s) / 2) ^ (p / 2) = (1 - s) / 2 * B := by
    rw [← Real.rpow_one_add' hr.le (by linarith)]; congr 1; ring
  rw [profile, h4, h5] at hs
  have h6 : B * (1 - s / 2) = 1 := by linear_combination hs - s / 2 * h3
  constructor
  · rw [show 1 - p / 2 = -(p / 2 - 1) by ring, Real.rpow_neg hr.le]
    exact inv_eq_of_mul_eq_one_right h6
  · linear_combination h6 + (1 - s / 2) * h3

lemma logs {s δ : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) (hsδ : s ≤ δ) : 0 ≤ -Real.log (1 - s) ∧
    -Real.log (1 - s) ≤ 2 * δ ∧ s / 2 ≤ -Real.log (1 - s / 2) ∧ -Real.log (1 - s / 2) ≤ s / 2 * (1 + s) := by
  have hr : 0 < 1 - s := by linarith
  have l1 : 0 ≤ -Real.log (1 - s) := by have := Real.log_le_sub_one_of_pos hr; linarith
  have l2 : -Real.log (1 - s) ≤ 2 * δ := by
    have h3 := Real.one_sub_inv_le_log_of_pos hr
    have h4 : (1 - s)⁻¹ ≤ 1 + 2 * s := by
      rw [inv_le_comm₀ hr (by linarith), ← one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have l3 : s / 2 ≤ -Real.log (1 - s / 2) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - s / 2 by linarith); linarith
  have l4 : -Real.log (1 - s / 2) ≤ s / 2 * (1 + s) := by
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - s / 2 by linarith)
    have h4 : (1 - s / 2)⁻¹ ≤ 1 + s / 2 * (1 + s) := by
      rw [inv_le_comm₀ (by linarith) (by nlinarith), ← one_div, div_le_iff₀ (by nlinarith)]
      nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
    linarith
  exact ⟨l1, l2, l3, l4⟩

lemma final {γ δ ε η : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 10 ^ 9) (hε2 : ε ≤ 1 / 10 ^ 9) (hδ1 : δ ≤ η)
    (hε1 : ε ≤ η) (up : Real.log 2 * γ ≤ 1 / 4 + 2 * δ) (lo : 1 / 4 - ε - 2 * δ ≤ Real.log 2 * γ) :
    0.36 ≤ γ ∧ γ ≤ 0.361 ∧ |4 * (Real.log 2 * γ) - 1| ≤ 20 * η := by
  have h1 : Real.log 2 * γ ≤ 0.6931471808 * γ := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hγ0.le
  have h2 : 0.6931471803 * γ ≤ Real.log 2 * γ := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hγ0.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- The estimates (4), with `η` in place of `10 ^ (-200)`. -/
lemma estimates {p η : ℝ} (h2 : 2 ≤ k) (h : IsCrossing k p) (hη : η ≤ 1 / 10 ^ 9) (hδ1 : 1 / (k : ℝ) ≤ η)
    (hε1 : Real.log (2 * k) / k ≤ η) : 1 - p / 2 ≤ 1 / k ∧ 0.36 ≤ k * (1 - p / 2) ∧ k * (1 - p / 2) ≤ 0.361 ∧
      |4 * (Real.log 2 * (k * (1 - p / 2))) - 1| ≤ 20 * η := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨s, h0, h1, e1, e2⟩ := crossing_eqs h2 h
  obtain ⟨hp1, hp2, -⟩ := h
  set u := 1 - p / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  set δ := 1 / (k : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hkδ : k * δ = 1 := by rw [hδ]; field_simp
  have hδ2 : δ ≤ 1 / 10 ^ 9 := hδ1.trans hη
  have hA : s ≤ s ^ (p - 1) := by
    conv_lhs => rw [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith)
  have hs1 : k * s ≤ 1 / (2 - s) := by
    rw [le_div_iff₀ (by linarith), ← e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hk0.le) (by linarith)
  have hsδ : s ≤ δ := by
    rw [hδ, le_div_iff₀ hk0]
    have : 1 / (2 - s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  -- the exponent
  set L := Real.log 2
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hr : 0 < 1 - s := by linarith
  have e3 : u * (L - Real.log (1 - s)) = -Real.log (1 - s / 2) := by
    have := congrArg Real.log e1
    rw [Real.log_rpow (by linarith), Real.log_div hr.ne' two_ne_zero] at this
    linarith
  obtain ⟨l1, l2, l3, l4⟩ := logs h0 (by linarith) hsδ
  set γ := k * u with hγ
  have hγ0 : 0 < γ := by positivity
  have hks : k * s ≤ 1 / 2 + δ := by
    refine hs1.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have up : L * γ ≤ 1 / 4 + 2 * δ := by
    have h3 : u * L ≤ s / 2 * (1 + s) := by nlinarith
    calc L * γ = k * (u * L) := by rw [hγ]; ring
      _ ≤ k * (s / 2 * (1 + s)) := mul_le_mul_of_nonneg_left h3 hk0.le
      _ = k * s / 2 * (1 + s) := by ring
      _ ≤ (1 / 2 + δ) / 2 * (1 + δ) := by gcongr
      _ ≤ _ := by nlinarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have huδ : u ≤ δ := by
    rw [hδ, le_div_iff₀ hk0]; linarith
  set ε := Real.log (2 * k) / k with hε
  have lo1 : -(2 * Real.log (2 * k)) ≤ Real.log s := by
    have h3 := congrArg Real.log e2
    have hs' : 0 < s ^ (p - 1) := by positivity
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul hk0.ne' hs'.ne', Real.log_rpow h0, Real.log_one] at h3
    have h4 : Real.log (2 - s) ≤ L := Real.log_le_log (by linarith) (by linarith)
    have h5 : Real.log (2 * k) = L + Real.log k := Real.log_mul two_ne_zero hk0.ne'
    have h6 : Real.log s ≤ 0 := Real.log_nonpos h0.le h1.le
    have h7 : 1 / 2 ≤ p - 1 := by rw [hu] at huδ; linarith
    nlinarith
  have lo2 : 1 / 2 - 2 * ε ≤ k * s := by
    have h3 : s = s ^ (p - 1) * s ^ (2 * u) := by
      rw [← Real.rpow_add h0]
      conv_lhs => rw [← Real.rpow_one s]
      congr 1; rw [hu]; ring
    have h4 : 1 - 4 * ε ≤ s ^ (2 * u) := by
      rw [Real.rpow_def_of_pos h0]
      refine le_trans ?_ (Real.add_one_le_exp _)
      have h5 := mul_le_mul_of_nonneg_left lo1 hu0.le
      have h6 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by have : (2 : ℝ) ≤ k := by exact_mod_cast h2
                                                            linarith)
      have h7 : u * Real.log (2 * k) ≤ ε := by
        rw [hε, div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left huδ h6
      linarith
    have h5 : 1 / 2 ≤ k * s ^ (p - 1) := by
      rw [div_le_iff₀ two_pos]
      have : 0 < k * s ^ (p - 1) := by positivity
      nlinarith
    have h6 : 0 ≤ s ^ (2 * u) := by positivity
    have h7 : k * s = k * s ^ (p - 1) * s ^ (2 * u) := by rw [mul_assoc, ← h3]
    have h8 := mul_le_mul_of_nonneg_right h5 h6
    linarith
  have lo : 1 / 4 - ε - 2 * δ ≤ L * γ := by
    have h3 : k * (s / 2) ≤ k * (u * (L - Real.log (1 - s))) := mul_le_mul_of_nonneg_left (e3 ▸ l3) hk0.le
    have h4 : k * (u * (L - Real.log (1 - s))) = L * γ + γ * -Real.log (1 - s) := by rw [hγ]; ring
    have h5 : γ * -Real.log (1 - s) ≤ 1 * (2 * δ) := mul_le_mul hγ1 l2 l1 zero_le_one
    linarith
  have hε2 : ε ≤ 1 / 10 ^ 9 := hε1.trans hη
  exact ⟨huδ, final hγ0 hδ0 hδ2 hε2 hδ1 hε1 up lo⟩

lemma scale_of {p : ℝ} (hk : (10 : ℝ) ^ 100 ≤ Real.log k) (h2 : 2 ≤ k) (h : IsCrossing k p) : Scale k p := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK : (10 : ℝ) ^ 500 ≤ k := by
    rw [← Real.log_le_log_iff (by positivity) hk0, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    refine le_trans ?_ hk
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    norm_num
  have hS : (10 : ℝ) ^ 250 ≤ √k := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hK)
    rw [← pow_mul]
  have hSS : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  have hS0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hlog : Real.log (2 * k) ≤ 10 ^ 2 * √k := by
    have h3 := Real.log_le_sub_one_of_pos hS0
    have h4 : Real.log (2 * k) = Real.log 2 + 2 * Real.log √k := by
      rw [Real.log_mul two_ne_zero hk0.ne', Real.log_sqrt hk0.le]; ring
    have h5 := Real.log_two_lt_d9
    have h6 : (1 : ℝ) ≤ √k := le_trans (one_le_pow₀ (by norm_num)) hS
    rw [h4]; linarith
  have hlogk : Real.log (2 * k) ≤ k / 10 ^ 200 := by
    refine hlog.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 10 ^ 2 * √(k : ℝ) * 10 ^ 200 = √k * 10 ^ 202 := by ring
      _ ≤ √k * √k := mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hS) hS0.le
      _ = k := hSS
  have hδ1 : 1 / (k : ℝ) ≤ 1 / 10 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hK)
  have hε1 : Real.log (2 * k) / k ≤ 1 / 10 ^ 200 := by
    rw [div_le_iff₀ hk0]; exact hlogk.trans (le_of_eq (by ring))
  obtain ⟨r1, r2, r3, r4⟩ := estimates h2 h (by norm_num) hδ1 hε1
  refine ⟨h, hk, le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hS, hlogk, ?_, r2, r3, ?_⟩
  · clear hK hS hlog hlogk hδ1 hε1
    have : 2 / (k : ℝ) = 2 * (1 / k) := by ring
    rw [this]; linarith
  · rw [show 2 * (2 * Real.log 2) * (k * (1 - p / 2)) = 4 * (Real.log 2 * (k * (1 - p / 2))) by ring]
    exact r4.trans (by norm_num)

theorem part2 : Part2 := by
  intro k hk
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    have h0 : 0 < Real.log k := lt_of_lt_of_le (by positivity) hk
    rcases this with rfl | rfl <;> simp at h0
  obtain ⟨p, hp⟩ := crossing_exists hk2
  exact ⟨p, scale_of hk hk2 hp, fun q hq => crossing_unique hk2 hq hp⟩

end FrameUniform
