import FrameEnergy.Bound

/-!
# Unit vectors, equality, and the extremal configuration
-/

namespace FrameEnergy

open Finset Module

variable {𝕜 : Type} [RCLike 𝕜] {d k m N : ℕ}

/-- The energy of vectors over `𝕜`. -/
noncomputable def energy (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p

/-- The coordinates with respect to the given vectors. -/
noncomputable def coords (v : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) where
  toFun x := WithLp.toLp 2 fun i => inner 𝕜 (v i) x
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' c x := by ext i; simp [inner_smul_right]

lemma coords_apply (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (x : EuclideanSpace 𝕜 (Fin d)) (i : Fin N) :
    coords v x i = inner 𝕜 (v i) x := rfl

lemma vector_core (hk : 1 ≤ k) (hN : N = k * d + m) {p : ℝ} (hp : 0 < p) (hpk : p ≤ 2 * k / (k + 1))
    {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) :
    basisEnergy d k m ≤ energy p v ∧
    (energy p v = basisEnergy d k m → ∑ i, 1 / ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = (d : ℝ) ∧
      ∀ i, (∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = k ∨ ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = k + 1) ∧
        ∀ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 0 ∨ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 1) := by
  have h := core hk hN hp hpk (LinearMap.range (coords v))
    ((LinearMap.finrank_range_le _).trans (by simp)) (fun i => coords v (v i)) (fun i => ⟨v i, rfl⟩)
    (fun i => by rw [coords_apply, inner_self_eq_norm_sq_to_K, hv i]; simp)
    (fun i j => by
      rw [coords_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hv, hv, one_mul])
  have hsymm : ∀ i j, ‖coords v (v i) j‖ = ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ := fun i j => by
    rw [coords_apply, norm_inner_symm]
  simp only [hsymm] at h
  exact h

lemma parallel {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ‖(inner 𝕜 x y : 𝕜)‖ = 1) : ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff (𝕜 := 𝕜) hx0 hy0).1 (by rw [h, hx, hy, one_mul])
  refine ⟨c, ?_, hc⟩
  have := congrArg norm hc
  rwa [norm_smul, hx, hy, mul_one, eq_comm] at this

/-- Inner products of multiples of basis vectors. -/
lemma norm_inner_repeated {v : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) {f : Fin N → Fin d} {c : Fin N → 𝕜}
    (h : ∀ i, ‖c i‖ = 1 ∧ v i = c i • b (f i)) (i j : Fin N) :
    ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = if f j = f i then 1 else 0 := by
  rw [(h i).2, (h j).2, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, (h i).1,
    (h j).1, one_mul, one_mul, orthonormal_iff_ite.1 b.orthonormal]
  by_cases hij : f i = f j
  · simp [hij]
  · simp [hij, Ne.symm hij]

lemma energy_repeated (hN : N = k * d + m) {p : ℝ} (hp : 0 < p) {v : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (h : IsRepeatedBasisOver 𝕜 k v) : energy p v = basisEnergy d k m := by
  obtain ⟨b, f, c, h1, h2⟩ := h
  set n : Fin d → ℝ := fun a => ((#(univ.filter fun i => f i = a) : ℕ) : ℝ)
  have hsum : ∑ a, n a = N := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := f) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    simp only [n]; exact_mod_cast this.symm
  have hin : ∀ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = n (f i) := by
    intro i
    have : ∀ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = if f j = f i then 1 else 0 := by
      intro j
      rw [norm_inner_repeated b h1]
      split_ifs
      · exact Real.one_rpow p
      · exact Real.zero_rpow hp.ne'
    simp only [this, sum_boole, n]
  have hsq : ∀ a, n a ^ 2 = (2 * k + 1) * n a - k * (k + 1) := by
    intro a
    have : n a = k ∨ n a = k + 1 := by
      simp only [n]
      rcases h2 a with h | h <;> rw [h]
      · exact Or.inl rfl
      · right; push_cast; ring
    rcases this with h | h <;> rw [h] <;> ring
  unfold energy
  rw [sum_congr rfl fun i _ => hin i]
  have h3 : ∑ i, n (f i) = ∑ a, n a ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) fun _ _ => mem_univ _]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, sq]
  rw [h3, sum_congr rfl fun a _ => hsq a, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h4 : (N : ℝ) = k * d + m := by exact_mod_cast hN
  rw [h4]; unfold basisEnergy; ring

/-- Equality forces a repeated basis. -/
lemma repeated_of_equality {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (h1 : ∑ i, 1 / ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = (d : ℝ))
    (h2 : ∀ i, (∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = k ∨ ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = k + 1) ∧
      ∀ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 0 ∨ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 1) :
    IsRepeatedBasisOver 𝕜 k v := by
  classical
  -- parallel vectors
  let s : Setoid (Fin N) :=
    { r := fun i j => ∃ c : 𝕜, ‖c‖ = 1 ∧ v j = c • v i
      iseqv :=
        { refl := fun i => ⟨1, norm_one, (one_smul _ _).symm⟩
          symm := by
            rintro i j ⟨c, hc, h⟩
            have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc; exact zero_ne_one hc
            exact ⟨c⁻¹, by rw [norm_inv, hc, inv_one], by rw [h, inv_smul_smul₀ hc0]⟩
          trans := by
            rintro i j l ⟨c, hc, h⟩ ⟨c', hc', h'⟩
            exact ⟨c' * c, by rw [norm_mul, hc, hc', one_mul], by rw [h', h, mul_smul]⟩ } }
  have hrel : ∀ i j, s.r i j ↔ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 1 := by
    intro i j
    constructor
    · rintro ⟨c, hc, h⟩
      rw [h, inner_smul_right, norm_mul, hc, one_mul, inner_self_eq_norm_sq_to_K, hv i]; simp
    · exact fun h => parallel (hv i) (hv j) h
  let Q := Quotient s
  let π : Fin N → Q := Quotient.mk s
  have hπ : ∀ i j, π j = π i ↔ ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = 1 := fun i j =>
    ⟨fun h => (hrel i j).1 (Quotient.exact h.symm), fun h => (Quotient.sound ((hrel i j).2 h)).symm⟩
  -- the row sums are the sizes of the classes
  have hsize : ∀ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = #(univ.filter fun j => π j = π i) := by
    intro i
    rw [← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : π j = π i
    · rw [ite_eq_left h, (hπ i j).1 h, one_pow]
    · rw [ite_eq_right h, ((h2 i).2 j).resolve_right fun h' => h ((hπ i j).2 h')]; norm_num
  have hcard : Fintype.card Q = d := by
    have h3 : ∑ i, 1 / ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = (Fintype.card Q : ℝ) := by
      rw [sum_congr rfl fun i _ => by rw [hsize i],
        ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π) fun _ _ => mem_univ _]
      have : ∀ q ∈ (univ : Finset Q), ∑ i ∈ univ.filter (fun i => π i = q),
          1 / (#(univ.filter fun j => π j = π i) : ℝ) = 1 := by
        intro q _
        rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
        refine mul_one_div_cancel ?_
        obtain ⟨i, hi⟩ := Quotient.exists_rep q
        exact_mod_cast (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩).ne'
      rw [sum_congr rfl this]; simp
    rw [h1] at h3
    exact_mod_cast h3.symm
  let g : Q ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let u : Fin d → EuclideanSpace 𝕜 (Fin d) := fun a => v (g.symm a).out
  have hout : ∀ q : Q, π q.out = q := fun q => Quotient.out_eq q
  have hu : Orthonormal 𝕜 u := by
    refine ⟨fun a => hv _, fun a a' haa => ?_⟩
    refine norm_eq_zero.1 (((h2 _).2 _).resolve_right fun h => haa ?_)
    have h3 := (hπ _ _).2 h
    rw [hout, hout] at h3
    exact (g.symm.injective h3).symm
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := 𝕜) (ι := Fin d)
    (by simp) (v := u) (s := Set.univ) (hu.comp _ Subtype.val_injective)
  have hf : ∀ i, ∃ c : 𝕜, ‖c‖ = 1 ∧ v i = c • b (g (π i)) := by
    intro i
    rw [hb _ (Set.mem_univ _)]
    simp only [u, Equiv.symm_apply_apply]
    exact Quotient.exact (hout (π i))
  choose c hc using hf
  refine ⟨b, fun i => g (π i), c, hc, fun a => ?_⟩
  have h3 : (univ.filter fun i => g (π i) = a) = univ.filter fun j => π j = π (g.symm a).out := by
    refine filter_congr fun i _ => ?_
    rw [hout, Equiv.eq_symm_apply]
  rw [h3]
  have h4 := (h2 (g.symm a).out).1
  rw [hsize] at h4
  exact h4.imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h

/-- A basis repeated as evenly as possible. -/
lemma exists_repeated (hm : m < d) (hN : N = k * d + m) :
    ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧ IsRepeatedBasisOver 𝕜 k v := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) 𝕜
  let J := (Fin k × Fin d) ⊕ Fin m
  let g : Fin N ≃ J := (Fintype.equivFinOfCardEq (by simp [J, hN])).symm
  let f' : J → Fin d := Sum.elim Prod.snd (Fin.castLE hm.le)
  refine ⟨fun i => b (f' (g i)), fun i => b.orthonormal.1 _, b, fun i => f' (g i), fun _ => 1,
    fun i => ⟨norm_one, (one_smul _ _).symm⟩, fun a => ?_⟩
  have h1 : #(univ.filter fun i => f' (g i) = a) = #(univ.filter fun j : J => f' j = a) :=
    card_equiv g fun i => by simp
  have h2 : #(univ.filter fun j : J => f' j = a) =
      #(univ.filter fun q : Fin k × Fin d => q.2 = a) + #(univ.filter fun j : Fin m => Fin.castLE hm.le j = a) := by
    simp only [card_filter]
    rw [Fintype.sum_sum_type]; rfl
  have h3 : #(univ.filter fun q : Fin k × Fin d => q.2 = a) = k := by
    have : (univ.filter fun q : Fin k × Fin d => q.2 = a) = univ ×ˢ {a} := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    rw [this, card_product]; simp
  have h4 : #(univ.filter fun j : Fin m => Fin.castLE hm.le j = a) ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    exact Fin.castLE_injective hm.le ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
  change #(univ.filter fun i => f' (g i) = a) = k ∨ #(univ.filter fun i => f' (g i) = a) = k + 1
  rw [h1, h2, h3]
  omega

theorem vectorTheorem : VectorTheorem 𝕜 := by
  intro d k m N hm hk hN p hp hpk
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := vector_core hk hN hp hpk hv
    refine ⟨h1, fun h => ?_, fun h => energy_repeated hN hp h⟩
    obtain ⟨h3, h4⟩ := h2 h
    exact repeated_of_equality hv h3 h4
  · obtain ⟨v, hv, hrep⟩ := exists_repeated (𝕜 := 𝕜) hm hN
    exact ⟨v, hv, energy_repeated hN hp hrep⟩

lemma isRepeatedBasis_iff (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsRepeatedBasisOver ℝ k v ↔ IsRepeatedBasis k v := by
  constructor
  · rintro ⟨b, f, c, h1, h2⟩
    refine ⟨b, f, fun i => ?_, h2⟩
    obtain ⟨h3, h4⟩ := h1 i
    rw [Real.norm_eq_abs] at h3
    rcases (abs_eq zero_le_one).1 h3 with h | h
    · left; rw [h4, h, one_smul]
    · right; rw [h4, h, neg_one_smul]
  · rintro ⟨b, f, h1, h2⟩
    have : ∀ i, ∃ c : ℝ, ‖c‖ = 1 ∧ v i = c • b (f i) := by
      intro i
      rcases h1 i with h | h
      · exact ⟨1, by simp, by rw [h, one_smul]⟩
      · exact ⟨-1, by simp, by rw [h, neg_one_smul]⟩
    choose c hc using this
    exact ⟨b, f, c, hc, h2⟩

theorem realTheorem : RealTheorem := by
  intro d k m N hm hk hN p hp hpk
  obtain ⟨h1, h2⟩ := vectorTheorem (𝕜 := ℝ) d k m N hm hk hN p hp hpk
  refine ⟨fun v hv => ?_, h2⟩
  rw [← isRepeatedBasis_iff]
  exact h1 v hv

theorem firstPowerTheorem : FirstPowerTheorem := by
  intro d N hd hN v hv
  have hk : 1 ≤ N / d := (Nat.one_le_div_iff hd).2 hN
  have hkr : (1 : ℝ) ≤ (N / d : ℕ) := by exact_mod_cast hk
  have h := ((realTheorem d (N / d) (N % d) N (Nat.mod_lt _ hd) hk (Nat.div_add_mod' N d).symm 1 one_pos
    (by rw [le_div_iff₀ (by positivity)]; linarith)).1 v hv).1
  simpa using h

end FrameEnergy
