import FrameUniform.Costs

/-!
# Groups of lines

A selection of planar blocks and of single lines of small cost, with the residual and the bounds (11) and (12).
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-- Selected blocks and single lines of small cost, pairwise different. -/
structure Groups (k : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (S U : Type) where
  a : S → Fin N
  b : S → Fin N
  y : S → Fin N
  u : U → Fin N
  elig : ∀ J, Eligible k v (a J) (b J) (y J)
  disj : ∀ J J', J ≠ J' → Disjoint (block v (a J) (b J) (y J)) (block v (a J') (b J') (y J'))
  low : ∀ j, ∑ i, cost p v (u j) i ≤ 1 / √k
  diff : ∀ j j', j ≠ j' → u j' ∉ line v (u j)
  off : ∀ j J, u j ∉ block v (a J) (b J) (y J)

/-- The group of a column. -/
def grp {S U : Type} : Col S U → S ⊕ U
  | Sum.inl i => Sum.inl i.2
  | Sum.inr j => Sum.inr j

section elig

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {a b y : Fin N}

lemma Eligible.closed (h : Eligible k v a b y) {i j : Fin N} (hi : i ∈ block v a b y) (hj : j ∈ line v i) :
    j ∈ block v a b y := by
  by_contra hn
  have := h.isolated i hi j hn
  rw [(mem_line i j).1 hj] at this
  norm_num at this

lemma Eligible.b_notin (h : Eligible k v a b y) (hk : (10 : ℝ) ^ 100 ≤ k) : b ∉ line v a := by
  intro hb
  rw [mem_line, sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hb
  have := h.upper
  rw [hb] at this
  have h1 : (1 : ℝ) ≤ k := le_trans (by norm_num) hk
  norm_num at this
  linarith

lemma Eligible.y_notin (h : Eligible k v a b y) : y ∉ line v a ∪ line v b := by
  rw [mem_union, mem_line, mem_line]
  rintro (h1 | h1)
  · have := h.con_a.2; norm_num [h1] at this
  · have := h.con_b.2; norm_num [h1] at this

lemma line_a_sub : line v a ⊆ block v a b y := fun _ h => mem_insert_of_mem (mem_union_left _ h)
lemma line_b_sub : line v b ⊆ block v a b y := fun _ h => mem_insert_of_mem (mem_union_right _ h)
lemma y_mem : y ∈ block v a b y := mem_insert_self _ _

lemma Eligible.sum_block (h : Eligible k v a b y) (hv : ∀ i, ‖v i‖ = 1) (hk : (10 : ℝ) ^ 100 ≤ k)
    {M : Type} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i ∈ block v a b y, f i = f y + (∑ i ∈ line v a, f i + ∑ i ∈ line v b, f i) := by
  rw [block, sum_insert h.y_notin, sum_union (line_disj hv (h.b_notin hk))]

end elig

namespace Groups

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {S U : Type} [Fintype S] [Fintype U]
  [DecidableEq S] [DecidableEq U] (g : Groups k p v S U)

/-- The positions of a selected block. -/
noncomputable def blk (J : S) : Finset (Fin N) := block v (g.a J) (g.b J) (g.y J)

/-- The positions outside all groups. -/
noncomputable def rem : Finset (Fin N) := (univ.biUnion g.blk ∪ univ.biUnion fun j => line v (g.u j))ᶜ

/-- One position on the line of each column. -/
def pl : Col S U → Fin N
  | Sum.inl (l, J) => ![g.a J, g.b J] l
  | Sum.inr j => g.u j

/-- The pairs of positions that are not in one selected block. -/
noncomputable def outside : Finset (Fin N × Fin N) := (univ.biUnion fun J => g.blk J ×ˢ g.blk J)ᶜ

/-- The residual. -/
noncomputable def R (m : ℕ) : ℝ := repeatedEnergy k d m - offEnergy p v + ∑ x ∈ g.outside, cost p v x.1 x.2

variable (h : Ctx k m p v)
include h

lemma split {M : Type} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i, f i = ∑ J, ∑ i ∈ g.blk J, f i + ∑ j, ∑ i ∈ line v (g.u j), f i + ∑ i ∈ g.rem, f i := by
  rw [rem, ← sum_add_sum_compl (univ.biUnion g.blk ∪ univ.biUnion fun j => line v (g.u j)), sum_union, sum_biUnion,
    sum_biUnion]
  · exact fun j _ j' _ hn => line_disj h.min.unit (g.diff j j' hn)
  · exact fun J _ J' _ hn => g.disj J J' hn
  · rw [disjoint_left]
    intro i h1 h2
    obtain ⟨J, -, h1⟩ := mem_biUnion.1 h1
    obtain ⟨j, -, h2⟩ := mem_biUnion.1 h2
    exact g.off j J ((g.elig J).closed h1 (line_symm h.min.unit h2))

lemma total_eq : ∑ i, ∑ j, cost p v i j + (repeatedEnergy k d m - offEnergy p v) =
    g.R m + ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ g.blk J, cost p v i j := by
  have h1 : ∑ x ∈ (univ.biUnion fun J => g.blk J ×ˢ g.blk J), cost p v x.1 x.2 =
      ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ g.blk J, cost p v i j := by
    rw [sum_biUnion]
    · exact sum_congr rfl fun J _ => sum_product _ _ _
    · exact fun J _ J' _ hn => disjoint_product.2 (Or.inl (g.disj J J' hn))
  have h2 := sum_add_sum_compl (univ.biUnion fun J => g.blk J ×ˢ g.blk J) fun x => cost p v x.1 x.2
  rw [Fintype.sum_prod_type] at h2
  rw [← h2, R, outside, ← h1]
  ring

lemma R_eq : g.R m = repeatedEnergy k d m - offEnergy p v + (∑ J, ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, cost p v i j +
    ∑ j, ∑ i ∈ line v (g.u j), ∑ l, cost p v i l + ∑ i ∈ g.rem, ∑ l, cost p v i l) := by
  have h1 := g.total_eq h
  rw [g.split h fun i => ∑ j, cost p v i j] at h1
  have h2 : ∑ J, ∑ i ∈ g.blk J, ∑ j, cost p v i j =
      ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ g.blk J, cost p v i j + ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, cost p v i j := by
    simp only [← sum_add_distrib, sum_add_sum_compl]
  linarith

lemma sum_out_le {P : Finset (Fin N × Fin N)} (hP : P ⊆ g.outside) : ∑ x ∈ P, cost p v x.1 x.2 ≤ g.R m := by
  have h1 := sum_le_sum_of_subset_of_nonneg hP fun x _ _ => cost_nonneg h.min.unit h.scale x.1 x.2
  have h2 := h.min.below
  rw [R]; linarith

lemma R_pos : 0 < g.R m := by
  have h1 := sum_nonneg fun x (_ : x ∈ g.outside) => cost_nonneg h.min.unit h.scale x.1 x.2
  have h2 := h.min.below
  rw [R]; linarith

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
lemma u_sep (j : U) (i : Fin N) (hi : i ∉ line v (g.u j)) : sq v (g.u j) i ≤ 1 - 1 / 10 ^ 4 := by
  refine (h.sep (g.u j) ((g.low j).trans ?_) i).resolve_left fun h1 => hi ((mem_line _ _).2 h1)
  exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) h.scale.sqrt_ge')

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
/-- A contact with an unselected line is paid by its cost. -/
lemma u_cost (j : U) (i : Fin N) (hi : i ∉ line v (g.u j)) : sq v (g.u j) i ≤ 27778 * k * cost p v (g.u j) i := by
  have h1 := cost_ge' h.min.unit h.scale (g.u j) i
  have h2 := g.u_sep h j i hi
  have h3 := sq_nonneg' (v := v) (g.u j) i
  have hk := h.scale.k_pos
  have h4 : 0.36 / k * (sq v (g.u j) i * (1 / 10 ^ 4)) ≤ cost p v (g.u j) i :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h3) (by positivity)) h1
  have h5 := mul_le_mul_of_nonneg_left h4 hk.le
  have h6 : (k : ℝ) * (0.36 / k * (sq v (g.u j) i * (1 / 10 ^ 4))) = 0.36 / 10 ^ 4 * sq v (g.u j) i := by
    field_simp
  linarith

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
/-- (11), first half. -/
lemma card_ge (c : Col S U) : (k : ℝ) - 3 * 10 ^ 4 * √k ≤ (line v (g.pl c)).card := by
  have hs := h.scale.sqrt_ge'
  norm_num at hs
  match c with
  | Sum.inl (l, J) =>
    have : (line v (g.pl (Sum.inl (l, J)))).card = k := by
      fin_cases l
      · exact (g.elig J).card_a
      · exact (g.elig J).card_b
    rw [this]; linarith
  | Sum.inr j =>
    change _ ≤ ((line v (g.u j)).card : ℝ)
    have h1 := h.row.row_ge (v (g.u j)) (h.min.unit _)
    have h2 : ∑ i, ‖(inner 𝕜 (v (g.u j)) (v i) : 𝕜)‖ ^ p = ∑ i, cost p v (g.u j) i + ∑ i, sq v (g.u j) i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [cost]; ring
    rw [h2, ← sum_add_sum_compl (line v (g.u j)) (sq v (g.u j)),
      sum_congr rfl fun i hi => (mem_line (v := v) (g.u j) i).1 hi] at h1
    have h3 : ∑ i ∈ (line v (g.u j))ᶜ, sq v (g.u j) i ≤ 27778 * k * (1 / √k) := by
      refine le_trans (sum_le_sum fun i hi => g.u_cost h j i (mem_compl.1 hi)) ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (g.low j)) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => cost_nonneg h.min.unit h.scale _ _
    have h4 : 27778 * (k : ℝ) * (1 / √k) = 27778 * √k := by
      nth_rewrite 1 [h.scale.k_eq]
      field_simp
    have h5 : 1 / √(k : ℝ) ≤ 1 := by rw [div_le_one h.scale.sqrt_pos]; linarith
    have h6 := g.low j
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    linarith

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
lemma card_ge' (c : Col S U) : 0.99 * (k : ℝ) ≤ (line v (g.pl c)).card := by
  have h1 := g.card_ge h c
  have h2 := h.scale.sqrt_le'
  have h3 := h.scale.sqrt_pos
  norm_num at h2
  linarith

omit g [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
lemma card_le (i : Fin N) : ((line v i).card : ℝ) ≤ k + 2 := by
  have h1 := h.row.row_le i
  refine le_trans ?_ h1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (line v i)) fun j _ _ => pw_nonneg i j)
  rw [sum_congr rfl fun j hj => show ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p = 1 by
    have := (line_pw (p := p) h.min.unit hj i).symm
    rw [pw_symm j, pw_self h.min.unit] at this
    exact this.symm]
  simp

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
lemma pl_mem (l : Fin 2) (J : S) : line v (g.pl (Sum.inl (l, J))) ⊆ g.blk J := by
  fin_cases l
  · exact line_a_sub
  · exact line_b_sub

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
/-- The lines of different columns are different. -/
lemma pl_notin {c c' : Col S U} (hc : c ≠ c') : g.pl c' ∉ line v (g.pl c) := by
  have hv := h.min.unit
  intro hm
  match c, c' with
  | Sum.inl (l, J), Sum.inl (l', J') =>
    have h1 : J = J' := by
      by_contra hJ
      exact disjoint_left.1 (g.disj J J' hJ) (g.pl_mem h l J hm) (g.pl_mem h l' J' (self_mem_line hv _))
    subst h1
    have h2 := (g.elig J).b_notin h.scale.k_ge
    fin_cases l <;> fin_cases l' <;> simp [pl] at hc hm
    · exact h2 hm
    · exact h2 (line_symm hv hm)
  | Sum.inl (l, J), Sum.inr j => exact g.off j J (g.pl_mem h l J hm)
  | Sum.inr j, Sum.inl (l, J) =>
    exact g.off j J ((g.elig J).closed (g.pl_mem h l J (self_mem_line hv _)) (line_symm hv hm))
  | Sum.inr j, Sum.inr j' => exact g.diff j j' (fun e => hc (by rw [e])) hm

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
/-- (11), second half. -/
lemma pl_far {c c' : Col S U} (hc : c ≠ c') : sq v (g.pl c) (g.pl c') ≤ 10 ^ 5 / √k := by
  have hv := h.min.unit
  have h1 := h.row.row_le (g.pl c)
  have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ (line v (g.pl c) ∪ line v (g.pl c')))
    fun i _ _ => pw_nonneg (p := p) (v := v) (g.pl c) i
  rw [sum_union (line_disj hv (g.pl_notin h hc))] at h2
  have h3 : ∀ i j, i ∈ line v j → pw p v (g.pl c) i = pw p v (g.pl c) j := fun i j hi => by
    rw [pw_symm, line_pw hv hi, pw_symm]
  rw [sum_congr rfl fun i hi => h3 i _ hi, sum_congr rfl fun i hi => h3 i _ hi, pw_self hv] at h2
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2
  have h4 := g.card_ge h c
  have h5 := mul_le_mul (g.card_ge' h c') (sq_le_pw hv h.scale (g.pl c) (g.pl c')) (sq_nonneg' _ _) (Nat.cast_nonneg _)
  have hs := h.scale.sqrt_ge'
  norm_num at hs
  have h6 : 0.99 * (k : ℝ) * sq v (g.pl c) (g.pl c') ≤ 4 * 10 ^ 4 * √k := by
    change ∑ i, pw p v (g.pl c) i ≤ _ at h1
    linarith
  rw [le_div_iff₀ h.scale.sqrt_pos]
  have h7 : 0.99 * (sq v (g.pl c) (g.pl c') * √k) ≤ 4 * 10 ^ 4 := by
    refine le_of_mul_le_mul_right ?_ h.scale.sqrt_pos
    calc _ = 0.99 * (√k * √k) * sq v (g.pl c) (g.pl c') := by ring
      _ ≤ _ := by rw [← h.scale.k_eq]; exact h6
  linarith

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] in
/-- A contact between groups is paid by a small multiple of its cost. -/
lemma pl_cost {c c' : Col S U} (hc : c ≠ c') :
    sq v (g.pl c) (g.pl c') ≤ 9 * k / 10 ^ 100 * cost p v (g.pl c) (g.pl c') := by
  have h1 := g.pl_far h hc
  have h2 := cost_ge (p := p) (v := v) h.scale (g.pl c) (g.pl c')
  have hk := h.scale.k_pos
  have hs := h.scale.sqrt_pos
  rcases (sq_nonneg' (v := v) (g.pl c) (g.pl c')).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (by positivity) (cost_nonneg h.min.unit h.scale _ _)
  set t := sq v (g.pl c) (g.pl c')
  have h3 : Real.log t ≤ -(Real.log k / 3) := by
    have e1 := Real.log_le_log h0 h1
    rw [Real.log_div (by positivity) hs.ne', Real.log_sqrt (by positivity)] at e1
    have e2 : Real.log (10 ^ 5) ≤ 10 ^ 5 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have e3 := h.scale.log_ge
    norm_num at e1 e2 e3
    linarith
  have h4 : t * (10 ^ 100 / 3) ≤ Real.negMulLog t := by
    rw [Real.negMulLog, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have e3 := h.scale.log_ge
    linarith
  have h5 : 0.36 / k * (t * (10 ^ 100 / 3)) ≤ cost p v (g.pl c) (g.pl c') :=
    le_trans (mul_le_mul (div_le_div_of_nonneg_right h.scale.γ_lower hk.le) h4 (by positivity)
      (div_nonneg (by linarith [h.scale.γ_lower]) hk.le)) h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
  have : 9 * (k : ℝ) / 10 ^ 100 * (0.36 / k * (t * (10 ^ 100 / 3))) = 1.08 * t := by field_simp; norm_num
  rw [this]; linarith

/-- The contacts between groups cost little. -/
lemma pairs_le : k * ∑ c, ∑ c', (if grp c = grp c' then 0 else sq v (g.pl c) (g.pl c')) ≤ 10 / 10 ^ 100 * g.R m := by
  classical
  have hk := h.scale.k_pos
  have hv := h.min.unit
  let T : Finset (Col S U × Col S U) := univ.filter fun x => grp x.1 ≠ grp x.2
  let F := fun x : Col S U × Col S U => line v (g.pl x.1) ×ˢ line v (g.pl x.2)
  have hne : ∀ x ∈ T, x.1 ≠ x.2 := fun x hx e => (mem_filter.1 hx).2 (by rw [e])
  have h1 : ∑ x ∈ T, ∑ z ∈ F x, cost p v z.1 z.2 ≤ g.R m := by
    rw [← sum_biUnion]
    · refine g.sum_out_le h fun z hz => ?_
      obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
      obtain ⟨z1, z2⟩ := mem_product.1 hz
      rw [outside, mem_compl, mem_biUnion]
      rintro ⟨J, -, hJ⟩
      obtain ⟨j1, j2⟩ := mem_product.1 hJ
      have key : ∀ c i, i ∈ line v (g.pl c) → i ∈ g.blk J → grp c = Sum.inl J := fun c i hi hiJ => by
        match c with
        | Sum.inl (l, J') =>
          by_contra hn
          exact disjoint_left.1 (g.disj J' J fun e => hn (by rw [e]; rfl)) (g.pl_mem h l J' hi) hiJ
        | Sum.inr j => exact absurd ((g.elig J).closed hiJ (line_symm hv hi)) (g.off j J)
      exact (mem_filter.1 hx).2 ((key _ _ z1 j1).trans (key _ _ z2 j2).symm)
    · intro x _ x' _ hn
      rw [Function.onFun, disjoint_product]
      by_cases hc : x.1 = x'.1
      · exact Or.inr (line_disj hv (g.pl_notin h fun e => hn (Prod.ext hc e)))
      · exact Or.inl (line_disj hv (g.pl_notin h hc))
  have h2 : ∀ x ∈ T, 0.98 * (k : ℝ) ^ 2 * cost p v (g.pl x.1) (g.pl x.2) ≤ ∑ z ∈ F x, cost p v z.1 z.2 := by
    intro x _
    rw [sum_congr rfl fun z hz => show cost p v z.1 z.2 = cost p v (g.pl x.1) (g.pl x.2) by
      rw [line_cost hv (mem_product.1 hz).1, cost_symm, line_cost hv (mem_product.1 hz).2, cost_symm]]
    rw [sum_const, nsmul_eq_mul, card_product]
    refine mul_le_mul_of_nonneg_right ?_ (cost_nonneg hv h.scale _ _)
    have := mul_le_mul (g.card_ge' h x.1) (g.card_ge' h x.2) (by positivity) (by positivity)
    push_cast
    nlinarith
  have h3 := (sum_le_sum h2).trans h1
  rw [← mul_sum] at h3
  have h4 : ∑ c, ∑ c', (if grp c = grp c' then 0 else sq v (g.pl c) (g.pl c')) =
      ∑ x ∈ T, sq v (g.pl x.1) (g.pl x.2) := by
    rw [sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by by_cases e : grp c = grp c' <;> simp [e]
  have h5 := sum_le_sum fun x hx => g.pl_cost h (hne x hx)
  rw [← mul_sum] at h5
  rw [h4]
  have h6 := mul_le_mul_of_nonneg_left h5 hk.le
  have h7 : (k : ℝ) * (9 * k / 10 ^ 100 * ∑ x ∈ T, cost p v (g.pl x.1) (g.pl x.2)) =
      9 / 0.98 / 10 ^ 100 * (0.98 * (k : ℝ) ^ 2 * ∑ x ∈ T, cost p v (g.pl x.1) (g.pl x.2)) := by ring
  rw [h7] at h6
  have h8 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 9 / 0.98 / 10 ^ 100 by positivity)
  have h9 := g.R_pos h
  norm_num at h6 h8 ⊢
  linarith

end Groups

end FrameUniform
