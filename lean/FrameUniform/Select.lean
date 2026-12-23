import FrameUniform.Planes

/-!
# The selection

All eligible blocks and all other lines of small cost are taken. When they have too many columns, some groups are
moved to the remaining positions. The bound (13) holds afterwards.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

namespace Groups

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)}

/-- The full selection. -/
lemma exists_full (h : Ctx k m p v) : ∃ (s u : ℕ) (g : Groups k p v (Fin s) (Fin u)),
    (∀ i ∈ g.rem, 1 / √k ≤ ∑ l, cost p v i l) ∧ ∀ j b y, ¬ Eligible k v (g.u j) b y := by
  classical
  have hv := h.min.unit
  let B : Finset (Finset (Fin N)) := univ.filter fun s => ∃ a b y, Eligible k v a b y ∧ block v a b y = s
  let C : Finset (Fin N) := univ.filter fun i => ∑ l, cost p v i l ≤ 1 / √k ∧ (∀ s ∈ B, i ∉ s) ∧ ∀ j ∈ line v i, i ≤ j
  have hB : ∀ s : B, ∃ a b y, Eligible k v a b y ∧ block v a b y = s := fun s => (mem_filter.1 s.2).2
  have hB' : ∀ a b y, Eligible k v a b y → block v a b y ∈ B := fun a b y e => mem_filter.2 ⟨mem_univ _, a, b, y, e, rfl⟩
  choose a b y hE hs using hB
  have hC : ∀ i : C, _ := fun i => (mem_filter.1 i.2).2
  let eB := B.equivFin.symm
  let eC := C.equivFin.symm
  let g : Groups k p v (Fin B.card) (Fin C.card) :=
    { a := fun J => a (eB J)
      b := fun J => b (eB J)
      y := fun J => y (eB J)
      u := fun j => eC j
      elig := fun J => hE _
      disj := fun J J' hn => by
        refine (h.apart _ _ _ _ _ _ (hE (eB J)) (hE (eB J'))).resolve_left fun e => hn ?_
        rw [hs, hs] at e
        exact eB.injective (Subtype.ext e)
      low := fun j => (hC (eC j)).1
      diff := fun j j' hn hl => hn (eC.injective (Subtype.ext
        (le_antisymm ((hC (eC j)).2.2 _ hl) ((hC (eC j')).2.2 _ (line_symm hv hl)))))
      off := fun j J => by
        rw [hs]; exact (hC (eC j)).2.1 _ (eB J).2 }
  refine ⟨_, _, g, fun i hi => ?_, fun j b y e => ?_⟩
  · by_contra hlow
    rw [not_le] at hlow
    rw [rem, mem_compl, mem_union, not_or] at hi
    have h1 : ∀ s ∈ B, i ∉ s := fun s hsB his => hi.1 (mem_biUnion.2 ⟨eB.symm ⟨s, hsB⟩, mem_univ _, by
      change i ∈ block v (a _) (b _) (y _)
      rw [hs]; simpa using his⟩)
    obtain ⟨l, hl, hmin⟩ := (line v i).exists_min_image id ⟨i, self_mem_line hv i⟩
    have h2 : l ∈ C := by
      refine mem_filter.2 ⟨mem_univ _, ?_, fun s hsB hls => ?_, fun j hj => ?_⟩
      · simp only [line_cost hv hl]; exact hlow.le
      · obtain ⟨a', b', y', e, rfl⟩ := (mem_filter.1 hsB).2
        exact h1 _ hsB (e.closed hls (line_symm hv hl))
      · rw [line_eq hv hl] at hj; exact hmin j hj
    refine hi.2 (mem_biUnion.2 ⟨eC.symm ⟨l, h2⟩, mem_univ _, ?_⟩)
    change i ∈ line v (eC (eC.symm ⟨l, h2⟩) : C)
    rw [Equiv.apply_symm_apply]
    exact line_symm hv hl
  · exact (hC (eC j)).2.1 _ (hB' _ _ _ e) (line_a_sub (self_mem_line hv _))

variable {S U S' U' : Type}

/-- Only some of the groups. -/
def restrict (g : Groups k p v S U) (f : S' → S) (q : U' → U) (hf : f.Injective) (hq : q.Injective) :
    Groups k p v S' U' where
  a := g.a ∘ f
  b := g.b ∘ f
  y := g.y ∘ f
  u := g.u ∘ q
  elig J := g.elig (f J)
  disj _ _ hn := g.disj _ _ fun e => hn (hf e)
  low j := g.low (q j)
  diff _ _ hn := g.diff _ _ fun e => hn (hq e)
  off _ _ := g.off _ _

variable [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] [Fintype S'] [Fintype U'] [DecidableEq S']
  [DecidableEq U'] (g : Groups k p v S U) (f : S' → S) (q : U' → U) (hf : f.Injective) (hq : q.Injective)

lemma restrict_R (h : Ctx k m p v) : g.R m ≤ (g.restrict f q hf hq).R m := by
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => cost_nonneg h.min.unit h.scale _ _)
  refine compl_subset_compl.2 fun x hx => ?_
  obtain ⟨J, -, hJ⟩ := mem_biUnion.1 hx
  exact mem_biUnion.2 ⟨f J, mem_univ _, hJ⟩

lemma card_blk (h : Ctx k m p v) (J : S) : (g.blk J).card = 2 * k + 1 := by
  have := (g.elig J).sum_block h.min.unit h.scale.k_ge fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one, (g.elig J).card_a, (g.elig J).card_b] at this
  rw [blk, this]; ring

lemma restrict_rem (h : Ctx k m p v) : ((g.restrict f q hf hq).rem.card : ℝ) ≤
    g.rem.card + 3 * k * ((Fintype.card S - Fintype.card S') + (Fintype.card U - Fintype.card U')) := by
  classical
  have hk : (2 : ℝ) ≤ k := le_trans (by norm_num) h.scale.k_ge
  have h1 : (g.restrict f q hf hq).rem ⊆ g.rem ∪ ((univ.image f)ᶜ.biUnion g.blk ∪
      (univ.image q)ᶜ.biUnion fun j => line v (g.u j)) := by
    intro i hi
    rw [rem, mem_compl, mem_union, not_or, mem_biUnion, mem_biUnion] at hi
    by_cases h2 : i ∈ g.rem
    · exact mem_union_left _ h2
    refine mem_union_right _ ?_
    rw [rem, mem_compl, not_not, mem_union, mem_biUnion, mem_biUnion] at h2
    rcases h2 with ⟨J, -, hJ⟩ | ⟨j, -, hj⟩
    · refine mem_union_left _ (mem_biUnion.2 ⟨J, ?_, hJ⟩)
      rw [mem_compl, mem_image]
      rintro ⟨J', -, rfl⟩
      exact hi.1 ⟨J', mem_univ _, hJ⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨j, ?_, hj⟩)
      rw [mem_compl, mem_image]
      rintro ⟨j', -, rfl⟩
      exact hi.2 ⟨j', mem_univ _, hj⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h3 : (((univ.image f)ᶜ.biUnion g.blk).card : ℝ) ≤ 3 * k * (Fintype.card S - Fintype.card S') := by
    have e1 := card_biUnion_le_card_mul (univ.image f)ᶜ g.blk (2 * k + 1) fun J _ => (g.card_blk h J).le
    have e2 : (((univ.image f)ᶜ.card : ℕ) : ℝ) = Fintype.card S - Fintype.card S' := by
      rw [card_compl, card_image_of_injective _ hf, card_univ, Nat.cast_sub (Fintype.card_le_of_injective f hf)]
    rw [← e2]
    refine (Nat.cast_le.2 e1).trans ?_
    push_cast
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((univ.image f)ᶜ.card : ℕ))]
  have h4 : (((univ.image q)ᶜ.biUnion fun j => line v (g.u j)).card : ℝ) ≤
      3 * k * (Fintype.card U - Fintype.card U') := by
    have e1 := card_biUnion_le_card_mul (univ.image q)ᶜ (fun j => line v (g.u j)) (k + 2) fun j _ => by
      exact_mod_cast card_le h (g.u j)
    have e2 : (((univ.image q)ᶜ.card : ℕ) : ℝ) = Fintype.card U - Fintype.card U' := by
      rw [card_compl, card_image_of_injective _ hq, card_univ, Nat.cast_sub (Fintype.card_le_of_injective q hq)]
    rw [← e2]
    refine (Nat.cast_le.2 e1).trans ?_
    push_cast
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((univ.image q)ᶜ.card : ℕ))]
  have h5 : ((g.restrict f q hf hq).rem.card : ℝ) ≤ g.rem.card + (((univ.image f)ᶜ.biUnion g.blk).card +
      ((univ.image q)ᶜ.biUnion fun j => line v (g.u j)).card) := by exact_mod_cast h2
  linarith

lemma rem_le (h : Ctx k m p v) (hr : ∀ i ∈ g.rem, 1 / √k ≤ ∑ l, cost p v i l) : (g.rem.card : ℝ) ≤ √k * g.R m := by
  have hc := fun i l => cost_nonneg (p := p) h.min.unit h.scale i l
  have h1 := sum_le_sum hr
  have h2 := h.min.below
  have h3 : 0 ≤ ∑ J, ∑ i ∈ g.blk J, ∑ j ∈ (g.blk J)ᶜ, cost p v i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
  have h4 : 0 ≤ ∑ j, ∑ i ∈ line v (g.u j), ∑ l, cost p v i l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ h.scale.sqrt_pos] at h1
  rw [mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ h.scale.sqrt_pos.le)
  rw [g.R_eq h]; linarith

/-- The final selection has at most `d` columns, and (13). -/
theorem exists_groups (h : Ctx k m p v) : ∃ (s u : ℕ) (g : Groups k p v (Fin s) (Fin u)), 2 * s + u ≤ d ∧
    (g.rem.card : ℝ) ≤ 2 * √k * g.R m ∧ ∀ j b y, ¬ Eligible k v (g.u j) b y := by
  obtain ⟨s, u, g, h1, h2⟩ := exists_full h
  obtain ⟨f⟩ := g.exists_planes h
  have h3 := f.excess h
  have h4 := f.gram_le h
  have h5 := g.rem_le h h1
  have h6 := g.R_pos h
  have hk := h.scale.k_pos
  have hc : (Fintype.card (Col (Fin s) (Fin u)) : ℝ) = 2 * s + u := by simp [Col]
  rw [hc] at h3
  obtain ⟨s', u', hs, hu, hd, hx⟩ : ∃ s' u' : ℕ, s' ≤ s ∧ u' ≤ u ∧ 2 * s' + u' ≤ d ∧
      ((s - s') + (u - u') = 0 ∨ (s - s') + (u - u') + d ≤ 2 * s + u) := by
    by_cases hd : 2 * s + u ≤ d
    · exact ⟨s, u, le_rfl, le_rfl, hd, by omega⟩
    · by_cases hu : 2 * s + u - d ≤ u
      · exact ⟨s, u - (2 * s + u - d), le_rfl, by omega, by omega, by omega⟩
      · exact ⟨d / 2, 0, by omega, by omega, by omega, by omega⟩
  let g' := g.restrict (Fin.castLE hs) (Fin.castLE hu) (Fin.castLE_injective hs) (Fin.castLE_injective hu)
  have h7 := g.restrict_rem (Fin.castLE hs) (Fin.castLE hu) (Fin.castLE_injective hs) (Fin.castLE_injective hu) h
  have h8 := g.restrict_R (Fin.castLE hs) (Fin.castLE hu) (Fin.castLE_injective hs) (Fin.castLE_injective hu) h
  refine ⟨s', u', g', hd, ?_, fun j b y => h2 _ b y⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by positivity))
  refine h7.trans ?_
  simp only [Fintype.card_fin]
  have h9 : (k : ℝ) * (((s : ℝ) - s') + (u - u')) ≤ 11 / 10 ^ 100 * g.R m := by
    have e : ((s : ℝ) - s') + (u - u') = (((s - s') + (u - u') : ℕ) : ℝ) := by push_cast [hs, hu]; ring
    rw [e]
    rcases hx with hx | hx
    · rw [hx]; simp only [Nat.cast_zero, mul_zero]; positivity
    · refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h3) hk.le) h4
      have : (((s - s') + (u - u') : ℕ) : ℝ) + d ≤ 2 * s + u := by exact_mod_cast hx
      linarith
  have h10 : (1 : ℝ) ≤ √k := le_trans (by norm_num) h.scale.sqrt_ge'
  have h11 : g.R m ≤ √k * g.R m := by nlinarith
  norm_num at h9
  nlinarith

end Groups

end FrameUniform
