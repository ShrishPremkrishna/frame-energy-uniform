import FrameUniform.Select

/-!
# The change of coordinates

The configuration of a selection in an orthonormal basis given by the polar decomposition of its columns, and its
frame operator.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

namespace Groups

variable {k m : ℕ} {p : ℝ} {v : Fin N → EuclideanSpace 𝕜 (Fin d)} {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ]
  [Fintype β] [DecidableEq S] [DecidableEq U] [DecidableEq ρ]

/-- The columns of a selection in an orthonormal basis. -/
structure Frame (g : Groups k p v S U) (ρ β : Type) [Fintype ρ] extends g.Planes where
  e : OrthonormalBasis (Ax S U ρ) 𝕜 (EuclideanSpace 𝕜 (Fin d))
  H : Matrix (Col S U) (Col S U) 𝕜
  pos : H.PosSemidef
  hcol : ∀ c, toPlanes.col c = ∑ i, H i c • e (Sum.inl i)
  z : β ≃ g.rem

namespace Frame

variable {g : Groups k p v S U} (f : g.Frame ρ β)

/-- The configuration in aligned coordinates. -/
noncomputable def cfg (m : ℕ) : Cfg 𝕜 S U ρ β where
  k := k
  R := g.R m
  Lc := 1 / k * ∑ J, ∑ i ∈ line v (g.a J) ∪ line v (g.b J), ∑ j ∈ (g.blk J)ᶜ, pw p v i j
  Ly := 1 / k * ∑ J, ∑ j ∈ (g.blk J)ᶜ, pw p v (g.y J) j
  γ := k * (1 - p / 2)
  n j := (line v (g.u j)).card
  M J := f.n J * (f.n J)ᴴ
  t := f.t
  c := f.c
  H := f.H
  x := Matrix.of fun i b => inner 𝕜 (f.e i) (v (f.z b))
  y := Matrix.of fun i J => inner 𝕜 (f.e i) (v (g.y J))

omit [Fintype β] in
lemma e_col (i : Ax S U ρ) (c : Col S U) :
    inner 𝕜 (f.e i) (f.col c) = (Sum.elim (fun i => f.H i c) (fun _ => 0) i : 𝕜) := by
  rw [f.hcol, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.1 f.e.orthonormal]
  rcases i with i | i <;> simp

omit [Fintype β] in
lemma H_mul (c : Col S U) (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ i, f.H c i * inner 𝕜 (f.e (Sum.inl i)) x = inner 𝕜 (f.col c) x := by
  rw [f.hcol, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, ← f.pos.1.apply c i]; rfl

omit [Fintype β] in
lemma HH (c c' : Col S U) : (f.H * f.H) c c' = inner 𝕜 (f.col c) (f.col c') := by
  rw [← f.H_mul, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [f.e_col]; rfl

lemma Hx (c : Col S U) (b : β) : ((f.cfg m).H * (f.cfg m).xa) c b = inner 𝕜 (f.col c) (v (f.z b)) :=
  f.H_mul c _

lemma Hy (c : Col S U) (J : S) : ((f.cfg m).H * (f.cfg m).ya) c J = inner 𝕜 (f.col c) (v (g.y J)) :=
  f.H_mul c _

omit [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U] [DecidableEq ρ] in
lemma sum_z {M : Type} [AddCommMonoid M] {r : Finset (Fin N)} (z : β ≃ r) (F : Fin N → M) :
    ∑ b, F (z b) = ∑ i ∈ r, F i :=
  (z.sum_comp fun i : r => F i).trans (sum_coe_sort r F)

/-- All positions in the coordinates of the basis. -/
noncomputable def X : Matrix (Ax S U ρ) (Fin N) 𝕜 := Matrix.of fun i a => inner 𝕜 (f.e i) (v a)

omit [Fintype β] in
lemma X_line (hv : ∀ i, ‖v i‖ = 1) (i i' : Ax S U ρ) {a b : Fin N} (hb : b ∈ line v a) :
    f.X i b * star (f.X i' b) = f.X i a * star (f.X i' a) := by
  obtain ⟨c, hc, e⟩ := line_smul hv hb
  have : c * star c = 1 := by rw [RCLike.star_def, RCLike.mul_conj, hc]; simp
  simp only [X, Matrix.of_apply, e, inner_smul_right, star_mul']
  linear_combination (inner 𝕜 (f.e i) (v a) * star (inner 𝕜 (f.e i') (v a))) * this

/-- The frame operator of the configuration is that of the original vectors. -/
lemma total_eq (h : Ctx k m p v) : (f.cfg m).total = f.X * f.Xᴴ := by
  have hv := h.min.unit
  let E : Matrix (Ax S U ρ) (Col S U) 𝕜 := Matrix.of fun i c => inner 𝕜 (f.e i) (f.col c)
  have hE : fromBlocks (f.H * (f.cfg m).core * f.H) 0 0 0 = E * (f.cfg m).core * Eᴴ := by
    have : E = fromRows f.H 0 := by
      ext i c; simp only [E, Matrix.of_apply, f.e_col]; rcases i with i | i <;> rfl
    rw [this, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols, f.pos.1.eq]
    simp
  have hcore : ∀ i i', (E * (f.cfg m).core * Eᴴ) i i' =
      ∑ J, (k : 𝕜) * ∑ l, ∑ l', E i (Sum.inl (l, J)) * (f.n J * (f.n J)ᴴ) l l' * star (E i' (Sum.inl (l', J))) +
      ∑ j, ((line v (g.u j)).card : 𝕜) * (E i (Sum.inr j) * star (E i' (Sum.inr j))) := by
    intro i i'
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.mul_apply, Cfg.core, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, sum_const_zero, add_zero, zero_add,
      conjTranspose_apply]
    congr 1
    · rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun J _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type_right, sum_eq_single J, mul_sum, mul_sum]
      · refine sum_congr rfl fun l' _ => ?_
        rw [blockDiagonal_apply_eq]
        change _ * (((k : 𝕜) • (f.n J * (f.n J)ᴴ)) l l' * _) = _
        rw [Matrix.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_apply, conjTranspose_apply]
        ring
      · intro J' _ hJ
        exact sum_eq_zero fun l' _ => by rw [blockDiagonal_apply_ne _ _ _ hJ.symm, zero_mul]
      · simp
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single j]
      · rw [diagonal_apply_eq]; change _ * (((line v (g.u j)).card : 𝕜) * _) = _; ring
      · intro j' _ hj; rw [diagonal_apply_ne _ hj.symm, zero_mul]
      · simp
  have ht : (f.cfg m).total = E * (f.cfg m).core * Eᴴ + (f.cfg m).x * (f.cfg m).xᴴ + (f.cfg m).y * (f.cfg m).yᴴ := by
    rw [← hE]; rfl
  ext i i'
  rw [ht, Matrix.add_apply, Matrix.add_apply, hcore, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [conjTranspose_apply]
  rw [g.split h fun a => f.X i a * star (f.X i' a)]
  have h1 : ∑ b, (f.cfg m).x i b * star ((f.cfg m).x i' b) = ∑ a ∈ g.rem, f.X i a * star (f.X i' a) :=
    sum_z f.z fun a => f.X i a * star (f.X i' a)
  have h2 : ∀ j, ∑ a ∈ line v (g.u j), f.X i a * star (f.X i' a) =
      ((line v (g.u j)).card : 𝕜) * (E i (Sum.inr j) * star (E i' (Sum.inr j))) := fun j => by
    rw [sum_congr rfl fun a ha => f.X_line hv i i' ha, sum_const, nsmul_eq_mul]; rfl
  have h3 : ∀ J, ∑ a ∈ g.blk J, f.X i a * star (f.X i' a) =
      (k : 𝕜) * ∑ l, ∑ l', E i (Sum.inl (l, J)) * (f.n J * (f.n J)ᴴ) l l' * star (E i' (Sum.inl (l', J))) +
        (f.cfg m).y i J * star ((f.cfg m).y i' J) := fun J => by
    rw [blk, (g.elig J).sum_block hv h.scale.k_ge, sum_congr rfl fun a ha => f.X_line hv i i' ha, sum_const,
      sum_congr rfl fun a ha => f.X_line hv i i' ha, sum_const, (g.elig J).card_a, (g.elig J).card_b, ← smul_add,
      nsmul_eq_mul, add_comm]
    congr 2
    have ea : ∀ i, f.X i (g.a J) = ∑ l, f.n J l 0 * E i (Sum.inl (l, J)) := fun i => by
      rw [X, Matrix.of_apply, f.va, inner_sum]
      exact sum_congr rfl fun l _ => inner_smul_right _ _ _
    have eb : ∀ i, f.X i (g.b J) = ∑ l, f.n J l 1 * E i (Sum.inl (l, J)) := fun i => by
      rw [X, Matrix.of_apply, f.vb, inner_sum]
      exact sum_congr rfl fun l _ => inner_smul_right _ _ _
    simp only [ea, eb, Fin.sum_univ_two, star_add, star_mul', Matrix.mul_apply, conjTranspose_apply]
    ring
  rw [h1, sum_congr rfl fun j _ => h2 j, sum_congr rfl fun J _ => h3 J, sum_add_distrib]
  ring

end Frame

/-- Every selection with at most `d` columns has such a basis. -/
lemma exists_frame (g : Groups k p v S U) (h : Ctx k m p v) (h7 : Part7 𝕜) (hd : Fintype.card (Col S U) ≤ d) :
    ∃ r : ℕ, Nonempty (g.Frame (Fin r) (Fin g.rem.card)) := by
  obtain ⟨f⟩ := g.exists_planes h
  obtain ⟨r, e, H, h1, h2⟩ := h7 d (Col S U) f.col hd
  exact ⟨r, ⟨{ f with e := e, H := H, pos := h1, hcol := h2, z := g.rem.equivFin.symm }⟩⟩

end Groups

end FrameUniform
