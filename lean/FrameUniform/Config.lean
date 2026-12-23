import FrameUniform.Statement
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.RCLike.Basic

/-!
# A configuration in aligned coordinates

The middle part of the proof works with finitely many coordinate vectors and matrices. The coordinates are those of
an orthonormal basis whose first members are aligned with the lines of high multiplicity.

* `S` indexes the selected planar blocks. Each has two lines of multiplicity `k` and one extra vector.
* `U` indexes the other lines of high multiplicity, `n j` copies of line `j`.
* `Col S U` indexes the aligned coordinates, two for every block and one for every other line. `ρ` indexes the rest.
* `β` indexes all other positions.

In these coordinates the column `i` of `H`, followed by zeros, is a unit vector in the plane of a block or on a
line. The columns of `x` are the remaining vectors and the columns of `y` are the extra vectors.
-/

namespace FrameUniform

open Finset Matrix
open scoped ComplexOrder

/-- The aligned coordinates. -/
abbrev Col (S U : Type) := (Fin 2 × S) ⊕ U

/-- All coordinates. -/
abbrev Ax (S U ρ : Type) := Col S U ⊕ ρ

/-- The sum of the squares of the absolute values of the entries. -/
noncomputable def frobSq {𝕜 m n : Type} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- The trace of `(A - k) (k + 1 - A)` for a Hermitian matrix `A`. -/
noncomputable def quadTr {𝕜 m : Type} [RCLike 𝕜] [Fintype m] (k : ℕ) (A : Matrix m m 𝕜) : ℝ :=
  (2 * k + 1) * RCLike.re A.trace - frobSq A - k * (k + 1) * Fintype.card m

/-- The function `(x - k) (k + 1 - x)`. -/
def quad (k : ℕ) (x : ℝ) : ℝ := (x - k) * (k + 1 - x)

/-- The data of a configuration in aligned coordinates. -/
structure Cfg (𝕜 : Type) [RCLike 𝕜] (S U ρ β : Type) where
  /-- The multiplicity. -/
  k : ℕ
  /-- The residual: the cost of all pairs outside the selected blocks, plus the assumed gain over the bound. -/
  R : ℝ
  /-- The cost of the outside contacts of the selected lines, divided by `k`. -/
  Lc : ℝ
  /-- The cost of the outside contacts of the extra vectors, divided by `k`. -/
  Ly : ℝ
  /-- The number `k (1 - p / 2)`. -/
  γ : ℝ
  /-- The multiplicities of the unselected lines. -/
  n : U → ℕ
  /-- The sum of the projections to the two lines of a block, in an orthonormal basis of the plane. -/
  M : S → Matrix (Fin 2) (Fin 2) 𝕜
  /-- The direction of the projection of the extra vector to the plane of its block. -/
  t : S → Fin 2 → 𝕜
  /-- The length of that projection. -/
  c : S → ℝ
  /-- The aligned part of the orthonormal bases of the groups. -/
  H : Matrix (Col S U) (Col S U) 𝕜
  /-- The remaining vectors, as columns. -/
  x : Matrix (Ax S U ρ) β 𝕜
  /-- The extra vectors, as columns. -/
  y : Matrix (Ax S U ρ) S 𝕜

namespace Cfg

variable {𝕜 : Type} [RCLike 𝕜] {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- The sum of the projections to all core positions, in the orthonormal bases of the groups. -/
noncomputable def core : Matrix (Col S U) (Col S U) 𝕜 :=
  fromBlocks (blockDiagonal fun J => (c.k : 𝕜) • c.M J) 0 0 (diagonal fun j => (c.n j : 𝕜))

/-- The aligned coordinates of the remaining vectors. -/
def xa : Matrix (Col S U) β 𝕜 := c.x.submatrix Sum.inl id

/-- The aligned coordinates of the extra vectors. -/
def ya : Matrix (Col S U) S 𝕜 := c.y.submatrix Sum.inl id

/-- The frame operator: the sum of the projections to all positions. -/
noncomputable def total : Matrix (Ax S U ρ) (Ax S U ρ) 𝕜 :=
  fromBlocks (c.H * c.core * c.H) 0 0 0 + c.x * c.xᴴ + c.y * c.yᴴ

/-- The aligned part of the frame operator. -/
noncomputable def A : Matrix (Col S U) (Col S U) 𝕜 := c.total.submatrix Sum.inl Sum.inl

/-- The operator of an ideal block with its extra vector. -/
def ideal (J : S) : Matrix (Fin 2) (Fin 2) 𝕜 := (c.k : 𝕜) • c.M J + vecMulVec (c.t J) (star (c.t J))

/-- The diagonal entry of the frame operator on an unselected line. -/
noncomputable def a (j : U) : ℝ := RCLike.re (c.A (Sum.inr j) (Sum.inr j))

/-- That entry moved to the nearest point of `[k, k + 1]`. -/
noncomputable def clip (j : U) : ℝ := max (c.k : ℝ) (min (c.k + 1) (c.a j))

/-- The block diagonal reference operator. -/
noncomputable def ref : Matrix (Ax S U ρ) (Ax S U ρ) 𝕜 :=
  fromBlocks (fromBlocks (blockDiagonal c.ideal) 0 0 (diagonal fun j => ((c.clip j : ℝ) : 𝕜))) 0 0
    (diagonal fun _ => (((c.k : ℝ) + 1 / 2 : ℝ) : 𝕜))

/-- The squared coordinate of a remaining vector on an unselected line. -/
noncomputable def p (j : U) (b : β) : ℝ := ‖c.x (Sum.inl (Sum.inr j)) b‖ ^ 2

/-- The squared inner product of a remaining vector with an unselected line. -/
noncomputable def con (j : U) (b : β) : ℝ := ‖(c.H * c.xa) (Sum.inr j) b‖ ^ 2

/-- The sum of `p` over the unselected lines. -/
noncomputable def P : ℝ := ∑ j, ∑ b, c.p j b

/-- The same sum over the coordinates of the selected blocks. -/
noncomputable def Ps : ℝ := ∑ i : Fin 2 × S, ∑ b, ‖c.x (Sum.inl (Sum.inl i)) b‖ ^ 2

/-- The variance on one line. -/
noncomputable def V (j : U) : ℝ := ∑ b, c.p j b * (1 - c.p j b)

/-- The error on one line. -/
noncomputable def e (j : U) : ℝ := |c.a j - c.n j - ∑ b, c.p j b|

/-- The loss on one line. -/
noncomputable def g (j : U) : ℝ := c.V j + c.e j - quad c.k (c.a j)

/-- The squared distance of the extra vectors from the aligned planes. -/
noncomputable def Ystar : ℝ := ∑ J, (1 - ∑ l : Fin 2, ‖c.y (Sum.inl (Sum.inl (l, J))) J‖ ^ 2)

/-- The error of the alignment, seen from the remaining vectors. -/
noncomputable def Θ : ℝ := frobSq ((c.H - 1) * c.xa)

/-- The lost squares. -/
noncomputable def Q : ℝ := frobSq (c.total - c.ref) + ∑ j, (c.g j - (c.a j - c.clip j) ^ 2)

/-- All that the later parts use about a configuration. The number `10 ^ (-96)` is the square of `10 ^ (-48)`. -/
structure Valid : Prop where
  k_large : (10 : ℝ) ^ 200 ≤ √c.k
  R_pos : 0 < c.R
  Lc_nonneg : 0 ≤ c.Lc
  Ly_nonneg : 0 ≤ c.Ly
  γ_lower : 0.36 ≤ c.γ
  γ_upper : c.γ ≤ 0.361
  γ_near : |2 * (2 * Real.log 2) * c.γ - 1| ≤ 1 / 10 ^ 190
  n_lower : ∀ j, (c.k : ℝ) - 3 * 10 ^ 4 * √c.k ≤ c.n j
  n_upper : ∀ j, (c.n j : ℝ) ≤ c.k + 2
  M_herm : ∀ J, (c.M J).IsHermitian
  /-- The two lines of a block are nearly orthogonal. -/
  M_near : ∀ J, frobSq (c.M J - 1) ≤ 2 * (0.52 / c.k) ^ 2
  t_unit : ∀ J, ∑ l, ‖c.t J l‖ ^ 2 = 1
  c_nonneg : ∀ J, 0 ≤ c.c J
  c_le : ∀ J, c.c J ≤ 1
  x_unit : ∀ b, ∑ i, ‖c.x i b‖ ^ 2 = 1
  y_unit : ∀ J, ∑ i, ‖c.y i J‖ ^ 2 = 1
  H_pos : c.H.PosSemidef
  /-- The columns of each block are orthonormal. -/
  H_block : ∀ J l l', (c.H * c.H) (Sum.inl (l, J)) (Sum.inl (l', J)) = if l = l' then 1 else 0
  /-- The unselected lines are given by unit vectors. -/
  H_line : ∀ j, (c.H * c.H) (Sum.inr j) (Sum.inr j) = 1
  /-- (12): different groups are nearly orthogonal. -/
  gram : c.k * frobSq (c.H * c.H - 1) ≤ 1 / 10 ^ 96 * c.R
  /-- The coordinates of the extra vector of a block in the plane of the block. -/
  y_plane : ∀ J l, (c.H * c.ya) (Sum.inl (l, J)) J = (c.c J : 𝕜) * c.t J l
  /-- (10): the distance of the extra vectors from their planes. -/
  leak : ∑ J, (1 - c.c J ^ 2) ≤ 1.02 * c.Ly + 1 / 10 ^ 96 * c.R
  /-- (13): the number of remaining positions. -/
  card : (Fintype.card β : ℝ) ≤ 2 * √c.k * c.R
  /-- The contacts of the remaining vectors with the unselected lines. -/
  con_sum : ∑ j, ∑ b, c.con j b ≤ 3 * 10 ^ 4 * c.R
  /-- The contacts of the remaining vectors with the planes of the blocks. -/
  plane_sum : ∑ i : Fin 2 × S, ∑ b, ‖(c.H * c.xa) (Sum.inl i) b‖ ^ 2 ≤ 1.001 * c.Lc
  /-- The contacts of the extra vectors with the unselected lines. -/
  line_sum : ∑ j, ∑ J, ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2 ≤ 2 * c.Ly
  /-- (7): no remaining vector is close to an unselected line. -/
  sep : ∀ j b, c.con j b ≤ 1 - 1 / 10 ^ 4
  /-- (9), second half. -/
  L_le : 11 * (c.Lc + c.Ly) ≤ c.R
  /-- (9), first half, with the assumed gain. -/
  main : ∑ J, quadTr c.k (c.ideal J) + c.R ≤ quadTr c.k c.total
  /-- (5) for all pairs outside the blocks. -/
  entropy : 11 * (c.Lc + c.Ly) + c.γ / c.k * (2 * ∑ j, ∑ b, c.n j * Real.negMulLog (c.con j b) +
    ∑ b, ∑ b', Real.negMulLog (‖(c.xᴴ * c.x) b b'‖ ^ 2)) ≤ c.R

/-- The conclusions of Part 8: the bounds (16) to (19). -/
structure QuadBounds : Prop where
  Θ_le : c.Θ ≤ 3 / 10 ^ 96 * c.R
  P_le : c.P ≤ 7 * 10 ^ 4 * c.R
  Ps_le : c.Ps + c.Ystar ≤ 1.1 * (c.Lc + c.Ly) + 400 / 10 ^ 96 * c.R
  e_le : ∑ j, c.e j ≤ 2.1 * (c.Lc + c.Ly) + 400 / 10 ^ 96 * c.R
  Q_le : c.Q ≤ 10 ^ 5 * c.R
  main : c.R + c.Q ≤ ∑ j, c.V j + 7 * (c.Lc + c.Ly) + 1 / 10 ^ 90 * c.R
  g_nonneg : ∀ j, 0 ≤ c.g j
  clip_le : ∀ j, (c.a j - c.clip j) ^ 2 ≤ c.g j
  g_sum : ∑ j, c.g j ≤ c.Q
  total_le : frobSq (c.total - c.ref) ≤ c.Q

end Cfg

/-! ### The polynomial that replaces the logarithm -/

/-- The polynomial below `-log x`. -/
noncomputable def ell (x : ℝ) : ℝ :=
  (1 - x) * (2 * Real.log 2 + (2 - 2 * Real.log 2) * (1 - 2 * x) + (1 - 2 * x) ^ 2 / 6)

/-- The gap between the entropy bound and the variance at one point. -/
noncomputable def pointGap (x : ℝ) : ℝ := x * ell x - 2 * Real.log 2 * (x * (1 - x))

namespace Cfg

variable {𝕜 : Type} [RCLike 𝕜] {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
  [DecidableEq S] [DecidableEq U] [DecidableEq ρ] (c : Cfg 𝕜 S U ρ β)

/-- A remaining vector with a large coordinate on an unselected line. -/
def Large (b : β) : Prop := ∃ j, 1 / 4 < c.p j b

/-- The part of a remaining vector outside the unselected lines. -/
noncomputable def rest (b : β) : ℝ := 1 - ∑ j, c.p j b

open Classical in
/-- The gap (25) of one remaining vector. -/
noncomputable def gap (b : β) : ℝ :=
  ∑ j, pointGap (c.p j b) + if c.Large b then c.rest b * ell (c.rest b) else 0

/-- The conclusions of Part 10: the first bound in (22), and (26), (27). -/
structure EntropyBounds : Prop where
  con_near : ∑ j, ∑ b, |c.con j b - c.p j b| ≤ 1 / 10 ^ 45 * c.R
  gap_large : ∀ b, c.Large b → 2 * Real.log 2 * (c.rest b * (1 - c.rest b)) +
    1 / 6 * ∑ j, c.p j b * (1 - c.p j b) * (1 - 2 * c.p j b) ^ 2 ≤ c.gap b
  gap_small : ∀ b, ¬ c.Large b → 0.3 * ∑ j, c.p j b * (1 - c.p j b) ≤ c.gap b
  small : c.Q + (c.Lc + c.Ly) + ∑ b, c.gap b ≤ 1 / 10 ^ 40 * c.R
  V_near : |∑ j, c.V j - c.R| ≤ 1 / 10 ^ 38 * c.R
  e_small : ∑ j, c.e j + c.Ystar ≤ 1 / 10 ^ 39 * c.R

/-- The conclusion of Part 11: a remaining vector and two unselected lines that form a block. -/
def Missed : Prop := ∃ (b : β) (i j : U), i ≠ j ∧ c.n i = c.k ∧ c.n j = c.k ∧
  0.49 ≤ c.k * ‖(c.H * c.H) (Sum.inr i) (Sum.inr j)‖ ∧ c.k * ‖(c.H * c.H) (Sum.inr i) (Sum.inr j)‖ ≤ 0.51 ∧
  |c.con i b - 1 / 2| ≤ 1 / 10 ^ 11 ∧ |c.con j b - 1 / 2| ≤ 1 / 10 ^ 11 ∧
  1 - 1 / 10 ^ 21 ≤ c.con i b + c.con j b ∧
  (∀ b', b' ≠ b → c.con i b' ≤ 1 / 10 ^ 18 ∧ c.con j b' ≤ 1 / 10 ^ 18) ∧
  ∀ J, ‖(c.H * c.ya) (Sum.inr i) J‖ ^ 2 ≤ 1 / 10 ^ 18 ∧ ‖(c.H * c.ya) (Sum.inr j) J‖ ^ 2 ≤ 1 / 10 ^ 18

end Cfg

end FrameUniform
