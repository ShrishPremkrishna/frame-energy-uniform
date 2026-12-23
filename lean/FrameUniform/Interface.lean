import FrameUniform.Config

/-!
# The parts of the proof as statements, and how they give the theorem

Each `PartN` is a statement. `transition_of_parts` derives the theorem from all of them, without further
assumptions. Numbers in parentheses, such as (7), label the main estimates in all files.
-/

namespace FrameUniform

open Finset Matrix FrameEnergy
open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-! ### Parts 1 to 3: the scalar threshold and the minimizer -/

/-- Part 1: repeated bases, the competitor above the crossing, and monotonicity in the exponent. -/
def Part1 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (k : ℕ) (p₀ : ℝ), 2 ≤ k → IsCrossing k p₀ → ∀ d m N : ℕ, 1 ≤ m → m < d → N = k * d + m →
    (∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k v) ∧
    (∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k v →
      ∀ p : ℝ, 0 < p → offEnergy p v = repeatedEnergy k d m) ∧
    (∀ p : ℝ, p₀ < p → ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      offEnergy p v < repeatedEnergy k d m) ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
      offEnergy p₀ v ≤ offEnergy p v)

/-- The consequences (4) of the crossing equation. -/
structure Scale (k : ℕ) (p : ℝ) : Prop where
  crossing : IsCrossing k p
  log_ge : (10 : ℝ) ^ 100 ≤ Real.log k
  sqrt_ge : (10 : ℝ) ^ 200 ≤ √k
  log_le : Real.log (2 * k) ≤ k / 10 ^ 200
  p_ge : 2 - 2 / k ≤ p
  γ_lower : 0.36 ≤ k * (1 - p / 2)
  γ_upper : k * (1 - p / 2) ≤ 0.361
  γ_near : |2 * (2 * Real.log 2) * (k * (1 - p / 2)) - 1| ≤ 1 / 10 ^ 190

/-- Part 2: the crossing exists, is unique and satisfies (4). -/
def Part2 : Prop :=
  ∀ k : ℕ, (10 : ℝ) ^ 100 ≤ Real.log k → ∃ p, Scale k p ∧ ∀ p', IsCrossing k p' → p' = p

/-- A minimizer with energy below the bound. -/
structure Minimizer (k d m : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop where
  m_pos : 1 ≤ m
  m_lt : m < d
  N_eq : N = k * d + m
  unit : ∀ i, ‖v i‖ = 1
  min : ∀ w : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖w i‖ = 1) → offEnergy p v ≤ offEnergy p w
  below : offEnergy p v < repeatedEnergy k d m

/-- One-position minimality and the row bounds (6). -/
structure RowFacts (k : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop where
  move : ∀ i z, ‖z‖ = 1 → ∑ j ∈ univ.erase i, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ≤
    ∑ j ∈ univ.erase i, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p
  row_ge : ∀ z, ‖z‖ = 1 → (k : ℝ) - 1 ≤ ∑ j, ‖(inner 𝕜 z (v j) : 𝕜)‖ ^ p
  row_le : ∀ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ≤ k + 2

/-- Part 3: a minimizer exists, and it has the row bounds. -/
def Part3 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (k d m N : ℕ) (p : ℝ), Scale k p → 1 ≤ m → m < d → N = k * d + m →
    ((∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧ offEnergy p v < repeatedEnergy k d m) →
      ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), Minimizer k d m p v) ∧
    ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), Minimizer k d m p v → RowFacts k p v

/-! ### Part 4: separation -/

/-- The squared inner product of two positions. -/
noncomputable def sq (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (i j : Fin N) : ℝ :=
  ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2

/-- The cost `C (t) = t ^ (p / 2) - t` of a pair. -/
noncomputable def cost (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (i j : Fin N) : ℝ :=
  ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p - sq v i j

/-- (7): a position of small cost is far from every other line. -/
def Separated (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∀ i, ∑ j, cost p v i j ≤ 1 / 10 ^ 6 → ∀ j, sq v i j = 1 ∨ sq v i j ≤ 1 - 1 / 10 ^ 4

/-- Part 4. -/
def Part4 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (k d m N : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)), Scale k p → Minimizer k d m p v →
    RowFacts k p v → Separated p v

/-! ### Part 5: planar blocks -/

open Classical in
/-- The positions on the line of position `i`. -/
noncomputable def line (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (i : Fin N) : Finset (Fin N) :=
  univ.filter fun j => sq v i j = 1

/-- The positions of a block: two lines and one extra position. -/
noncomputable def block (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (a b y : Fin N) : Finset (Fin N) :=
  insert y (line v a ∪ line v b)

/-- The positions `a`, `b`, `y` give an eligible block. The vector `z` is the projection of the extra vector to the
plane of the two lines. -/
structure Eligible (k : ℕ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (a b y : Fin N) : Prop where
  card_a : (line v a).card = k
  card_b : (line v b).card = k
  lower : 0.48 ≤ k * ‖(inner 𝕜 (v a) (v b) : 𝕜)‖
  upper : k * ‖(inner 𝕜 (v a) (v b) : 𝕜)‖ ≤ 0.52
  con_a : 0.4 ≤ sq v a y ∧ sq v a y ≤ 0.6
  con_b : 0.4 ≤ sq v b y ∧ sq v b y ≤ 0.6
  plane : ∃ z ∈ Submodule.span 𝕜 {v a, v b}, inner 𝕜 (v a) (v y - z) = (0 : 𝕜) ∧
    inner 𝕜 (v b) (v y - z) = (0 : 𝕜) ∧
    0.48 * ‖z‖ ^ 2 ≤ sq v a y ∧ sq v a y ≤ 0.52 * ‖z‖ ^ 2 ∧
    0.48 * ‖z‖ ^ 2 ≤ sq v b y ∧ sq v b y ≤ 0.52 * ‖z‖ ^ 2
  isolated : ∀ i ∈ block v a b y, ∀ j ∉ block v a b y, sq v i j ≤ 1 / 10 ^ 14

/-- Coordinates in the plane of a block, the local comparison, and the two bounds for its outside contacts. -/
def BlockData (k : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (a b y : Fin N) : Prop :=
  ∃ (w : Fin 2 → EuclideanSpace 𝕜 (Fin d)) (n : Matrix (Fin 2) (Fin 2) 𝕜) (t : Fin 2 → 𝕜) (c : ℝ),
    Orthonormal 𝕜 w ∧ v a = ∑ l, n l 0 • w l ∧ v b = ∑ l, n l 1 • w l ∧
    frobSq (n * nᴴ - 1) ≤ 2 * (0.52 / k) ^ 2 ∧
    ∑ l, ‖t l‖ ^ 2 = 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ (∀ l, inner 𝕜 (w l) (v y) = (c : 𝕜) * t l) ∧
    (k - 2) * (1 - c ^ 2) ≤ 1.01 * ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v y) (v j) : 𝕜)‖ ^ p +
      202 / k * ∑ i ∈ line v a ∪ line v b, ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ∧
    11 / k * ∑ i ∈ block v a b y, ∑ j ∈ (block v a b y)ᶜ, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p ≤
      ∑ i ∈ block v a b y, ∑ j ∈ (block v a b y)ᶜ, cost p v i j ∧
    quadTr k ((k : 𝕜) • (n * nᴴ) + vecMulVec t (star t)) ≤
      ∑ i ∈ block v a b y, ∑ j ∈ block v a b y, cost p v i j

/-- Part 5: the data of each eligible block. Two eligible blocks are equal or disjoint. -/
def Part5 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (k d m N : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)), Scale k p → Minimizer k d m p v →
    RowFacts k p v →
    (∀ a b y, Eligible k v a b y → BlockData k p v a b y) ∧
    ∀ a b y a' b' y', Eligible k v a b y → Eligible k v a' b' y' →
      block v a b y = block v a' b' y' ∨ Disjoint (block v a b y) (block v a' b' y')

/-! ### Parts 6 and 7: the aligned configuration -/

/-- Part 7: a polar decomposition. At most `d` vectors are a positive semidefinite matrix applied to the first
members of an orthonormal basis. -/
def Part7 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (d : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (w : κ → EuclideanSpace 𝕜 (Fin d)), Fintype.card κ ≤ d →
    ∃ (r : ℕ) (e : OrthonormalBasis (κ ⊕ Fin r) 𝕜 (EuclideanSpace 𝕜 (Fin d))) (H : Matrix κ κ 𝕜),
      H.PosSemidef ∧ ∀ j, w j = ∑ i, H i j • e (Sum.inl i)

/-- The configuration `c` is `v` in other coordinates, and no unselected line belongs to an eligible block. -/
structure Realization {S U ρ β : Type} [Fintype S] [Fintype U] [Fintype ρ] [Fintype β]
    [DecidableEq S] [DecidableEq U] [DecidableEq ρ]
    (k : ℕ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (c : Cfg 𝕜 S U ρ β) where
  /-- The new coordinates. -/
  e : OrthonormalBasis (Ax S U ρ) 𝕜 (EuclideanSpace 𝕜 (Fin d))
  /-- One position on each unselected line. -/
  pu : U → Fin N
  /-- The remaining positions. -/
  pb : β → Fin N
  /-- The extra positions. -/
  py : S → Fin N
  k_eq : c.k = k
  hu : ∀ j, v (pu j) = ∑ i, c.H i (Sum.inr j) • e (Sum.inl i)
  hb : ∀ i b, c.x i b = inner 𝕜 (e i) (v (pb b))
  hy : ∀ i J, c.y i J = inner 𝕜 (e i) (v (py J))
  hn : ∀ j, c.n j = (line v (pu j)).card
  far : ∀ j j', j ≠ j' → sq v (pu j) (pu j') ≤ 1 / 10 ^ 60
  /-- Every position is on an unselected line, or remaining, or extra, or on a selected line. -/
  cover : ∀ a, (∃ j, a ∈ line v (pu j)) ∨ (∃ b, a = pb b) ∨ (∃ J, a = py J) ∨ ∀ j, sq v (pu j) a ≤ 1 / 10 ^ 60
  unselected : ∀ j b y, ¬ Eligible k v (pu j) b y

/-- Part 6: selecting the blocks and the core lines, (11) to (13), and the change of coordinates. -/
def Part6 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  Part7 𝕜 → ∀ (k d m N : ℕ) (p : ℝ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)), Scale k p → Minimizer k d m p v →
    RowFacts k p v → Separated p v → (∀ a b y, Eligible k v a b y → BlockData k p v a b y) →
    (∀ a b y a' b' y', Eligible k v a b y → Eligible k v a' b' y' →
      block v a b y = block v a' b' y' ∨ Disjoint (block v a b y) (block v a' b' y')) →
    ∃ (s u r n : ℕ) (c : Cfg 𝕜 (Fin s) (Fin u) (Fin r) (Fin n)), c.Valid ∧ Nonempty (Realization k v c)

/-! ### Parts 8 to 12: the aligned configuration has a block that was missed -/

/-- Part 8: the bounds for the lost squares and the errors. -/
def Part8 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (s u r n : ℕ) (c : Cfg 𝕜 (Fin s) (Fin u) (Fin r) (Fin n)), c.Valid → c.QuadBounds

/-- Part 9: the polynomial comparison (20) and the transfer (21). -/
structure Part9 : Prop where
  ell_nonneg : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ ell x
  ell_le : ∀ x, 0 ≤ x → x ≤ 1 → ell x ≤ 3
  ell_log : ∀ x, 0 < x → x ≤ 1 → ell x ≤ -Real.log x
  vector : ∀ (ι : Type) [Fintype ι] (x : ι → ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
    1 / 6 * ∑ i, x i * (1 - x i) * (1 - 2 * x i) ^ 2 ≤ ∑ i, pointGap (x i)
  point : ∀ x, 0 ≤ x → x ≤ 1 / 4 → 0.3 * (x * (1 - x)) ≤ pointGap x
  transfer : ∀ w M r t : ℝ, 0 ≤ w → w ≤ M → 1 ≤ M → 0 ≤ r → r ≤ Real.exp (-w) → 0 ≤ t → t ≤ 1 →
    w * r - M * |t - r| ≤ Real.negMulLog t

/-- Part 10: the entropy pays for all coordinates and missing dimensions. -/
def Part10 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (s u r n : ℕ) (c : Cfg 𝕜 (Fin s) (Fin u) (Fin r) (Fin n)), Part9 → c.Valid → c.QuadBounds → c.EntropyBounds

/-- Part 11: some remaining vector and two unselected lines form a block. -/
def Part11 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (s u r n : ℕ) (c : Cfg 𝕜 (Fin s) (Fin u) (Fin r) (Fin n)), c.Valid → c.QuadBounds → c.EntropyBounds → c.Missed

/-- Part 12: such a block is eligible in the original configuration. -/
def Part12 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (k d N s u r n : ℕ) (v : Fin N → EuclideanSpace 𝕜 (Fin d)) (c : Cfg 𝕜 (Fin s) (Fin u) (Fin r) (Fin n)),
    (∀ i, ‖v i‖ = 1) → c.Valid → ∀ R : Realization k v c, c.Missed → ∃ j b y, Eligible k v (R.pu j) b y

/-- The parts give the theorem. -/
theorem transition_of_parts (h1 : Part1 𝕜) (h2 : Part2) (h3 : Part3 𝕜) (h4 : Part4 𝕜) (h5 : Part5 𝕜)
    (h6 : Part6 𝕜) (h7 : Part7 𝕜) (h8 : Part8 𝕜) (h9 : Part9) (h10 : Part10 𝕜)
    (h11 : Part11 𝕜) (h12 : Part12 𝕜) :
    TransitionTheorem 𝕜 := by
  intro k hk
  obtain ⟨p₀, hs, hu⟩ := h2 k hk
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    have h0 : 0 < Real.log k := lt_of_lt_of_le (by positivity) hk
    rcases this with rfl | rfl <;> simp at h0
  refine ⟨p₀, hs.crossing, hu, hs.p_ge, fun d m N hm hmd hN => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := h1 k p₀ hk2 hs.crossing d m N hm hmd hN
  refine ⟨r1, r2, fun p hp hpp v hv => ?_, r3⟩
  refine le_trans ?_ (r4 p hp hpp v hv)
  by_contra hlt
  obtain ⟨v, hv⟩ := (h3 k d m N p₀ hs hm hmd hN).1 ⟨v, hv, not_le.1 hlt⟩
  have hr := (h3 k d m N p₀ hs hm hmd hN).2 v hv
  obtain ⟨b1, b2⟩ := h5 k d m N p₀ v hs hv hr
  obtain ⟨s, u, r, n, c, hc, ⟨R⟩⟩ := h6 h7 k d m N p₀ v hs hv hr (h4 k d m N p₀ v hs hv hr) b1 b2
  have hq := h8 s u r n c hc
  obtain ⟨j, b, y, hj⟩ := h12 k d N s u r n v c hv.unit hc R (h11 s u r n c hc hq (h10 s u r n c h9 hc hq))
  exact R.unselected j b y hj

end FrameUniform
