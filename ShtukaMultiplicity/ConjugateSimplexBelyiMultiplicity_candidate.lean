import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import ShtukaMultiplicity.AbsoluteShtukaJetTower_candidate

/-!
# X-Axis Conjugate-Symmetric Two-Leg Shtuka Simplex Determinant, All-Odd-Primes CM `Λ`-Ring Divisibility, Native CM-Radix Power Sharing, and Belyi–Beta Idempotent Multiplicity Filter

> **STATUS: ACTIVE FRONTIER (Native Absolute Shtuka / CM Lemniscatic Formulation — Zero Tensor Vocabulary)**

This module constructs and proves four native Absolute Shtuka multiplicity mechanisms on `ℤ[i]`
and `v^2 = u^3 - u`:

1. **Artin–Hasse / Dwork Second-Witt-Ghost Valuation Slope (`d_p = (p - 1) / p^2`)**
   (`dworkSecondGhostSlope`, `dwork_artinHasse_second_ghost_slope`):
   Cancelling Witt ghost levels `j = 0, 1` in Dwork's formal-group exponential leaves residual
   Witt ghost levels `j ≥ 2`, where every degree-`r · p^j` valuation exponent satisfies the
   universal lower bound
   `r * p^j * ((p - 1) / p^2) ≤ r * ((p^j - 1) / (p - 1) - j)` for all `p ≥ 2`, `j ≥ 2`, `r ≥ 0`,
   with exact equality at the second Witt ghost level `j = 2`.

2. **Closed-Form X-Axis Conjugate-Symmetric Two-Leg Shtuka Simplex Determinant & Simultaneous
   All-Odd-Primes CM `Λ`-Ring Divisibility**
   (`det_simplexVandermondeMatrix`, `det_conjugateSimplexMatrix`,
   `conjugateSimplex_all_odd_primes_dvd`):
   Evaluating the conjugate-symmetric two-leg basis `{z^j z̄^ℓ : j + ℓ ≤ M}` of dimension
   `K = (M + 1)(M + 2) / 2` at the Gaussian simplex `z_{a, b} = u_a + i v_b` (`a + b ≤ M`) yields:
   - Exact algebraic closed-form determinant in `ℤ[i]`:
     `det E_M(u, v) = (-2 i)^(M (M + 1)(M + 2) / 6) · (∏_{0 ≤ r < s ≤ M} (u_s - u_r)^(M + 1 - s)) · (∏_{0 ≤ r < s ≤ M} (v_s - v_r)^(M + 1 - s))`;
   - Simultaneous divisibility on **one fixed global Gaussian-integer matrix** across **all odd
     primes `p`**—both split (`p ≡ 1 (mod 4)`, `ψ_p = id`) and inert (`p ≡ 3 (mod 4)`,
     `ψ_p = star`)—keeping inert primes at full `1 / p` slope with zero `π_p` archimedean tax:
     `(p : ℤ[i])^(∑_{(j, ℓ) ∈ Δ_M} (⌊j / p⌋ + ⌊ℓ / p⌋)) ∣ det E_M(u, v)`.

3. **Native CM Endomorphism Radix `q = N(α)` `m`-th Power Sharing & Rank Retention**
   (`cmIsogeny_radix_power_share_rank_retention`):
   For any split Gaussian prime CM endomorphism `[α] : E → E` of `v^2 = u^3 - u` with prime norm
   `q = N(α)` and `m = q^u`, decomposing `y(v) = α^m v = w(v, c) + z(v, c)` with
   `w(v, c) = α^m (v - b^(q^u))` and `z(v, c) = (α b)^(q^u)` (`b = (v - c) mod q`) makes `z` an
   exact `m`-th power in `ℤ[i]`, pins `w(v, c) ≡ α^m c (mod α^(m + 1))` across all `q = N(α)` rows
   simultaneously, collapses all rows modulo `α^m`, and retains full nonzero Vandermonde determinant
   of order `q = N(α)` in characteristic `0`.

4. **Order-`m` Belyi–Beta Shtuka Polynomial as Universal Idempotent Multiplicity Filter &
   Polarized One-Slot Slope Cancellation**
   (`belyiBetaPoly_l1_le_three_pow`, `belyiBetaPoly_idempotent_hasseDeriv_filter`,
   `belyiBetaPoly_commuting_window_elimination`, `ordered_slope_window_one_slot_cancellation`):
   Our order-`m` Belyi–Beta shtuka polynomial `b_m(X) = belyiBetaHomog m X 1 ∈ ℤ[X]` satisfies
   `∑_{u ≤ 2m - 1} |coeff(b_m, u)| ≤ 3^(2m - 1)`, fixes every idempotent `M^2 = M` in **any**
   (possibly noncommutative) unital ring `A`, annihilates all low-multiplicity Hasse derivatives
   `(D^(i) b_m)(M) = 0` for `1 ≤ i < m`, and reduces every high-order Hasse derivative `i ≥ m` to
   an affine idempotent combination `c_i + d_i M`. Combined with alternating sign pairing on any
   ordered prime log-slope window `[a, b]`, `2m - 1` prime slopes compress into the single-slot
   interval `[a, b]` independently of `m`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Polynomial
open Polynomial Matrix Filter Topology

/-! ## Section 1. Artin–Hasse / Dwork Second-Witt-Ghost Valuation Slope (`d_p = (p - 1) / p^2`) -/

/-- The intrinsic Dwork–Artin–Hasse second-Witt-ghost valuation slope `d_p = (p - 1) / p^2`. -/
def dworkSecondGhostSlope (p : ℕ) : ℝ :=
  ((p : ℝ) - 1) / ((p : ℝ) ^ 2)

private lemma second_ghost_poly_le_pow (p k : ℕ) (hp : 2 ≤ p) :
    (p : ℝ) ^ k * ((p : ℝ) - 1) ^ 2 + ((k : ℝ) + 2) * ((p : ℝ) - 1) + 1 ≤ (p : ℝ) ^ (k + 2) := by
  induction k with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_add]
      linarith [sq_nonneg ((p : ℝ) - 1)]
  | succ k ih =>
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by linarith
      have hmul : (p : ℝ) * ((p : ℝ) ^ k * ((p : ℝ) - 1) ^ 2 + ((k : ℝ) + 2) * ((p : ℝ) - 1) + 1) ≤
          (p : ℝ) * (p : ℝ) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left ih hp_pos
      have hgap :
          (p : ℝ) * ((p : ℝ) ^ k * ((p : ℝ) - 1) ^ 2 + ((k : ℝ) + 2) * ((p : ℝ) - 1) + 1) -
            ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1) ^ 2 + (((k + 1 : ℕ) : ℝ) + 2) * ((p : ℝ) - 1) + 1) =
          ((k : ℝ) + 2) * ((p : ℝ) - 1) ^ 2 := by
        push_cast
        ring
      have hgap_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 2) * ((p : ℝ) - 1) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hpow_step : (p : ℝ) * (p : ℝ) ^ (k + 2) = (p : ℝ) ^ (k + 1 + 2) :=
        (pow_succ' (p : ℝ) (k + 2)).symm
      linarith

/-- **Artin–Hasse / Dwork Second-Witt-Ghost Valuation Slope Theorem**:
For every integer base `p ≥ 2`:
1. `0 < dworkSecondGhostSlope p` and `dworkSecondGhostSlope p < 1 / p`;
2. Exact equality at the second Witt ghost level `j = 2`:
   `((p : ℝ)^2 - 1) / ((p : ℝ) - 1) - 2 = (p : ℝ)^2 * dworkSecondGhostSlope p`;
3. Universal lower bound across all residual Witt ghost levels `j ≥ 2` and multiplicities `r ≥ 0`:
   `r * (p : ℝ)^j * dworkSecondGhostSlope p ≤ r * (((p : ℝ)^j - 1) / ((p : ℝ) - 1) - (j : ℝ))`. -/
theorem dwork_artinHasse_second_ghost_slope {p : ℕ} (hp : 2 ≤ p) :
    (0 < dworkSecondGhostSlope p ∧ dworkSecondGhostSlope p < 1 / (p : ℝ)) ∧
    (((p : ℝ) ^ 2 - 1) / ((p : ℝ) - 1) - 2 = (p : ℝ) ^ 2 * dworkSecondGhostSlope p) ∧
    (∀ {j : ℕ} {r : ℝ}, 2 ≤ j → 0 ≤ r →
      r * (p : ℝ) ^ j * dworkSecondGhostSlope p ≤
        r * (((p : ℝ) ^ j - 1) / ((p : ℝ) - 1) - (j : ℝ))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold dworkSecondGhostSlope
    exact div_pos hp1_pos (pow_pos hp_pos 2)
  · unfold dworkSecondGhostSlope
    rw [div_lt_div_iff₀ (pow_pos hp_pos 2) hp_pos]
    have hdiff : (1 : ℝ) * (p : ℝ) ^ 2 - ((p : ℝ) - 1) * (p : ℝ) = (p : ℝ) := by ring
    linarith
  · unfold dworkSecondGhostSlope
    field_simp [hp_ne, hp1_ne]
    ring
  · intro j r hj hr
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
    have hbase := second_ghost_poly_le_pow p k hp
    have hcore : (p : ℝ) ^ (k + 2) * dworkSecondGhostSlope p ≤
        ((p : ℝ) ^ (k + 2) - 1) / ((p : ℝ) - 1) - ((k + 2 : ℕ) : ℝ) := by
      unfold dworkSecondGhostSlope
      have h1 : (p : ℝ) ^ (k + 2) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) =
          (p : ℝ) ^ k * ((p : ℝ) - 1) := by
        rw [pow_add]
        field_simp [hp_ne]
      rw [h1, le_sub_iff_add_le, le_div_iff₀ hp1_pos]
      have hlhs : ((p : ℝ) ^ k * ((p : ℝ) - 1) + ((k + 2 : ℕ) : ℝ)) * ((p : ℝ) - 1) =
          (p : ℝ) ^ k * ((p : ℝ) - 1) ^ 2 + ((k : ℝ) + 2) * ((p : ℝ) - 1) := by
        push_cast; ring
      linarith
    calc r * (p : ℝ) ^ (k + 2) * dworkSecondGhostSlope p
        = r * ((p : ℝ) ^ (k + 2) * dworkSecondGhostSlope p) := by ring
      _ ≤ r * (((p : ℝ) ^ (k + 2) - 1) / ((p : ℝ) - 1) - ((k + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcore hr

/-! ## Section 2. X-Axis Conjugate-Symmetric Two-Leg Shtuka Simplex Determinant & All-Odd-Primes CM Divisibility -/

/-- The finite 2D integer simplex `Δ_M = {(a, b) ∈ ℕ × ℕ : a + b ≤ M}` of cardinality
`(M + 1)(M + 2) / 2`. -/
def simplexFinset (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab => ab.1 + ab.2 ≤ M)

/-- Subtype of lattice points in the 2D simplex `Δ_M`. -/
abbrev SimplexIdx (M : ℕ) : Type :=
  {ab : ℕ × ℕ // ab ∈ simplexFinset M}

@[simp]
theorem mem_simplexFinset_iff {M : ℕ} {ab : ℕ × ℕ} :
    ab ∈ simplexFinset M ↔ ab.1 + ab.2 ≤ M := by
  simp only [simplexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma sum_simplexIdx_eq {α : Type*} [AddCommMonoid α] (M : ℕ) (g : ℕ × ℕ → α) :
    (∑ cd : SimplexIdx M, g cd.1) = ∑ pair ∈ simplexFinset M, g pair := by
  rw [Finset.univ_eq_attach]
  exact (simplexFinset M).sum_attach g

/-- Row-peeling equivalence `(b = 0) ⊕ (b ≥ 1)` decomposing `Δ_{m + 1} ≃ Fin (m + 2) ⊕ Δ_m`. -/
def simplexRowStepEquiv (m : ℕ) : Fin (m + 2) ⊕ SimplexIdx m ≃ SimplexIdx (m + 1) where
  toFun
    | Sum.inl a => ⟨(a.1, 0), mem_simplexFinset_iff.mpr (by omega)⟩
    | Sum.inr ab => ⟨(ab.1.1, ab.1.2 + 1),
        mem_simplexFinset_iff.mpr (by have := mem_simplexFinset_iff.mp ab.2; omega)⟩
  invFun xy :=
    if h0 : xy.1.2 = 0 then
      Sum.inl ⟨xy.1.1, by have := mem_simplexFinset_iff.mp xy.2; omega⟩
    else
      Sum.inr ⟨(xy.1.1, xy.1.2 - 1),
        mem_simplexFinset_iff.mpr (by have := mem_simplexFinset_iff.mp xy.2; omega)⟩
  left_inv x := by
    rcases x with a | ab
    · simp
    · have hne : ab.1.2 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      congr 1
  right_inv xy := by
    by_cases h0 : xy.1.2 = 0
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext <;> simp [h0]
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext
      · simp
      · dsimp; omega

/-- Total-degree slice equivalence `(a + b ≤ m) ⊕ (a + b = m + 1)` decomposing
`Δ_{m + 1} ≃ Δ_m ⊕ Fin (m + 2)`. -/
def simplexDegStepEquiv (m : ℕ) : SimplexIdx m ⊕ Fin (m + 2) ≃ SimplexIdx (m + 1) where
  toFun
    | Sum.inl ab => ⟨ab.1, mem_simplexFinset_iff.mpr (by have := mem_simplexFinset_iff.mp ab.2; omega)⟩
    | Sum.inr s => ⟨(m + 1 - s.1, s.1), mem_simplexFinset_iff.mpr (by omega)⟩
  invFun xy :=
    if hle : xy.1.1 + xy.1.2 ≤ m then
      Sum.inl ⟨xy.1, mem_simplexFinset_iff.mpr hle⟩
    else
      Sum.inr ⟨xy.1.2, by have := mem_simplexFinset_iff.mp xy.2; omega⟩
  left_inv x := by
    rcases x with ab | s
    · have hle : ab.1.1 + ab.1.2 ≤ m := mem_simplexFinset_iff.mp ab.2
      simp [hle]
    · have hnot : ¬((m + 1 - s.1) + s.1 ≤ m) := by omega
      simp [hnot]
  right_inv xy := by
    by_cases hle : xy.1.1 + xy.1.2 ≤ m
    · simp [hle]
    · have htot : xy.1.1 + xy.1.2 ≤ m + 1 := mem_simplexFinset_iff.mp xy.2
      simp only [hle, ↓reduceDIte]
      apply Subtype.ext
      ext
      · dsimp; omega
      · rfl

/-- Exact cardinality of the 2D simplex `Δ_M`: `card(Δ_M) = (M + 1)(M + 2) / 2`. -/
theorem card_simplexIdx (M : ℕ) :
    Fintype.card (SimplexIdx M) = (M + 1) * (M + 2) / 2 := by
  have htwo : ∀ n : ℕ, 2 * Fintype.card (SimplexIdx n) = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero =>
        have h0 : simplexFinset 0 = {(0, 0)} := by decide
        rw [Fintype.card_coe, h0]
        norm_num
    | succ m ih =>
        rw [← Fintype.card_congr (simplexDegStepEquiv m), Fintype.card_sum, Fintype.card_fin]
        linarith
  rw [← htwo M, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma det_simplex_zero {R : Type*} [CommRing R]
    (A : Matrix (SimplexIdx 0) (SimplexIdx 0) R) :
    A.det = A ⟨(0, 0), mem_simplexFinset_iff.mpr (by omega)⟩
      ⟨(0, 0), mem_simplexFinset_iff.mpr (by omega)⟩ := by
  let d0 : SimplexIdx 0 := ⟨(0, 0), mem_simplexFinset_iff.mpr (by omega)⟩
  letI : Unique (SimplexIdx 0) :=
    { default := d0
      uniq := fun xy => by
        have h := mem_simplexFinset_iff.mp xy.2
        apply Subtype.ext; ext <;> dsimp [d0] <;> omega }
  exact Matrix.det_unique A

private lemma prod_simplex_zero {R : Type*} [CommMonoid R]
    (g : SimplexIdx 0 → R) :
    (∏ ab : SimplexIdx 0, g ab) = g ⟨(0, 0), mem_simplexFinset_iff.mpr (by omega)⟩ := by
  let d0 : SimplexIdx 0 := ⟨(0, 0), mem_simplexFinset_iff.mpr (by omega)⟩
  letI : Unique (SimplexIdx 0) :=
    { default := d0
      uniq := fun xy => by
        have h := mem_simplexFinset_iff.mp xy.2
        apply Subtype.ext; ext <;> dsimp [d0] <;> omega }
  exact Fintype.prod_unique g

private lemma fin_Ioi_castSucc (n : ℕ) (i : Fin n) :
    Finset.Ioi i.castSucc =
      (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪ {Fin.last n} ∧
    Fin.last n ∉ (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  refine ⟨?_, ?_⟩
  · ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Fin.castSucc_lt_last]
    · simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_singleton,
        Function.Embedding.coeFn_mk, Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last k).ne,
        or_false]
      exact ⟨fun h => ⟨k, h, rfl⟩,
        by rintro ⟨a, ha, hka⟩; cases Fin.castSucc_injective n hka; exact ha⟩
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro a _ ha
    exact (Fin.castSucc_lt_last a).ne ha

/-- Universal determinant-`1` lemma for any family of simplex matrices `A M` that is upper
unitriangular with respect to total degree `j + ℓ`. -/
private lemma det_eq_one_of_degUpperUnitriangular {R : Type*} [CommRing R]
    (coeffFn : ℕ × ℕ → ℕ × ℕ → R)
    (h_gt : ∀ ab cd : ℕ × ℕ, cd.1 + cd.2 < ab.1 + ab.2 → coeffFn ab cd = 0)
    (h_eq : ∀ ab cd : ℕ × ℕ, ab.1 + ab.2 = cd.1 + cd.2 →
      coeffFn ab cd = if ab = cd then 1 else 0) :
    ∀ M : ℕ, (Matrix.of (fun (ab cd : SimplexIdx M) => coeffFn ab.1 cd.1)).det = 1 := by
  intro M
  induction M with
  | zero =>
      rw [det_simplex_zero]
      simp [h_eq (0, 0) (0, 0) rfl]
  | succ m ih =>
      let A := Matrix.of (fun (ab cd : SimplexIdx (m + 1)) => coeffFn ab.1 cd.1)
      let e := simplexDegStepEquiv m
      have hre : A.det = (A.submatrix e e).det :=
        (Matrix.det_reindex_self e.symm A).symm
      rw [hre]
      let A₁₁ : Matrix (SimplexIdx m) (SimplexIdx m) R :=
        Matrix.of (fun ab cd => coeffFn ab.1 cd.1)
      let A₁₂ : Matrix (SimplexIdx m) (Fin (m + 2)) R :=
        Matrix.of (fun ab s => A (e (Sum.inl ab)) (e (Sum.inr s)))
      have hblocks : A.submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 1 := by
        apply Matrix.ext
        intro x y
        rcases x with ab | r <;> rcases y with cd | s
        · rfl
        · rfl
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          have hcd : cd.1.1 + cd.1.2 ≤ m := mem_simplexFinset_iff.mp cd.2
          have hr : (m + 1 - r.1) + r.1 = m + 1 := by omega
          exact h_gt (m + 1 - r.1, r.1) cd.1 (by omega)
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hsum_eq : ((m + 1 - r.1) + r.1) = ((m + 1 - s.1) + s.1) := by omega
          dsimp [A, e, simplexDegStepEquiv]
          rw [h_eq _ _ hsum_eq]
          by_cases hrs : r = s
          · subst hrs; simp
          · have hval : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
            have hpair : (m + 1 - r.1, r.1) ≠ (m + 1 - s.1, s.1) := by
              intro hp; exact hval (Prod.mk.inj hp).2
            simp [hrs, hpair]
      rw [hblocks, Matrix.det_fromBlocks_zero₂₁, ih, Matrix.det_one, mul_one]

/-- The real-imaginary two-leg simplex Vandermonde matrix `V_M(u, v)_{(a, b), (j, ℓ)} = u_a^j v_b^ℓ`
for `(a, b), (j, ℓ) ∈ Δ_M`. -/
def simplexVandermondeMatrix {R : Type*} [CommRing R] (M : ℕ) (u v : ℕ → R) :
    Matrix (SimplexIdx M) (SimplexIdx M) R :=
  Matrix.of fun ab jℓ => u ab.1.1 ^ jℓ.1.1 * v ab.1.2 ^ jℓ.1.2

/-- The closed-form weighted simplex difference product
`∏_{0 ≤ r < s ≤ M} (w_s - w_r)^(M + 1 - s)`. -/
def simplexDiffProd {R : Type*} [CommRing R] (M : ℕ) (w : ℕ → R) : R :=
  ∏ s ∈ Finset.range (M + 1), ∏ r ∈ Finset.range s, (w s - w r) ^ (M + 1 - s)

private lemma det_vandermonde_eq_range_prod {R : Type*} [CommRing R] (n : ℕ) (u : ℕ → R) :
    (Matrix.vandermonde (fun i : Fin n => u i.1)).det =
      ∏ s ∈ Finset.range n, ∏ r ∈ Finset.range s, (u s - u r) := by
  rw [Matrix.det_vandermonde]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]
      have hlast : (∏ j ∈ Finset.Ioi (Fin.last n), (u j.1 - u (Fin.last n).1)) = 1 := by
        convert Finset.prod_empty
        ext j
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      rw [hlast, mul_one]
      have hsplit :
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.castSucc, (u j.1 - u (i.castSucc).1)) =
            ∏ i : Fin n, ((∏ j ∈ Finset.Ioi i, (u j.1 - u i.1)) * (u n - u i.1)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rcases fin_Ioi_castSucc n i with ⟨hset, hnotmem⟩
        rw [hset, Finset.union_comm, Finset.prod_union (Finset.disjoint_singleton_left.mpr hnotmem),
          Finset.prod_singleton, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, Fin.val_castSucc, Fin.val_last, mul_comm]
      rw [hsplit, Finset.prod_mul_distrib, ih,
        Fin.prod_univ_eq_prod_range (fun r => u n - u r) n]

private lemma vandermonde_mul_simplexDiffProd {R : Type*} [CommRing R] (m : ℕ) (u : ℕ → R) :
    (∏ s ∈ Finset.range (m + 2), ∏ r ∈ Finset.range s, (u s - u r)) * simplexDiffProd m u =
      simplexDiffProd (m + 1) u := by
  unfold simplexDiffProd
  rw [Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ (m + 1)]
  have hlast : (∏ r ∈ Finset.range (m + 1), (u (m + 1) - u r) ^ (m + 1 + 1 - (m + 1))) =
      ∏ r ∈ Finset.range (m + 1), (u (m + 1) - u r) := by
    have hexp : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hexp]
    simp only [pow_one]
  rw [hlast]
  have hmerge :
      (∏ s ∈ Finset.range (m + 1), ∏ r ∈ Finset.range s, (u s - u r)) *
        (∏ s ∈ Finset.range (m + 1), ∏ r ∈ Finset.range s, (u s - u r) ^ (m + 1 - s)) =
      ∏ s ∈ Finset.range (m + 1), ∏ r ∈ Finset.range s, (u s - u r) ^ (m + 1 + 1 - s) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hs_lt : s < m + 1 := Finset.mem_range.mp hs
    have hexp : m + 1 + 1 - s = (m + 1 - s) + 1 := by omega
    rw [hexp, pow_succ']
  rw [← hmerge]
  ring

private lemma prod_simplexIdx_snd {R : Type*} [CommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∏ ab : SimplexIdx m, f ab.1.2) = ∏ b ∈ Finset.range (m + 1), (f b) ^ (m + 1 - b) := by
  induction m generalizing f with
  | zero =>
      rw [prod_simplex_zero]
      simp
  | succ m ih =>
      rw [← Equiv.prod_comp (simplexRowStepEquiv m), Fintype.prod_sum_type]
      simp only [simplexRowStepEquiv, Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [ih (fun b => f (b + 1)), Finset.prod_range_succ' _ (m + 1)]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]

private lemma rowFactor_mul_shifted_simplexDiffProd {R : Type*} [CommRing R] (m : ℕ) (v : ℕ → R) :
    (∏ ab : SimplexIdx m, (v (ab.1.2 + 1) - v 0)) *
        simplexDiffProd m (fun b => v (b + 1) - v 0) =
      simplexDiffProd (m + 1) v := by
  rw [prod_simplexIdx_snd m (fun b => v (b + 1) - v 0)]
  unfold simplexDiffProd
  rw [Finset.prod_range_succ' _ (m + 1)]
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_range_succ' _ b]
  have hexp : m + 1 + 1 - (b + 1) = m + 1 - b := by omega
  rw [hexp, mul_comm ((v (b + 1) - v 0) ^ (m + 1 - b))]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  ring

/-- **Exact Closed-Form Determinant of the Two-Leg Simplex Vandermonde Matrix `V_M(u, v)`**:
Over any commutative ring `R`,
`det V_M(u, v) = (∏_{0 ≤ r < s ≤ M} (u_s - u_r)^(M + 1 - s)) · (∏_{0 ≤ r < s ≤ M} (v_s - v_r)^(M + 1 - s))`. -/
theorem det_simplexVandermondeMatrix {R : Type*} [CommRing R] (M : ℕ) (u v : ℕ → R) :
    (simplexVandermondeMatrix M u v).det = simplexDiffProd M u * simplexDiffProd M v := by
  induction M generalizing v with
  | zero =>
      rw [det_simplex_zero]
      unfold simplexVandermondeMatrix simplexDiffProd
      simp
  | succ m ih =>
      let shiftCoeff : ℕ × ℕ → ℕ × ℕ → R := fun pair jℓ =>
        ∑ k ∈ Finset.range (jℓ.2 + 1),
          if (jℓ.1, k) = pair then (jℓ.2.choose k : R) * (-v 0) ^ (jℓ.2 - k) else 0
      let S : Matrix (SimplexIdx (m + 1)) (SimplexIdx (m + 1)) R :=
        Matrix.of fun ab cd => shiftCoeff ab.1 cd.1
      have hS_det : S.det = 1 := by
        refine det_eq_one_of_degUpperUnitriangular shiftCoeff ?_ ?_ (m + 1)
        · intro ab cd hlt
          dsimp [shiftCoeff]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [if_neg]
          intro hpair
          have h1 := (Prod.mk.inj hpair).1
          have h2 := (Prod.mk.inj hpair).2
          have hk_le : k ≤ cd.2 := by have := Finset.mem_range.mp hk; omega
          omega
        · intro ab cd heq
          dsimp [shiftCoeff]
          by_cases hpair : ab = cd
          · subst hpair
            rw [Finset.sum_eq_single ab.2]
            · simp
            · intro k _ hkne
              rw [if_neg]
              intro hp; exact hkne (Prod.mk.inj hp).2
            · intro hnot
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hpair]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [if_neg]
            intro hp
            have h1 := (Prod.mk.inj hp).1
            have h2 := (Prod.mk.inj hp).2
            have hk_le : k ≤ cd.2 := by have := Finset.mem_range.mp hk; omega
            apply hpair
            ext
            · exact h1.symm
            · dsimp at heq h1 h2 ⊢; omega
      let Vtilde : Matrix (SimplexIdx (m + 1)) (SimplexIdx (m + 1)) R :=
        Matrix.of fun ab jℓ => u ab.1.1 ^ jℓ.1.1 * (v ab.1.2 - v 0) ^ jℓ.1.2
      have hVS_eq : simplexVandermondeMatrix (m + 1) u v * S = Vtilde := by
        apply Matrix.ext
        intro ab jℓ
        simp only [Matrix.mul_apply, simplexVandermondeMatrix, S, Vtilde, Matrix.of_apply]
        rw [sum_simplexIdx_eq (m + 1)
          (fun pair => (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) * shiftCoeff pair jℓ.1)]
        dsimp [shiftCoeff]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hjℓ_le : jℓ.1.1 + jℓ.1.2 ≤ m + 1 := mem_simplexFinset_iff.mp jℓ.2
        have hcollapse :
            (∑ k ∈ Finset.range (jℓ.1.2 + 1),
              ∑ pair ∈ simplexFinset (m + 1),
                (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
                  (if (jℓ.1.1, k) = pair then
                    (jℓ.1.2.choose k : R) * (-v 0) ^ (jℓ.1.2 - k) else 0)) =
            ∑ k ∈ Finset.range (jℓ.1.2 + 1),
              u ab.1.1 ^ jℓ.1.1 * ((jℓ.1.2.choose k : R) * v ab.1.2 ^ k * (-v 0) ^ (jℓ.1.2 - k)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hmem : (jℓ.1.1, k) ∈ simplexFinset (m + 1) := by
            rw [mem_simplexFinset_iff]
            have := Finset.mem_range.mp hk
            omega
          have hite :
              (∑ pair ∈ simplexFinset (m + 1),
                (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
                  (if (jℓ.1.1, k) = pair then
                    (jℓ.1.2.choose k : R) * (-v 0) ^ (jℓ.1.2 - k) else 0)) =
              ∑ pair ∈ simplexFinset (m + 1),
                if (jℓ.1.1, k) = pair then
                  (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
                    ((jℓ.1.2.choose k : R) * (-v 0) ^ (jℓ.1.2 - k))
                else 0 := by
            refine Finset.sum_congr rfl fun pair _ => ?_
            split_ifs <;> ring
          rw [hite, Finset.sum_ite_eq, if_pos hmem]
          ring
        rw [hcollapse, ← Finset.mul_sum]
        congr 1
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hdet_eq : (simplexVandermondeMatrix (m + 1) u v).det = Vtilde.det := by
        calc (simplexVandermondeMatrix (m + 1) u v).det
            = (simplexVandermondeMatrix (m + 1) u v).det * S.det := by rw [hS_det, mul_one]
          _ = (simplexVandermondeMatrix (m + 1) u v * S).det := (Matrix.det_mul _ _).symm
          _ = Vtilde.det := by rw [hVS_eq]
      rw [hdet_eq]
      let er := simplexRowStepEquiv m
      have hre : Vtilde.det = (Vtilde.submatrix er er).det :=
        (Matrix.det_reindex_self er.symm Vtilde).symm
      rw [hre]
      let B₁₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
        Matrix.vandermonde (fun a : Fin (m + 2) => u a.1)
      let B₂₁ : Matrix (SimplexIdx m) (Fin (m + 2)) R :=
        Matrix.of fun ab j => Vtilde (er (Sum.inr ab)) (er (Sum.inl j))
      let B₂₂ : Matrix (SimplexIdx m) (SimplexIdx m) R :=
        Matrix.of fun ab jℓ =>
          (v (ab.1.2 + 1) - v 0) *
            simplexVandermondeMatrix m u (fun b => v (b + 1) - v 0) ab jℓ
      have hblocks : Vtilde.submatrix er er = Matrix.fromBlocks B₁₁ 0 B₂₁ B₂₂ := by
        apply Matrix.ext
        intro x y
        rcases x with a | ab <;> rcases y with j | jℓ
        · simp [Vtilde, er, simplexRowStepEquiv, B₁₁]
        · simp [Vtilde, er, simplexRowStepEquiv]
        · rfl
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Vtilde, er,
            simplexRowStepEquiv, Equiv.coe_fn_mk, B₂₂, simplexVandermondeMatrix, Matrix.of_apply]
          rw [pow_succ']
          ring
      rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
      have hB₁₁ : B₁₁.det = ∏ s ∈ Finset.range (m + 2), ∏ r ∈ Finset.range s, (u s - u r) :=
        det_vandermonde_eq_range_prod (m + 2) u
      have hB₂₂ : B₂₂.det =
          (∏ ab : SimplexIdx m, (v (ab.1.2 + 1) - v 0)) *
            (simplexVandermondeMatrix m u (fun b => v (b + 1) - v 0)).det :=
        Matrix.det_mul_column (fun ab => v (ab.1.2 + 1) - v 0)
          (simplexVandermondeMatrix m u (fun b => v (b + 1) - v 0))
      rw [hB₁₁, hB₂₂, ih (fun b => v (b + 1) - v 0)]
      calc (∏ s ∈ Finset.range (m + 2), ∏ r ∈ Finset.range s, (u s - u r)) *
            ((∏ ab : SimplexIdx m, (v (ab.1.2 + 1) - v 0)) *
              (simplexDiffProd m u * simplexDiffProd m (fun b => v (b + 1) - v 0)))
          = ((∏ s ∈ Finset.range (m + 2), ∏ r ∈ Finset.range s, (u s - u r)) * simplexDiffProd m u) *
              ((∏ ab : SimplexIdx m, (v (ab.1.2 + 1) - v 0)) *
                simplexDiffProd m (fun b => v (b + 1) - v 0)) := by ring
        _ = simplexDiffProd (m + 1) u * simplexDiffProd (m + 1) v := by
              rw [vandermonde_mul_simplexDiffProd, rowFactor_mul_shifted_simplexDiffProd]

private lemma gaussianInt_toComplex_injective :
    Function.Injective (fun z : GaussianInt => (z : ℂ)) := by
  intro x y h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at hre him
  ext
  · exact_mod_cast hre
  · exact_mod_cast him

/-- The `X`-axis conjugate-symmetric two-leg shtuka simplex evaluation matrix over `ℤ[i]`:
`E_M(u, v)_{(a, b), (j, ℓ)} = (u_a + i v_b)^j (u_a - i v_b)^ℓ` for `(a, b), (j, ℓ) ∈ Δ_M`.
When `u_a, v_b ∈ ℤ`, note `u_a - i v_b = star (u_a + i v_b)` is the exact `X`-axis complex
conjugate of `z_{a, b} = u_a + i v_b`. -/
def conjugateSimplexMatrix (M : ℕ) (u v : ℕ → GaussianInt) :
    Matrix (SimplexIdx M) (SimplexIdx M) GaussianInt :=
  Matrix.of fun ab jℓ =>
    (u ab.1.1 + gaussianI * v ab.1.2) ^ jℓ.1.1 *
      (u ab.1.1 - gaussianI * v ab.1.2) ^ jℓ.1.2

private def conjSlicePoly (d s : ℕ) : GaussianInt[X] :=
  (1 + C gaussianI * X) ^ (d - s) * (1 - C gaussianI * X) ^ s

private def conjSliceMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) GaussianInt :=
  Matrix.of fun r s => (conjSlicePoly d s.1).coeff r.1

private lemma natDegree_conjSlicePoly_le {d s : ℕ} (hs : s ≤ d) :
    (conjSlicePoly d s).natDegree ≤ d := by
  unfold conjSlicePoly
  have hlin1 : (1 + C gaussianI * X : GaussianInt[X]).natDegree ≤ 1 := by
    have h1 : (1 : GaussianInt[X]) = C 1 := rfl
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [h1, natDegree_C]; omega
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hlin2 : (1 - C gaussianI * X : GaussianInt[X]).natDegree ≤ 1 := by
    have h1 : (1 : GaussianInt[X]) = C 1 := rfl
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [h1, natDegree_C]; omega
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  refine (natDegree_mul_le).trans ?_
  have hp1 := (natDegree_pow_le (p := (1 + C gaussianI * X : GaussianInt[X])) (n := d - s)).trans
    (Nat.mul_le_mul_left (d - s) hlin1)
  have hp2 := (natDegree_pow_le (p := (1 - C gaussianI * X : GaussianInt[X])) (n := s)).trans
    (Nat.mul_le_mul_left s hlin2)
  omega

private lemma conjSlicePoly_homog_eval {d s : ℕ} (hs : s ≤ d) (u v : GaussianInt) :
    ∑ r ∈ Finset.range (d + 1),
        u ^ (d - r) * v ^ r * (conjSlicePoly d s).coeff r =
      (u + gaussianI * v) ^ (d - s) * (u - gaussianI * v) ^ s := by
  apply gaussianInt_toComplex_injective
  have hI : (gaussianI : ℂ) = Complex.I := by
    apply Complex.ext <;> simp [gaussianI, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  have hdeg := natDegree_conjSlicePoly_le hs
  let f : ℂ → ℂ := fun z =>
    ∑ r ∈ Finset.range (d + 1),
      z ^ (d - r) * (v : ℂ) ^ r * ((conjSlicePoly d s).coeff r : ℂ)
  let g : ℂ → ℂ := fun z =>
    (z + Complex.I * (v : ℂ)) ^ (d - s) * (z - Complex.I * (v : ℂ)) ^ s
  have hf_eq_g_ne0 : ∀ z : ℂ, z ≠ 0 → f z = g z := by
    intro z hz
    dsimp [f, g]
    let Q : ℂ[X] := (conjSlicePoly d s).map GaussianInt.toComplex
    have hQ_deg : Q.natDegree ≤ d := (natDegree_map_le).trans hdeg
    have hQ_eval : Q.eval ((v : ℂ) / z) =
        (1 + Complex.I * ((v : ℂ) / z)) ^ (d - s) * (1 - Complex.I * ((v : ℂ) / z)) ^ s := by
      dsimp [Q, conjSlicePoly]
      rw [Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change (1 + (gaussianI : ℂ) * ((v : ℂ) / z)) ^ (d - s) *
        (1 - (gaussianI : ℂ) * ((v : ℂ) / z)) ^ s = _
      rw [hI]
    have hQ_sum : Q.eval ((v : ℂ) / z) =
        ∑ r ∈ Finset.range (d + 1), ((conjSlicePoly d s).coeff r : ℂ) * ((v : ℂ) / z) ^ r := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [Q]
      rw [Polynomial.coeff_map]
    have hlhs :
        ∑ r ∈ Finset.range (d + 1),
          z ^ (d - r) * (v : ℂ) ^ r * ((conjSlicePoly d s).coeff r : ℂ) =
        z ^ d * Q.eval ((v : ℂ) / z) := by
      rw [hQ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ d := by have := Finset.mem_range.mp hr; omega
      have hzr_ne : z ^ r ≠ 0 := pow_ne_zero r hz
      have hpow_split : z ^ d = z ^ (d - r) * z ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr_le]
      rw [div_pow, hpow_split]
      field_simp [hzr_ne]
    rw [hlhs, hQ_eval]
    have hsplit_d : z ^ d = z ^ (d - s) * z ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have h1 : z * (1 + Complex.I * ((v : ℂ) / z)) = z + Complex.I * (v : ℂ) := by
      field_simp [hz]
    have h2 : z * (1 - Complex.I * ((v : ℂ) / z)) = z - Complex.I * (v : ℂ) := by
      field_simp [hz]
    calc z ^ d * ((1 + Complex.I * ((v : ℂ) / z)) ^ (d - s) *
            (1 - Complex.I * ((v : ℂ) / z)) ^ s)
        = (z ^ (d - s) * (1 + Complex.I * ((v : ℂ) / z)) ^ (d - s)) *
            (z ^ s * (1 - Complex.I * ((v : ℂ) / z)) ^ s) := by rw [hsplit_d]; ring
      _ = (z * (1 + Complex.I * ((v : ℂ) / z))) ^ (d - s) *
            (z * (1 - Complex.I * ((v : ℂ) / z))) ^ s := by rw [← mul_pow, ← mul_pow]
      _ = (z + Complex.I * (v : ℂ)) ^ (d - s) * (z - Complex.I * (v : ℂ)) ^ s := by rw [h1, h2]
  have hgoal : f (u : ℂ) = g (u : ℂ) := by
    by_cases hu0 : (u : ℂ) = 0
    · rw [hu0]
      have hf_cont : Continuous f := by
        dsimp [f]
        refine continuous_finset_sum _ fun r _ => ?_
        exact ((continuous_pow (d - r)).mul continuous_const).mul continuous_const
      have hg_cont : Continuous g := by
        dsimp [g]
        exact ((continuous_id.add continuous_const).pow (d - s)).mul
          ((continuous_id.sub continuous_const).pow s)
      let seq : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := by
        intro n h
        have hr : (1 : ℝ) / ((n : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
        have h0 : Tendsto seq atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [Complex.ofReal_zero] at h0
      have hfg_seq : (f ∘ seq) = (g ∘ seq) := funext fun n => hf_eq_g_ne0 (seq n) (hseq_ne n)
      have ht1 : Tendsto (f ∘ seq) atTop (𝓝 (f 0)) := (hf_cont.tendsto 0).comp hseq_tend
      have ht2 : Tendsto (f ∘ seq) atTop (𝓝 (g 0)) := by
        rw [hfg_seq]; exact (hg_cont.tendsto 0).comp hseq_tend
      exact tendsto_nhds_unique ht1 ht2
    · exact hf_eq_g_ne0 (u : ℂ) hu0
  change GaussianInt.toComplex (∑ r ∈ Finset.range (d + 1),
      u ^ (d - r) * v ^ r * (conjSlicePoly d s).coeff r) =
    GaussianInt.toComplex ((u + gaussianI * v) ^ (d - s) * (u - gaussianI * v) ^ s)
  simp only [map_sum, map_mul, map_pow, map_add, map_sub, hI]
  exact hgoal

private lemma sum_fin_Ioi_card (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : (Finset.Ioi (Fin.last n)).card = 0 := by
        rw [Finset.card_eq_zero]
        ext j
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      have hstep : ∀ i : Fin n, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
        intro i
        rcases fin_Ioi_castSucc n i with ⟨hset, hnotmem⟩
        rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
          Finset.card_map, Finset.card_singleton]
      simp_rw [hstep, hlast, add_zero]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ih]
      simp only [Nat.add_sub_cancel]
      have htwo : ∀ k : ℕ, 2 * (k * (k - 1) / 2 + k) = (k + 1) * k := by
        intro k
        rcases k with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]
          rcases Nat.even_mul_succ_self m with ⟨t, ht⟩
          have hmul : (m + 1) * m = 2 * t := by linarith
          rw [hmul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
          linarith
      rw [← htwo n, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma det_conjSliceMatrix (d : ℕ) :
    (conjSliceMatrix d).det = (-2 * gaussianI) ^ (d * (d + 1) / 2) := by
  apply gaussianInt_toComplex_injective
  let x : Fin (d + 1) → GaussianInt := fun k => (k.1 : GaussianInt)
  have hmul : Matrix.vandermonde x * conjSliceMatrix d =
      Matrix.projVandermonde (fun k => 1 - gaussianI * x k) (fun k => 1 + gaussianI * x k) := by
    apply Matrix.ext
    intro k s
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, conjSliceMatrix, Matrix.of_apply,
      Matrix.projVandermonde_apply, Fin.val_rev]
    rw [show d + 1 - (s.1 + 1) = d - s.1 by omega]
    rw [Fin.sum_univ_eq_sum_range (fun r => x k ^ r * (conjSlicePoly d s.1).coeff r) (d + 1)]
    have h1 := conjSlicePoly_homog_eval (Nat.le_of_lt_succ s.2) 1 (x k)
    simp only [one_pow, one_mul] at h1
    rw [h1, mul_comm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_projVandermonde] at hdet
  let c : GaussianInt := -2 * gaussianI
  have hpair : ∀ (i j : Fin (d + 1)),
      ((1 - gaussianI * x j) * (1 + gaussianI * x i) -
        (1 - gaussianI * x i) * (1 + gaussianI * x j)) =
      c * (x j - x i) := by
    intro i j; dsimp [c]; ring
  have hinner : ∀ i : Fin (d + 1),
      (∏ j ∈ Finset.Ioi i, ((1 - gaussianI * x j) * (1 + gaussianI * x i) -
        (1 - gaussianI * x i) * (1 + gaussianI * x j))) =
      c ^ (Finset.Ioi i).card * (∏ j ∈ Finset.Ioi i, (x j - x i)) := by
    intro i
    simp_rw [hpair]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hinner] at hdet
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_Ioi_card (d + 1),
    Nat.add_sub_cancel, mul_comm (d + 1) d, ← Matrix.det_vandermonde x] at hdet
  have hdetC := congrArg GaussianInt.toComplex hdet
  simp only [map_mul] at hdetC
  have hv_ne0 : ((Matrix.vandermonde x).det : ℂ) ≠ 0 := by
    change GaussianInt.toComplex (Matrix.vandermonde x).det ≠ 0
    rw [Matrix.det_vandermonde, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij_fin : i < j := Finset.mem_Ioi.mp hj
    have hij : i.1 < j.1 := hij_fin
    dsimp [x]
    simp only [map_sub, map_natCast]
    exact sub_ne_zero.mpr (by
      intro heq
      have : j.1 = i.1 := Nat.cast_injective heq
      omega)
  have hcancel : ((conjSliceMatrix d).det : ℂ) =
      ((c ^ (d * (d + 1) / 2) : GaussianInt) : ℂ) := by
    apply mul_left_cancel₀ hv_ne0
    calc ((Matrix.vandermonde x).det : ℂ) * ((conjSliceMatrix d).det : ℂ)
        = GaussianInt.toComplex (Matrix.vandermonde x).det *
            GaussianInt.toComplex (conjSliceMatrix d).det := rfl
      _ = GaussianInt.toComplex (c ^ (d * (d + 1) / 2)) *
            GaussianInt.toComplex (Matrix.vandermonde x).det := hdetC
      _ = ((Matrix.vandermonde x).det : ℂ) *
            ((c ^ (d * (d + 1) / 2) : GaussianInt) : ℂ) := mul_comm _ _
  exact hcancel

private lemma sum_triangular_eq_tetrahedral (M : ℕ) :
    (∑ d ∈ Finset.range (M + 1), d * (d + 1) / 2) = M * (M + 1) * (M + 2) / 6 := by
  have hsix : ∀ n : ℕ,
      6 * (∑ d ∈ Finset.range (n + 1), d * (d + 1) / 2) = n * (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        rcases Nat.even_mul_succ_self (m + 1) with ⟨t, ht⟩
        have hdiv : 6 * ((m + 1) * (m + 2) / 2) = 3 * ((m + 1) * (m + 2)) := by
          have hmul : (m + 1) * (m + 2) = 2 * t := by linarith
          rw [hmul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
          linarith
        rw [hdiv]
        ring
  rw [← hsix M, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]

/-- **Exact Closed-Form Determinant of the X-Axis Conjugate-Symmetric Two-Leg Simplex Matrix `E_M(u, v)`**:
For all sequences `u, v : ℕ → ℤ[i]` and every degree `M : ℕ`,
`det E_M(u, v) = (-2 i)^(M (M + 1)(M + 2) / 6) · simplexDiffProd M u · simplexDiffProd M v`. -/
theorem det_conjugateSimplexMatrix (M : ℕ) (u v : ℕ → GaussianInt) :
    (conjugateSimplexMatrix M u v).det =
      (-2 * gaussianI) ^ (M * (M + 1) * (M + 2) / 6) *
        simplexDiffProd M u * simplexDiffProd M v := by
  let transCoeff : ℕ × ℕ → ℕ × ℕ → GaussianInt := fun pair jℓ =>
    ∑ r ∈ Finset.range (jℓ.1 + jℓ.2 + 1),
      if (jℓ.1 + jℓ.2 - r, r) = pair then (conjSlicePoly (jℓ.1 + jℓ.2) jℓ.2).coeff r else 0
  let T : ∀ n : ℕ, Matrix (SimplexIdx n) (SimplexIdx n) GaussianInt := fun n =>
    Matrix.of fun ab cd => transCoeff ab.1 cd.1
  have hVT : simplexVandermondeMatrix M u v * T M = conjugateSimplexMatrix M u v := by
    apply Matrix.ext
    intro ab jℓ
    simp only [Matrix.mul_apply, simplexVandermondeMatrix, T, conjugateSimplexMatrix,
      Matrix.of_apply]
    rw [sum_simplexIdx_eq M
      (fun pair => (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) * transCoeff pair jℓ.1)]
    dsimp [transCoeff]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hjℓ_le : jℓ.1.1 + jℓ.1.2 ≤ M := mem_simplexFinset_iff.mp jℓ.2
    have hcollapse :
        (∑ r ∈ Finset.range (jℓ.1.1 + jℓ.1.2 + 1),
          ∑ pair ∈ simplexFinset M,
            (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
              (if (jℓ.1.1 + jℓ.1.2 - r, r) = pair then
                (conjSlicePoly (jℓ.1.1 + jℓ.1.2) jℓ.1.2).coeff r else 0)) =
        ∑ r ∈ Finset.range (jℓ.1.1 + jℓ.1.2 + 1),
          u ab.1.1 ^ (jℓ.1.1 + jℓ.1.2 - r) * v ab.1.2 ^ r *
            (conjSlicePoly (jℓ.1.1 + jℓ.1.2) jℓ.1.2).coeff r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ jℓ.1.1 + jℓ.1.2 := by have := Finset.mem_range.mp hr; omega
      have hmem : (jℓ.1.1 + jℓ.1.2 - r, r) ∈ simplexFinset M := by
        rw [mem_simplexFinset_iff]; omega
      have hite :
          (∑ pair ∈ simplexFinset M,
            (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
              (if (jℓ.1.1 + jℓ.1.2 - r, r) = pair then
                (conjSlicePoly (jℓ.1.1 + jℓ.1.2) jℓ.1.2).coeff r else 0)) =
          ∑ pair ∈ simplexFinset M,
            if (jℓ.1.1 + jℓ.1.2 - r, r) = pair then
              (u ab.1.1 ^ pair.1 * v ab.1.2 ^ pair.2) *
                (conjSlicePoly (jℓ.1.1 + jℓ.1.2) jℓ.1.2).coeff r
            else 0 := by
        refine Finset.sum_congr rfl fun pair _ => ?_
        split_ifs <;> ring
      rw [hite, Finset.sum_ite_eq, if_pos hmem]
    rw [hcollapse, conjSlicePoly_homog_eval (by omega : jℓ.1.2 ≤ jℓ.1.1 + jℓ.1.2) (u ab.1.1) (v ab.1.2)]
    have hsub : jℓ.1.1 + jℓ.1.2 - jℓ.1.2 = jℓ.1.1 := by omega
    rw [hsub]
  have hT_det : ∀ n : ℕ, (T n).det =
      ∏ d ∈ Finset.range (n + 1), (-2 * gaussianI) ^ (d * (d + 1) / 2) := by
    intro n
    induction n with
    | zero =>
        rw [det_simplex_zero]
        simp [T, transCoeff, conjSlicePoly]
    | succ m ih =>
        let e := simplexDegStepEquiv m
        have hre : (T (m + 1)).det = ((T (m + 1)).submatrix e e).det :=
          (Matrix.det_reindex_self e.symm (T (m + 1))).symm
        rw [hre]
        have hblocks : (T (m + 1)).submatrix e e =
            Matrix.fromBlocks (T m) 0 0 (conjSliceMatrix (m + 1)) := by
          apply Matrix.ext
          intro x y
          rcases x with ab | r <;> rcases y with cd | s
          · rfl
          · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              T, Matrix.of_apply, e, simplexDegStepEquiv, Equiv.coe_fn_mk, transCoeff]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [if_neg]
            intro hp
            have h1 : (m + 1 - s.1) + s.1 - k = ab.1.1 := congrArg Prod.fst hp
            have h2 : k = ab.1.2 := congrArg Prod.snd hp
            have hs_lt : s.1 < m + 2 := s.2
            have hab : ab.1.1 + ab.1.2 ≤ m := mem_simplexFinset_iff.mp ab.2
            have hk_le : k ≤ (m + 1 - s.1) + s.1 := by have := Finset.mem_range.mp hk; omega
            omega
          · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
              T, Matrix.of_apply, e, simplexDegStepEquiv, Equiv.coe_fn_mk, transCoeff]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [if_neg]
            intro hp
            have h1 : cd.1.1 + cd.1.2 - k = m + 1 - r.1 := congrArg Prod.fst hp
            have h2 : k = r.1 := congrArg Prod.snd hp
            have hr_lt : r.1 < m + 2 := r.2
            have hcd : cd.1.1 + cd.1.2 ≤ m := mem_simplexFinset_iff.mp cd.2
            have hk_le : k ≤ cd.1.1 + cd.1.2 := by have := Finset.mem_range.mp hk; omega
            omega
          · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, T, conjSliceMatrix,
              Matrix.of_apply, e, simplexDegStepEquiv, Equiv.coe_fn_mk, transCoeff]
            have htot : (m + 1 - s.1) + s.1 = m + 1 := by omega
            rw [htot, Finset.sum_eq_single r.1]
            · simp
            · intro k _ hkne
              rw [if_neg]
              intro hp; exact hkne (Prod.mk.inj hp).2
            · intro hnot
              exact absurd (Finset.mem_range.mpr r.2) hnot
        rw [hblocks, Matrix.det_fromBlocks_zero₁₂, ih, det_conjSliceMatrix (m + 1),
          ← Finset.prod_range_succ]
  rw [← hVT, Matrix.det_mul, det_simplexVandermondeMatrix, hT_det M,
    Finset.prod_pow_eq_pow_sum, sum_triangular_eq_tetrahedral]
  ring

/-- **Simultaneous All-Odd-Primes CM `Λ`-Ring Divisibility of `det (conjugateSimplexMatrix M u v)`**:
For **every** integer sequence pair `u, v : ℕ → ℤ`, **every** degree `M : ℕ`, and **every** odd
prime `p`—**both split (`p ≡ 1 (mod 4)`) and inert (`p ≡ 3 (mod 4)`)**—the single fixed global
Gaussian-integer determinant `det E_M(u, v)` is divisible in `ℤ[i]` by
`(p : ℤ[i])^(∑_{(j, ℓ) ∈ Δ_M} (j / p + ℓ / p))`, keeping inert primes at the full `1 / p` slope
with zero `π_p` archimedean tax. -/
theorem conjugateSimplex_all_odd_primes_dvd (M : ℕ) (u v : ℕ → ℤ)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (p : GaussianInt) ^ (∑ jℓ : SimplexIdx M, (jℓ.1.1 / p + jℓ.1.2 / p)) ∣
      (conjugateSimplexMatrix M (fun a => (u a : GaussianInt))
        (fun b => (v b : GaussianInt))).det := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let uG : ℕ → GaussianInt := fun a => (u a : GaussianInt)
  let vG : ℕ → GaussianInt := fun b => (v b : GaussianInt)
  let expPair : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ := fun jℓ ab =>
    if p % 4 = 3 then
      (jℓ.1 % p + p * ab.1 + (jℓ.2 / p - ab.2),
       jℓ.2 % p + p * ab.2 + (jℓ.1 / p - ab.1))
    else
      (jℓ.1 % p + p * ab.1 + (jℓ.1 / p - ab.1),
       jℓ.2 % p + p * ab.2 + (jℓ.2 / p - ab.2))
  let binomSign : ℕ × ℕ → ℕ × ℕ → GaussianInt := fun jℓ ab =>
    (((jℓ.1 / p).choose ab.1 : ℤ) * ((jℓ.2 / p).choose ab.2 : ℤ) *
      (-1 : ℤ) ^ ((jℓ.1 / p - ab.1) + (jℓ.2 / p - ab.2)) : GaussianInt)
  let frobCoeff : ℕ × ℕ → ℕ × ℕ → GaussianInt := fun pair jℓ =>
    ∑ ab ∈ Finset.range (jℓ.1 / p + 1) ×ˢ Finset.range (jℓ.2 / p + 1),
      if expPair jℓ ab = pair then binomSign jℓ ab else 0
  let U : Matrix (SimplexIdx M) (SimplexIdx M) GaussianInt :=
    Matrix.of fun xy jℓ => frobCoeff xy.1 jℓ.1
  have hexp_sum : ∀ (jℓ ab : ℕ × ℕ),
      ab.1 ≤ jℓ.1 / p → ab.2 ≤ jℓ.2 / p →
      (expPair jℓ ab).1 + (expPair jℓ ab).2 +
        (p - 1) * ((jℓ.1 / p - ab.1) + (jℓ.2 / p - ab.2)) = jℓ.1 + jℓ.2 := by
    intro jℓ ab ha hb
    have hj := Nat.mod_add_div jℓ.1 p
    have hℓ := Nat.mod_add_div jℓ.2 p
    have hsub1 : p * ab.1 + (jℓ.1 / p - ab.1) + (p - 1) * (jℓ.1 / p - ab.1) =
        p * (jℓ.1 / p) := by
      calc p * ab.1 + (jℓ.1 / p - ab.1) + (p - 1) * (jℓ.1 / p - ab.1)
          = p * ab.1 + (1 + (p - 1)) * (jℓ.1 / p - ab.1) := by ring
        _ = p * ab.1 + p * (jℓ.1 / p - ab.1) := by
            rw [show 1 + (p - 1) = p by omega]
        _ = p * (ab.1 + (jℓ.1 / p - ab.1)) := by ring
        _ = p * (jℓ.1 / p) := by rw [Nat.add_sub_of_le ha]
    have hsub2 : p * ab.2 + (jℓ.2 / p - ab.2) + (p - 1) * (jℓ.2 / p - ab.2) =
        p * (jℓ.2 / p) := by
      calc p * ab.2 + (jℓ.2 / p - ab.2) + (p - 1) * (jℓ.2 / p - ab.2)
          = p * ab.2 + (1 + (p - 1)) * (jℓ.2 / p - ab.2) := by ring
        _ = p * ab.2 + p * (jℓ.2 / p - ab.2) := by
            rw [show 1 + (p - 1) = p by omega]
        _ = p * (ab.2 + (jℓ.2 / p - ab.2)) := by ring
        _ = p * (jℓ.2 / p) := by rw [Nat.add_sub_of_le hb]
    dsimp [expPair]
    split_ifs <;> linarith
  have hU_det : U.det = 1 := by
    refine det_eq_one_of_degUpperUnitriangular frobCoeff ?_ ?_ M
    · intro xy jℓ hlt
      dsimp [frobCoeff]
      refine Finset.sum_eq_zero fun ab hab => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have hs := hexp_sum jℓ ab (by omega) (by omega)
      rw [if_neg]
      intro hp_eq
      rw [hp_eq] at hs
      omega
    · intro xy jℓ heq
      dsimp [frobCoeff]
      have htop_pair : expPair jℓ (jℓ.1 / p, jℓ.2 / p) = jℓ := by
        have hj := Nat.mod_add_div jℓ.1 p
        have hℓ := Nat.mod_add_div jℓ.2 p
        dsimp [expPair]
        split_ifs <;> ext <;> dsimp <;> omega
      by_cases hpair : xy = jℓ
      · subst hpair
        rw [Finset.sum_eq_single (xy.1 / p, xy.2 / p)]
        · rw [if_pos htop_pair]
          dsimp [binomSign]
          simp
        · intro ab hab hne
          simp only [Finset.mem_product, Finset.mem_range] at hab
          have hs := hexp_sum xy ab (by omega) (by omega)
          rw [if_neg]
          intro hp_eq
          rw [hp_eq] at hs
          have hzero : (p - 1) * ((xy.1 / p - ab.1) + (xy.2 / p - ab.2)) = 0 := by omega
          have hdiff0 : (xy.1 / p - ab.1) + (xy.2 / p - ab.2) = 0 :=
            (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
          apply hne
          ext <;> dsimp <;> omega
        · intro hnot
          exact absurd (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩) hnot
      · rw [if_neg hpair]
        refine Finset.sum_eq_zero fun ab hab => ?_
        simp only [Finset.mem_product, Finset.mem_range] at hab
        have hs := hexp_sum jℓ ab (by omega) (by omega)
        rw [if_neg]
        intro hp_eq
        rw [hp_eq, heq] at hs
        have hzero : (p - 1) * ((jℓ.1 / p - ab.1) + (jℓ.2 / p - ab.2)) = 0 := by omega
        have hdiff0 : (jℓ.1 / p - ab.1) + (jℓ.2 / p - ab.2) = 0 :=
          (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
        have hab_eq : ab = (jℓ.1 / p, jℓ.2 / p) := by
          ext <;> dsimp <;> omega
        rw [hab_eq, htop_pair] at hp_eq
        exact hpair hp_eq.symm
  let E := conjugateSimplexMatrix M uG vG
  have hstar_z : ∀ a b : ℕ, star (uG a + gaussianI * vG b) = uG a - gaussianI * vG b := by
    intro a b
    dsimp [uG, vG, gaussianI]
    ext <;> simp
  have hEU_entry : ∀ (rc jℓ : SimplexIdx M),
      (E * U) rc jℓ =
        (uG rc.1.1 + gaussianI * vG rc.1.2) ^ (jℓ.1.1 % p) *
          (uG rc.1.1 - gaussianI * vG rc.1.2) ^ (jℓ.1.2 % p) *
          ((uG rc.1.1 + gaussianI * vG rc.1.2) ^ p -
            gaussianLambdaPsi p (uG rc.1.1 + gaussianI * vG rc.1.2)) ^ (jℓ.1.1 / p) *
          ((uG rc.1.1 - gaussianI * vG rc.1.2) ^ p -
            gaussianLambdaPsi p (uG rc.1.1 - gaussianI * vG rc.1.2)) ^ (jℓ.1.2 / p) := by
    intro rc jℓ
    let z : GaussianInt := uG rc.1.1 + gaussianI * vG rc.1.2
    let w : GaussianInt := uG rc.1.1 - gaussianI * vG rc.1.2
    have hw_star : star z = w := hstar_z rc.1.1 rc.1.2
    have hz_star : star w = z := by rw [← hw_star, star_star]
    simp only [Matrix.mul_apply, E, conjugateSimplexMatrix, U, Matrix.of_apply]
    change (∑ xy : SimplexIdx M, (z ^ xy.1.1 * w ^ xy.1.2) * frobCoeff xy.1 jℓ.1) =
      z ^ (jℓ.1.1 % p) * w ^ (jℓ.1.2 % p) *
        (z ^ p - gaussianLambdaPsi p z) ^ (jℓ.1.1 / p) *
        (w ^ p - gaussianLambdaPsi p w) ^ (jℓ.1.2 / p)
    rw [sum_simplexIdx_eq M (fun pair => (z ^ pair.1 * w ^ pair.2) * frobCoeff pair jℓ.1)]
    dsimp [frobCoeff]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hjℓ_le : jℓ.1.1 + jℓ.1.2 ≤ M := mem_simplexFinset_iff.mp jℓ.2
    have hcollapse :
        (∑ ab ∈ Finset.range (jℓ.1.1 / p + 1) ×ˢ Finset.range (jℓ.1.2 / p + 1),
          ∑ pair ∈ simplexFinset M,
            (z ^ pair.1 * w ^ pair.2) *
              (if expPair jℓ.1 ab = pair then binomSign jℓ.1 ab else 0)) =
        ∑ ab ∈ Finset.range (jℓ.1.1 / p + 1) ×ˢ Finset.range (jℓ.1.2 / p + 1),
          binomSign jℓ.1 ab * z ^ (expPair jℓ.1 ab).1 * w ^ (expPair jℓ.1 ab).2 := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have hs := hexp_sum jℓ.1 ab (by omega) (by omega)
      have hmem : expPair jℓ.1 ab ∈ simplexFinset M := by
        rw [mem_simplexFinset_iff]; omega
      have hite :
          (∑ pair ∈ simplexFinset M,
            (z ^ pair.1 * w ^ pair.2) *
              (if expPair jℓ.1 ab = pair then binomSign jℓ.1 ab else 0)) =
          ∑ pair ∈ simplexFinset M,
            if expPair jℓ.1 ab = pair then (z ^ pair.1 * w ^ pair.2) * binomSign jℓ.1 ab else 0 := by
        refine Finset.sum_congr rfl fun pair _ => ?_
        split_ifs <;> ring
      rw [hite, Finset.sum_ite_eq, if_pos hmem]
      ring
    rw [hcollapse, Finset.sum_product]
    by_cases h3 : p % 4 = 3
    · have hpsi_z : gaussianLambdaPsi p z = w := by
        unfold gaussianLambdaPsi; rw [if_pos h3]; exact hw_star
      have hpsi_w : gaussianLambdaPsi p w = z := by
        unfold gaussianLambdaPsi; rw [if_pos h3]; exact hz_star
      rw [hpsi_z, hpsi_w]
      have hpow1 : (z ^ p - w) ^ (jℓ.1.1 / p) =
          ∑ a ∈ Finset.range (jℓ.1.1 / p + 1),
            (((jℓ.1.1 / p).choose a : ℤ) : GaussianInt) *
              (-1 : GaussianInt) ^ (jℓ.1.1 / p - a) * z ^ (p * a) * w ^ (jℓ.1.1 / p - a) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← pow_mul, neg_eq_neg_one_mul w, mul_pow]
        push_cast; ring
      have hpow2 : (w ^ p - z) ^ (jℓ.1.2 / p) =
          ∑ b ∈ Finset.range (jℓ.1.2 / p + 1),
            (((jℓ.1.2 / p).choose b : ℤ) : GaussianInt) *
              (-1 : GaussianInt) ^ (jℓ.1.2 / p - b) * w ^ (p * b) * z ^ (jℓ.1.2 / p - b) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← pow_mul, neg_eq_neg_one_mul z, mul_pow]
        push_cast; ring
      rw [hpow1, hpow2, mul_assoc (z ^ (jℓ.1.1 % p) * w ^ (jℓ.1.2 % p)),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [expPair, binomSign]
      rw [if_pos h3]
      push_cast
      simp only [pow_add]
      ring
    · have hpsi_z : gaussianLambdaPsi p z = z := by
        unfold gaussianLambdaPsi; rw [if_neg h3, RingHom.id_apply]
      have hpsi_w : gaussianLambdaPsi p w = w := by
        unfold gaussianLambdaPsi; rw [if_neg h3, RingHom.id_apply]
      rw [hpsi_z, hpsi_w]
      have hpow1 : (z ^ p - z) ^ (jℓ.1.1 / p) =
          ∑ a ∈ Finset.range (jℓ.1.1 / p + 1),
            (((jℓ.1.1 / p).choose a : ℤ) : GaussianInt) *
              (-1 : GaussianInt) ^ (jℓ.1.1 / p - a) * z ^ (p * a + (jℓ.1.1 / p - a)) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pow_add, ← pow_mul, neg_eq_neg_one_mul z, mul_pow]
        push_cast; ring
      have hpow2 : (w ^ p - w) ^ (jℓ.1.2 / p) =
          ∑ b ∈ Finset.range (jℓ.1.2 / p + 1),
            (((jℓ.1.2 / p).choose b : ℤ) : GaussianInt) *
              (-1 : GaussianInt) ^ (jℓ.1.2 / p - b) * w ^ (p * b + (jℓ.1.2 / p - b)) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pow_add, ← pow_mul, neg_eq_neg_one_mul w, mul_pow]
        push_cast; ring
      rw [hpow1, hpow2, mul_assoc (z ^ (jℓ.1.1 % p) * w ^ (jℓ.1.2 % p)),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [expPair, binomSign]
      rw [if_neg h3]
      push_cast
      simp only [pow_add]
      ring
  let Qmat : Matrix (SimplexIdx M) (SimplexIdx M) GaussianInt :=
    Matrix.of fun rc jℓ =>
      (uG rc.1.1 + gaussianI * vG rc.1.2) ^ (jℓ.1.1 % p) *
        (uG rc.1.1 - gaussianI * vG rc.1.2) ^ (jℓ.1.2 % p) *
        (-gaussianBuiumDeriv p (uG rc.1.1 + gaussianI * vG rc.1.2)) ^ (jℓ.1.1 / p) *
        (-gaussianBuiumDeriv p (uG rc.1.1 - gaussianI * vG rc.1.2)) ^ (jℓ.1.2 / p)
  have hEU_scale : E * U =
      Matrix.of (fun rc jℓ =>
        (p : GaussianInt) ^ (jℓ.1.1 / p + jℓ.1.2 / p) * Qmat rc jℓ) := by
    apply Matrix.ext
    intro rc jℓ
    rw [hEU_entry rc jℓ]
    simp only [Matrix.of_apply, Qmat]
    have hbuium : ∀ ξ : GaussianInt,
        ξ ^ p - gaussianLambdaPsi p ξ = (p : GaussianInt) * (-gaussianBuiumDeriv p ξ) := by
      intro ξ
      have h := mul_gaussianBuiumDeriv hp hp2 ξ
      calc ξ ^ p - gaussianLambdaPsi p ξ
          = -(gaussianLambdaPsi p ξ - ξ ^ p) := by ring
        _ = -((p : GaussianInt) * gaussianBuiumDeriv p ξ) := by rw [← h]
        _ = (p : GaussianInt) * (-gaussianBuiumDeriv p ξ) := by ring
    rw [hbuium (uG rc.1.1 + gaussianI * vG rc.1.2),
      hbuium (uG rc.1.1 - gaussianI * vG rc.1.2), mul_pow, mul_pow, pow_add]
    ring
  have hdet_E : E.det = (E * U).det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  rw [hdet_E, hEU_scale,
    Matrix.det_mul_row (fun jℓ : SimplexIdx M => (p : GaussianInt) ^ (jℓ.1.1 / p + jℓ.1.2 / p)) Qmat,
    Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-! ## Section 3. Native CM Endomorphism Radix `q = N(α)` `m`-th Power Sharing & Rank Retention -/

private lemma int_prime_dvd_pow_prime_pow_sub_self {q : ℕ} (hq : Nat.Prime q) :
    ∀ (u : ℕ) (b : ℤ), (q : ℤ) ∣ b ^ (q ^ u) - b := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hstep : ∀ x : ℤ, (q : ℤ) ∣ x ^ q - x := by
    intro x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  intro u
  induction u with
  | zero => intro b; simp
  | succ u ih =>
      intro b
      have hpow : b ^ (q ^ (u + 1)) - b =
          ((b ^ (q ^ u)) ^ q - b ^ (q ^ u)) + (b ^ (q ^ u) - b) := by
        rw [pow_succ, pow_mul]; ring
      rw [hpow]
      exact dvd_add (hstep (b ^ (q ^ u))) (ih b)

private lemma gaussianInt_mul_star_eq_norm (α : GaussianInt) :
    α * star α = ((Zsqrtd.norm α : ℤ) : GaussianInt) := by
  ext
  · simp [Zsqrtd.norm]
  · simp [Zsqrtd.norm]; ring

/-- **Native CM Isogeny Radix `q = N(α)` `m`-th Power Sharing & Vandermonde Rank Retention**:
Let `α ∈ ℤ[i]` be a CM endomorphism of the lemniscatic curve `v^2 = u^3 - u` whose norm
`q = N(α)` is a rational prime (`q ≡ 1 (mod 4)` or `q = 2`), and let `m = q^u`.
For every fixed residue target `c : ℤ`, decomposing the `q` CM-scaled lattice points
`y(v) = α^m · (v : ℤ[i])` (`v ∈ Fin q`) via `b(v, c) = ((v : ℤ) - c) mod q`,
`w(v, c) = α^m · ((v : ℤ[i]) - (b(v, c) : ℤ[i])^m)`, and `z(v, c) = (α · (b(v, c) : ℤ[i]))^m`
satisfies simultaneously:
1. **Exact Additive CM Decomposition**: `w(v, c) + z(v, c) = y(v)` for all `v ∈ Fin q`;
2. **Exact `m`-th Power Structure**: `z(v, c) = (α · b(v, c))^m` is a genuine `m`-th power in `ℤ[i]`;
3. **Uniform `α^(m + 1)` Next-Digit Pinning**: `α^(m + 1) ∣ (w(v, c) - α^m · (c : ℤ[i]))` across
   all `q = N(α)` rows simultaneously;
4. **Modulo `α^m` Collapse**: `α^m ∣ y(v)` for every `v ∈ Fin q`;
5. **Characteristic-`0` Full Rank `q = N(α)`**: the `q × q` Vandermonde matrix `(y(v)^j)_{v, j ∈ Fin q}`
   has nonzero determinant in `ℤ[i]`. -/
theorem cmIsogeny_radix_power_share_rank_retention
    {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hnorm : Zsqrtd.norm α = (q : ℤ))
    (u : ℕ) (c : ℤ) :
    let m := q ^ u
    let y : Fin q → GaussianInt := fun v => α ^ m * (v.1 : GaussianInt)
    let b : Fin q → ℤ := fun v => ((v.1 : ℤ) - c) % (q : ℤ)
    let w : Fin q → GaussianInt := fun v =>
      α ^ m * ((v.1 : GaussianInt) - ((b v : ℤ) : GaussianInt) ^ m)
    let z : Fin q → GaussianInt := fun v => (α * ((b v : ℤ) : GaussianInt)) ^ m
    (∀ v : Fin q, w v + z v = y v) ∧
    (∀ v : Fin q, ∃ ξ : GaussianInt, z v = ξ ^ m) ∧
    (∀ v : Fin q, α ^ (m + 1) ∣ w v - α ^ m * ((c : ℤ) : GaussianInt)) ∧
    (∀ v : Fin q, α ^ m ∣ y v) ∧
    (Matrix.vandermonde y).det ≠ 0 := by
  intro m y b w z
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp [Zsqrtd.norm] at hnorm
    exact hq.ne_zero (by omega)
  have hq_fac : ((q : ℤ) : GaussianInt) = α * star α := by
    rw [← hnorm, gaussianInt_mul_star_eq_norm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    dsimp [w, z, y]
    rw [mul_pow]
    ring
  · intro v
    exact ⟨α * ((b v : ℤ) : GaussianInt), rfl⟩
  · intro v
    have hmod_dvd : (q : ℤ) ∣ ((v.1 : ℤ) - c) - b v := by
      dsimp [b]
      exact ⟨((v.1 : ℤ) - c) / (q : ℤ), by
        have h := Int.mul_ediv_add_emod ((v.1 : ℤ) - c) (q : ℤ)
        linarith⟩
    have hfermat_dvd : (q : ℤ) ∣ (b v) ^ m - b v :=
      int_prime_dvd_pow_prime_pow_sub_self hq u (b v)
    have hcomb_int : (q : ℤ) ∣ ((v.1 : ℤ) - (b v) ^ m - c) := by
      have heq : (v.1 : ℤ) - (b v) ^ m - c = (((v.1 : ℤ) - c) - b v) - ((b v) ^ m - b v) := by
        ring
      rw [heq]
      exact dvd_sub hmod_dvd hfermat_dvd
    rcases hcomb_int with ⟨k, hk⟩
    have hcomb_gauss : ((v.1 : GaussianInt) - ((b v : ℤ) : GaussianInt) ^ m -
        ((c : ℤ) : GaussianInt)) = α * (star α * (k : GaussianInt)) := by
      have hcast : (((v.1 : ℤ) - (b v) ^ m - c : ℤ) : GaussianInt) =
          (((q : ℤ) * k : ℤ) : GaussianInt) := congrArg Int.cast hk
      push_cast at hcast
      have hqG : (q : GaussianInt) = α * star α := by simpa using hq_fac
      rw [hqG] at hcast
      rw [hcast]; ring
    refine ⟨star α * (k : GaussianInt), ?_⟩
    dsimp [w]
    calc α ^ m * ((v.1 : GaussianInt) - ((b v : ℤ) : GaussianInt) ^ m) -
          α ^ m * ((c : ℤ) : GaussianInt)
        = α ^ m * ((v.1 : GaussianInt) - ((b v : ℤ) : GaussianInt) ^ m -
            ((c : ℤ) : GaussianInt)) := by ring
      _ = α ^ m * (α * (star α * (k : GaussianInt))) := by rw [hcomb_gauss]
      _ = α ^ (m + 1) * (star α * (k : GaussianInt)) := by rw [pow_succ]; ring
  · intro v
    exact ⟨(v.1 : GaussianInt), rfl⟩
  · intro hdet0
    have hdetC : GaussianInt.toComplex (Matrix.vandermonde y).det = 0 := by
      rw [hdet0]; exact map_zero GaussianInt.toComplex
    rw [Matrix.det_vandermonde, map_prod] at hdetC
    rcases Finset.prod_eq_zero_iff.mp hdetC with ⟨i, _, hi⟩
    rw [map_prod] at hi
    rcases Finset.prod_eq_zero_iff.mp hi with ⟨j, hj, hij0⟩
    have hij_fin : i < j := Finset.mem_Ioi.mp hj
    have hij_lt : i.1 < j.1 := hij_fin
    dsimp [y] at hij0
    have hfac : α ^ m * ((j.1 : GaussianInt) - (i.1 : GaussianInt)) =
        α ^ m * (j.1 : GaussianInt) - α ^ m * (i.1 : GaussianInt) := by ring
    rw [← hfac, map_mul, map_pow] at hij0
    have hαC_ne0 : GaussianInt.toComplex α ≠ 0 := by
      intro h0
      apply hα_ne0
      apply gaussianInt_toComplex_injective
      change GaussianInt.toComplex α = GaussianInt.toComplex 0
      rw [map_zero]
      exact h0
    have hdiff0 : GaussianInt.toComplex ((j.1 : GaussianInt) - (i.1 : GaussianInt)) = 0 :=
      (mul_eq_zero.mp hij0).resolve_left (pow_ne_zero m hαC_ne0)
    simp only [map_sub, map_natCast] at hdiff0
    have hjeqi : j.1 = i.1 := Nat.cast_injective (sub_eq_zero.mp hdiff0)
    omega

/-! ## Section 4. Order-`m` Belyi–Beta Shtuka Polynomial as Universal Idempotent Filter & One-Slot Slope Cancellation -/

/-- The univariate integer order-`m` Belyi–Beta shtuka polynomial
`b_m(X) = belyiBetaHomog m X 1 = ∑_{j = 0}^{m - 1} C(2m - 1, m + j) X^(m + j) (1 - X)^(m - 1 - j) ∈ ℤ[X]`. -/
def belyiBetaPoly (m : ℕ) : ℤ[X] :=
  belyiBetaHomog m X 1

private lemma natDegree_belyiBetaPoly_le {m : ℕ} (hm : 1 ≤ m) :
    (belyiBetaPoly m).natDegree ≤ 2 * m - 1 := by
  unfold belyiBetaPoly belyiBetaHomog
  refine (natDegree_sum_le _ _).trans ?_
  simp only [Finset.fold_max_le]
  refine ⟨by omega, fun j hj => ?_⟩
  have hj_lt : j < m := Finset.mem_range.mp hj
  have h1X : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    have h1 : (1 : ℤ[X]) = C 1 := rfl
    refine (natDegree_sub_le _ _).trans (max_le ?_ natDegree_X_le)
    rw [h1, natDegree_C]; omega
  have hC : (((2 * m - 1).choose (m + j) : ℕ) : ℤ[X]) =
      C (((2 * m - 1).choose (m + j) : ℕ) : ℤ) := (C_eq_natCast _).symm
  dsimp only [Function.comp_apply]
  rw [hC, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_mul_le).trans ?_
  have hp1 := natDegree_X_pow_le (R := ℤ) (m + j)
  have hp2 := (natDegree_pow_le (p := (1 - X : ℤ[X])) (n := m - 1 - j)).trans
    (Nat.mul_le_mul_left (m - 1 - j) h1X)
  omega

private lemma coeff_abs_sum_one_sub_X_pow (k N : ℕ) (hk : k ≤ N) :
    (∑ n ∈ Finset.range (N + 1), |((1 - X : ℤ[X]) ^ k).coeff n|) ≤ (2 : ℤ) ^ k := by
  induction k generalizing N with
  | zero =>
      rw [pow_zero, pow_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn0; rw [coeff_one, if_neg hn0]; simp
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  | succ k ih =>
      have hkN : k ≤ N - 1 := by omega
      have hN_eq : N = (N - 1) + 1 := by omega
      have hstep : (1 - X : ℤ[X]) ^ (k + 1) = (1 - X) ^ k - X * (1 - X) ^ k := by
        rw [pow_succ']; ring
      rw [hstep]
      have htri :
          (∑ n ∈ Finset.range (N + 1), |((1 - X : ℤ[X]) ^ k - X * (1 - X) ^ k).coeff n|) ≤
          (∑ n ∈ Finset.range (N + 1), |((1 - X : ℤ[X]) ^ k).coeff n|) +
            (∑ n ∈ Finset.range (N + 1), |(X * (1 - X : ℤ[X]) ^ k).coeff n|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [coeff_sub]
        exact abs_sub _ _
      have hfirst : (∑ n ∈ Finset.range (N + 1), |((1 - X : ℤ[X]) ^ k).coeff n|) ≤ (2 : ℤ) ^ k :=
        ih N (by omega)
      have hsecond :
          (∑ n ∈ Finset.range (N + 1), |(X * (1 - X : ℤ[X]) ^ k).coeff n|) ≤ (2 : ℤ) ^ k := by
        conv_lhs => rw [hN_eq]
        rw [Finset.sum_range_succ' _ (N - 1 + 1)]
        simp only [mul_comm X, coeff_mul_X, coeff_mul_X_zero, abs_zero, add_zero]
        exact ih (N - 1) hkN
      rw [pow_succ']
      linarith

/-- **Order-`m` Belyi–Beta Shtuka Polynomial Vanishing Order & `ℓ^1` Coefficient Bound**:
For every `m ≥ 1`:
1. `(belyiBetaPoly m).coeff u = 0` for all `u < m`;
2. `(belyiBetaPoly m).natDegree ≤ 2 * m - 1`;
3. `∑_{u = 0}^{2m - 1} |(belyiBetaPoly m).coeff u| ≤ 3^(2m - 1)`. -/
theorem belyiBetaPoly_l1_le_three_pow {m : ℕ} (hm : 1 ≤ m) :
    (∀ u < m, (belyiBetaPoly m).coeff u = 0) ∧
    (belyiBetaPoly m).natDegree ≤ 2 * m - 1 ∧
    (∑ u ∈ Finset.range (2 * m), |(belyiBetaPoly m).coeff u|) ≤ (3 : ℤ) ^ (2 * m - 1) := by
  have hlow : ∀ u < m, (belyiBetaPoly m).coeff u = 0 := by
    rcases (belyiBetaHomog_multiplicity hm X (1 : ℤ[X])).1 with ⟨Q₀, hQ₀⟩
    intro u hu
    unfold belyiBetaPoly
    rw [hQ₀, coeff_X_pow_mul', if_neg (not_le_of_gt hu)]
  refine ⟨hlow, natDegree_belyiBetaPoly_le hm, ?_⟩
  have htri_sum : ∀ (S : Finset ℕ) (F : ℕ → ℤ[X]),
      (∑ u ∈ Finset.range (2 * m), |(∑ j ∈ S, F j).coeff u|) ≤
        ∑ j ∈ S, ∑ u ∈ Finset.range (2 * m), |(F j).coeff u| := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
        simp_rw [Finset.sum_cons]
        calc (∑ u ∈ Finset.range (2 * m), |(F a + ∑ j ∈ T, F j).coeff u|)
            ≤ (∑ u ∈ Finset.range (2 * m), |(F a).coeff u|) +
                (∑ u ∈ Finset.range (2 * m), |(∑ j ∈ T, F j).coeff u|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun u _ => ?_
              rw [coeff_add]; exact abs_add_le _ _
          _ ≤ (∑ u ∈ Finset.range (2 * m), |(F a).coeff u|) +
                ∑ j ∈ T, ∑ u ∈ Finset.range (2 * m), |(F j).coeff u| :=
              add_le_add le_rfl ih
  unfold belyiBetaPoly belyiBetaHomog
  refine (htri_sum (Finset.range m) _).trans ?_
  have hterm_le : ∀ j ∈ Finset.range m,
      (∑ u ∈ Finset.range (2 * m),
        |((((2 * m - 1).choose (m + j) : ℕ) : ℤ[X]) * X ^ (m + j) *
            (1 - X) ^ (m - 1 - j)).coeff u|) ≤
        ((2 * m - 1).choose (m + j) : ℤ) * (2 : ℤ) ^ (m - 1 - j) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    let c : ℤ := ((2 * m - 1).choose (m + j) : ℤ)
    have hc_nonneg : 0 ≤ c := Nat.cast_nonneg _
    have hpoly_eq :
        (((2 * m - 1).choose (m + j) : ℕ) : ℤ[X]) * X ^ (m + j) * (1 - X) ^ (m - 1 - j) =
          C c * (X ^ (m + j) * (1 - X) ^ (m - 1 - j)) := by
      dsimp [c]
      rw [← C_eq_natCast, mul_assoc]
    rw [hpoly_eq]
    have hpull_c :
        (∑ u ∈ Finset.range (2 * m),
          |(C c * (X ^ (m + j) * (1 - X : ℤ[X]) ^ (m - 1 - j))).coeff u|) =
        c * ∑ u ∈ Finset.range (2 * m),
          |(X ^ (m + j) * (1 - X : ℤ[X]) ^ (m - 1 - j)).coeff u| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [coeff_C_mul, abs_mul, abs_of_nonneg hc_nonneg]
    rw [hpull_c]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    have hsplit_len : 2 * m = (m + j) + (m - 1 - j + 1) := by omega
    rw [hsplit_len, Finset.sum_range_add]
    have hzero_head :
        (∑ u ∈ Finset.range (m + j),
          |(X ^ (m + j) * (1 - X : ℤ[X]) ^ (m - 1 - j)).coeff u|) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hlt : u < m + j := Finset.mem_range.mp hu
      rw [coeff_X_pow_mul', if_neg (not_le_of_gt hlt), abs_zero]
    rw [hzero_head, zero_add]
    have hshift :
        (∑ k ∈ Finset.range (m - 1 - j + 1),
          |(X ^ (m + j) * (1 - X : ℤ[X]) ^ (m - 1 - j)).coeff (m + j + k)|) =
        ∑ k ∈ Finset.range (m - 1 - j + 1), |((1 - X : ℤ[X]) ^ (m - 1 - j)).coeff k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_comm (m + j) k, coeff_X_pow_mul]
    rw [hshift]
    exact coeff_abs_sum_one_sub_X_pow (m - 1 - j) (m - 1 - j) le_rfl
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hbinom_three :
      ((3 : ℤ) ^ (2 * m - 1)) =
        (∑ r ∈ Finset.range m, ((2 * m - 1).choose r : ℤ) * (2 : ℤ) ^ (2 * m - 1 - r)) +
          (∑ j ∈ Finset.range m, ((2 * m - 1).choose (m + j) : ℤ) * (2 : ℤ) ^ (m - 1 - j)) := by
    have h3 : (3 : ℤ) ^ (2 * m - 1) = ((1 : ℤ) + 2) ^ (2 * m - 1) := by norm_num
    rw [h3, add_pow]
    have hlen : 2 * m - 1 + 1 = m + m := by omega
    rw [hlen, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by simp; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : 2 * m - 1 - (m + j) = m - 1 - j := by omega
      rw [hexp]; simp; ring
  have hhead_nonneg :
      (0 : ℤ) ≤ ∑ r ∈ Finset.range m, ((2 * m - 1).choose r : ℤ) * (2 : ℤ) ^ (2 * m - 1 - r) :=
    Finset.sum_nonneg fun r _ => by positivity
  linarith

private lemma X_mul_one_sub_X_dvd_of_eval_zero_one {P : ℤ[X]}
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) :
    X * (1 - X) ∣ P := by
  have hd0 : X - C 0 ∣ P := dvd_iff_isRoot.mpr h0
  simp only [map_zero, sub_zero] at hd0
  rcases hd0 with ⟨Q, hQ⟩
  have hQ1 : Q.eval 1 = 0 := by
    have he := congrArg (Polynomial.eval 1) hQ
    rw [h1, eval_mul, eval_X, one_mul] at he
    exact he.symm
  rcases dvd_iff_isRoot.mpr hQ1 with ⟨R, hR⟩
  refine ⟨-R, ?_⟩
  rw [hQ, hR]
  have hC1 : (C 1 : ℤ[X]) = 1 := rfl
  rw [hC1]
  ring

private lemma belyiBetaPoly_divisibility_filter {m : ℕ} (hm : 1 ≤ m) :
    (X * (1 - X) ∣ belyiBetaPoly m - X) ∧
    (∀ i : ℕ, 1 ≤ i → i < m → X * (1 - X) ∣ hasseDeriv i (belyiBetaPoly m)) ∧
    (∀ H : ℤ[X], X * (1 - X) ∣
      H - (C (H.eval 0) + C (H.eval 1 - H.eval 0) * X)) := by
  rcases (belyiBetaHomog_multiplicity hm X (1 : ℤ[X])).1 with ⟨Q₀, hQ₀⟩
  have h1pow : (1 : ℤ[X]) ^ (2 * m - 1) = 1 := one_pow _
  have hd1 := (belyiBetaHomog_multiplicity hm X (1 : ℤ[X])).2.2
  rw [h1pow] at hd1
  rcases hd1 with ⟨Q₁, hQ₁⟩
  have hm_ne0 : m ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply X_mul_one_sub_X_dvd_of_eval_zero_one
    · have he0 : (belyiBetaPoly m).eval 0 = 0 := by
        unfold belyiBetaPoly
        rw [hQ₀, eval_mul, eval_pow, eval_X, zero_pow hm_ne0, zero_mul]
      simp [he0]
    · have he1 : (1 - belyiBetaPoly m).eval 1 = 0 := by
        unfold belyiBetaPoly
        rw [hQ₁, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
          zero_pow hm_ne0, zero_mul]
      rw [eval_sub, eval_one] at he1
      have h1eq : (belyiBetaPoly m).eval 1 = 1 := by linarith
      simp [h1eq]
  · intro i hi1 him
    apply X_mul_one_sub_X_dvd_of_eval_zero_one
    · rw [← taylor_coeff]
      have ht0 : taylor 0 (belyiBetaPoly m) = belyiBetaPoly m := by
        simp
      rw [ht0, (belyiBetaPoly_l1_le_three_pow hm).1 i him]
    · have hsub_hd : hasseDeriv i (1 - belyiBetaPoly m) = -hasseDeriv i (belyiBetaPoly m) := by
        have h1C : (1 : ℤ[X]) = monomial 0 1 := rfl
        rw [map_sub, h1C, hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
        simp
      have hev1 : (hasseDeriv i (1 - belyiBetaPoly m)).eval 1 = 0 := by
        rw [← taylor_coeff, taylor_apply]
        unfold belyiBetaPoly
        rw [hQ₁, mul_comp, pow_comp, sub_comp, one_comp, X_comp]
        have hsimp : (1 - (X + C 1) : ℤ[X]) = -X := by
          have hC1 : (C 1 : ℤ[X]) = 1 := rfl
          rw [hC1]; ring
        have hneg_pow : (-X : ℤ[X]) ^ m * Q₁.comp (X + C 1) =
            X ^ m * ((-1 : ℤ[X]) ^ m * Q₁.comp (X + C 1)) := by
          have hnegX : (-X : ℤ[X]) = (-1 : ℤ[X]) * X := by ring
          rw [hnegX, mul_pow]; ring
        rw [hsimp, hneg_pow, coeff_X_pow_mul', if_neg (not_le_of_gt him)]
      rw [hsub_hd, eval_neg, neg_eq_zero] at hev1
      exact hev1
  · intro H
    apply X_mul_one_sub_X_dvd_of_eval_zero_one <;> simp

/-- **Universal Noncommutative-Ring Idempotent Hasse-Derivative Filter for `belyiBetaPoly m`**:
In **any** (possibly noncommutative) unital ring `A`, for **any** idempotent `M ∈ A` (`M * M = M`)
and any `m ≥ 1`:
1. `aeval M (belyiBetaPoly m) = M`;
2. For every `1 ≤ i < m`, `aeval M (hasseDeriv i (belyiBetaPoly m)) = 0`;
3. For every `i : ℕ`, there exist explicit integers `c_i, d_i ∈ ℤ` such that
   `aeval M (hasseDeriv i (belyiBetaPoly m)) = (c_i : A) + (d_i : A) * M`. -/
theorem belyiBetaPoly_idempotent_hasseDeriv_filter {A : Type*} [Ring A]
    {m : ℕ} (hm : 1 ≤ m) {M : A} (hM : M * M = M) :
    aeval M (belyiBetaPoly m) = M ∧
    (∀ i : ℕ, 1 ≤ i → i < m → aeval M (hasseDeriv i (belyiBetaPoly m)) = 0) ∧
    (∀ i : ℕ, ∃ c d : ℤ,
      aeval M (hasseDeriv i (belyiBetaPoly m)) = (c : A) + (d : A) * M) := by
  have hann : ∀ G : ℤ[X], X * (1 - X) ∣ G → aeval M G = 0 := by
    rintro G ⟨R, hR⟩
    rw [hR, map_mul, map_mul, map_sub, map_one, aeval_X]
    have hM0 : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
    rw [hM0, zero_mul]
  rcases belyiBetaPoly_divisibility_filter hm with ⟨hd0, hdi, hdH⟩
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hann _ hd0
    rw [map_sub, aeval_X] at h0
    exact sub_eq_zero.mp h0
  · intro i hi1 him
    exact hann _ (hdi i hi1 him)
  · intro i
    let H := hasseDeriv i (belyiBetaPoly m)
    refine ⟨H.eval 0, H.eval 1 - H.eval 0, ?_⟩
    have h0 := hann _ (hdH H)
    rw [map_sub, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h0
    simp only [eq_intCast] at h0
    exact sub_eq_zero.mp h0

private lemma aeval_add_eq_sum_hasseDeriv_of_commute {A : Type*} [Ring A]
    {M W : A} (hMW : Commute M W) (P : ℤ[X]) (N : ℕ) (hdeg : P.natDegree ≤ N) :
    aeval (M + W) P =
      ∑ i ∈ Finset.range (N + 1), aeval M (hasseDeriv i P) * W ^ i := by
  have hP_sum : P = ∑ u ∈ Finset.range (N + 1), monomial u (P.coeff u) := by
    ext k
    rw [finset_sum_coeff]
    by_cases hk : k < N + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro u _ huk; rw [coeff_monomial, if_neg huk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : u ≠ k := by have := Finset.mem_range.mp hu; omega
      rw [coeff_monomial, if_neg hne]
  conv_lhs => rw [hP_sum]
  rw [map_sum]
  have hmonom : ∀ u ∈ Finset.range (N + 1),
      aeval (M + W) (monomial u (P.coeff u)) =
        ∑ i ∈ Finset.range (N + 1),
          aeval M (hasseDeriv i (monomial u (P.coeff u))) * W ^ i := by
    intro u hu
    have hu_le : u ≤ N := by have := Finset.mem_range.mp hu; omega
    rw [aeval_monomial, eq_intCast, hMW.add_pow,
      ← Finset.sum_range_reflect (fun j => M ^ j * W ^ (u - j) * (u.choose j : A)) (u + 1),
      Finset.mul_sum]
    have hsplit : N + 1 = (u + 1) + (N - u) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail0 :
        (∑ k ∈ Finset.range (N - u),
          aeval M (hasseDeriv (u + 1 + k) (monomial u (P.coeff u))) * W ^ (u + 1 + k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega : u < u + 1 + k)]
      simp
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ u := by have := Finset.mem_range.mp hi; omega
    have href : u + 1 - 1 - i = u - i := by omega
    have hsub : u - (u - i) = i := by omega
    rw [href, hsub, Nat.choose_symm hi_le, hasseDeriv_monomial, aeval_monomial,
      eq_intCast, Int.cast_mul, Int.cast_natCast]
    have hnat_comm : Commute (M ^ (u - i) * W ^ i) ((u.choose i : A)) := by
      rw [← Int.cast_natCast (u.choose i)]
      exact (Commute.intCast_left : Commute (((u.choose i : ℕ) : ℤ) : A) (M ^ (u - i) * W ^ i)).symm
    calc (P.coeff u : A) * (M ^ (u - i) * W ^ i * (u.choose i : A))
        = (P.coeff u : A) * ((u.choose i : A) * (M ^ (u - i) * W ^ i)) := by
            rw [hnat_comm.eq]
      _ = ((u.choose i : A) * (P.coeff u : A)) * M ^ (u - i) * W ^ i := by
            rw [← mul_assoc, ← mul_assoc, ← Int.cast_natCast, ← Int.cast_mul, mul_comm (P.coeff u),
              Int.cast_mul, Int.cast_natCast]
  rw [Finset.sum_congr rfl hmonom, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← hP_sum]

/-- **Order-`m` Belyi–Beta Commuting Idempotent Window Elimination Theorem**:
In **any** (possibly noncommutative) unital ring `A`, for any `m ≥ 1`, any idempotent `M ∈ A`
(`M * M = M`), and any `W ∈ A` commuting with `M` (`Commute M W`), there exist integer weights
`c_i, d_i ∈ ℤ` (`m ≤ i ≤ 2m - 1`) such that all low-multiplicity window terms `W^1, ..., W^(m - 1)`
are **identically eliminated**:
`∑_{u = m}^{2m - 1} ((belyiBetaPoly m).coeff u : A) * ((M + W)^u - W^u) = M + ∑_{i = m}^{2m - 1} W^i * ((c_i : A) + (d_i : A) * M)`,
with `∑_{u = 0}^{2m - 1} |(belyiBetaPoly m).coeff u| ≤ 3^(2m - 1)`. -/
theorem belyiBetaPoly_commuting_window_elimination {A : Type*} [Ring A]
    {m : ℕ} (hm : 1 ≤ m) {M W : A} (hM : M * M = M) (hMW : Commute M W) :
    ∃ (c d : ℕ → ℤ),
      (∑ u ∈ Finset.Ico m (2 * m),
        ((belyiBetaPoly m).coeff u : A) * ((M + W) ^ u - W ^ u)) =
      M + ∑ i ∈ Finset.Ico m (2 * m), W ^ i * ((c i : A) + (d i : A) * M) := by
  let P := belyiBetaPoly m
  rcases belyiBetaPoly_l1_le_three_pow hm with ⟨hlow, hdeg, _⟩
  rcases belyiBetaPoly_idempotent_hasseDeriv_filter hm hM with ⟨hP_M, hzero_low, haff⟩
  choose c₀ d₀ hcd₀ using haff
  refine ⟨fun i => c₀ i - P.coeff i, d₀, ?_⟩
  have hN : 2 * m - 1 + 1 = 2 * m := by omega
  have htaylor := aeval_add_eq_sum_hasseDeriv_of_commute hMW P (2 * m - 1) hdeg
  rw [hN] at htaylor
  have hP_sum : P = ∑ u ∈ Finset.range (2 * m), monomial u (P.coeff u) := by
    ext k
    rw [finset_sum_coeff]
    by_cases hk : k < 2 * m
    · rw [Finset.sum_eq_single k]
      · simp
      · intro u _ huk; rw [coeff_monomial, if_neg huk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · dsimp only [P]
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : u ≠ k := by have := Finset.mem_range.mp hu; omega
      rw [coeff_monomial, if_neg hne]
  have hlhs_diff :
      aeval (M + W) P - aeval W P =
        ∑ u ∈ Finset.Ico m (2 * m), (P.coeff u : A) * ((M + W) ^ u - W ^ u) := by
    conv_lhs => rw [hP_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    have hsplit_range : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2
      omega
    rw [hsplit_range, Finset.sum_union hdisj]
    have hhead0 :
        (∑ u ∈ Finset.range m,
          (aeval (M + W) (monomial u (P.coeff u)) - aeval W (monomial u (P.coeff u)))) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [hlow u (Finset.mem_range.mp hu), monomial_zero_right, map_zero, map_zero, sub_self]
    rw [hhead0, zero_add]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [aeval_monomial, aeval_monomial, eq_intCast, mul_sub]
  rw [← hlhs_diff, htaylor]
  have hsplit_range : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega
  have haeval_W :
      aeval W P = ∑ i ∈ Finset.Ico m (2 * m), (P.coeff i : A) * W ^ i := by
    conv_lhs => rw [hP_sum]
    rw [map_sum, hsplit_range, Finset.sum_union hdisj]
    have h0 : (∑ i ∈ Finset.range m, aeval W (monomial i (P.coeff i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hlow i (Finset.mem_range.mp hi), monomial_zero_right, map_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => by rw [aeval_monomial, eq_intCast]
  rw [hsplit_range, Finset.sum_union hdisj, haeval_W]
  have hlow_M :
      (∑ i ∈ Finset.range m, aeval M (hasseDeriv i P) * W ^ i) = M := by
    rw [Finset.sum_eq_single 0]
    · simp [P, hP_M]
    · intro i hi hi0
      rw [hzero_low i (by omega) (Finset.mem_range.mp hi), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hlow_M, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd₀ i]
  have hWi_M : Commute ((c₀ i : A) + (d₀ i : A) * M) (W ^ i) :=
    (Commute.intCast_left : Commute (c₀ i : A) (W ^ i)).add_left
      ((Commute.intCast_left : Commute (d₀ i : A) (W ^ i)).mul_left (hMW.pow_right i))
  have hWi_P : (P.coeff i : A) * W ^ i = W ^ i * (P.coeff i : A) :=
    (Commute.intCast_left : Commute (P.coeff i : A) (W ^ i)).eq
  rw [hWi_M.eq, hWi_P, ← mul_sub, Int.cast_sub]
  congr 1
  abel

/-- **Polarized One-Slot Ordered Slope-Window Cancellation Theorem**:
For any `k : ℕ` (`2k + 1` prime slots) and any nondecreasing log-slope sequence
`a ≤ L 0 ≤ L 1 ≤ ... ≤ L (2k) ≤ b` (for example `L r = log p_r` in a dyadic window `[X / 2, X]`,
where `b - a ≤ log 2`), the alternating sum `∑_{r = 0}^{2k} (-1)^r L r` satisfies
`a ≤ L 0 ≤ ∑_{r = 0}^{2k} (-1)^r L r ≤ L (2k) ≤ b`—compressing `2k + 1` prime slopes into the
single-slot archimedean interval `[a, b]` independently of `k`. -/
theorem ordered_slope_window_one_slot_cancellation
    (k : ℕ) {a b : ℝ} (L : ℕ → ℝ)
    (ha : a ≤ L 0) (hb : L (2 * k) ≤ b)
    (hmono : ∀ r < 2 * k, L r ≤ L (r + 1)) :
    a ≤ ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * L r ∧
      (∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * L r) ≤ b := by
  have hlow : ∀ (n : ℕ) (F : ℕ → ℝ),
      (∀ r < 2 * n, F r ≤ F (r + 1)) →
      F 0 ≤ ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ r * F r := by
    intro n
    induction n with
    | zero => intro F _; simp
    | succ n ih =>
        intro F hF
        have hsplit : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev := ih F (fun r hr => hF r (by omega))
        have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have hp2 : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
          rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; norm_num
        rw [hp1, hp2]
        have hstep := hF (2 * n + 1) (by omega)
        linarith
  have hhigh : ∀ (n : ℕ) (F : ℕ → ℝ),
      (∀ r < 2 * n, F r ≤ F (r + 1)) →
      (∑ r ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ r * F r) ≤ F (2 * n) := by
    intro n
    induction n with
    | zero => intro F _; simp
    | succ n ih =>
        intro F hF
        have hsplit : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
        rw [hsplit, Finset.sum_range_succ' _ (2 * n + 1 + 1), Finset.sum_range_succ' _ (2 * n + 1)]
        have hsign : ∀ r : ℕ, (-1 : ℝ) ^ (r + 1 + 1) = (-1 : ℝ) ^ r := by
          intro r
          rw [show r + 1 + 1 = r + 2 by omega, pow_add]
          norm_num
        simp_rw [hsign]
        have htail := ih (fun r => F (r + 2)) (fun r hr => by
          simpa [show r + 2 + 1 = (r + 2) + 1 by omega] using hF (r + 2) (by omega))
        have h01 : F 0 ≤ F 1 := hF 0 (by omega)
        have hx2 : ∀ x : ℕ, x + 1 + 1 = x + 2 := fun _ => rfl
        have h01_eq : (0 + 1 : ℕ) = 1 := rfl
        simp_rw [hx2, h01_eq]
        simp only [pow_zero, pow_one, one_mul, neg_one_mul] at htail ⊢
        have hidx : 2 * n + 2 = 2 * (n + 1) := by omega
        rw [hidx] at htail
        linarith
  exact ⟨ha.trans (hlow k L hmono), (hhigh k L hmono).trans hb⟩

end
end F1.ThetaLinkModel
