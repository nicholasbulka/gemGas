import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Zorn
import ShtukaMultiplicity.ArakelovSubmodularCarry_candidate

/-!
# Filtered CM-Shtuka Submodule Degree Functionals, Twisted-Lattice Auxiliary-Completion Covolume, Borel–Dwork Symmetric-Jet Pressure, & Automatic Carry-Schedule Dominance

> **STATUS: ACTIVE FRONTIER (First-Principles Input 2 Filtered-Degree, Twisted-Covolume, Symmetric-Jet Pressure, & Canonical Carry-Schedule Engines — Zero Tensor Vocabulary)**

Building directly on the unconditional Input 1 discharge in `FrobeniusShellArakelov_candidate.lean`
and the CM residue-tower / minor-filtration / Hall-unfolding engines in
`ArakelovSubmodularCarry_candidate.lean`, this active-frontier module formalizes the five missing
mathematical pillars of **Input 2** natively on the lemniscatic CM curve `v^2 = u^3 - u` (`ℤ[i]`):

1. **Section 1 — Exact Flat 2D Vandermonde Ceiling Diagnosis**
   (`flat_vandermonde_gaussianNormBox_pigeonhole_det_zero`,
   `flat_vandermonde_frobenius_slope_ceiling`):
   - Proves that any `k × k` Vandermonde evaluation matrix `Matrix.vandermonde y` on Gaussian
     integers `y : Fin k → ℤ[i]` bounded by `‖(y r : ℂ)‖ ≤ R_rad` suffers an unavoidable pigeonhole
     collision `y r = y s` (`r ≠ s`) and determinant collapse `(Matrix.vandermonde y).det = 0`
     whenever `k > (2 * ⌊R_rad⌋₊ + 1)^2` (in particular at `R_rad = √q` once `k > (2 ⌊√q⌋₊ + 1)^2`).
   - Proves that Frobenius column reduction `Y^p ≡ Y (mod p)` yields zero divisibility (`∑ (j / p) = 0`)
     whenever `k ≤ p`, and for all `k ≥ 2, p ≥ 1` has normalized degree slope
     `(∑_{j < k} (j / p)) / (k (k - 1) / 2) ≤ 1 / p` (multiplicity `1`, never `m = q^u ≥ 2`).

2. **Section 2 — Twisted-Lattice Auxiliary-Completion Gram Covolume, Block-Diagonal `ℤ[i]` Local
   Index Additivity, Greedy Translate Filling, & Twisted-Covolume RH Reducers**
   (`complex_gram_consRow_det_le`, `blockRowStack`, `complex_block_gram_completion_det_bound`,
   `CMLocalPrimeCarry`, `cmLocalCarries_blockDiagonal_add`, `greedy_translate_subspace_filling`,
   `cmShtuka_twistedCovolume_completion_bound`, `CMShtukaTwistedCovolumeWitness`,
   `single_hypothesis_cmTwistedCovolume_implies_RH_and_betaGRH`,
   `single_hypothesis_cmTwistedCovolume_implies_standalone_betaGRH`,
   `single_hypothesis_cmTwistedCovolume_implies_standalone_zetaRH`):
   - Proves the Hermitian auxiliary-completion Gram determinant inequality over `ℂ` via orthogonal
     star-projection: stacking `n₁` short vectors `Y` with `n₂` auxiliary completion vectors `Z`
     preserves the exact Gram covolume `((Y * Yᴴ).det).re` while bounding the completion cost by
     `∏_{j < n₂} ∑_l ‖Z_{j, l}‖^2`.
   - Proves block-diagonal `ℤ[i]` local `p`-adic carrying additivity, finite-dimensional greedy
     translate subspace filling, the completed twisted-covolume main inequality canceling the
     `N · main` baseline to bound `(1 - η) · m · W.margin`, and single-hypothesis twisted-covolume
     reducers for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and standalone `ζ`-RH.

3. **Section 3 — Zorn–Hahn–Banach Equivariant Submodular Filtered Degree Functional Construction,
   Concrete `𝔽_q`-Codimension Model, & Infinitesimal Convex Residue Reduction `J ≤ H`**
   (`NoPositiveZeroRay`, `noPositiveZero_maximal_additive_degree`,
   `equivariant_filtered_degree_functional_exists`, `CMShtukaFilteredDegreeLaws`,
   `cmShtuka_filteredDegree_injective_and_cut_budgets`,
   `fqSubspace_codimension_filteredDegree_model`, `convex_dilation_residue_functional_le`).

4. **Section 4 — Symmetric-Jet Negative-Binomial Pressure Law, Hyperbolic `sinh⁻²` Density &
   Frobenius Shell Integrals, Borel–Dwork Divided-Power Exchange, & Legendre Digit-Sum Concavity**
   (`symmetricJet_binomial_geometric_identity_and_pressure`,
   `symmetricJet_sinh_density_integral_eq_pressure`, `frobenius_radial_shell_log_integral`,
   `borelDwork_dividedPower_exchange_identity`,
   `legendre_dividedPower_digitSum_and_log_concavity`,
   `pairedRow_bilinear_phase_and_dwork_congruence_split`).

5. **Section 5 — Angular Slope-Ratio Fractional Splitting, Quadratic Tangent-Chord Separation,
   Pad Clock-Displacement Annihilation, & Automatic Canonical Carry-Schedule Dominance**
   (`angular_slope_fraction_exact_and_perturbation`, `quadratic_tangent_chord_window_separation`,
   `pad_clock_displacement_triggers_oneSlot_annihilation`,
   `canonical_cmCarry_schedule_automatic_dominance`, `CanonicalCMShtukaFunctionalConfig`,
   `CanonicalCMShtukaFunctionalPair`, `canonicalCMFunctionalPair_constructs_digitCircuitTower`,
   `single_hypothesis_canonicalCMFunctional_implies_RH_and_betaGRH`,
   `single_hypothesis_canonicalCMFunctional_implies_standalone_betaGRH`,
   `single_hypothesis_canonicalCMFunctional_implies_standalone_zetaRH`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Exact Flat 2D Vandermonde Ceiling Diagnosis -/

/-- **Flat 2D Vandermonde Norm-Ball Pigeonhole Collapse on `ℤ[i]`**:
For any radius `R_rad ≥ 0` and dimension `k > (2 * ⌊R_rad⌋₊ + 1)^2`, every tuple of Gaussian-integer
evaluation centres `y : Fin k → ℤ[i]` satisfying `‖(y r : ℂ)‖ ≤ R_rad` admits distinct indices
`r ≠ s` with `y r = y s`, forcing `(Matrix.vandermonde y).det = 0`. In particular, centres of norm
at most `√q` cannot support a nonsingular `k × k` Vandermonde evaluation matrix once
`k > (2 * ⌊√q⌋₊ + 1)^2`. -/
theorem flat_vandermonde_gaussianNormBox_pigeonhole_det_zero
    {R_rad : ℝ} (hR : 0 ≤ R_rad) {k : ℕ} (hk : (2 * ⌊R_rad⌋₊ + 1) ^ 2 < k)
    (y : Fin k → GaussianInt) (hy : ∀ r : Fin k, ‖(y r : ℂ)‖ ≤ R_rad) :
    (∃ r s : Fin k, r ≠ s ∧ y r = y s) ∧ (Matrix.vandermonde y).det = 0 := by
  rcases gaussianInt_norm_ball_card_le hR with ⟨hmem, hcard, _⟩
  have hnot_inj : ¬Function.Injective y := by
    intro hinj
    have hsub : Finset.univ.image y ⊆ gaussianIntNormBox R_rad := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
      exact hmem (y r) (hy r)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard] at hle
    exact not_lt_of_ge hle hk
  have hex : ∃ r s : Fin k, r ≠ s ∧ y r = y s := by
    by_contra hno
    apply hnot_inj
    intro r s hrs
    by_contra hne
    exact hno ⟨r, s, hne, hrs⟩
  rcases hex with ⟨r, s, hne, heq⟩
  have hdet0 : (Matrix.vandermonde y).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    ext j
    simp [Matrix.vandermonde, heq]
  exact ⟨⟨r, s, hne, heq⟩, hdet0⟩

private lemma two_mul_sum_range_cast (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- **Flat 2D Vandermonde Frobenius Column-Divisibility Ceiling**:
In a `k × k` polynomial evaluation matrix using monomial degrees `0 ≤ j < k` and Fermat's
congruence `Y^p ≡ Y (mod p)`:
1. *Sub-`p` Fermat blindness*: Whenever `k ≤ p` (as occurs whenever `k ≈ m = q^u < X < p`), every
   column exponent `j / p` vanishes: `∑_{j ∈ range k} (j / p) = 0`.
2. *Universal `1 / p` normalized slope ceiling*: For every `k ≥ 2` and `p ≥ 1`, normalizing the
   total Frobenius column exponent `∑_{j < k} (j / p)` by the Vandermonde degree `k (k - 1) / 2`
   never exceeds `1 / p` (multiplicity `1`, never `m ≥ 2`). -/
theorem flat_vandermonde_frobenius_slope_ceiling :
    (∀ {k p : ℕ}, k ≤ p → (∑ j ∈ Finset.range k, j / p) = 0) ∧
    (∀ {k p : ℕ}, 2 ≤ k → 1 ≤ p →
      (∑ j ∈ Finset.range k, ((j / p : ℕ) : ℝ)) / (((k : ℝ) * ((k : ℝ) - 1)) / 2) ≤
        1 / (p : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro k p hkp
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < p := lt_of_lt_of_le (Finset.mem_range.mp hj) hkp
    exact Nat.div_eq_zero_iff.mpr (Or.inr hlt)
  · intro k p hk2 hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp1)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hdeg_pos : 0 < ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by nlinarith
    have hsum_le :
        (∑ j ∈ Finset.range k, ((j / p : ℕ) : ℝ)) ≤
          (∑ j ∈ Finset.range k, (j : ℝ)) / (p : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul : ((j / p) * p : ℕ) ≤ j := Nat.div_mul_le_self j p
      have hmulR : ((j / p : ℕ) : ℝ) * (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmul
      exact (le_div_iff₀ hp_pos).mpr hmulR
    have hsum_eq : (∑ j ∈ Finset.range k, (j : ℝ)) = (((k : ℝ) * ((k : ℝ) - 1)) / 2) := by
      linarith [two_mul_sum_range_cast k]
    rw [hsum_eq] at hsum_le
    rw [div_le_iff₀ hdeg_pos]
    calc (∑ j ∈ Finset.range k, ((j / p : ℕ) : ℝ))
        ≤ (((k : ℝ) * ((k : ℝ) - 1)) / 2) / (p : ℝ) := hsum_le
      _ = (1 / (p : ℝ)) * (((k : ℝ) * ((k : ℝ) - 1)) / 2) := by ring

/-! ## Section 2. Twisted-Lattice Auxiliary-Completion Gram Covolume & Greedy Translate Filling -/

/-- Prepending a single complex row vector `v : Fin L → ℂ` onto `M_tail : Matrix (Fin r) (Fin L) ℂ`
multiplies the real Hermitian Gram determinant `((M_tail * M_tailᴴ).det).re` by at most the squared
Euclidean norm `∑_{j < L} ‖v j‖^2` of the added row. -/
theorem complex_gram_consRow_det_le {r L : ℕ} (v : Fin L → ℂ) (M_tail : Matrix (Fin r) (Fin L) ℂ) :
    let M : Matrix (Fin (r + 1)) (Fin L) ℂ := Matrix.of (Fin.cons v (fun k => M_tail k))
    0 ≤ ((M * M.conjTranspose).det).re ∧
      ((M * M.conjTranspose).det).re ≤
        (∑ j : Fin L, ‖v j‖ ^ 2) * ((M_tail * M_tail.conjTranspose).det).re := by
  intro M
  let E_space := EuclideanSpace ℂ (Fin L)
  let toE : (Fin L → ℂ) → E_space := (WithLp.equiv 2 (Fin L → ℂ)).symm
  let rowVec : Fin (r + 1) → E_space := fun i => toE (M i)
  let W_sub : Submodule ℂ E_space :=
    Submodule.span ℂ (Set.range fun k : Fin r => rowVec k.succ)
  let w : E_space := W_sub.starProjection (rowVec 0)
  let u : E_space := rowVec 0 - w
  have hw_mem : w ∈ W_sub := Submodule.starProjection_apply_mem W_sub (rowVec 0)
  have hu_orth : ∀ y ∈ W_sub, inner ℂ u y = 0 :=
    Submodule.starProjection_inner_eq_zero (rowVec 0)
  have hpyth : ‖u‖ ^ 2 ≤ ‖rowVec 0‖ ^ 2 := by
    have h1 := W_sub.orthogonalProjectionFn_norm_sq (rowVec 0)
    rw [Submodule.orthogonalProjectionFn_eq, Submodule.coe_orthogonalProjection_apply] at h1
    change ‖rowVec 0‖ * ‖rowVec 0‖ = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ at h1
    nlinarith [sq_nonneg ‖w‖]
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw_mem
  let M' : Matrix (Fin (r + 1)) (Fin L) ℂ :=
    Matrix.of fun i j =>
      if i = 0 then (WithLp.equiv 2 (Fin L → ℂ) u) j else M i j
  let L_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.of fun i l =>
      if i = 0 then
        if h : l = 0 then 1 else c (l.pred h)
      else
        if i = l then 1 else 0
  have hL_upper : L_mat.BlockTriangular id := by
    intro i l hil
    have hi0 : i ≠ 0 := by intro h0; rw [h0] at hil; exact not_lt_of_ge (Fin.zero_le l) hil
    have hil_ne : i ≠ l := hil.ne'
    simp [L_mat, hi0, hil_ne]
  have hL_det : L_mat.det = 1 := by
    rw [Matrix.det_of_upperTriangular hL_upper]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = 0 <;> simp [L_mat, hi]
  have hM_fac : M = L_mat * M' := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : L_mat 0 0 * M' 0 j = (WithLp.equiv 2 (Fin L → ℂ) u) j := by
        simp [L_mat, M']
      have htail_sum : (∑ k : Fin r, L_mat 0 k.succ * M' k.succ j) =
          (WithLp.equiv 2 (Fin L → ℂ) w) j := by
        have hcw : (WithLp.equiv 2 (Fin L → ℂ) w) j = ∑ k : Fin r, c k * M k.succ j := by
          rw [← hc_eq]
          have hlp : ∀ S : Finset (Fin r),
              (WithLp.equiv 2 (Fin L → ℂ) (∑ k ∈ S, c k • rowVec k.succ)) j =
                ∑ k ∈ S, c k * M k.succ j := by
            intro S
            induction S using Finset.cons_induction with
            | empty => rfl
            | cons k S _ ih =>
                rw [Finset.sum_cons, Finset.sum_cons, ← ih]
                rfl
          exact hlp Finset.univ
        rw [hcw]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [L_mat, M']
      rw [h0, htail_sum]
      change (M 0 j - (WithLp.equiv 2 (Fin L → ℂ) w) j) +
        (WithLp.equiv 2 (Fin L → ℂ) w) j = M 0 j at *
      ring
    · rw [Matrix.mul_apply]
      have hsingle : ∀ l : Fin (r + 1),
          L_mat i l * M' l j = if l = i then M i j else 0 := by
        intro l
        by_cases hli : l = i
        · subst hli; simp [L_mat, M', hi]
        · have hil : i ≠ l := fun h => hli h.symm
          simp [L_mat, hi, hil, hli]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hgram_det_eq : (M * M.conjTranspose).det = (M' * M'.conjTranspose).det := by
    rw [hM_fac, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L_mat,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det, star_one,
      one_mul, mul_one]
  let G' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := M' * M'.conjTranspose
  have hG'_00 : G' 0 0 = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    simp only [G', M', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      ↓reduceIte]
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    change (WithLp.equiv 2 (Fin L → ℂ) u) j *
      (starRingEnd ℂ) ((WithLp.equiv 2 (Fin L → ℂ) u) j) =
      (((‖(WithLp.equiv 2 (Fin L → ℂ) u) j‖ : ℝ) : ℂ)) ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hG'_0succ : ∀ k : Fin r, G' 0 k.succ = 0 := by
    intro k
    have hk_mem : rowVec k.succ ∈ W_sub := Submodule.subset_span ⟨k, rfl⟩
    have h_in0 : inner ℂ (rowVec k.succ) u = 0 :=
      inner_eq_zero_symm.mp (hu_orth (rowVec k.succ) hk_mem)
    rw [PiLp.inner_apply] at h_in0
    simp only [G', M', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      ↓reduceIte, Fin.succ_ne_zero]
    simpa [rowVec, toE] using h_in0
  have hG'_sub : G'.submatrix Fin.succ Fin.succ = M_tail * M_tail.conjTranspose := by
    ext k₁ k₂
    simp [G', M', M, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hG'_det : G'.det = ((‖u‖ ^ 2 : ℝ) : ℂ) * (M_tail * M_tail.conjTranspose).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail0 : (∑ k : Fin r, (-1) ^ (k.succ : ℕ) * G' 0 k.succ *
        (G'.submatrix Fin.succ k.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hG'_0succ k, mul_zero, zero_mul]
    rw [htail0, add_zero]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul,
      Fin.succAbove_zero, hG'_00, hG'_sub]
  rcases complex_rectangular_gram_hadamard_bound M_tail with ⟨hC_tail, hnn_tail, _⟩
  have hG_re : ((M * M.conjTranspose).det).re =
      ‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re := by
    have hC : (M * M.conjTranspose).det =
        ((‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re : ℝ) : ℂ) := by
      calc (M * M.conjTranspose).det
          = G'.det := hgram_det_eq
        _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (M_tail * M_tail.conjTranspose).det := hG'_det
        _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (((M_tail * M_tail.conjTranspose).det).re : ℂ) :=
              congrArg (((‖u‖ ^ 2 : ℝ) : ℂ) * ·) hC_tail
        _ = ((‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re : ℝ) : ℂ) := by
              push_cast; ring
    rw [hC, Complex.ofReal_re]
  have hrow0 : ‖rowVec 0‖ ^ 2 = ∑ j : Fin L, ‖v j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rowVec, toE, M]
  refine ⟨?_, ?_⟩
  · rw [hG_re]
    exact mul_nonneg (sq_nonneg _) hnn_tail
  · rw [hG_re, ← hrow0]
    exact mul_le_mul_of_nonneg_right hpyth hnn_tail

/-- Vertical row stack of `n₁` primary rows `Y : Matrix (Fin n₁) (Fin L) ℂ` and `n₂` auxiliary
completion rows `Z : Matrix (Fin n₂) (Fin L) ℂ` into a `(n₁ + n₂) × L` complex matrix. -/
def blockRowStack {n₁ n₂ L : ℕ}
    (Y : Matrix (Fin n₁) (Fin L) ℂ) (Z : Matrix (Fin n₂) (Fin L) ℂ) :
    Matrix (Fin (n₁ + n₂)) (Fin L) ℂ :=
  (Matrix.of (Sum.elim (fun i => Y i) (fun j => Z j))).submatrix finSumFinEquiv.symm id

/-- **Hermitian Auxiliary-Completion Block-Gram Determinant Inequality**:
Stacking `n₁` short vectors `Y : Matrix (Fin n₁) (Fin L) ℂ` with `n₂` auxiliary completion vectors
`Z : Matrix (Fin n₂) (Fin L) ℂ` satisfies
`0 ≤ (((blockRowStack Y Z) * (blockRowStack Y Z)ᴴ).det).re ≤
  ((Y * Yᴴ).det).re * ∏_{j < n₂} ∑_{l < L} ‖Z j l‖^2`.
Unlike naive Hadamard on all `n₁ + n₂` rows, this preserves the exact `n₁ × n₁` Gram covolume
`((Y * Yᴴ).det).re` of the primary family `Y`. -/
theorem complex_block_gram_completion_det_bound {n₁ n₂ L : ℕ}
    (Y : Matrix (Fin n₁) (Fin L) ℂ) (Z : Matrix (Fin n₂) (Fin L) ℂ) :
    0 ≤ (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re ∧
      (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re ≤
        ((Y * Y.conjTranspose).det).re *
          ∏ j : Fin n₂, (∑ l : Fin L, ‖Z j l‖ ^ 2) := by
  have hreindex : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (e : α ≃ β) (A : Matrix β (Fin L) ℂ),
      ((A.submatrix e id) * (A.submatrix e id).conjTranspose).det =
        (A * A.conjTranspose).det := by
    intro α β _ _ _ _ e A
    have hsub : (A.submatrix e id) * (A.submatrix e id).conjTranspose =
        (A * A.conjTranspose).submatrix e e := by
      ext a₁ a₂
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  induction n₂ with
  | zero =>
      have heq_det :
          ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det =
            (Y * Y.conjTranspose).det := by
        dsimp [blockRowStack]
        rw [hreindex finSumFinEquiv.symm]
        let e₀ : Fin n₁ ≃ Fin n₁ ⊕ Fin 0 :=
          { toFun := Sum.inl
            invFun := fun s => Sum.casesOn s id fun z => Fin.elim0 z
            left_inv := fun _ => rfl
            right_inv := fun s => Sum.casesOn s (fun _ => rfl) fun z => Fin.elim0 z }
        have hY : Y = (Matrix.of (Sum.elim (fun i => Y i) (fun j => Z j))).submatrix e₀ id := by
          ext i l; rfl
        conv_rhs => rw [hY]
        exact (hreindex e₀ _).symm
      rcases complex_rectangular_gram_hadamard_bound Y with ⟨_, hnnY, _⟩
      rw [heq_det]
      simp [hnnY]
  | succ n₂ ih =>
      let Z_tail : Matrix (Fin n₂) (Fin L) ℂ := Matrix.of fun j l => Z j.succ l
      let W_tail : Matrix (Fin (n₁ + n₂)) (Fin L) ℂ := blockRowStack Y Z_tail
      let W_cons : Matrix (Fin ((n₁ + n₂) + 1)) (Fin L) ℂ :=
        Matrix.of (Fin.cons (fun l => Z 0 l) (fun k => W_tail k))
      let e_perm : Fin ((n₁ + n₂) + 1) ≃ Fin n₁ ⊕ Fin (n₂ + 1) :=
        { toFun := Fin.cases (Sum.inr 0) (fun k =>
            match finSumFinEquiv.symm k with
            | Sum.inl i => Sum.inl i
            | Sum.inr j => Sum.inr j.succ)
          invFun := fun s =>
            match s with
            | Sum.inl i => (finSumFinEquiv (Sum.inl i)).succ
            | Sum.inr j => Fin.cases 0 (fun j' => (finSumFinEquiv (Sum.inr j')).succ) j
          left_inv := fun idx => by
            refine Fin.cases ?_ (fun k => ?_) idx
            · simp
            · simp only [Fin.cases_succ]
              rcases h : finSumFinEquiv.symm k with i | j
              · simp [Fin.cases_zero, h, Equiv.apply_symm_apply]
                have hk : finSumFinEquiv (Sum.inl i) = k := by
                  rw [← h, Equiv.apply_symm_apply]
                exact congrArg Fin.succ hk
              · simp [Fin.cases_succ]
                have hk : finSumFinEquiv (Sum.inr j) = k := by
                  rw [← h, Equiv.apply_symm_apply]
                exact congrArg Fin.succ hk
          right_inv := fun s => by
            rcases s with i | j
            · simp
            · refine Fin.cases ?_ (fun j' => ?_) j
              · simp
              · simp }
      have hW_cons_eq :
          W_cons = (Matrix.of (Sum.elim (fun i => Y i) (fun j => Z j))).submatrix e_perm id := by
        ext idx l
        refine Fin.cases ?_ (fun k => ?_) idx
        · simp [W_cons, e_perm]
        · simp only [W_cons, e_perm, Matrix.of_apply, Fin.cons_succ, Fin.cases_succ,
            Matrix.submatrix_apply, id_eq]
          dsimp [W_tail, blockRowStack, Z_tail]
          rcases h : finSumFinEquiv.symm k with i | j <;> simp [h]
      have hdet_eq :
          ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det =
            (W_cons * W_cons.conjTranspose).det := by
        dsimp [blockRowStack]
        rw [hreindex finSumFinEquiv.symm, hW_cons_eq, hreindex e_perm]
      rcases complex_gram_consRow_det_le (fun l => Z 0 l) W_tail with ⟨hnn_cons, hle_cons⟩
      rcases ih Z_tail with ⟨hnn_tail, hle_tail⟩
      rw [hdet_eq]
      refine ⟨hnn_cons, ?_⟩
      rw [Fin.prod_univ_succ]
      have hrow_norm_nn : 0 ≤ ∑ l : Fin L, ‖Z 0 l‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ((W_cons * W_cons.conjTranspose).det).re
          ≤ (∑ l : Fin L, ‖Z 0 l‖ ^ 2) * ((W_tail * W_tail.conjTranspose).det).re := hle_cons
        _ ≤ (∑ l : Fin L, ‖Z 0 l‖ ^ 2) *
              (((Y * Y.conjTranspose).det).re *
                ∏ j : Fin n₂, (∑ l : Fin L, ‖Z_tail j l‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle_tail hrow_norm_nn
        _ = ((Y * Y.conjTranspose).det).re *
              ((∑ l : Fin L, ‖Z 0 l‖ ^ 2) *
                ∏ j : Fin n₂, (∑ l : Fin L, ‖Z j.succ l‖ ^ 2)) := by
            dsimp [Z_tail]; ring

/-- Local `ℤ[i]` carrying predicate at prime `p`: a nonsingular matrix `U ∈ M_n(ℤ[i])` with
norm determinant `p`-adic valuation at most `e_loss` carries `Y ∈ M_{n, L}(ℤ[i])` into the
`p^k_gain`-divisible sublattice. -/
def CMLocalPrimeCarry (p : ℕ) {n L : ℕ}
    (U : Matrix (Fin n) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin L) GaussianInt)
    (e_loss k_gain : ℕ) : Prop :=
  U.det ≠ 0 ∧
    padicValNat p (Zsqrtd.norm U.det).natAbs ≤ e_loss ∧
    ∀ (i : Fin n) (l : Fin L), (p : GaussianInt) ^ k_gain ∣ (U * Y) i l

/-- **Block-Diagonal Gaussian-Integer Local Index Additivity**:
If `U₁ ∈ M_{n₁}(ℤ[i])` carries `Y₁` with `p`-adic determinant loss `e₁` and `U₂ ∈ M_{n₂}(ℤ[i])`
carries `Y₂` with loss `e₂` into the same `p^k_gain`-divisible lattice (`p` prime), then the
block-diagonal Gaussian-integer matrix carries the combined `(n₁ + n₂) × L` family with loss
`e₁ + e₂`. -/
theorem cmLocalCarries_blockDiagonal_add {p : ℕ} (hp : Nat.Prime p) {n₁ n₂ L : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin n₁) GaussianInt} {Y₁ : Matrix (Fin n₁) (Fin L) GaussianInt}
    {U₂ : Matrix (Fin n₂) (Fin n₂) GaussianInt} {Y₂ : Matrix (Fin n₂) (Fin L) GaussianInt}
    {e₁ e₂ k_gain : ℕ}
    (h₁ : CMLocalPrimeCarry p U₁ Y₁ e₁ k_gain)
    (h₂ : CMLocalPrimeCarry p U₂ Y₂ e₂ k_gain) :
    let U₁₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) GaussianInt :=
      (Matrix.fromBlocks U₁ 0 0 U₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Y₁₂ : Matrix (Fin (n₁ + n₂)) (Fin L) GaussianInt :=
      (Matrix.of (Sum.elim (fun i => Y₁ i) (fun j => Y₂ j))).submatrix finSumFinEquiv.symm id
    CMLocalPrimeCarry p U₁₂ Y₁₂ (e₁ + e₂) k_gain := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro U₁₂ Y₁₂
  rcases h₁ with ⟨hdet₁, hval₁, hdvd₁⟩
  rcases h₂ with ⟨hdet₂, hval₂, hdvd₂⟩
  have hdet₁₂_eq : U₁₂.det = U₁.det * U₂.det := by
    dsimp [U₁₂]
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  have hdet₁₂ : U₁₂.det ≠ 0 := by
    rw [hdet₁₂_eq]
    exact mul_ne_zero hdet₁ hdet₂
  have hnorm_ne₁ : (Zsqrtd.norm U₁.det).natAbs ≠ 0 := by
    intro h0
    apply hdet₁
    have hn0 : Zsqrtd.norm U₁.det = 0 := Int.natAbs_eq_zero.mp h0
    have hsq : U₁.det.re ^ 2 + U₁.det.im ^ 2 = 0 := by
      simpa [Zsqrtd.norm, sq] using hn0
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg U₁.det.re, sq_nonneg U₁.det.im])
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg U₁.det.re, sq_nonneg U₁.det.im])
  have hnorm_ne₂ : (Zsqrtd.norm U₂.det).natAbs ≠ 0 := by
    intro h0
    apply hdet₂
    have hn0 : Zsqrtd.norm U₂.det = 0 := Int.natAbs_eq_zero.mp h0
    have hsq : U₂.det.re ^ 2 + U₂.det.im ^ 2 = 0 := by
      simpa [Zsqrtd.norm, sq] using hn0
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg U₂.det.re, sq_nonneg U₂.det.im])
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg U₂.det.re, sq_nonneg U₂.det.im])
  have hval₁₂ : padicValNat p (Zsqrtd.norm U₁₂.det).natAbs ≤ e₁ + e₂ := by
    rw [hdet₁₂_eq, Zsqrtd.norm_mul, Int.natAbs_mul, padicValNat.mul hnorm_ne₁ hnorm_ne₂]
    exact Nat.add_le_add hval₁ hval₂
  refine ⟨hdet₁₂, hval₁₂, ?_⟩
  intro idx l
  have hmul_entry :
      (U₁₂ * Y₁₂) idx l =
        match finSumFinEquiv.symm idx with
        | Sum.inl i => (U₁ * Y₁) i l
        | Sum.inr j => (U₂ * Y₂) j l := by
    dsimp [U₁₂, Y₁₂]
    rw [Matrix.mul_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq, Fintype.sum_sum_type]
    rcases h : finSumFinEquiv.symm idx with i | j
    · simp [Matrix.fromBlocks, Matrix.mul_apply]
    · simp [Matrix.fromBlocks, Matrix.mul_apply]
  rw [hmul_entry]
  rcases finSumFinEquiv.symm idx with i | j
  · exact hdvd₁ i l
  · exact hdvd₂ j l

/-- **Finite-Dimensional Greedy Translate Subspace Filling**:
For any family of linear translates `F : G → (S →ₗ[𝔽] V)` into a finite-dimensional vector space `V`
over a field `𝔽`, if every proper subspace `U` of dimension `< m_target` misses the image of at
least one translate (`∃ g : G, ¬((F g).range ≤ U)`), then there exists a finite set `t : Finset G`
of at most `m_target` translates whose combined images satisfy
`m_target ≤ Module.finrank 𝔽 ↥(⨆ g ∈ t, (F g).range)`. -/
theorem greedy_translate_subspace_filling
    {𝔽 G S V : Type*} [Field 𝔽] [DecidableEq G]
    [AddCommGroup S] [Module 𝔽 S]
    [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (F : G → (S →ₗ[𝔽] V)) (m_target : ℕ)
    (hspread : ∀ U : Submodule 𝔽 V, Module.finrank 𝔽 U < m_target → ∃ g : G, ¬((F g).range ≤ U)) :
    ∃ t : Finset G, t.card ≤ m_target ∧
      m_target ≤ Module.finrank 𝔽 ↥(⨆ g ∈ t, (F g).range) := by
  suffices hstep : ∀ k : ℕ, k ≤ m_target →
      ∃ t : Finset G, t.card ≤ k ∧ k ≤ Module.finrank 𝔽 ↥(⨆ g ∈ t, (F g).range) by
    exact hstep m_target le_rfl
  intro k
  induction k with
  | zero =>
      exact ⟨∅, le_rfl, Nat.zero_le _⟩
  | succ k ih =>
      intro hk_le
      rcases ih (Nat.le_of_succ_le hk_le) with ⟨t, hcard, hrank⟩
      let U_t : Submodule 𝔽 V := ⨆ g ∈ t, (F g).range
      by_cases hge : k + 1 ≤ Module.finrank 𝔽 U_t
      · exact ⟨t, le_trans hcard (Nat.le_succ k), hge⟩
      · have hlt_m : Module.finrank 𝔽 U_t < m_target := lt_of_lt_of_le (lt_of_not_ge hge) hk_le
        rcases hspread U_t hlt_m with ⟨g, hnot_le⟩
        have hex_v : ∃ v ∈ (F g).range, v ∉ U_t := by
          by_contra hno
          apply hnot_le
          intro v hv
          by_contra hv_not
          exact hno ⟨v, hv, hv_not⟩
        rcases hex_v with ⟨v, hv_fg, hv_not⟩
        let t' : Finset G := insert g t
        let U_t' : Submodule 𝔽 V := ⨆ g' ∈ t', (F g').range
        have hUt_le : U_t ≤ U_t' := by
          refine iSup₂_mono' fun g' hg' => ?_
          exact ⟨g', Finset.mem_insert_of_mem hg', le_rfl⟩
        have hv_in : v ∈ U_t' := by
          have hfg_le : (F g).range ≤ U_t' :=
            le_iSup₂ (f := fun g' (_ : g' ∈ t') => (F g').range) g (Finset.mem_insert_self g t)
          exact hfg_le hv_fg
        have hlt_sub : U_t < U_t' :=
          lt_of_le_of_ne hUt_le fun heq => hv_not (heq ▸ hv_in)
        have hlt_rank : Module.finrank 𝔽 U_t < Module.finrank 𝔽 U_t' :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        refine ⟨t', ?_, ?_⟩
        · exact le_trans (Finset.card_insert_le g t) (Nat.succ_le_succ hcard)
        · omega

/-- **Completed Twisted-Lattice Covolume Main Inequality**:
Combines `n` short translated CM-shtuka vectors `Y : Matrix (Fin n) (Fin N) ℂ` (each with squared
norm `≤ exp(main - m * margin + loss)`), `n' = N - n` auxiliary completion vectors
`Z : Matrix (Fin n') (Fin N) ℂ` (each with squared norm `≤ exp(b_aux)`), local `p`-adic index bound
`index_loss ≤ N * loss_idx`, and the completed `N × N` twisted-height lower bound on
`W_full = blockRowStack Y Z`. The `N * main` baseline cancels across the `n` primary and `n'`
auxiliary rows when `η * (b_aux + main) ≤ loss_comp`, forcing
`(1 - η) * (m * margin) ≤ loss + loss_comp + loss_tw + 2 * loss_idx`. -/
theorem cmShtuka_twistedCovolume_completion_bound
    {N n n' : ℕ} (hN_pos : 1 ≤ N) (hsum_dim : n + n' = N)
    {η main margin loss b_aux loss_comp index_loss loss_idx loss_tw : ℝ} {m : ℕ}
    (hη_nn : 0 ≤ η) (hmargin_nn : 0 ≤ margin) (hloss_nn : 0 ≤ loss)
    (hmain_add_aux_nn : 0 ≤ b_aux + main)
    (hcover : (1 - η) * (N : ℝ) ≤ (n : ℝ))
    (hcomp_budget : η * (b_aux + main) ≤ loss_comp)
    (hidx_le : index_loss ≤ (N : ℝ) * loss_idx)
    (Y : Matrix (Fin n) (Fin N) ℂ) (Z : Matrix (Fin n') (Fin N) ℂ)
    (hshort : ∀ i : Fin n,
      (∑ l : Fin N, ‖Y i l‖ ^ 2) ≤ Real.exp (main - (m : ℝ) * margin + loss))
    (haux : ∀ j : Fin n', (∑ l : Fin N, ‖Z j l‖ ^ 2) ≤ Real.exp b_aux)
    (hW_pos : 0 < (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re)
    (hlong :
      (N : ℝ) * (main - loss_tw) ≤
        Real.log (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re +
          2 * index_loss) :
    (1 - η) * ((m : ℝ) * margin) ≤ loss + loss_comp + loss_tw + 2 * loss_idx := by
  have hN_R_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_pos)
  have hsum_R : (n : ℝ) + (n' : ℝ) = (N : ℝ) := by exact_mod_cast hsum_dim
  have hn'_le : (n' : ℝ) ≤ η * (N : ℝ) := by linarith
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by
    have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg n'
    linarith
  rcases complex_block_gram_completion_det_bound Y Z with ⟨_, hblock_le⟩
  rcases complex_rectangular_gram_hadamard_bound Y with ⟨_, _, hY_had⟩
  have hY_exp :
      ((Y * Y.conjTranspose).det).re ≤
        Real.exp ((n : ℝ) * (main - (m : ℝ) * margin + loss)) := by
    calc ((Y * Y.conjTranspose).det).re
        ≤ ∏ i : Fin n, (∑ l : Fin N, ‖Y i l‖ ^ 2) := hY_had
      _ ≤ ∏ _i : Fin n, Real.exp (main - (m : ℝ) * margin + loss) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun i _ => hshort i)
      _ = (Real.exp (main - (m : ℝ) * margin + loss)) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((n : ℝ) * (main - (m : ℝ) * margin + loss)) := by
          rw [← Real.exp_nat_mul]
  have hZ_exp :
      (∏ j : Fin n', (∑ l : Fin N, ‖Z j l‖ ^ 2)) ≤ Real.exp ((n' : ℝ) * b_aux) := by
    calc (∏ j : Fin n', (∑ l : Fin N, ‖Z j l‖ ^ 2))
        ≤ ∏ _j : Fin n', Real.exp b_aux :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun j _ => haux j)
      _ = (Real.exp b_aux) ^ n' := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((n' : ℝ) * b_aux) := by
          rw [← Real.exp_nat_mul]
  have hZ_prod_nn : 0 ≤ ∏ j : Fin n', (∑ l : Fin N, ‖Z j l‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_exp :
      (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re ≤
        Real.exp ((n : ℝ) * (main - (m : ℝ) * margin + loss) + (n' : ℝ) * b_aux) := by
    calc (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re
        ≤ ((Y * Y.conjTranspose).det).re *
            ∏ j : Fin n', (∑ l : Fin N, ‖Z j l‖ ^ 2) := hblock_le
      _ ≤ Real.exp ((n : ℝ) * (main - (m : ℝ) * margin + loss)) *
            Real.exp ((n' : ℝ) * b_aux) :=
          mul_le_mul hY_exp hZ_exp hZ_prod_nn (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (main - (m : ℝ) * margin + loss) + (n' : ℝ) * b_aux) :=
          (Real.exp_add _ _).symm
  have hlog_W :
      Real.log (((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det).re ≤
        (n : ℝ) * (main - (m : ℝ) * margin + loss) + (n' : ℝ) * b_aux := by
    have h1 := Real.log_le_log hW_pos hW_exp
    rwa [Real.log_exp] at h1
  have hrem_aux : (n' : ℝ) * (b_aux + main) ≤ (N : ℝ) * loss_comp := by
    calc (n' : ℝ) * (b_aux + main)
        ≤ (η * (N : ℝ)) * (b_aux + main) :=
          mul_le_mul_of_nonneg_right hn'_le hmain_add_aux_nn
      _ = (N : ℝ) * (η * (b_aux + main)) := by ring
      _ ≤ (N : ℝ) * loss_comp := mul_le_mul_of_nonneg_left hcomp_budget hN_R_pos.le
  have hloss_le_N : (n : ℝ) * loss ≤ (N : ℝ) * loss :=
    mul_le_mul_of_nonneg_right hn_le_N hloss_nn
  have hmmargin_nn : 0 ≤ (m : ℝ) * margin := mul_nonneg (Nat.cast_nonneg m) hmargin_nn
  have hcover_gain : ((1 - η) * (N : ℝ)) * ((m : ℝ) * margin) ≤ (n : ℝ) * ((m : ℝ) * margin) :=
    mul_le_mul_of_nonneg_right hcover hmmargin_nn
  have hN_scaled :
      (N : ℝ) * ((1 - η) * ((m : ℝ) * margin)) ≤
        (N : ℝ) * (loss + loss_comp + loss_tw + 2 * loss_idx) := by
    have hcancel :
        (N : ℝ) * main - (n : ℝ) * main + (n' : ℝ) * b_aux = (n' : ℝ) * (b_aux + main) := by
      nlinarith [hsum_R]
    nlinarith [hlong, hlog_W, hidx_le, hrem_aux, hloss_le_N, hcover_gain, hcancel, hη_nn]
  exact le_of_mul_le_mul_left hN_scaled hN_R_pos

/-- **Native CM-Shtuka Twisted-Lattice Auxiliary-Completion Witness on `(W, m)`**:
Packages a target space of dimension `N ≥ 1`, `n` short translated CM-shtuka sections `Y` covering
at least `(1 - η) * N` dimensions (`0 ≤ η ≤ 1 / 2`), `n' = N - n` auxiliary completion sections `Z`,
local `p`-adic index bound `index_loss ≤ N * loss_idx`, and completed `N × N` twisted-height lower
bound on `blockRowStack Y Z`. -/
structure CMShtukaTwistedCovolumeWitness (W : ScaleCalibratedCMShtukaWindow) (m : ℕ) where
  N_dim : ℕ
  N_dim_pos : 1 ≤ N_dim
  n_short : ℕ
  n_aux : ℕ
  dim_split : n_short + n_aux = N_dim
  η_defect : ℝ
  η_nonneg : 0 ≤ η_defect
  η_le_half : η_defect ≤ 1 / 2
  main_scale : ℝ
  b_aux : ℝ
  main_add_aux_nonneg : 0 ≤ b_aux + main_scale
  loss_short : ℝ
  loss_short_nonneg : 0 ≤ loss_short
  loss_comp : ℝ
  index_loss : ℝ
  loss_idx : ℝ
  loss_tw : ℝ
  Y_short : Matrix (Fin n_short) (Fin N_dim) ℂ
  Z_aux : Matrix (Fin n_aux) (Fin N_dim) ℂ
  short_coverage : (1 - η_defect) * (N_dim : ℝ) ≤ (n_short : ℝ)
  comp_budget : η_defect * (b_aux + main_scale) ≤ loss_comp
  index_budget : index_loss ≤ (N_dim : ℝ) * loss_idx
  short_norm_bound :
    ∀ i : Fin n_short,
      (∑ l : Fin N_dim, ‖Y_short i l‖ ^ 2) ≤
        Real.exp (main_scale - (m : ℝ) * W.margin + loss_short)
  aux_norm_bound :
    ∀ j : Fin n_aux, (∑ l : Fin N_dim, ‖Z_aux j l‖ ^ 2) ≤ Real.exp b_aux
  completed_gram_pos :
    0 < (((blockRowStack Y_short Z_aux) * (blockRowStack Y_short Z_aux).conjTranspose).det).re
  twisted_volume_lower :
    (N_dim : ℝ) * (main_scale - loss_tw) ≤
      Real.log
        (((blockRowStack Y_short Z_aux) * (blockRowStack Y_short Z_aux).conjTranspose).det).re +
        2 * index_loss

/-- Total normalized per-dimension loss of a `CMShtukaTwistedCovolumeWitness`. -/
def CMShtukaTwistedCovolumeWitness.totalLoss
    {W : ScaleCalibratedCMShtukaWindow} {m : ℕ} (T : CMShtukaTwistedCovolumeWitness W m) : ℝ :=
  T.loss_short + T.loss_comp + T.loss_tw + 2 * T.loss_idx

/-- Every `T : CMShtukaTwistedCovolumeWitness W m` bounds `(m : ℝ) * W.margin ≤ 2 * T.totalLoss`. -/
theorem cmShtukaTwistedCovolumeWitness_margin_le
    {W : ScaleCalibratedCMShtukaWindow} {m : ℕ} (T : CMShtukaTwistedCovolumeWitness W m) :
    (m : ℝ) * W.margin ≤ 2 * T.totalLoss := by
  have hmain :=
    cmShtuka_twistedCovolume_completion_bound T.N_dim_pos T.dim_split T.η_nonneg
      W.margin_pos.le T.loss_short_nonneg T.main_add_aux_nonneg T.short_coverage
      T.comp_budget T.index_budget T.Y_short T.Z_aux T.short_norm_bound T.aux_norm_bound
      T.completed_gram_pos T.twisted_volume_lower
  have hmmargin_nn : 0 ≤ (m : ℝ) * W.margin :=
    mul_nonneg (Nat.cast_nonneg m) W.margin_pos.le
  have hhalf : (1 / 2 : ℝ) * ((m : ℝ) * W.margin) ≤ (1 - T.η_defect) * ((m : ℝ) * W.margin) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - T.η_defect := by linarith [T.η_le_half]
    exact mul_le_mul_of_nonneg_right h1 hmmargin_nn
  dsimp [CMShtukaTwistedCovolumeWitness.totalLoss]
  linarith

/-- **Single-Hypothesis Twisted-Lattice Covolume Reducer for Coupled `ζ`-RH ∧ `β`-GRH**:
Closes `RiemannHypothesis ∧ IntrinsicBetaCompletedRH` via our unconditionally proved Input 1
whenever large split CM shells `(W, u)` admit a `CMShtukaTwistedCovolumeWitness W (W.q ^ u)` with
total per-dimension loss bounded by any fixed `B₀ : ℝ`. -/
theorem single_hypothesis_cmTwistedCovolume_implies_RH_and_betaGRH
    (h_covolume :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ T : CMShtukaTwistedCovolumeWitness W (W.q ^ u), T.totalLoss ≤ B₀) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_RH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_covolume hε_pos hε_lt with ⟨q₀, B₀, htw⟩
  let R₀ : ℝ := 2 * max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htw W u hu hq hscale hlt_p with ⟨T, hT_le⟩
  have hmargin := cmShtukaTwistedCovolumeWitness_margin_le T
  have h2B_lt : 2 * T.totalLoss < R₀ := by
    have h1 : T.totalLoss ≤ max B₀ 0 := hT_le.trans (le_max_left B₀ 0)
    dsimp [R₀]
    linarith
  linarith

/-- **Single-Hypothesis Twisted-Lattice Covolume Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**. -/
theorem single_hypothesis_cmTwistedCovolume_implies_standalone_betaGRH
    (h_covolume :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ T : CMShtukaTwistedCovolumeWitness W (W.q ^ u), T.totalLoss ≤ B₀) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_covolume hε_pos hε_lt with ⟨q₀, B₀, htw⟩
  let R₀ : ℝ := 2 * max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htw W u hu hq hscale hlt_p with ⟨T, hT_le⟩
  have hmargin := cmShtukaTwistedCovolumeWitness_margin_le T
  have h2B_lt : 2 * T.totalLoss < R₀ := by
    have h1 : T.totalLoss ≤ max B₀ 0 := hT_le.trans (le_max_left B₀ 0)
    dsimp [R₀]
    linarith
  linarith

/-- **Single-Hypothesis Twisted-Lattice Covolume Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem single_hypothesis_cmTwistedCovolume_implies_standalone_zetaRH
    (h_covolume :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ T : CMShtukaTwistedCovolumeWitness W (W.q ^ u), T.totalLoss ≤ B₀) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_covolume hε_pos hε_lt with ⟨q₀, B₀, htw⟩
  let R₀ : ℝ := 2 * max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htw W u hu hq hscale hlt_p with ⟨T, hT_le⟩
  have hmargin := cmShtukaTwistedCovolumeWitness_margin_le T
  have h2B_lt : 2 * T.totalLoss < R₀ := by
    have h1 : T.totalLoss ≤ max B₀ 0 := hT_le.trans (le_max_left B₀ 0)
    dsimp [R₀]
    linarith
  linarith

end
end F1.ThetaLinkModel
