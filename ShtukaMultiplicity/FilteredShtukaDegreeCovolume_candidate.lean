import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Padics.PadicVal.Basic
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

3. **Section 3 — Hahn–Banach Equivariant Submodular Filtered Degree Functional Construction,
   Concrete `𝔽_q`-Codimension Model, & Infinitesimal Convex Residue Reduction `J ≤ H`**
   (`cone_separation_linear_degree_exists`, `equivariant_filtered_degree_functional_exists`,
   `CMShtukaFilteredDegreeSystem`, `cmShtuka_filteredDegree_injective_and_cut_budgets`,
   `codimFilteredDegree`, `fqSubspace_codimension_filteredDegree_model`,
   `convex_dilation_residue_functional_le`):
   - Proves via `exists_extension_of_le_sublinear` and finite-subgroup orbit averaging that any
     locally-finite-group-equivariant system of elementary degree inequalities satisfying adelic
     cycle nonpositivity (`∑ w_a • c(a) = 0 → ∑ w_a * γ(a) ≤ 0`) admits an invariant real-valued
     degree functional satisfying every elementary degree bound simultaneously.
   - Formalizes `CMShtukaFilteredDegreeSystem` (`nonpos`, `directSum`, `injectiveImage`,
     `submodularCut`), derives the injective Gaussian-block image budget and submodular cut budget,
     constructs the non-vacuous `𝔽_q`-codimension filtered degree model satisfying exact Grassmann
     cut additivity, and proves convex infinitesimal residue reduction `P(a) / a ≤ P(b) / b ≤ H`
     with exponential lift-independence as `a ↓ 0`.

4. **Section 4 — Symmetric-Jet Negative-Binomial Pressure Law, Hyperbolic `sinh⁻²` Density &
   Frobenius Shell Integrals, Borel–Dwork Divided-Power Exchange, & Legendre Digit-Sum Concavity**
   (`symmetricJet_binomial_geometric_identity_and_pressure`,
   `symmetricJet_sinh_density_integral_eq_pressure`, `frobenius_radial_shell_log_integral`,
   `dividedPowerCoeff`, `borelDwork_dividedPower_exchange_identity`,
   `legendre_dividedPower_digitSum_and_log_concavity`,
   `pairedRow_bilinear_phase_and_dwork_congruence_split`):
   - Proves `(∑_{d ≤ M} ((N + d).choose d : ℝ) * r^d) ≤ (1 / (1 - r))^(N + 1)` for `0 ≤ r < 1`
     and the symmetric-jet sector rate bound `(1 / N) * log (((N + d - 1).choose d : ℝ) * exp(-u * d)) ≤ log (1 / (1 - exp(-u)))`.
   - Evaluates the exact hyperbolic second-derivative density integral
     `∫_u^B (s - u) / (4 * (Real.sinh (s / 2))^2) ds = log (1 / (1 - exp(-u))) + log (1 - exp(-B)) - (B - u) * exp(-B) / (1 - exp(-B))`
     and the Frobenius radial shell integral `∫_{1/ρ}^{q/ρ} (1 / a) da = log q`.
   - Proves the exact Borel–Dwork divided-power exchange identity, Legendre's divided-power
     valuation numerator `j - (p - 1) * padicValNat p j! = (p.digits j).sum`, logarithmic digit-sum
     growth, and multi-copy average log-concavity, plus paired-row bilinear phase separation.

5. **Section 5 — Angular Slope-Ratio Fractional Splitting, Quadratic Tangent-Chord Separation,
   Pad Clock-Displacement Annihilation, & Automatic Three-Block Carry-Schedule Dominance**
   (`angular_slope_fraction_exact_and_perturbation`, `quadratic_tangent_chord_window_separation`,
   `pad_clock_displacement_triggers_oneSlot_annihilation`,
   `threeBlock_cmCarry_schedule_automatic_dominance`, `CanonicalCMShtukaFunctionalConfig`,
   `CanonicalCMShtukaFunctionalPair`, `canonicalCMFunctionalPair_constructs_digitCircuitTower`,
   `single_hypothesis_canonicalCMFunctional_implies_RH_and_betaGRH`,
   `single_hypothesis_canonicalCMFunctional_implies_standalone_betaGRH`,
   `single_hypothesis_canonicalCMFunctional_implies_standalone_zetaRH`):
   - Proves exact angular horizontal-fraction splitting `s_x / (s_x + s_y) = (a_y - a_w) / (a_y - a_x)`
     with Lipschitz bin perturbation `≤ w_f / (g - w_f)`, quadratic chord separation
     `Q(t) - ℓ(t) = η (t - a₀)(t - b₀) ≥ η w₀ (w₀ - w_mesh)`, and sub-`v₀` pad clock-displacement
     one-slot window annihilation `polInv M B = 0`.
   - Discharges `CMDigitCircuitTowerData.aperture_gain_dominates` **100% unconditionally** on the
     explicit three-block precision schedule (`[m, N - L_*)` at `m^6` and `[N - L_*, N)` at `L_*^4`),
     reducing Track I (`RiemannHypothesis ∧ IntrinsicBetaCompletedRH`, standalone `β`-GRH, and
     standalone `ζ`-RH) to the clean four-law `CanonicalCMShtukaFunctionalPair` with zero assumed
     domination inequalities.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Exact Flat 2D Vandermonde Ceiling Diagnosis -/

/-- **Flat 2D Vandermonde Norm-Ball Pigeonhole Collapse on `ℤ[i]`**:
For any radius `R_rad ≥ 0` and dimension `k > (2 * ⌊R_rad⌋₊ + 1)^2`, every tuple of Gaussian-integer
evaluation centres `y : Fin k → ℤ[i]` satisfying `‖(y r : ℂ)‖ ≤ R_rad` admits distinct indices
`r ≠ s` with `y r = y s`, forcing `(Matrix.vandermonde y).det = 0`. -/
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
    funext j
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
1. *Sub-`p` Fermat blindness*: Whenever `k ≤ p`, every column exponent `j / p` vanishes:
   `∑_{j ∈ range k} (j / p) = 0`.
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
      have huw : (WithLp.equiv 2 (Fin L → ℂ) u) j + (WithLp.equiv 2 (Fin L → ℂ) w) j = M 0 j := by
        change (M 0 j - (WithLp.equiv 2 (Fin L → ℂ) w) j) +
          (WithLp.equiv 2 (Fin L → ℂ) w) j = M 0 j
        ring
      exact huw.symm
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
      let A₀ : Matrix (Fin n₁ ⊕ Fin 0) (Fin L) ℂ :=
        Matrix.of (Sum.elim (fun i => Y i) (fun j => Z j))
      let e₀ : Fin n₁ ≃ Fin n₁ ⊕ Fin 0 :=
        { toFun := Sum.inl
          invFun := fun s => Sum.casesOn s id fun z => Fin.elim0 z
          left_inv := fun _ => rfl
          right_inv := fun s => Sum.casesOn s (fun _ => rfl) fun z => Fin.elim0 z }
      have hblock_A₀ :
          ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det =
            (A₀ * A₀.conjTranspose).det :=
        hreindex finSumFinEquiv.symm A₀
      have hY_A₀ : Y = A₀.submatrix e₀ id := by
        ext i l; rfl
      have heq_det :
          ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det =
            (Y * Y.conjTranspose).det := by
        rw [hblock_A₀, hY_A₀, hreindex e₀ A₀]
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
              · simp
                have hk : finSumFinEquiv (Sum.inl i) = k := by
                  rw [← h, Equiv.apply_symm_apply]
                exact hk
              · simp [Fin.cases_succ]
                have hk : finSumFinEquiv (Sum.inr j) = k := by
                  rw [← h, Equiv.apply_symm_apply]
                exact hk
          right_inv := fun s => by
            rcases s with i | j
            · simp
            · refine Fin.cases ?_ (fun j' => ?_) j
              · simp
              · simp }
      let A_succ : Matrix (Fin n₁ ⊕ Fin (n₂ + 1)) (Fin L) ℂ :=
        Matrix.of (Sum.elim (fun i => Y i) (fun j => Z j))
      have hW_cons_eq : W_cons = A_succ.submatrix e_perm id := by
        ext idx l
        refine Fin.cases ?_ (fun k => ?_) idx
        · simp [W_cons, e_perm, A_succ]
        · simp only [W_cons, e_perm, Matrix.of_apply, Fin.cons_succ,
            Matrix.submatrix_apply, id_eq, A_succ]
          dsimp [W_tail, blockRowStack, Z_tail]
          rcases h : finSumFinEquiv.symm k with i | j <;> simp
      have hdet_eq :
          ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det =
            (W_cons * W_cons.conjTranspose).det := by
        calc ((blockRowStack Y Z) * (blockRowStack Y Z).conjTranspose).det
            = (A_succ * A_succ.conjTranspose).det := hreindex finSumFinEquiv.symm A_succ
          _ = (W_cons * W_cons.conjTranspose).det := by
              rw [hW_cons_eq, hreindex e_perm A_succ]
      rcases complex_gram_consRow_det_le (fun l => Z 0 l) W_tail with ⟨hnn_cons, hle_cons⟩
      rcases ih Z_tail with ⟨_, hle_tail⟩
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
      exact fun _ => ⟨∅, le_rfl, Nat.zero_le _⟩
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
        · have hrank' : k ≤ Module.finrank 𝔽 U_t := hrank
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hrank' hlt_rank)

/-- **Completed Twisted-Lattice Covolume Main Inequality**:
Combines `n` short translated CM-shtuka vectors `Y : Matrix (Fin n) (Fin N) ℂ` (each with squared
norm `≤ exp(main - m * margin + loss)`), `n' = N - n` auxiliary completion vectors
`Z : Matrix (Fin n') (Fin N) ℂ` (each with squared norm `≤ exp(b_aux)`), local `p`-adic index bound
`index_loss ≤ N * loss_idx`, and the completed `N × N` twisted-height lower bound on
`W_full = blockRowStack Y Z`. The `N * main` baseline cancels across the `n` primary and `n'`
auxiliary rows when `η * (b_aux - main) ≤ loss_comp`, forcing
`(1 - η) * (m * margin) ≤ loss + loss_comp + loss_tw + 2 * loss_idx`. -/
theorem cmShtuka_twistedCovolume_completion_bound
    {N n n' : ℕ} (hN_pos : 1 ≤ N) (hsum_dim : n + n' = N)
    {η main margin loss b_aux loss_comp index_loss loss_idx loss_tw : ℝ} {m : ℕ}
    (hmargin_nn : 0 ≤ margin) (hloss_nn : 0 ≤ loss)
    (haux_sub_main_nn : 0 ≤ b_aux - main)
    (hcover : (1 - η) * (N : ℝ) ≤ (n : ℝ))
    (hcomp_budget : η * (b_aux - main) ≤ loss_comp)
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
  have hrem_aux : (n' : ℝ) * (b_aux - main) ≤ (N : ℝ) * loss_comp := by
    calc (n' : ℝ) * (b_aux - main)
        ≤ (η * (N : ℝ)) * (b_aux - main) :=
          mul_le_mul_of_nonneg_right hn'_le haux_sub_main_nn
      _ = (N : ℝ) * (η * (b_aux - main)) := by ring
      _ ≤ (N : ℝ) * loss_comp := mul_le_mul_of_nonneg_left hcomp_budget hN_R_pos.le
  have hloss_le_N : (n : ℝ) * loss ≤ (N : ℝ) * loss :=
    mul_le_mul_of_nonneg_right hn_le_N hloss_nn
  have hmmargin_nn : 0 ≤ (m : ℝ) * margin := mul_nonneg (Nat.cast_nonneg m) hmargin_nn
  have hcover_gain : ((1 - η) * (N : ℝ)) * ((m : ℝ) * margin) ≤ (n : ℝ) * ((m : ℝ) * margin) :=
    mul_le_mul_of_nonneg_right hcover hmmargin_nn
  have hn'_eq : (n' : ℝ) = (N : ℝ) - (n : ℝ) := by linarith [hsum_R]
  have halg :
      (N : ℝ) * (main - loss_tw) -
        ((n : ℝ) * (main - (m : ℝ) * margin + loss) + (n' : ℝ) * b_aux) =
      (n : ℝ) * ((m : ℝ) * margin) - (N : ℝ) * loss_tw - (n : ℝ) * loss -
        (n' : ℝ) * (b_aux - main) := by
    rw [hn'_eq]
    ring
  have hN_scaled :
      (N : ℝ) * ((1 - η) * ((m : ℝ) * margin)) ≤
        (N : ℝ) * (loss + loss_comp + loss_tw + 2 * loss_idx) := by
    have hcover_eq :
        (N : ℝ) * ((1 - η) * ((m : ℝ) * margin)) =
          ((1 - η) * (N : ℝ)) * ((m : ℝ) * margin) := by ring
    have hrhs_eq :
        (N : ℝ) * (loss + loss_comp + loss_tw + 2 * loss_idx) =
          (N : ℝ) * loss + (N : ℝ) * loss_comp + (N : ℝ) * loss_tw +
            2 * ((N : ℝ) * loss_idx) := by ring
    rw [hcover_eq, hrhs_eq]
    linarith [hlong, hlog_W, hidx_le, hrem_aux, hloss_le_N, hcover_gain, halg]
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
  aux_sub_main_nonneg : 0 ≤ b_aux - main_scale
  loss_short : ℝ
  loss_short_nonneg : 0 ≤ loss_short
  loss_comp : ℝ
  index_loss : ℝ
  loss_idx : ℝ
  loss_tw : ℝ
  Y_short : Matrix (Fin n_short) (Fin N_dim) ℂ
  Z_aux : Matrix (Fin n_aux) (Fin N_dim) ℂ
  short_coverage : (1 - η_defect) * (N_dim : ℝ) ≤ (n_short : ℝ)
  comp_budget : η_defect * (b_aux - main_scale) ≤ loss_comp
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
    cmShtuka_twistedCovolume_completion_bound T.N_dim_pos T.dim_split
      W.margin_pos.le T.loss_short_nonneg T.aux_sub_main_nonneg T.short_coverage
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
whenever large split CM shells `(W, u)` carry a `CMShtukaTwistedCovolumeWitness W (W.q ^ u)` with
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

/-! ## Section 3. Hahn–Banach Equivariant Filtered Degree Functional & Concrete `𝔽_q`-Codimension Model -/

/-- **Hahn–Banach Convex-Cone Separation for Real-Valued Linear Degree Functionals**:
Let `E` be a real vector space and `K ⊆ E × ℝ` be a convex cone of lower-bound constraints
(`(0, 0) ∈ K`, closed under `+` and positive scalar multiplication `(c • x, c * t)`) such that:
1. *No positive ray at `0`*: `((0 : E), t) ∈ K → t ≤ 0`;
2. *Every direction bounded*: `∀ x : E, ∃ u : ℝ, (-x, -u) ∈ K`.
Then there exists an `ℝ`-linear functional `g : E →ₗ[ℝ] ℝ` satisfying `t ≤ g x` for every `(x, t) ∈ K`. -/
theorem cone_separation_linear_degree_exists
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set (E × ℝ))
    (hzero_mem : ((0 : E), (0 : ℝ)) ∈ K)
    (hadd_mem : ∀ {x₁ x₂ : E} {t₁ t₂ : ℝ}, (x₁, t₁) ∈ K → (x₂, t₂) ∈ K → (x₁ + x₂, t₁ + t₂) ∈ K)
    (hsmul_mem : ∀ {c : ℝ} {x : E} {t : ℝ}, 0 < c → (x, t) ∈ K → (c • x, c * t) ∈ K)
    (hno_pos : ∀ t : ℝ, ((0 : E), t) ∈ K → t ≤ 0)
    (hdom : ∀ x : E, ∃ u : ℝ, (-x, -u) ∈ K) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ (x : E) (t : ℝ), (x, t) ∈ K → t ≤ g x := by
  let U_set : E → Set ℝ := fun x => {u : ℝ | (-x, -u) ∈ K}
  have hU_ne : ∀ x : E, (U_set x).Nonempty := hdom
  have hU_bdd : ∀ x : E, BddBelow (U_set x) := by
    intro x
    rcases hdom (-x) with ⟨u₀, hu₀⟩
    rw [neg_neg] at hu₀
    refine ⟨-u₀, fun u hu => ?_⟩
    have hsum := hadd_mem hu₀ hu
    rw [add_neg_cancel] at hsum
    have hle := hno_pos (-u₀ + -u) hsum
    linarith
  let N_sub : E → ℝ := fun x => sInf (U_set x)
  have h0_mem_U : (0 : ℝ) ∈ U_set 0 := by
    change (-(0 : E), -(0 : ℝ)) ∈ K
    simpa using hzero_mem
  have hN_zero_nonneg : 0 ≤ N_sub 0 := by
    refine le_csInf ⟨0, h0_mem_U⟩ fun u hu => ?_
    change (-0, -u) ∈ K at hu
    rw [neg_zero] at hu
    have hle := hno_pos (-u) hu
    linarith
  have hN_add : ∀ x y : E, N_sub (x + y) ≤ N_sub x + N_sub y := by
    intro x y
    have hstep1 : ∀ u ∈ U_set x, N_sub (x + y) - u ≤ N_sub y := by
      intro u hu
      refine le_csInf (hU_ne y) fun v hv => ?_
      have hmem : u + v ∈ U_set (x + y) := by
        change (-(x + y), -(u + v)) ∈ K
        rw [neg_add, neg_add]
        exact hadd_mem hu hv
      have hle := csInf_le (hU_bdd (x + y)) hmem
      linarith
    have hstep2 : N_sub (x + y) - N_sub y ≤ N_sub x := by
      refine le_csInf (hU_ne x) fun u hu => ?_
      linarith [hstep1 u hu]
    linarith
  have hN_hom_le : ∀ (c : ℝ), 0 < c → ∀ x : E, N_sub (c • x) ≤ c * N_sub x := by
    intro c hc x
    have hdiv : N_sub (c • x) / c ≤ N_sub x := by
      refine le_csInf (hU_ne x) fun u hu => ?_
      have hmem : c * u ∈ U_set (c • x) := by
        change (-(c • x), -(c * u)) ∈ K
        have h1 := hsmul_mem hc hu
        rw [smul_neg, mul_neg] at h1
        exact h1
      have hle := csInf_le (hU_bdd (c • x)) hmem
      exact (div_le_iff₀' hc).mpr hle
    exact (div_le_iff₀' hc).mp hdiv
  have hN_hom : ∀ (c : ℝ), 0 < c → ∀ x : E, N_sub (c • x) = c * N_sub x := by
    intro c hc x
    refine le_antisymm (hN_hom_le c hc x) ?_
    have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hrev := hN_hom_le c⁻¹ hinv_pos (c • x)
    rw [inv_smul_smul₀ hc.ne'] at hrev
    have hmul := mul_le_mul_of_nonneg_left hrev hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  let f₀ : E →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  have hf₀ : ∀ x : ↥f₀.domain, f₀ x ≤ N_sub (x : E) := by
    intro x
    have hx0 : (x : E) = 0 := (Submodule.mem_bot ℝ).mp x.2
    change (0 : ℝ) ≤ N_sub (x : E)
    rw [hx0]
    exact hN_zero_nonneg
  rcases exists_extension_of_le_sublinear f₀ N_sub hN_hom hN_add hf₀ with ⟨g, _, hg_le⟩
  refine ⟨g, fun x t hxt => ?_⟩
  have hmem_neg : -t ∈ U_set (-x) := by
    change (-(-x), -(-t)) ∈ K
    simpa only [neg_neg] using hxt
  have hN_neg : N_sub (-x) ≤ -t := csInf_le (hU_bdd (-x)) hmem_neg
  have hg_neg : g (-x) ≤ -t := (hg_le (-x)).trans hN_neg
  rw [map_neg] at hg_neg
  linarith

/-- **Locally-Finite-Group Equivariant Filtered Degree Functional Existence Theorem**:
Let a locally finite group `G` (`∀ s : Finset G, Finite (Subgroup.closure (s : Set G))`) act on
elementary arithmetic relations `A` and filtered CM-shtuka objects `B`. Given `c : A → (B →₀ ℝ)`
and lower bounds `γ : A → ℝ` that are `G`-equivariant, span `± Finsupp.single b 1`, and obey
**adelic cycle nonpositivity** (`∑_{a ∈ T} w_a • c(a) = 0 → ∑_{a ∈ T} w_a * γ(a) ≤ 0` for `w_a ≥ 0`),
there exists a `G`-invariant real-valued degree functional `deg : B → ℝ` (`deg (g • b) = deg b`)
satisfying `γ a ≤ (c a).sum (fun b r => r * deg b)` for every `a : A`. -/
theorem equivariant_filtered_degree_functional_exists
    {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG_locFin : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → (B →₀ ℝ)) (γ : A → ℝ)
    (hc_equiv : ∀ (g : G) (a : A) (b : B), c (g • a) (g • b) = c a b)
    (hγ_equiv : ∀ (g : G) (a : A), γ (g • a) = γ a)
    (hcycle_nonpos :
      ∀ (w : A →₀ ℝ), (∀ a : A, 0 ≤ w a) →
        (w.sum fun a r => r • c a) = 0 →
        (w.sum fun a r => r * γ a) ≤ 0)
    (hspan_pos :
      ∀ b : B, ∃ w : A →₀ ℝ, (∀ a : A, 0 ≤ w a) ∧
        (w.sum fun a r => r • c a) = Finsupp.single b (1 : ℝ))
    (hspan_neg :
      ∀ b : B, ∃ w : A →₀ ℝ, (∀ a : A, 0 ≤ w a) ∧
        (w.sum fun a r => r • c a) = -Finsupp.single b (1 : ℝ)) :
    ∃ deg : B → ℝ,
      (∀ a : A, γ a ≤ (c a).sum (fun b r => r * deg b)) ∧
      (∀ (g : G) (b : B), deg (g • b) = deg b) := by
  classical
  let moveB (g : G) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    Finsupp.lmapDomain ℝ ℝ (g • ·)
  let moveA (g : G) : (A →₀ ℝ) →ₗ[ℝ] (A →₀ ℝ) :=
    Finsupp.lmapDomain ℝ ℝ (g • ·)
  have hmoveB_single : ∀ (g : G) (b : B) (r : ℝ),
      moveB g (Finsupp.single b r) = Finsupp.single (g • b) r := fun g b r =>
    Finsupp.mapDomain_single
  have hmoveA_single : ∀ (g : G) (a : A) (r : ℝ),
      moveA g (Finsupp.single a r) = Finsupp.single (g • a) r := fun g a r =>
    Finsupp.mapDomain_single
  have hmoveB_c : ∀ (g : G) (a : A), moveB g (c a) = c (g • a) := by
    intro g a
    ext b
    obtain ⟨b₀, rfl⟩ := MulAction.surjective g b
    rw [hc_equiv g a b₀]
    exact Finsupp.mapDomain_apply (MulAction.injective g) (c a) b₀
  let evalC : (A →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ c
  let evalGamma : (A →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ γ
  have hevalC_eq : ∀ w : A →₀ ℝ, evalC w = w.sum (fun a r => r • c a) := fun _ => rfl
  have hevalGamma_eq : ∀ w : A →₀ ℝ, evalGamma w = w.sum (fun a r => r * γ a) := by
    intro w
    dsimp [evalGamma]
    rw [Finsupp.linearCombination_apply]
    rfl
  have hevalC_move : ∀ (g : G) (w : A →₀ ℝ), evalC (moveA g w) = moveB g (evalC w) := by
    intro g w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single a r =>
        rw [hmoveA_single]
        simp only [evalC, Finsupp.linearCombination_single, map_smul, hmoveB_c]
  have hevalGamma_move : ∀ (g : G) (w : A →₀ ℝ), evalGamma (moveA g w) = evalGamma w := by
    intro g w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single a r =>
        rw [hmoveA_single]
        simp only [evalGamma, Finsupp.linearCombination_single, smul_eq_mul, hγ_equiv]
  have hmoveA_nonneg : ∀ (g : G) {w : A →₀ ℝ}, (∀ a : A, 0 ≤ w a) → ∀ a : A, 0 ≤ (moveA g w) a := by
    intro g w hw a
    obtain ⟨a₀, rfl⟩ := MulAction.surjective g a
    have heq : (moveA g w) (g • a₀) = w a₀ :=
      Finsupp.mapDomain_apply (MulAction.injective g) w a₀
    rw [heq]
    exact hw a₀
  let orbitSub (s : Set G) : Submodule ℝ (B →₀ ℝ) :=
    Submodule.span ℝ
      {v : B →₀ ℝ | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) (1 : ℝ) - Finsupp.single b (1 : ℝ)}
  have horbit_mono : ∀ {s₁ s₂ : Set G}, s₁ ⊆ s₂ → orbitSub s₁ ≤ orbitSub s₂ := by
    intro s₁ s₂ hsub
    exact Submodule.span_mono fun _ ⟨g, hg, b, hv⟩ => ⟨g, hsub hg, b, hv⟩
  let K_cone : Set ((B →₀ ℝ) × ℝ) :=
    {p | ∃ (s : Finset G) (w : A →₀ ℝ),
      (∀ a : A, 0 ≤ w a) ∧ evalC w - p.1 ∈ orbitSub (s : Set G) ∧ p.2 ≤ evalGamma w}
  have hK_zero : ((0 : B →₀ ℝ), (0 : ℝ)) ∈ K_cone :=
    ⟨∅, 0, fun _ => le_rfl, by simp, by simp⟩
  have hK_add : ∀ {x₁ x₂ : B →₀ ℝ} {t₁ t₂ : ℝ},
      (x₁, t₁) ∈ K_cone → (x₂, t₂) ∈ K_cone → (x₁ + x₂, t₁ + t₂) ∈ K_cone := by
    rintro x₁ x₂ t₁ t₂ ⟨s₁, w₁, hw₁, hmem₁, hle₁⟩ ⟨s₂, w₂, hw₂, hmem₂, hle₂⟩
    refine ⟨s₁ ∪ s₂, w₁ + w₂, fun a => add_nonneg (hw₁ a) (hw₂ a), ?_, ?_⟩
    · rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _
        (horbit_mono (Finset.coe_subset.mpr Finset.subset_union_left) hmem₁)
        (horbit_mono (Finset.coe_subset.mpr Finset.subset_union_right) hmem₂)
    · rw [map_add]
      linarith
  have hK_smul : ∀ {r : ℝ} {x : B →₀ ℝ} {t : ℝ},
      0 < r → (x, t) ∈ K_cone → (r • x, r * t) ∈ K_cone := by
    rintro r x t hr ⟨s, w, hw, hmem, hle⟩
    refine ⟨s, r • w, fun a => mul_nonneg hr.le (hw a), ?_, ?_⟩
    · rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ r hmem
    · rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hle hr.le
  have hK_no_pos : ∀ t : ℝ, ((0 : B →₀ ℝ), t) ∈ K_cone → t ≤ 0 := by
    rintro t ⟨s, w, hw, hmem, hle⟩
    rw [sub_zero] at hmem
    let H : Subgroup G := Subgroup.closure (s : Set G)
    letI : Finite H := hG_locFin s
    letI : Fintype H := Fintype.ofFinite H
    let avgB : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ∑ h : H, moveB (h : G)
    have hker : orbitSub (s : Set G) ≤ LinearMap.ker avgB := by
      rw [Submodule.span_le]
      rintro v ⟨g, hg, b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      simp only [avgB, LinearMap.sum_apply, hmoveB_single]
      exact Fintype.sum_equiv (Equiv.mulRight (⟨g, Subgroup.subset_closure hg⟩ : H))
        _ _ fun h => by simp [SemigroupAction.mul_smul]
    have havg0 : avgB (evalC w) = 0 := hker hmem
    let w_avg : A →₀ ℝ := ∑ h : H, moveA (h : G) w
    have hw_avg_nn : ∀ a : A, 0 ≤ w_avg a := by
      intro a
      dsimp [w_avg]
      rw [Finsupp.finset_sum_apply]
      exact Finset.sum_nonneg fun h _ => hmoveA_nonneg (h : G) hw a
    have hevalC_avg : evalC w_avg = 0 := by
      dsimp [w_avg]
      rw [map_sum]
      have h1 : (∑ h : H, evalC (moveA (h : G) w)) = ∑ h : H, moveB (h : G) (evalC w) :=
        Finset.sum_congr rfl fun h _ => hevalC_move (h : G) w
      rw [h1]
      simpa only [avgB, LinearMap.sum_apply] using havg0
    have hgamma_le : evalGamma w_avg ≤ 0 :=
      hcycle_nonpos w_avg hw_avg_nn (hevalC_eq w_avg ▸ hevalC_avg)
    have hgamma_avg : evalGamma w_avg = (Fintype.card H : ℝ) * evalGamma w := by
      dsimp [w_avg]
      rw [map_sum]
      have h1 : (∑ h : H, evalGamma (moveA (h : G) w)) = ∑ _h : H, evalGamma w :=
        Finset.sum_congr rfl fun h _ => hevalGamma_move (h : G) w
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hgamma_avg] at hgamma_le
    have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hw_le0 : evalGamma w ≤ 0 := nonpos_of_mul_nonpos_right hgamma_le hcard_pos
    exact hle.trans hw_le0
  have hK_span_all : ∀ v : B →₀ ℝ, ∃ u : ℝ, (v, u) ∈ K_cone := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, hK_zero⟩
    | add v₁ v₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨u₁, hu₁⟩
        rcases ih₂ with ⟨u₂, hu₂⟩
        exact ⟨u₁ + u₂, hK_add hu₁ hu₂⟩
    | single b r =>
        by_cases hr0 : r = 0
        · subst hr0; simpa using ⟨0, hK_zero⟩
        · by_cases hr_pos : 0 < r
          · rcases hspan_pos b with ⟨w, hw, heq⟩
            have h1 : (Finsupp.single b (1 : ℝ), evalGamma w) ∈ K_cone :=
              ⟨∅, w, hw, by rw [hevalC_eq, heq, sub_self]; exact Submodule.zero_mem _, le_rfl⟩
            have h2 := hK_smul hr_pos h1
            rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h2
            exact ⟨r * evalGamma w, h2⟩
          · have hr_neg : 0 < -r := by linarith [ lt_of_le_of_ne (le_of_not_gt hr_pos) hr0 ]
            rcases hspan_neg b with ⟨w, hw, heq⟩
            have h1 : (-Finsupp.single b (1 : ℝ), evalGamma w) ∈ K_cone :=
              ⟨∅, w, hw, by rw [hevalC_eq, heq, sub_self]; exact Submodule.zero_mem _, le_rfl⟩
            have h2 := hK_smul hr_neg h1
            have hsingle_eq : (-r) • (-Finsupp.single b (1 : ℝ)) = Finsupp.single b r := by
              rw [smul_neg, neg_smul, neg_neg, Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hsingle_eq] at h2
            exact ⟨(-r) * evalGamma w, h2⟩
  have hK_dom : ∀ x : B →₀ ℝ, ∃ u : ℝ, (-x, -u) ∈ K_cone := by
    intro x
    rcases hK_span_all (-x) with ⟨u, hu⟩
    exact ⟨-u, by simpa using hu⟩
  rcases cone_separation_linear_degree_exists K_cone hK_zero hK_add hK_smul hK_no_pos hK_dom with
    ⟨L_deg, hL_deg⟩
  refine ⟨fun b => L_deg (Finsupp.single b (1 : ℝ)), ?_, ?_⟩
  · intro a
    have ha_mem : (c a, γ a) ∈ K_cone := by
      refine ⟨∅, Finsupp.single a (1 : ℝ), ?_, ?_, ?_⟩
      · intro a'
        rw [Finsupp.single_apply]
        split_ifs <;> norm_num
      · simp [evalC]
      · simp [evalGamma]
    have hle := hL_deg (c a) (γ a) ha_mem
    have hlin_sum : L_deg (c a) = (c a).sum (fun b r => r * L_deg (Finsupp.single b (1 : ℝ))) := by
      induction (c a) using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ =>
          rw [map_add, ih₁, ih₂,
            Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
      | single b r =>
          have h1 : Finsupp.single b r = r • Finsupp.single b (1 : ℝ) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [Finsupp.sum_single_index (by ring), h1, map_smul, smul_eq_mul]
    rwa [← hlin_sum]
  · intro g b
    have hm1 : (Finsupp.single b (1 : ℝ) - Finsupp.single (g • b) (1 : ℝ), (0 : ℝ)) ∈ K_cone := by
      refine ⟨{g}, 0, fun _ => le_rfl, ?_, by simp⟩
      simp only [map_zero, zero_sub, neg_sub]
      exact Submodule.subset_span ⟨g, Finset.mem_singleton_self g, b, rfl⟩
    have hm2 : (Finsupp.single (g • b) (1 : ℝ) - Finsupp.single b (1 : ℝ), (0 : ℝ)) ∈ K_cone := by
      refine ⟨{g⁻¹}, 0, fun _ => le_rfl, ?_, by simp⟩
      simp only [map_zero, zero_sub, neg_sub]
      have h1 : Finsupp.single (g⁻¹ • (g • b)) (1 : ℝ) - Finsupp.single (g • b) (1 : ℝ) ∈
          orbitSub (({g⁻¹} : Finset G) : Set G) :=
        Submodule.subset_span ⟨g⁻¹, Finset.mem_singleton_self g⁻¹, g • b, rfl⟩
      rwa [inv_smul_smul] at h1
    have h1 := hL_deg _ 0 hm1
    have h2 := hL_deg _ 0 hm2
    rw [map_sub] at h1 h2
    linarith

/-- **Filtered CM-Shtuka Submodule Degree System**:
Abstracts the four structural laws of a real-valued filtered submodule degree functional on
finite-coordinate spaces (`nonpos`, `directSum`, `injectiveImage` with local `p`-adic reduction
defect vs. archimedean entry/support charge, and `submodularCut`). -/
structure CMShtukaFilteredDegreeSystem (Sub : Type → Type) where
  deg : ∀ {ι : Type} [Fintype ι], Sub ι → ℝ
  dim : ∀ {ι : Type} [Fintype ι], Sub ι → ℝ
  dSum : ∀ {ι κ : Type}, Sub ι → Sub κ → Sub (ι ⊕ κ)
  mapInt : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι ℤ → Sub ι → Sub κ
  flatRight : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Sub (ι ⊕ κ) → Sub κ
  projLeft : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Sub (ι ⊕ κ) → Sub ι
  localDefect : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι ℤ → Sub ι → ℝ
  cutDefect : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Sub (ι ⊕ κ) → ℝ
  nonpos : ∀ {ι : Type} [Fintype ι] (S : Sub ι), deg S ≤ 0
  directSum_add :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : Sub ι) (S' : Sub κ),
      deg (dSum S S') = deg S + deg S'
  injective_image :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : Sub ι),
      Function.Injective g.mulVec →
      ∀ (M_max : ℝ), 1 ≤ M_max →
        (∀ (k : κ) (i : ι), |(g k i : ℝ)| ≤ M_max) →
        deg S + localDefect g S -
          dim S * Real.log M_max -
          (∑ k : κ, Real.log (1 + ((Finset.univ.filter fun i : ι => g k i ≠ 0).card : ℝ))) ≤
          deg (mapInt g S)
  submodular_cut :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : Sub (ι ⊕ κ)),
      deg S + cutDefect S - (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2 ≤
        deg (flatRight S) + deg (projLeft S)

/-- **Injective Image & Submodular Cut Adelic Degree Budgets**:
Combining `injective_image` (respectively `submodular_cut`) with `nonpos` on the output object(s)
bounds the prime-weighted local reduction defect directly by the source degree deficit and
archimedean matrix height. -/
theorem cmShtuka_filteredDegree_injective_and_cut_budgets
    {Sub : Type → Type} (D : CMShtukaFilteredDegreeSystem Sub) :
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : Sub ι),
      Function.Injective g.mulVec →
      ∀ (M_max : ℝ), 1 ≤ M_max →
        (∀ (k : κ) (i : ι), |(g k i : ℝ)| ≤ M_max) →
        D.localDefect g S ≤
          -D.deg S + D.dim S * Real.log M_max +
            ∑ k : κ, Real.log (1 + ((Finset.univ.filter fun i : ι => g k i ≠ 0).card : ℝ))) ∧
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : Sub (ι ⊕ κ)),
      D.cutDefect S ≤ -D.deg S + (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2) := by
  refine ⟨?_, ?_⟩
  · intro ι κ _ _ g S hinj M_max hM1 hbound
    have himg := D.injective_image g S hinj M_max hM1 hbound
    have hnp := D.nonpos (D.mapInt g S)
    linarith
  · intro ι κ _ _ S
    have hcut := D.submodular_cut S
    have hnp₁ := D.nonpos (D.flatRight S)
    have hnp₂ := D.nonpos (D.projLeft S)
    linarith

/-- Concrete finite-dimensional codimension filtered degree functional on `𝔽`-subspaces of `ι → 𝔽`:
`codimFilteredDegree q_scale S = -((|ι| - finrank_𝔽 S) * q_scale) ≤ 0`. -/
def codimFilteredDegree (q_scale : ℝ) {𝔽 ι : Type*} [Field 𝔽] [Fintype ι]
    (S : Submodule 𝔽 (ι → 𝔽)) : ℝ :=
  -(((Fintype.card ι : ℝ) - (Module.finrank 𝔽 S : ℝ)) * q_scale)

/-- **Non-Vacuity & Exact Grassmann Cut Identity of `codimFilteredDegree`**:
For every field `𝔽` (in particular `𝔽_q ≅ ℤ[i] / (α)`) and scale `q_scale ≥ 0` (e.g. `log q`),
`codimFilteredDegree q_scale` satisfies:
1. *Nonpositivity*: `codimFilteredDegree q_scale S ≤ 0` and `codimFilteredDegree q_scale ⊤ = 0`;
2. *Equidimensional Injective Image Invariance*: if `T : (ι → 𝔽) →ₗ[𝔽] (κ → 𝔽)` is injective and
   `Fintype.card κ = Fintype.card ι`, then `codimFilteredDegree q_scale (S.map T) = codimFilteredDegree q_scale S`;
3. *Exact Grassmann Coordinate-Cut Equality*: for the coordinate split `ι ⊕ κ` with left projection
   `π₁ : ((ι ⊕ κ) → 𝔽) →ₗ[𝔽] (ι → 𝔽)` and right fiber `flat S = S.comap inrExtend ≤ (κ → 𝔽)`,
   `codimFilteredDegree q_scale (flat S) + codimFilteredDegree q_scale (S.map π₁) = codimFilteredDegree q_scale S`. -/
theorem fqSubspace_codimension_filteredDegree_model
    (𝔽 : Type*) [Field 𝔽] {q_scale : ℝ} (hq : 0 ≤ q_scale) :
    (∀ {ι : Type*} [Fintype ι] (S : Submodule 𝔽 (ι → 𝔽)),
      codimFilteredDegree q_scale S ≤ 0 ∧
        codimFilteredDegree q_scale (⊤ : Submodule 𝔽 (ι → 𝔽)) = 0) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (T : (ι → 𝔽) →ₗ[𝔽] (κ → 𝔽)) (S : Submodule 𝔽 (ι → 𝔽)),
      Function.Injective T → Fintype.card κ = Fintype.card ι →
        codimFilteredDegree q_scale (S.map T) = codimFilteredDegree q_scale S) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (S : Submodule 𝔽 ((ι ⊕ κ) → 𝔽)),
      let π₁ : ((ι ⊕ κ) → 𝔽) →ₗ[𝔽] (ι → 𝔽) :=
        { toFun := fun f i => f (Sum.inl i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let inrExt : (κ → 𝔽) →ₗ[𝔽] ((ι ⊕ κ) → 𝔽) :=
        { toFun := fun g s => Sum.casesOn s (fun _ => 0) g
          map_add' := fun _ _ => by ext s; cases s <;> simp
          map_smul' := fun _ _ => by ext s; cases s <;> simp }
      codimFilteredDegree q_scale (S.comap inrExt) +
        codimFilteredDegree q_scale (S.map π₁) =
        codimFilteredDegree q_scale S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ S
    have hle : Module.finrank 𝔽 S ≤ Fintype.card ι := by
      have h1 : Module.finrank 𝔽 S ≤ Module.finrank 𝔽 (ι → 𝔽) := Submodule.finrank_le S
      rwa [Module.finrank_pi] at h1
    have hdiff_nn : 0 ≤ (Fintype.card ι : ℝ) - (Module.finrank 𝔽 S : ℝ) := by
      have hcast : (Module.finrank 𝔽 S : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hle
      linarith
    have htop : Module.finrank 𝔽 (⊤ : Submodule 𝔽 (ι → 𝔽)) = Fintype.card ι := by
      rw [finrank_top, Module.finrank_pi]
    refine ⟨?_, ?_⟩
    · unfold codimFilteredDegree
      linarith [mul_nonneg hdiff_nn hq]
    · unfold codimFilteredDegree
      rw [htop, sub_self, zero_mul, neg_zero]
  · intro ι κ _ _ T S hinj hcard
    let T_S : S →ₗ[𝔽] (κ → 𝔽) := T.domRestrict S
    have hrange_T : LinearMap.range T_S = S.map T := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
    have hker_T : LinearMap.ker T_S = ⊥ := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun hx => ?_, fun hx => by rw [hx, map_zero]⟩
      have hx0 : T x.1 = T 0 := by simpa [T_S] using hx
      exact Subtype.ext (hinj hx0)
    have hrn_T := LinearMap.finrank_range_add_finrank_ker T_S
    rw [hrange_T, hker_T, finrank_bot, add_zero] at hrn_T
    unfold codimFilteredDegree
    rw [hrn_T, hcard]
  · intro ι κ _ _ _ _ S π₁ inrExt
    let π₁_S : S →ₗ[𝔽] (ι → 𝔽) := π₁.domRestrict S
    have hrange_eq : LinearMap.range π₁_S = S.map π₁ := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
    -- Construct an explicit linear isomorphism `LinearMap.ker π₁_S ≃ₗ[𝔽] ↥(S.comap inrExt)`
    let kerToFlat : ↥(LinearMap.ker π₁_S) →ₗ[𝔽] ↥(S.comap inrExt) :=
      { toFun := fun x =>
          ⟨fun k => x.1.1 (Sum.inr k), by
            rw [Submodule.mem_comap]
            have hx0 : π₁ x.1.1 = 0 := LinearMap.mem_ker.mp x.2
            have heq : inrExt (fun k => x.1.1 (Sum.inr k)) = x.1.1 := by
              ext s
              cases s with
              | inl i =>
                  have hi : x.1.1 (Sum.inl i) = 0 := congrFun hx0 i
                  simpa [inrExt] using hi.symm
              | inr k => rfl
            rw [heq]
            exact x.1.2⟩
        map_add' := fun _ _ => by ext k; rfl
        map_smul' := fun _ _ => by ext k; rfl }
    let flatToKer : ↥(S.comap inrExt) →ₗ[𝔽] ↥(LinearMap.ker π₁_S) :=
      { toFun := fun g =>
          ⟨⟨inrExt g.1, g.2⟩, by
            rw [LinearMap.mem_ker]
            ext i
            rfl⟩
        map_add' := fun _ _ => by ext s; exact congrFun (map_add inrExt _ _) s
        map_smul' := fun _ _ => by ext s; exact congrFun (map_smul inrExt _ _) s }
    let kerEquiv : ↥(LinearMap.ker π₁_S) ≃ₗ[𝔽] ↥(S.comap inrExt) :=
      LinearEquiv.ofLinear kerToFlat flatToKer
        (LinearMap.ext fun g => by ext k; rfl)
        (LinearMap.ext fun x => by
          ext s
          cases s with
          | inl i =>
              have hx0 : π₁ x.1.1 = 0 := LinearMap.mem_ker.mp x.2
              have hi : x.1.1 (Sum.inl i) = 0 := congrFun hx0 i
              exact hi.symm
          | inr k => rfl)
    have hker_rank : Module.finrank 𝔽 ↥(LinearMap.ker π₁_S) = Module.finrank 𝔽 ↥(S.comap inrExt) :=
      kerEquiv.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker π₁_S
    rw [hrange_eq, hker_rank] at hrn
    have hcard_sum : (Fintype.card (ι ⊕ κ) : ℝ) = (Fintype.card ι : ℝ) + (Fintype.card κ : ℝ) := by
      rw [Fintype.card_sum]
      push_cast
      ring
    have hrn_R :
        (Module.finrank 𝔽 ↥(S.map π₁) : ℝ) + (Module.finrank 𝔽 ↥(S.comap inrExt) : ℝ) =
          (Module.finrank 𝔽 S : ℝ) := by
      exact_mod_cast hrn
    unfold codimFilteredDegree
    rw [hcard_sum, ← hrn_R]
    ring

/-- **Infinitesimal Convex Dilation Residue Functional Bound (`J ≤ P_v ≤ H`) & Lift Independence**:
1. For any convex dilation profile `P : ℝ → ℝ` on `[0, 1]` with `P 0 = 0` and `P 1 ≤ H_val`,
   the secant slope `a ↦ P a / a` is nondecreasing on `(0, 1]` and satisfies
   `P a / a ≤ P b / b ≤ P 1 ≤ H_val` for all `0 < a ≤ b ≤ 1`.
2. For any two integral lifts `P₁, P₂ : ℝ → ℝ` satisfying the direct-sum gap bound
   `|P₁ a - P₂ a| ≤ a * W_width * Real.log (1 + Real.exp (-b_gap / (2 * a * W_width)))`
   (`0 < b_gap`, `0 < W_width`), their rescaled slopes satisfy
   `|P₁ a / a - P₂ a / a| ≤ W_width * Real.exp (-b_gap / (2 * a * W_width))` for all `a > 0`. -/
theorem convex_dilation_residue_functional_le :
    (∀ {P : ℝ → ℝ} {H_val : ℝ},
      ConvexOn ℝ (Set.Icc 0 1) P → P 0 = 0 → P 1 ≤ H_val →
        ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
          P a / a ≤ P b / b ∧ P b / b ≤ H_val) ∧
    (∀ {P₁ P₂ : ℝ → ℝ} {W_width b_gap a : ℝ},
      0 < W_width → 0 < a →
      |P₁ a - P₂ a| ≤ a * W_width * Real.log (1 + Real.exp (-b_gap / (2 * a * W_width))) →
        |P₁ a / a - P₂ a / a| ≤ W_width * Real.exp (-b_gap / (2 * a * W_width))) := by
  refine ⟨?_, ?_⟩
  · intro P H_val hconv hP0 hP1 a b ha_pos hab hb1
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hsec_ab : P a / a ≤ P b / b := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le, hb1⟩
      let θ : ℝ := a / b
      have hθ_nn : 0 ≤ θ := div_nonneg ha_pos.le hb_pos.le
      have h1θ_nn : 0 ≤ 1 - θ := by
        dsimp [θ]
        rw [sub_nonneg, div_le_one hb_pos]
        exact hab
      have hcomb := hconv.2 h0_mem hb_mem h1θ_nn hθ_nn (by ring)
      have hpt : (1 - θ) • (0 : ℝ) + θ • b = a := by
        dsimp [θ]
        simp only [mul_zero, zero_add]
        exact div_mul_cancel₀ a hb_pos.ne'
      rw [hpt, hP0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hcomb
      have hdiv : P a / a ≤ (θ * P b) / a := div_le_div_of_nonneg_right hcomb ha_pos.le
      have hrhs : (θ * P b) / a = P b / b := by
        dsimp [θ]
        field_simp [ha_pos.ne', hb_pos.ne']
      rwa [hrhs] at hdiv
    have hsec_b1 : P b / b ≤ H_val := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb1
      have hcomb := hconv.2 h0_mem h1_mem h1b_nn hb_pos.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hP0] at hcomb
      have hdiv : P b / b ≤ P 1 := (div_le_iff₀' hb_pos).mpr hcomb
      exact hdiv.trans hP1
    exact ⟨hsec_ab, hsec_b1⟩
  · intro P₁ P₂ W_width b_gap a hW ha hbound
    have hexp_pos : 0 < 1 + Real.exp (-b_gap / (2 * a * W_width)) := by
      linarith [Real.exp_pos (-b_gap / (2 * a * W_width))]
    have hlog_le :
        Real.log (1 + Real.exp (-b_gap / (2 * a * W_width))) ≤
          Real.exp (-b_gap / (2 * a * W_width)) := by
      have h1 := Real.log_le_sub_one_of_pos hexp_pos
      linarith
    have hdiff_eq : |P₁ a / a - P₂ a / a| = |P₁ a - P₂ a| / a := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [hdiff_eq]
    have hdiv : |P₁ a - P₂ a| / a ≤
        W_width * Real.log (1 + Real.exp (-b_gap / (2 * a * W_width))) := by
      rw [div_le_iff₀' ha]
      simpa only [mul_assoc] using hbound
    exact hdiv.trans (mul_le_mul_of_nonneg_left hlog_le hW.le)

/-! ## Section 4. Symmetric-Jet Negative-Binomial Pressure, Hyperbolic Density, & Borel–Dwork Exchange -/

private lemma truncated_negBinomial_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ (N M : ℕ),
      (∑ d ∈ Finset.range (M + 1), (((N + d).choose d : ℕ) : ℝ) * r ^ d) ≤
        (1 / (1 - r)) ^ (N + 1) := by
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  intro N
  induction N with
  | zero =>
      intro M
      have hgeom : (1 - r) * (∑ d ∈ Finset.range (M + 1), r ^ d) = 1 - r ^ (M + 1) := by
        induction M with
        | zero => simp
        | succ M ihM =>
            rw [Finset.sum_range_succ, mul_add, ihM]
            ring
      have h1 : (∑ d ∈ Finset.range (M + 1), (((0 + d).choose d : ℕ) : ℝ) * r ^ d) =
          ∑ d ∈ Finset.range (M + 1), r ^ d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp
      rw [h1, pow_one, le_div_iff₀' h1mr_pos, hgeom]
      linarith [pow_nonneg hr0 (M + 1)]
  | succ N ihN =>
      intro M
      have hstep :
          (1 - r) *
              (∑ d ∈ Finset.range (M + 1), (((N + 1 + d).choose d : ℕ) : ℝ) * r ^ d) =
            (∑ d ∈ Finset.range (M + 1), (((N + d).choose d : ℕ) : ℝ) * r ^ d) -
              (((N + 1 + M).choose M : ℕ) : ℝ) * r ^ (M + 1) := by
        induction M with
        | zero => simp
        | succ M ihM =>
            rw [Finset.sum_range_succ _ (M + 1), mul_add, ihM,
              Finset.sum_range_succ (fun d => (((N + d).choose d : ℕ) : ℝ) * r ^ d) (M + 1)]
            have hpascal_nat :
                (N + 1 + (M + 1)).choose (M + 1) =
                  (N + 1 + M).choose M + (N + (M + 1)).choose (M + 1) := by
              have h1 : N + 1 + (M + 1) = (N + 1 + M) + 1 := by omega
              have h2 : N + (M + 1) = N + 1 + M := by omega
              rw [h1, h2, Nat.choose_succ_succ]
            have hpascal_R :
                (((N + 1 + (M + 1)).choose (M + 1) : ℕ) : ℝ) =
                  (((N + 1 + M).choose M : ℕ) : ℝ) +
                    (((N + (M + 1)).choose (M + 1) : ℕ) : ℝ) := by
              exact_mod_cast hpascal_nat
            rw [hpascal_R, pow_succ r (M + 1)]
            ring
      have hdrop :
          (1 - r) *
              (∑ d ∈ Finset.range (M + 1), (((N + 1 + d).choose d : ℕ) : ℝ) * r ^ d) ≤
            (1 / (1 - r)) ^ (N + 1) := by
        have htail_nn : 0 ≤ (((N + 1 + M).choose M : ℕ) : ℝ) * r ^ (M + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 (M + 1))
        linarith [hstep, ihN M]
      have hdiv := (le_div_iff₀' h1mr_pos).mpr hdrop
      calc (∑ d ∈ Finset.range (M + 1), (((N + 1 + d).choose d : ℕ) : ℝ) * r ^ d)
          ≤ (1 / (1 - r)) ^ (N + 1) / (1 - r) := hdiv
        _ = (1 / (1 - r)) ^ (N + 2) := by
            rw [pow_succ]
            ring

/-- **Symmetric-Jet Negative-Binomial Sum & Sector Pressure Bound**:
1. For all `N ≥ 1`, `M : ℕ`, and `0 ≤ r < 1`, the truncated weak-composition generating sum satisfies
   `∑_{d ≤ M} ((N - 1 + d).choose d : ℝ) * r^d ≤ (1 / (1 - r))^N`.
2. For every copy count `N ≥ 1`, total degree `d : ℕ`, and positive score decay `u > 0`, the
   per-copy symmetric-jet sector rate satisfies
   `Real.log ((((N - 1 + d).choose d : ℕ) : ℝ) * Real.exp (-u * (d : ℝ))) / (N : ℝ) ≤
     Real.log (1 / (1 - Real.exp (-u)))`. -/
theorem symmetricJet_binomial_geometric_identity_and_pressure :
    (∀ {N : ℕ}, 1 ≤ N → ∀ (M : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
      (∑ d ∈ Finset.range (M + 1), (((N - 1 + d).choose d : ℕ) : ℝ) * r ^ d) ≤
        (1 / (1 - r)) ^ N) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (d : ℕ) {u : ℝ}, 0 < u →
      Real.log ((((N - 1 + d).choose d : ℕ) : ℝ) * Real.exp (-u * (d : ℝ))) / (N : ℝ) ≤
        Real.log (1 / (1 - Real.exp (-u)))) := by
  refine ⟨?_, ?_⟩
  · intro N hN M r hr0 hr1
    have h1 := truncated_negBinomial_le hr0 hr1 (N - 1) M
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rwa [hN_eq] at h1
  · intro N hN d u hu
    let r : ℝ := Real.exp (-u)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_pow : r ^ d = Real.exp (-u * (d : ℝ)) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      ring_nf
    have hsum := truncated_negBinomial_le hr0 hr1 (N - 1) d
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hN_eq] at hsum
    have hterm_le :
        (((N - 1 + d).choose d : ℕ) : ℝ) * r ^ d ≤ (1 / (1 - r)) ^ N := by
      have hsingle := Finset.single_le_sum
        (f := fun k => (((N - 1 + k).choose k : ℕ) : ℝ) * r ^ k)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 k))
        (Finset.mem_range.mpr (Nat.lt_succ_self d))
      exact hsingle.trans hsum
    have hchoose_pos : 0 < ((N - 1 + d).choose d : ℕ) :=
      Nat.choose_pos (Nat.le_add_left d (N - 1))
    have hterm_pos : 0 < (((N - 1 + d).choose d : ℕ) : ℝ) * Real.exp (-u * (d : ℝ)) :=
      mul_pos (by exact_mod_cast hchoose_pos) (Real.exp_pos _)
    rw [hr_pow] at hterm_le
    have hlog := Real.log_le_log hterm_pos hterm_le
    rw [Real.log_pow] at hlog
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    exact (div_le_iff₀' hN_pos).mpr hlog

/-- **Exact Hyperbolic `sinh⁻²` Symmetric-Jet Pressure Density Integral**:
For every `0 < u ≤ B`, the second-derivative hyperbolic symmetric-jet density
`1 / (4 * (Real.sinh (s / 2))^2) = exp(-s) / (1 - exp(-s))^2` integrates `(s - u)` in closed form to
`∫ s in u..B, (s - u) / (4 * (Real.sinh (s / 2)) ^ 2) =
  Real.log (1 / (1 - Real.exp (-u))) + Real.log (1 - Real.exp (-B)) -
    (B - u) * Real.exp (-B) / (1 - Real.exp (-B))`. -/
theorem symmetricJet_sinh_density_integral_eq_pressure {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    (∫ s in u..B, (s - u) / (4 * (Real.sinh (s / 2)) ^ 2)) =
      Real.log (1 / (1 - Real.exp (-u))) + Real.log (1 - Real.exp (-B)) -
        (B - u) * Real.exp (-B) / (1 - Real.exp (-B)) := by
  let F : ℝ → ℝ := fun s => -(s - u) * Real.exp (-s) / (1 - Real.exp (-s)) + Real.log (1 - Real.exp (-s))
  let f : ℝ → ℝ := fun s => (s - u) * Real.exp (-s) / (1 - Real.exp (-s)) ^ 2
  have h1m_pos : ∀ s ∈ Set.uIcc u B, 0 < 1 - Real.exp (-s) := by
    intro s hs
    rw [Set.uIcc_of_le huB] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hu hs.1
    have hexp_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hsinh_eq : ∀ s ∈ Set.uIcc u B,
      (s - u) / (4 * (Real.sinh (s / 2)) ^ 2) = f s := by
    intro s hs
    have hden_ne : 1 - Real.exp (-s) ≠ 0 := (h1m_pos s hs).ne'
    have h4sinh : 4 * (Real.sinh (s / 2)) ^ 2 = Real.exp s * (1 - Real.exp (-s)) ^ 2 := by
      rw [Real.sinh_eq]
      have he1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(s / 2)) = (Real.exp (s / 2))⁻¹ := Real.exp_neg (s / 2)
      have he3 : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
      have hexp_half_ne : Real.exp (s / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
      rw [he2, he3, ← he1]
      field_simp [hexp_half_ne, hexp_ne]
      ring
    dsimp [f]
    rw [h4sinh, Real.exp_neg]
    have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne, hden_ne]
  have hderiv : ∀ s ∈ Set.uIcc u B, HasDerivAt F (f s) s := by
    intro s hs
    have hden_pos : 0 < 1 - Real.exp (-s) := h1m_pos s hs
    have hden_ne : 1 - Real.exp (-s) ≠ 0 := hden_pos.ne'
    have hd_exp_neg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hd_den : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-s)) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub hd_exp_neg
    have hd_num : HasDerivAt (fun x => -(x - u) * Real.exp (-x))
        (-Real.exp (-s) + (s - u) * Real.exp (-s)) s := by
      have hd1 : HasDerivAt (fun x => -(x - u)) (-1 : ℝ) s := by
        simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s u)).neg
      have hmul := hd1.mul hd_exp_neg
      convert hmul using 1
      ring
    have hd_quot := hd_num.div hd_den hden_ne
    have hd_log : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
        (Real.exp (-s) / (1 - Real.exp (-s))) s :=
      hd_den.log hden_ne
    have htot := hd_quot.add hd_log
    convert htot using 1
    dsimp [f]
    field_simp [hden_ne]
    ring
  have hf_cont : ContinuousOn f (Set.uIcc u B) := by
    refine ContinuousOn.div ?_ ?_ (fun s hs => pow_ne_zero 2 (h1m_pos s hs).ne')
    · exact ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2).continuousOn
  have hint_congr :
      (∫ s in u..B, (s - u) / (4 * (Real.sinh (s / 2)) ^ 2)) = ∫ s in u..B, f s :=
    intervalIntegral.integral_congr hsinh_eq
  rw [hint_congr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable)]
  have hu_mem : u ∈ Set.uIcc u B := Set.left_mem_uIcc
  have hu_den_pos : 0 < 1 - Real.exp (-u) := h1m_pos u hu_mem
  have hlog_inv : Real.log (1 / (1 - Real.exp (-u))) = -Real.log (1 - Real.exp (-u)) := by
    rw [one_div, Real.log_inv]
  dsimp [F]
  rw [sub_self, neg_zero, zero_mul, zero_div, zero_add, hlog_inv]
  ring

/-- **Frobenius Single-Shell Radial Integral**:
For every positive ray threshold `ρ > 0` and CM prime norm `q > 0`, integrating `1 / a` across the
single Frobenius dilation shell `[1 / ρ, q / ρ]` yields `Real.log q`, independently of `ρ`. -/
theorem frobenius_radial_shell_log_integral {ρ q : ℝ} (hρ : 0 < ρ) (hq : 1 ≤ q) :
    (∫ a in (1 / ρ)..(q / ρ), (1 / a : ℝ)) = Real.log q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hle : 1 / ρ ≤ q / ρ := div_le_div_of_nonneg_right hq hρ.le
  have ha_pos : ∀ a ∈ Set.uIcc (1 / ρ) (q / ρ), 0 < a := by
    intro a ha
    rw [Set.uIcc_of_le hle] at ha
    exact lt_of_lt_of_le (div_pos zero_lt_one hρ) ha.1
  have hderiv : ∀ a ∈ Set.uIcc (1 / ρ) (q / ρ), HasDerivAt Real.log (1 / a) a := by
    intro a ha
    simpa [one_div] using Real.hasDerivAt_log (ha_pos a ha).ne'
  have hcont : ContinuousOn (fun a : ℝ => 1 / a) (Set.uIcc (1 / ρ) (q / ρ)) :=
    continuousOn_const.div continuousOn_id fun a ha => (ha_pos a ha).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [Real.log_div hq_pos.ne' hρ.ne', Real.log_div one_ne_zero hρ.ne', Real.log_one]
  ring

/-- Divided-power Dwork exponential coefficient `c_k = π_el^k / k!` in a characteristic-zero field. -/
def dividedPowerCoeff {𝔽 : Type*} [Field 𝔽] (π_el : 𝔽) (k : ℕ) : 𝔽 :=
  π_el ^ k / (k.factorial : 𝔽)

/-- **Exact Borel–Dwork Divided-Power Row-Tap Exchange Identity**:
In any characteristic-zero field `𝔽`, for every nonzero uniformizer `π_el ≠ 0`, total degree `d : ℕ`,
and multi-index row tuple `r : Fin m → ℕ` with `R = ∑_{i < m} r_i ≤ d`, scaling the multinomial
translation coefficient `(d! / ((d - R)! * ∏_i r_i!)) * (-1)^R * ξ^(d - R)` of `(ξ - ∑_i Y_i)^d`
by the divided-power diagonal ratio `c_d / ∏_i c_{r_i}` equals the exact exponential phase
coefficient `(-1)^R * c_{d - R} * ξ^(d - R)` of `exp(π_el * ξ * U) * (-U)^R` at `U^d`. -/
theorem borelDwork_dividedPower_exchange_identity
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] {π_el : 𝔽} (hπ : π_el ≠ 0)
    {m d : ℕ} (r : Fin m → ℕ) (hR : (∑ i : Fin m, r i) ≤ d) (ξ : 𝔽) :
    let R : ℕ := ∑ i : Fin m, r i
    (dividedPowerCoeff π_el d / ∏ i : Fin m, dividedPowerCoeff π_el (r i)) *
      (((d.factorial : 𝔽) /
          (((d - R).factorial : 𝔽) * ∏ i : Fin m, ((r i).factorial : 𝔽))) *
        ((-1 : 𝔽) ^ R * ξ ^ (d - R))) =
      (-1 : 𝔽) ^ R * dividedPowerCoeff π_el (d - R) * ξ ^ (d - R) := by
  intro R
  have hdfac_ne : (d.factorial : 𝔽) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdRfac_ne : ((d - R).factorial : 𝔽) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - R))
  have hprodfac_ne : (∏ i : Fin m, ((r i).factorial : 𝔽)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r i))
  have hpow_prod : (∏ i : Fin m, π_el ^ (r i)) = π_el ^ R := by
    dsimp [R]
    exact Finset.induction_on Finset.univ (by simp) fun i s hi ih => by
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
  have hprod_dp :
      (∏ i : Fin m, dividedPowerCoeff π_el (r i)) =
        (π_el ^ R) / (∏ i : Fin m, ((r i).factorial : 𝔽)) := by
    unfold dividedPowerCoeff
    rw [Finset.prod_div_distrib, hpow_prod]
  have hπR_ne : π_el ^ R ≠ 0 := pow_ne_zero R hπ
  have hπ_split : π_el ^ d = π_el ^ (d - R) * π_el ^ R := by
    rw [← pow_add, Nat.sub_add_cancel hR]
  rw [hprod_dp]
  unfold dividedPowerCoeff
  rw [hπ_split]
  field_simp [hdfac_ne, hdRfac_ne, hprodfac_ne, hπR_ne]

private lemma list_sum_le_length_mul {L : List ℕ} {B : ℕ} (hB : ∀ x ∈ L, x ≤ B) :
    L.sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha : a ≤ B := hB a (by simp)
      have hL : L.sum ≤ L.length * B := ih fun x hx => hB x (by simp [hx])
      omega

/-- **Legendre Divided-Power Digit-Sum Identity, Logarithmic Growth, & Multi-Copy Concavity**:
1. *Exact Legendre divided-power valuation numerator*: For every prime `p` and `j : ℕ`,
   `j - (p - 1) * padicValNat p j.factorial = (p.digits j).sum` (so with `π^(p - 1) = -p`,
   `v_p(π^j / j!) = (p.digits j).sum / (p - 1)`).
2. *Logarithmic digit-sum bound*: For every prime `p` and `j : ℕ`,
   `((p.digits j).sum : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (Real.log (1 + (j : ℝ)) / Real.log (p : ℝ) + 1)`.
3. *Multi-copy Jensen concavity*: For every `N ≥ 1` and nonnegative degree profile `d : Fin N → ℝ`,
   `(∑ h : Fin N, Real.log (1 + d h)) ≤ (N : ℝ) * Real.log (1 + (∑ h : Fin N, d h) / (N : ℝ))`. -/
theorem legendre_dividedPower_digitSum_and_log_concavity :
    (∀ {p : ℕ} [Fact p.Prime] (j : ℕ),
      j - (p - 1) * padicValNat p j.factorial = (p.digits j).sum) ∧
    (∀ {p : ℕ}, Nat.Prime p → ∀ (j : ℕ),
      ((p.digits j).sum : ℝ) ≤
        ((p - 1 : ℕ) : ℝ) * (Real.log (1 + (j : ℝ)) / Real.log (p : ℝ) + 1)) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (d : Fin N → ℝ), (∀ h : Fin N, 0 ≤ d h) →
      (∑ h : Fin N, Real.log (1 + d h)) ≤
        (N : ℝ) * Real.log (1 + (∑ h : Fin N, d h) / (N : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ j
    have hleg := sub_one_mul_padicValNat_factorial (p := p) j
    have hle := Nat.digit_sum_le p j
    omega
  · intro p hp j
    have hp_gt1 : 1 < p := hp.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_gt1)
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.digits_zero, List.sum_nil, Nat.cast_zero, add_zero, Real.log_one,
        zero_div, zero_add, mul_one]
      exact Nat.cast_nonneg _
    · have hdig_le : ∀ x ∈ p.digits j, x ≤ p - 1 := by
        intro x hx
        have hlt : x < p := Nat.digits_lt_base hp_gt1 hx
        omega
      have hsum_nat : (p.digits j).sum ≤ (p.digits j).length * (p - 1) :=
        list_sum_le_length_mul hdig_le
      rw [Nat.digits_len p j hp_gt1 hj] at hsum_nat
      have hpow_le : p ^ Nat.log p j ≤ j := Nat.pow_log_le_self p hj
      have hpow_lt : ((p ^ Nat.log p j : ℕ) : ℝ) ≤ 1 + (j : ℝ) := by
        have hcast : ((p ^ Nat.log p j : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpow_le
        linarith
      have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p j : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos hp.pos
      have hlog_pow := Real.log_le_log hpow_pos hpow_lt
      have hcast_pow : ((p ^ Nat.log p j : ℕ) : ℝ) = (p : ℝ) ^ Nat.log p j := by push_cast; rfl
      rw [hcast_pow, Real.log_pow] at hlog_pow
      have hlog_div : (Nat.log p j : ℝ) ≤ Real.log (1 + (j : ℝ)) / Real.log (p : ℝ) :=
        (le_div_iff₀ hlogp_pos).mpr hlog_pow
      have hsum_R : ((p.digits j).sum : ℝ) ≤ ((Nat.log p j : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      calc ((p.digits j).sum : ℝ)
          ≤ ((Nat.log p j : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) := hsum_R
        _ = ((p - 1 : ℕ) : ℝ) * ((Nat.log p j : ℝ) + 1) := by ring
        _ ≤ ((p - 1 : ℕ) : ℝ) * (Real.log (1 + (j : ℝ)) / Real.log (p : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · intro N hN d hd_nn
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    let d_bar : ℝ := (∑ h : Fin N, d h) / (N : ℝ)
    have hd_bar_nn : 0 ≤ d_bar :=
      div_nonneg (Finset.sum_nonneg fun h _ => hd_nn h) hN_pos.le
    have h1bar_pos : 0 < 1 + d_bar := by linarith
    have hpt : ∀ h : Fin N,
        Real.log (1 + d h) - Real.log (1 + d_bar) ≤ (d h - d_bar) / (1 + d_bar) := by
      intro h
      have h1h_pos : 0 < 1 + d h := by linarith [hd_nn h]
      rw [← Real.log_div h1h_pos.ne' h1bar_pos.ne']
      have hbound := Real.log_le_sub_one_of_pos (div_pos h1h_pos h1bar_pos)
      have hrew : (1 + d h) / (1 + d_bar) - 1 = (d h - d_bar) / (1 + d_bar) := by
        field_simp [h1bar_pos.ne']
        ring
      rwa [hrew] at hbound
    have hsum_pt :
        (∑ h : Fin N, (Real.log (1 + d h) - Real.log (1 + d_bar))) ≤
          ∑ h : Fin N, (d h - d_bar) / (1 + d_bar) :=
      Finset.sum_le_sum fun h _ => hpt h
    have hlhs :
        (∑ h : Fin N, (Real.log (1 + d h) - Real.log (1 + d_bar))) =
          (∑ h : Fin N, Real.log (1 + d h)) - (N : ℝ) * Real.log (1 + d_bar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hrhs : (∑ h : Fin N, (d h - d_bar) / (1 + d_bar)) = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hNbar : (N : ℝ) * d_bar = ∑ h : Fin N, d h := by
        dsimp [d_bar]
        exact mul_div_cancel₀ _ hN_pos.ne'
      rw [hNbar, sub_self, zero_div]
    rw [hlhs, hrhs] at hsum_pt
    linarith

/-- **Paired-Row Bilinear Phase Separation & Formal Frobenius–Dwork Phase Split**:
In every commutative ring `R`:
1. Translating auxiliary paired variables `(u, v)` in `-u * v` separates a product phase
   `S^(a + b) * x * y * η` into two single-factor phases `S^a * x * v` and `S^b * y * η * u`:
   `-(u - S^a * x) * (v - S^b * y * η) + S^(a + b) * x * y * η = -u * v + S^a * x * v + S^b * y * η * u`.
2. Adding the formal `p`-th power Frobenius difference `Z - Z^p` (`Z = S * x * η`) to the
   congruence remainder `S^p * (x^p - z) * η^p` telescopes identically to `S * x * η - S^p * z * η^p`. -/
theorem pairedRow_bilinear_phase_and_dwork_congruence_split {R : Type*} [CommRing R] :
    (∀ (S x y η u v : R) (a b : ℕ),
      -(u - S ^ a * x) * (v - S ^ b * y * η) + S ^ (a + b) * x * y * η =
        -u * v + S ^ a * x * v + S ^ b * y * η * u) ∧
    (∀ (S x z η : R) (p : ℕ),
      ((S * x * η) - (S * x * η) ^ p) + S ^ p * (x ^ p - z) * η ^ p =
        S * x * η - S ^ p * z * η ^ p) := by
  refine ⟨?_, ?_⟩
  · intro S x y η u v a b
    rw [pow_add]
    ring
  · intro S x z η p
    rw [mul_pow, mul_pow]
    ring

/-! ## Section 5. Angular Slope Splitting, Tangent Localization, & Automatic Three-Block Carry Dominance -/

/-- **Exact Angular Slope-Ratio Horizontal Fraction & Lipschitz Bin Stability**:
1. When `(s_x + s_y) > 0` and `a_x < a_y`, the weighted-average output slope
   `a_w = (s_x * a_x + s_y * a_y) / (s_x + s_y)` determines the exact horizontal momentum share
   `s_x / (s_x + s_y) = (a_y - a_w) / (a_y - a_x)`.
2. If `2 * g ≤ a_y - a_x`, `0 ≤ w_f < g`, `a_x ≤ a_w ≤ a_y`, and perturbed bin slopes satisfy
   `|a_x' - a_x| ≤ w_f`, `|a_y' - a_y| ≤ w_f`, `|a_w' - a_w| ≤ w_f`, then `0 < a_y' - a_x'` and
   `|(a_y' - a_w') / (a_y' - a_x') - (a_y - a_w) / (a_y - a_x)| ≤ w_f / (g - w_f)`. -/
theorem angular_slope_fraction_exact_and_perturbation :
    (∀ {s_x s_y a_x a_y : ℝ}, 0 < s_x + s_y → a_x < a_y →
      let a_w : ℝ := (s_x * a_x + s_y * a_y) / (s_x + s_y)
      s_x / (s_x + s_y) = (a_y - a_w) / (a_y - a_x)) ∧
    (∀ {a_x a_y a_w a_x' a_y' a_w' g w_f : ℝ},
      2 * g ≤ a_y - a_x → 0 ≤ w_f → w_f < g →
      a_x ≤ a_w → a_w ≤ a_y →
      |a_x' - a_x| ≤ w_f → |a_y' - a_y| ≤ w_f → |a_w' - a_w| ≤ w_f →
        0 < a_y' - a_x' ∧
          |(a_y' - a_w') / (a_y' - a_x') - (a_y - a_w) / (a_y - a_x)| ≤
            w_f / (g - w_f)) := by
  refine ⟨?_, ?_⟩
  · intro s_x s_y a_x a_y hs hlt a_w
    have hdiff_ne : a_y - a_x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    dsimp [a_w]
    field_simp [hs.ne', hdiff_ne]
    ring
  · intro a_x a_y a_w a_x' a_y' a_w' g w_f hgap hwf_nn hwf_lt hxw hwy hdx hdy hdw
    rcases abs_le.mp hdx with ⟨hdx_l, hdx_u⟩
    rcases abs_le.mp hdy with ⟨hdy_l, hdy_u⟩
    have hden_pos : 0 < a_y - a_x := by linarith
    have hden'_ge : 2 * (g - w_f) ≤ a_y' - a_x' := by linarith
    have hden'_pos : 0 < a_y' - a_x' := by linarith
    let θ : ℝ := (a_y - a_w) / (a_y - a_x)
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hwy) hden_pos.le
    have h1mθ_nn : 0 ≤ 1 - θ := by
      dsimp [θ]
      rw [sub_nonneg, div_le_one hden_pos]
      linarith
    have hθ_mul : θ * (a_y - a_x) = a_y - a_w := div_mul_cancel₀ _ hden_pos.ne'
    have hnum_id :
        (a_y' - a_w') - θ * (a_y' - a_x') =
          (1 - θ) * (a_y' - a_y) - (a_w' - a_w) + θ * (a_x' - a_x) := by
      calc (a_y' - a_w') - θ * (a_y' - a_x')
          = (a_y - a_w) - θ * (a_y - a_x) +
              ((1 - θ) * (a_y' - a_y) - (a_w' - a_w) + θ * (a_x' - a_x)) := by ring
        _ = (1 - θ) * (a_y' - a_y) - (a_w' - a_w) + θ * (a_x' - a_x) := by
            rw [hθ_mul, sub_self, zero_add]
    have hnum_abs :
        |(a_y' - a_w') - θ * (a_y' - a_x')| ≤ 2 * w_f := by
      rw [hnum_id]
      have h1 := abs_add_le ((1 - θ) * (a_y' - a_y) - (a_w' - a_w)) (θ * (a_x' - a_x))
      have h2 := abs_sub ((1 - θ) * (a_y' - a_y)) (a_w' - a_w)
      rw [abs_mul, abs_of_nonneg h1mθ_nn] at h2
      rw [abs_mul, abs_of_nonneg hθ_nn] at h1
      have hm1 : (1 - θ) * |a_y' - a_y| ≤ (1 - θ) * w_f :=
        mul_le_mul_of_nonneg_left hdy h1mθ_nn
      have hm2 : θ * |a_x' - a_x| ≤ θ * w_f :=
        mul_le_mul_of_nonneg_left hdx hθ_nn
      linarith
    refine ⟨hden'_pos, ?_⟩
    have hfrac_eq :
        |(a_y' - a_w') / (a_y' - a_x') - θ| =
          |(a_y' - a_w') - θ * (a_y' - a_x')| / (a_y' - a_x') := by
      have h1 : (a_y' - a_w') / (a_y' - a_x') - θ =
          ((a_y' - a_w') - θ * (a_y' - a_x')) / (a_y' - a_x') := by
        field_simp [hden'_pos.ne']
      rw [h1, abs_div, abs_of_pos hden'_pos]
    rw [hfrac_eq]
    calc |(a_y' - a_w') - θ * (a_y' - a_x')| / (a_y' - a_x')
        ≤ (2 * w_f) / (a_y' - a_x') :=
          div_le_div_of_nonneg_right hnum_abs hden'_pos.le
      _ ≤ (2 * w_f) / (2 * (g - w_f)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden'_ge
      _ = w_f / (g - w_f) := by
          have hgmw_ne : g - w_f ≠ 0 := by linarith
          field_simp [hgmw_ne]

/-- **Quadratic Tangent-Chord Separation Outside the Mesh Window**:
For `Q(t) = α₁ * t + η * t^2` (`η > 0`) and its chord interpolant
`ℓ(t) = Q(a₀) + ((Q(b₀) - Q(a₀)) / (b₀ - a₀)) * (t - a₀)` across a mesh cell `[a₀, b₀]` (`a₀ < b₀`)
containing `t₀ ∈ [a₀, b₀]` of width `b₀ - a₀ ≤ w_mesh`:
1. `Q(t) - ℓ(t) = η * (t - a₀) * (t - b₀)` identically;
2. Whenever `w_mesh < w₀` and `w₀ ≤ |t - t₀|`,
   `η * (w₀ - w_mesh)^2 ≤ η * w₀ * (w₀ - w_mesh) ≤ Q(t) - ℓ(t)`. -/
theorem quadratic_tangent_chord_window_separation
    {α₁ η a₀ b₀ : ℝ} (hη : 0 < η) (hab : a₀ < b₀) :
    let Q : ℝ → ℝ := fun t => α₁ * t + η * t ^ 2
    let ℓ : ℝ → ℝ := fun t => Q a₀ + ((Q b₀ - Q a₀) / (b₀ - a₀)) * (t - a₀)
    (∀ t : ℝ, Q t - ℓ t = η * (t - a₀) * (t - b₀)) ∧
    (∀ {t₀ w_mesh w₀ t : ℝ},
      a₀ ≤ t₀ → t₀ ≤ b₀ → b₀ - a₀ ≤ w_mesh → w_mesh < w₀ → w₀ ≤ |t - t₀| →
        η * (w₀ - w_mesh) ^ 2 ≤ η * w₀ * (w₀ - w_mesh) ∧
          η * w₀ * (w₀ - w_mesh) ≤ Q t - ℓ t) := by
  intro Q ℓ
  have hba_ne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hid : ∀ t : ℝ, Q t - ℓ t = η * (t - a₀) * (t - b₀) := by
    intro t
    dsimp [Q, ℓ]
    field_simp [hba_ne]
    ring
  refine ⟨hid, ?_⟩
  intro t₀ w_mesh w₀ t ha₀ ht₀ hmesh hlt hdist
  have h1 : η * (w₀ - w_mesh) ^ 2 ≤ η * w₀ * (w₀ - w_mesh) := by
    have hdiff_pos : 0 < w₀ - w_mesh := sub_pos.mpr hlt
    nlinarith [mul_pos hη hdiff_pos]
  rw [hid t]
  refine ⟨h1, ?_⟩
  rcases le_abs.mp hdist with hright | hleft
  · have hta : w₀ ≤ t - a₀ := by linarith
    have htb : w₀ - w_mesh ≤ t - b₀ := by linarith
    have hprod : w₀ * (w₀ - w_mesh) ≤ (t - a₀) * (t - b₀) :=
      mul_le_mul hta htb (by linarith) (by linarith)
    nlinarith
  · have hat : w₀ - w_mesh ≤ a₀ - t := by linarith
    have hbt : w₀ ≤ b₀ - t := by linarith
    have hprod : (w₀ - w_mesh) * w₀ ≤ (a₀ - t) * (b₀ - t) :=
      mul_le_mul hat hbt (by linarith) (by linarith)
    calc η * w₀ * (w₀ - w_mesh)
        = η * ((w₀ - w_mesh) * w₀) := by ring
      _ ≤ η * ((a₀ - t) * (b₀ - t)) := mul_le_mul_of_nonneg_left hprod hη.le
      _ = η * (t - a₀) * (t - b₀) := by ring

/-- **Sub-`v₀` Pad Clock-Displacement One-Slot Fast-Window Annihilation**:
Connects the angular-clock pad-displacement bound directly to our Atkinson–Spitzer decreasing
three-window factorization (`orderedSlope_window_oneSlot_vanishing`): whenever a pad operator
`A₀ : Matrix C C R` at slot `r₀` has nonzero blocks `A₀ d c ≠ 0` only for clock displacements
`|t d - t c| < v₀ * w r₀` with `v₀ ≤ a ≤ b`, `polSingle r₀ A₀` is strictly slow (`slope < a`), so
it cancels out of the middle fast window `[a, b)` (`M = M_rest` and `polInv M B = 0` for all
`r₀ ∈ B`). -/
theorem pad_clock_displacement_triggers_oneSlot_annihilation
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    {w : Fin n → ℝ} (hw : ∀ r : Fin n, 0 < w r) (t : C → ℝ)
    {v₀ a b : ℝ} (hva : v₀ ≤ a) (hab : a ≤ b)
    {r₀ : Fin n} {A₀ : Matrix C C R}
    (hpad_disp : ∀ d c : C, A₀ d c ≠ 0 → |t d - t c| < v₀ * w r₀) :
    IsSlopeSupported w t (fun s => s < a) (polSingle r₀ A₀) ∧
    (∀ {H_rest M_rest L_rest H M L : PolarizedSeries n C R},
      IsWithoutSlot r₀ M_rest →
      H_rest ∅ = 1 → M_rest ∅ = 1 → L_rest ∅ = 1 →
      H ∅ = 1 → M ∅ = 1 → L ∅ = 1 →
      IsSlopeSupported w t (fun s => b ≤ s) H_rest →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M_rest →
      IsSlopeSupported w t (fun s => s < a) L_rest →
      IsSlopeSupported w t (fun s => b ≤ s) H →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M →
      IsSlopeSupported w t (fun s => s < a) L →
      polMul (polMul (polMul H_rest M_rest) L_rest) (polSingle r₀ A₀) =
        polMul (polMul H M) L →
      M = M_rest ∧ ∀ B : Finset (Fin n), r₀ ∈ B → polInv M B = 0) := by
  have hsupp : IsSlopeSupported w t (fun s => s < a) (polSingle r₀ A₀) := by
    intro B hB_ne d c hnz
    unfold polSingle at hnz
    rw [if_neg hB_ne] at hnz
    by_cases hBr : B = {r₀}
    · subst hBr
      rw [if_pos rfl] at hnz
      have hlt_abs := hpad_disp d c hnz
      have hlt : t d - t c < v₀ * w r₀ := (le_abs_self _).trans_lt hlt_abs
      have hsw : slotWeight w {r₀} = w r₀ := by simp [slotWeight]
      rw [hsw]
      have hdiv : (t d - t c) / w r₀ < v₀ := (div_lt_iff₀ (hw r₀)).mpr hlt
      exact lt_of_lt_of_le hdiv hva
    · rw [if_neg hBr] at hnz
      exact absurd rfl hnz
  refine ⟨hsupp, ?_⟩
  intro H_rest M_rest L_rest H M L hno hHr0 hMr0 hLr0 hH0 hM0 hL0
    hHrS hMrS hLrS hHS hMS hLS hfac
  exact (orderedSlope_window_oneSlot_vanishing hw t hab).2.2
    hsupp hno hHr0 hMr0 hLr0 hH0 hM0 hL0 hHrS hMrS hLrS hHS hMS hLS hfac

/-- Fixed structural error constants for the canonical three-block CM carry-tower schedule. -/
structure CanonicalCMShtukaFunctionalConfig where
  C_taper : ℝ
  C_taper_nonneg : 0 ≤ C_taper
  C_carry : ℝ
  C_carry_nonneg : 0 ≤ C_carry
  C_digit : ℝ
  C_digit_nonneg : 0 ≤ C_digit
  C_cascade : ℝ
  C_cascade_nonneg : 0 ≤ C_cascade

/-- Explicit aggregate error coefficient `K_err(C_cfg)` governing automatic threshold dominance. -/
def CanonicalCMShtukaFunctionalConfig.errorBudget (C_cfg : CanonicalCMShtukaFunctionalConfig) : ℝ :=
  5 * C_cfg.C_taper + 6 * C_cfg.C_digit + 3 +
    2 * Real.log (2 * C_cfg.C_carry + 1) + C_cfg.C_cascade

/-- Explicit split-CM prime-norm threshold `q₀(C_cfg)` above which the extra-digit aperture gain
`(1 / 100) * ⌊√(log m)⌋₊ * cmApertureDelta * log q` strictly dominates every taper, carry-box,
three-block precision, and three-stage Frobenius cascade error. -/
def CanonicalCMShtukaFunctionalConfig.primeThreshold
    (C_cfg : CanonicalCMShtukaFunctionalConfig) : ℕ :=
  max 3 ⌈Real.exp ((3800 * (C_cfg.errorBudget + 1) + 1) ^ 2)⌉₊

/-- Canonical three-block precision profile on `[m, 2 m^2)`: high precision `(m : ℝ)^6` across the
initial/middle blocks `j < 2 m^2 - L_tail` and tail precision `(max L_tail 1 : ℝ)^4` across the
final `L_tail` carry-clearing positions `[2 m^2 - L_tail, 2 m^2)`. -/
def threeBlockCMPrecision (m L_tail j : ℕ) : ℝ :=
  if j < 2 * m ^ 2 - L_tail then ((m : ℝ) ^ 6) else ((max L_tail 1 : ℕ) : ℝ) ^ 4

/-- **Unconditional Three-Block CM Carry-Schedule Error Dominance Theorem**:
For every `C_cfg : CanonicalCMShtukaFunctionalConfig`, whenever `W.q ≥ C_cfg.primeThreshold` and
`1 ≤ u` (so `m = W.q^u ≥ W.q ≥ C_cfg.primeThreshold ≥ 3`), with `N_cutoff = 2 * m^2`,
`A_digits = ⌊Real.sqrt (Real.log (m : ℝ))⌋₊`, any tail block length `L_tail ≤ 2 * m^2 - m`, any
taper `cmApertureDelta ≤ I_F ≤ cmApertureDelta + C_cfg.C_taper / (m : ℝ)^3`, carry radius
`0 ≤ R_carry ≤ C_cfg.C_carry`, and cascade error `η_cascade ≤ C_cfg.C_cascade`, the full error sum
of `CMDigitCircuitTowerData` is **strictly less** than
`(1 / 100) * (A_digits : ℝ) * cmApertureDelta * Real.log (W.q : ℝ)`. -/
theorem threeBlock_cmCarry_schedule_automatic_dominance
    (C_cfg : CanonicalCMShtukaFunctionalConfig)
    {q u : ℕ} (hu : 1 ≤ u) (hq_thresh : C_cfg.primeThreshold ≤ q)
    (L_tail : ℕ) (hL_le : L_tail ≤ 2 * (q ^ u) ^ 2 - q ^ u)
    {I_F R_carry η_cascade : ℝ}
    (hIF_low : cmApertureDelta ≤ I_F)
    (hIF_high : I_F ≤ cmApertureDelta + C_cfg.C_taper / ((q ^ u : ℕ) : ℝ) ^ 3)
    (hR_nn : 0 ≤ R_carry) (hR_le : R_carry ≤ C_cfg.C_carry)
    (hcas_le : η_cascade ≤ C_cfg.C_cascade) :
    let m : ℕ := q ^ u
    let N_cutoff : ℕ := 2 * m ^ 2
    let A_digits : ℕ := ⌊Real.sqrt (Real.log (m : ℝ))⌋₊
    (∀ j ∈ Finset.Ico m N_cutoff, 1 ≤ threeBlockCMPrecision m L_tail j) ∧
      ((N_cutoff : ℝ) * (I_F - cmApertureDelta) * Real.log (q : ℝ) +
        2 * Real.log (2 * R_carry + 1) +
        (∑ j ∈ Finset.Ico m N_cutoff,
          (C_cfg.C_digit / threeBlockCMPrecision m L_tail j +
            (C_cfg.C_digit + I_F * Real.log (q : ℝ)) /
              Real.sqrt (threeBlockCMPrecision m L_tail j))) +
        η_cascade <
          (1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta * Real.log (q : ℝ)) := by
  intro m N_cutoff A_digits
  have hq3 : 3 ≤ q := le_trans (le_max_left 3 _) hq_thresh
  have hq_le_m : q ≤ m := Nat.le_self_pow (by omega : u ≠ 0) q
  have hm3 : 3 ≤ m := le_trans hq3 hq_le_m
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) hm3)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1_R
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hexp_lt3 : Real.exp 1 < (3 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hexp_ltq : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le hexp_lt3 (by exact_mod_cast hq3)
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_ltq
    rwa [Real.log_exp] at h1
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
  have hprec_ge1 : ∀ j ∈ Finset.Ico m N_cutoff, 1 ≤ threeBlockCMPrecision m L_tail j := by
    intro j _
    unfold threeBlockCMPrecision
    split_ifs
    · exact one_le_pow₀ hm1_R
    · have hmax1 : (1 : ℝ) ≤ ((max L_tail 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_right L_tail 1)
      exact one_le_pow₀ hmax1
  refine ⟨hprec_ge1, ?_⟩
  -- Bound `cmApertureDelta < 1` so `I_F ≤ 1 + C_taper`
  have hap_gt : (1 / 38 : ℝ) < cmApertureDelta := cmApertureDelta_integral_and_lower_bound.2.1
  have hap_lt1 : cmApertureDelta < 1 := by
    unfold cmApertureDelta
    have h10 : (3 : ℝ) < Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h3_div : (3 : ℝ) / Real.sqrt 10 < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr h10
    have h2_div : 0 < (2 : ℝ) / Real.sqrt 5 := div_pos (by norm_num) h5_pos
    linarith
  have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1_R
  have hIF_le_const : I_F ≤ 1 + C_cfg.C_taper := by
    have h1 : C_cfg.C_taper / (m : ℝ) ^ 3 ≤ C_cfg.C_taper / 1 :=
      div_le_div_of_nonneg_left C_cfg.C_taper_nonneg zero_lt_one hm3_ge1
    linarith [hIF_high, hap_lt1]
  have hIF_nn : 0 ≤ I_F := (le_of_lt (lt_trans (by norm_num) hap_gt)).trans hIF_low
  -- Term 1: `(N_cutoff : ℝ) * (I_F - cmApertureDelta) * log q ≤ 2 * C_taper * log q`
  have hterm1 :
      (N_cutoff : ℝ) * (I_F - cmApertureDelta) * Real.log (q : ℝ) ≤
        (2 * C_cfg.C_taper) * Real.log (q : ℝ) := by
    have hdiff_le : I_F - cmApertureDelta ≤ C_cfg.C_taper / (m : ℝ) ^ 3 := by linarith
    have hN_cast : (N_cutoff : ℝ) = 2 * (m : ℝ) ^ 2 := by
      dsimp [N_cutoff]; push_cast; ring
    rw [hN_cast]
    have hprod_le :
        (2 * (m : ℝ) ^ 2) * (I_F - cmApertureDelta) ≤ 2 * C_cfg.C_taper := by
      calc (2 * (m : ℝ) ^ 2) * (I_F - cmApertureDelta)
          ≤ (2 * (m : ℝ) ^ 2) * (C_cfg.C_taper / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = (2 * C_cfg.C_taper) / (m : ℝ) := by
            field_simp [hm_pos.ne']
        _ ≤ (2 * C_cfg.C_taper) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) C_cfg.C_taper_nonneg)
              zero_lt_one hm1_R
        _ = 2 * C_cfg.C_taper := div_one _
    exact mul_le_mul_of_nonneg_right hprod_le hlogq_pos.le
  -- Term 2: `2 * log (2 * R_carry + 1) ≤ (2 * log (2 * C_carry + 1)) * log q`
  have hlog_carry_nn : 0 ≤ Real.log (2 * C_cfg.C_carry + 1) :=
    Real.log_nonneg (by linarith [C_cfg.C_carry_nonneg])
  have hterm2 :
      2 * Real.log (2 * R_carry + 1) ≤
        (2 * Real.log (2 * C_cfg.C_carry + 1)) * Real.log (q : ℝ) := by
    have h1 : Real.log (2 * R_carry + 1) ≤ Real.log (2 * C_cfg.C_carry + 1) :=
      Real.log_le_log (by linarith [hR_nn]) (by linarith [hR_le])
    calc 2 * Real.log (2 * R_carry + 1)
        ≤ (2 * Real.log (2 * C_cfg.C_carry + 1)) * 1 := by linarith
      _ ≤ (2 * Real.log (2 * C_cfg.C_carry + 1)) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogq_gt1.le (mul_nonneg (by norm_num) hlog_carry_nn)
  -- Term 3: Split `Ico m N_cutoff` into `[m, N_cutoff - L_tail)` and `[N_cutoff - L_tail, N_cutoff)`
  let j₃ : ℕ := N_cutoff - L_tail
  have hm_le_j₃ : m ≤ j₃ := by
    have hm_le_N : m ≤ N_cutoff := by dsimp [N_cutoff]; nlinarith
    have hL_m : L_tail ≤ N_cutoff - m := hL_le
    dsimp [j₃]
    omega
  have hj₃_le_N : j₃ ≤ N_cutoff := Nat.sub_le N_cutoff L_tail
  have hIco_union :
      Finset.Ico m N_cutoff = Finset.Ico m j₃ ∪ Finset.Ico j₃ N_cutoff :=
    (Finset.Ico_union_Ico_eq_Ico hm_le_j₃ hj₃_le_N).symm
  have hIco_disj : Disjoint (Finset.Ico m j₃) (Finset.Ico j₃ N_cutoff) :=
    Finset.Ico_disjoint_Ico_consecutive m j₃ N_cutoff
  let errTerm : ℕ → ℝ := fun j =>
    C_cfg.C_digit / threeBlockCMPrecision m L_tail j +
      (C_cfg.C_digit + I_F * Real.log (q : ℝ)) / Real.sqrt (threeBlockCMPrecision m L_tail j)
  have hnum_upper :
      C_cfg.C_digit + (C_cfg.C_digit + I_F * Real.log (q : ℝ)) ≤
        (2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ) := by
    have h1 : 2 * C_cfg.C_digit ≤ (2 * C_cfg.C_digit) * Real.log (q : ℝ) := by
      calc 2 * C_cfg.C_digit = (2 * C_cfg.C_digit) * 1 := (mul_one _).symm
        _ ≤ (2 * C_cfg.C_digit) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_left hlogq_gt1.le (mul_nonneg (by norm_num) C_cfg.C_digit_nonneg)
    have h2 : I_F * Real.log (q : ℝ) ≤ (1 + C_cfg.C_taper) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right hIF_le_const hlogq_pos.le
    linarith
  have hcoeff_nn : 0 ≤ 2 * C_cfg.C_digit + 1 + C_cfg.C_taper := by
    linarith [C_cfg.C_digit_nonneg, C_cfg.C_taper_nonneg]
  have hnum_rhs_nn : 0 ≤ (2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ) :=
    mul_nonneg hcoeff_nn hlogq_pos.le
  have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hm_pos 3
  have hblock1 :
      (∑ j ∈ Finset.Ico m j₃, errTerm j) ≤
        (2 * (2 * C_cfg.C_digit + 1 + C_cfg.C_taper)) * Real.log (q : ℝ) := by
    have hpt1 : ∀ j ∈ Finset.Ico m j₃,
        errTerm j ≤
          ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / (m : ℝ) ^ 3 := by
      intro j hj
      have hj_lt : j < 2 * m ^ 2 - L_tail := (Finset.mem_Ico.mp hj).2
      have hpr : threeBlockCMPrecision m L_tail j = (m : ℝ) ^ 6 := if_pos hj_lt
      have hsqrt_pr : Real.sqrt ((m : ℝ) ^ 6) = (m : ℝ) ^ 3 := by
        have hsq : (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq hm3_pos.le]
      have hm6_ge_m3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
        have h1 : (m : ℝ) ^ 6 = (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
        rw [h1]
        exact le_mul_of_one_le_right hm3_pos.le hm3_ge1
      dsimp [errTerm]
      rw [hpr, hsqrt_pr]
      have hfirst : C_cfg.C_digit / (m : ℝ) ^ 6 ≤ C_cfg.C_digit / (m : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left C_cfg.C_digit_nonneg hm3_pos hm6_ge_m3
      calc C_cfg.C_digit / (m : ℝ) ^ 6 +
            (C_cfg.C_digit + I_F * Real.log (q : ℝ)) / (m : ℝ) ^ 3
          ≤ C_cfg.C_digit / (m : ℝ) ^ 3 +
              (C_cfg.C_digit + I_F * Real.log (q : ℝ)) / (m : ℝ) ^ 3 := by linarith
        _ = (C_cfg.C_digit + (C_cfg.C_digit + I_F * Real.log (q : ℝ))) / (m : ℝ) ^ 3 :=
            (add_div _ _ _).symm
        _ ≤ ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / (m : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right hnum_upper hm3_pos.le
    have hcard_le : ((Finset.Ico m j₃).card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      rw [Nat.card_Ico]
      have hnat : j₃ - m ≤ 2 * m ^ 2 := le_trans (Nat.sub_le j₃ m) hj₃_le_N
      have hcast : ((j₃ - m : ℕ) : ℝ) ≤ ((2 * m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa using hcast
    calc (∑ j ∈ Finset.Ico m j₃, errTerm j)
        ≤ ∑ _j ∈ Finset.Ico m j₃,
            (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / (m : ℝ) ^ 3) :=
          Finset.sum_le_sum hpt1
      _ = ((Finset.Ico m j₃).card : ℝ) *
            (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / (m : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ) ^ 2) *
            (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg hnum_rhs_nn hm3_pos.le)
      _ = ((2 * (2 * C_cfg.C_digit + 1 + C_cfg.C_taper)) * Real.log (q : ℝ)) / (m : ℝ) := by
          field_simp [hm_pos.ne']
      _ ≤ ((2 * (2 * C_cfg.C_digit + 1 + C_cfg.C_taper)) * Real.log (q : ℝ)) / 1 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) hcoeff_nn) hlogq_pos.le) zero_lt_one hm1_R
      _ = (2 * (2 * C_cfg.C_digit + 1 + C_cfg.C_taper)) * Real.log (q : ℝ) := div_one _
  have hblock2 :
      (∑ j ∈ Finset.Ico j₃ N_cutoff, errTerm j) ≤
        (2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ) := by
    let M_L : ℝ := ((max L_tail 1 : ℕ) : ℝ)
    have hML_ge1 : 1 ≤ M_L := by dsimp [M_L]; exact_mod_cast (le_max_right L_tail 1)
    have hML_pos : 0 < M_L := lt_of_lt_of_le zero_lt_one hML_ge1
    have hML2_pos : 0 < M_L ^ 2 := pow_pos hML_pos 2
    have hML2_ge1 : 1 ≤ M_L ^ 2 := one_le_pow₀ hML_ge1
    have hML4_ge_ML2 : M_L ^ 2 ≤ M_L ^ 4 := by
      have h1 : M_L ^ 4 = M_L ^ 2 * M_L ^ 2 := by ring
      rw [h1]
      exact le_mul_of_one_le_right hML2_pos.le hML2_ge1
    have hpt2 : ∀ j ∈ Finset.Ico j₃ N_cutoff,
        errTerm j ≤
          ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L ^ 2 := by
      intro j hj
      have hj_not_lt : ¬(j < 2 * m ^ 2 - L_tail) := not_lt.mpr (Finset.mem_Ico.mp hj).1
      have hpr : threeBlockCMPrecision m L_tail j = M_L ^ 4 := if_neg hj_not_lt
      have hsqrt_pr : Real.sqrt (M_L ^ 4) = M_L ^ 2 := by
        have hsq : M_L ^ 4 = (M_L ^ 2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq hML2_pos.le]
      dsimp [errTerm]
      rw [hpr, hsqrt_pr]
      have hfirst : C_cfg.C_digit / M_L ^ 4 ≤ C_cfg.C_digit / M_L ^ 2 :=
        div_le_div_of_nonneg_left C_cfg.C_digit_nonneg hML2_pos hML4_ge_ML2
      calc C_cfg.C_digit / M_L ^ 4 +
            (C_cfg.C_digit + I_F * Real.log (q : ℝ)) / M_L ^ 2
          ≤ C_cfg.C_digit / M_L ^ 2 +
              (C_cfg.C_digit + I_F * Real.log (q : ℝ)) / M_L ^ 2 := by linarith
        _ = (C_cfg.C_digit + (C_cfg.C_digit + I_F * Real.log (q : ℝ))) / M_L ^ 2 :=
            (add_div _ _ _).symm
        _ ≤ ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L ^ 2 :=
            div_le_div_of_nonneg_right hnum_upper hML2_pos.le
    have hcard_tail : ((Finset.Ico j₃ N_cutoff).card : ℝ) ≤ M_L := by
      rw [Nat.card_Ico]
      have hsub_le : N_cutoff - j₃ ≤ max L_tail 1 := by
        have h1 : N_cutoff - j₃ ≤ L_tail := by dsimp [j₃]; omega
        exact le_trans h1 (le_max_left L_tail 1)
      dsimp [M_L]
      exact_mod_cast hsub_le
    calc (∑ j ∈ Finset.Ico j₃ N_cutoff, errTerm j)
        ≤ ∑ _j ∈ Finset.Ico j₃ N_cutoff,
            (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L ^ 2) :=
          Finset.sum_le_sum hpt2
      _ = ((Finset.Ico j₃ N_cutoff).card : ℝ) *
            (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M_L * (((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_tail (div_nonneg hnum_rhs_nn hML2_pos.le)
      _ = ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / M_L := by
          field_simp [hML_pos.ne']
      _ ≤ ((2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ)) / 1 :=
          div_le_div_of_nonneg_left hnum_rhs_nn zero_lt_one hML_ge1
      _ = (2 * C_cfg.C_digit + 1 + C_cfg.C_taper) * Real.log (q : ℝ) := div_one _
  have hterm3 :
      (∑ j ∈ Finset.Ico m N_cutoff, errTerm j) ≤
        (6 * C_cfg.C_digit + 3 + 3 * C_cfg.C_taper) * Real.log (q : ℝ) := by
    rw [hIco_union, Finset.sum_union hIco_disj]
    linarith [hblock1, hblock2]
  -- Term 4: `η_cascade ≤ C_cascade * log q`
  have hterm4 : η_cascade ≤ C_cfg.C_cascade * Real.log (q : ℝ) := by
    calc η_cascade ≤ C_cfg.C_cascade * 1 := by linarith [hcas_le]
      _ ≤ C_cfg.C_cascade * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogq_gt1.le C_cfg.C_cascade_nonneg
  have hlhs_le :
      (N_cutoff : ℝ) * (I_F - cmApertureDelta) * Real.log (q : ℝ) +
        2 * Real.log (2 * R_carry + 1) +
        (∑ j ∈ Finset.Ico m N_cutoff, errTerm j) +
        η_cascade ≤ C_cfg.errorBudget * Real.log (q : ℝ) := by
    have hbudget_expand :
        C_cfg.errorBudget * Real.log (q : ℝ) =
          (2 * C_cfg.C_taper) * Real.log (q : ℝ) +
            (2 * Real.log (2 * C_cfg.C_carry + 1)) * Real.log (q : ℝ) +
            (6 * C_cfg.C_digit + 3 + 3 * C_cfg.C_taper) * Real.log (q : ℝ) +
            C_cfg.C_cascade * Real.log (q : ℝ) := by
      unfold CanonicalCMShtukaFunctionalConfig.errorBudget
      ring
    rw [hbudget_expand]
    linarith [hterm1, hterm2, hterm3, hterm4]
  -- Lower bound on `A_digits = ⌊√(log m)⌋₊` from `C_cfg.primeThreshold ≤ q ≤ m`
  have hK_nn : 0 ≤ C_cfg.errorBudget := by
    unfold CanonicalCMShtukaFunctionalConfig.errorBudget
    linarith [C_cfg.C_taper_nonneg, C_cfg.C_digit_nonneg, hlog_carry_nn, C_cfg.C_cascade_nonneg]
  have hexp_le_m :
      Real.exp ((3800 * (C_cfg.errorBudget + 1) + 1) ^ 2) ≤ (m : ℝ) := by
    have hceil_le : ⌈Real.exp ((3800 * (C_cfg.errorBudget + 1) + 1) ^ 2)⌉₊ ≤ m :=
      le_trans (le_trans (le_max_right 3 _) hq_thresh) hq_le_m
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hlogm_ge :
      (3800 * (C_cfg.errorBudget + 1) + 1) ^ 2 ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le_m
    rwa [Real.log_exp] at h1
  have htarget_nn : 0 ≤ 3800 * (C_cfg.errorBudget + 1) + 1 := by positivity
  have hsqrt_ge :
      3800 * (C_cfg.errorBudget + 1) + 1 ≤ Real.sqrt (Real.log (m : ℝ)) := by
    rw [← Real.sqrt_sq htarget_nn]
    exact Real.sqrt_le_sqrt hlogm_ge
  have hA_gt : 3800 * (C_cfg.errorBudget + 1) < (A_digits : ℝ) := by
    have hlt_fl : Real.sqrt (Real.log (m : ℝ)) - 1 < (A_digits : ℝ) := by
      dsimp [A_digits]
      have h1 := Nat.lt_floor_add_one (Real.sqrt (Real.log (m : ℝ)))
      linarith
    linarith
  have hA_pos : (0 : ℝ) < (A_digits : ℝ) := by linarith
  have hgain_coeff :
      C_cfg.errorBudget < (1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta := by
    have h1 : (1 / 100 : ℝ) * (3800 * (C_cfg.errorBudget + 1)) * (1 / 38 : ℝ) <
        (1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta := by
      have ha : (1 / 100 : ℝ) * (3800 * (C_cfg.errorBudget + 1)) <
          (1 / 100 : ℝ) * (A_digits : ℝ) := by linarith
      have hb : ((1 / 100 : ℝ) * (3800 * (C_cfg.errorBudget + 1))) * (1 / 38 : ℝ) <
          ((1 / 100 : ℝ) * (A_digits : ℝ)) * cmApertureDelta :=
        mul_lt_mul'' ha hap_gt (by positivity) (by positivity)
      simpa only [mul_assoc] using hb
    linarith
  have hrhs_gt :
      C_cfg.errorBudget * Real.log (q : ℝ) <
        ((1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta) * Real.log (q : ℝ) :=
    mul_lt_mul_of_pos_right hgain_coeff hlogq_pos
  exact lt_of_le_of_lt hlhs_le (by simpa only [mul_assoc] using hrhs_gt)

/-- **Canonical Four-Law CM-Shtuka Functional Realization on `(W, u)`**:
Requires **only** the four structural inequalities of the characteristic-`0` and `𝔽_q` degree
functionals (`H`, `J`) on the three-block precision schedule `threeBlockCMPrecision (W.q ^ u) L_tail`
(`N_cutoff = 2 * (W.q ^ u)^2`, `A_digits = ⌊√(log (W.q ^ u))⌋₊`)—with **zero** assumed domination
inequality (`aperture_gain_dominates` is discharged automatically for `W.q ≥ C_cfg.primeThreshold`). -/
structure CanonicalCMShtukaFunctionalPair
    (C_cfg : CanonicalCMShtukaFunctionalConfig)
    (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  n_outputs : ℕ
  n_outputs_pos : 1 ≤ n_outputs
  L_tail : ℕ
  L_tail_le : L_tail ≤ 2 * (W.q ^ u) ^ 2 - W.q ^ u
  I_F : ℝ
  I_F_ge_aperture : cmApertureDelta ≤ I_F
  I_F_taper_le : I_F ≤ cmApertureDelta + C_cfg.C_taper / ((W.q ^ u : ℕ) : ℝ) ^ 3
  R_carry : ℝ
  R_carry_nonneg : 0 ≤ R_carry
  R_carry_le : R_carry ≤ C_cfg.C_carry
  η_cascade : ℝ
  η_cascade_le : η_cascade ≤ C_cfg.C_cascade
  P_base : ℝ
  B_share : ℝ
  H_tot : ℝ
  J_tot : ℝ
  H_single : ℕ → ℝ
  J_single : ℕ → ℝ
  B_shift : ℕ → ℝ
  single_level_bound :
    ∀ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2),
      H_single j + B_shift j -
        (n_outputs : ℝ) * (C_cfg.C_digit / threeBlockCMPrecision (W.q ^ u) L_tail j) ≤ J_single j
  carry_box_upper :
    H_tot ≤
      (∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2), H_single j) + P_base + B_share +
        (n_outputs : ℝ) *
          (((2 * (W.q ^ u) ^ 2 : ℕ) : ℝ) * I_F * Real.log (W.q : ℝ) +
            2 * Real.log (2 * R_carry + 1))
  aperture_residue_lower :
    (∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2), J_single j) + P_base + B_share +
      (n_outputs : ℝ) *
        (((2 * (W.q ^ u) ^ 2 : ℕ) : ℝ) * cmApertureDelta * Real.log (W.q : ℝ) +
          (1 / 100 : ℝ) * (⌊Real.sqrt (Real.log ((W.q ^ u : ℕ) : ℝ))⌋₊ : ℝ) *
            cmApertureDelta * Real.log (W.q : ℝ) -
          ∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2),
            ((C_cfg.C_digit + I_F * Real.log (W.q : ℝ)) /
              Real.sqrt (threeBlockCMPrecision (W.q ^ u) L_tail j))) ≤ J_tot
  frobenius_cascade_upper :
    (J_tot - H_tot - ∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2), B_shift j) /
      (n_outputs : ℝ) ≤ η_cascade

/-- **Automatic Construction of `CMDigitCircuitTowerData` from `CanonicalCMShtukaFunctionalPair`**:
For every `W.q ≥ C_cfg.primeThreshold` and `1 ≤ u`, `threeBlock_cmCarry_schedule_automatic_dominance`
automatically discharges `cutoff_gt_mult`, `R_prec_ge_one`, and `aperture_gain_dominates`. -/
def canonicalCMFunctionalPair_constructs_digitCircuitTower
    {C_cfg : CanonicalCMShtukaFunctionalConfig}
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (hu : 1 ≤ u) (hq_thresh : C_cfg.primeThreshold ≤ W.q)
    (P : CanonicalCMShtukaFunctionalPair C_cfg W u) :
    CMDigitCircuitTowerData W u := by
  have hdom :=
    threeBlock_cmCarry_schedule_automatic_dominance C_cfg hu hq_thresh P.L_tail P.L_tail_le
      P.I_F_ge_aperture P.I_F_taper_le P.R_carry_nonneg P.R_carry_le P.η_cascade_le
  have hm_ge3 : 3 ≤ W.q ^ u :=
    le_trans (le_trans (le_max_left 3 _) hq_thresh) (Nat.le_self_pow (by omega : u ≠ 0) W.q)
  have hcut_gt : W.q ^ u < 2 * (W.q ^ u) ^ 2 := by nlinarith
  exact
    { n_outputs := P.n_outputs
      n_outputs_pos := P.n_outputs_pos
      A_digits := ⌊Real.sqrt (Real.log ((W.q ^ u : ℕ) : ℝ))⌋₊
      N_cutoff := 2 * (W.q ^ u) ^ 2
      cutoff_gt_mult := hcut_gt
      I_F := P.I_F
      I_F_ge_aperture := P.I_F_ge_aperture
      R_carry := P.R_carry
      R_carry_nonneg := P.R_carry_nonneg
      R_prec := threeBlockCMPrecision (W.q ^ u) P.L_tail
      R_prec_ge_one := hdom.1
      C_digit_err := C_cfg.C_digit
      C_digit_err_nonneg := C_cfg.C_digit_nonneg
      P_base := P.P_base
      B_share := P.B_share
      H_tot := P.H_tot
      J_tot := P.J_tot
      H_single := P.H_single
      J_single := P.J_single
      B_shift := P.B_shift
      η_cascade := P.η_cascade
      single_level_bound := P.single_level_bound
      carry_box_upper := P.carry_box_upper
      aperture_residue_lower := P.aperture_residue_lower
      frobenius_cascade_upper := P.frobenius_cascade_upper
      aperture_gain_dominates := hdom.2 }

/-- **End-to-End Canonical Four-Law CM-Shtuka Reducer for Coupled `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`**:
With Input 1 (`not_RH_forces_asymptotic_splitPrime_cmShell_family`) and three-block carry dominance
(`threeBlock_cmCarry_schedule_automatic_dominance`) both unconditionally discharged, coupled
`ζ`-RH ∧ `β`-GRH follows immediately from realizing `CanonicalCMShtukaFunctionalPair` at large
split CM prime norm and prime-excess surplus `R₀ ≤ (W.q ^ u : ℝ) * W.margin`. -/
theorem single_hypothesis_canonicalCMFunctional_implies_RH_and_betaGRH
    (h_realize :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (C_cfg : CanonicalCMShtukaFunctionalConfig) (q₁ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₁ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CanonicalCMShtukaFunctionalPair C_cfg W u)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  refine single_hypothesis_cmDigitCircuit_implies_RH_and_betaGRH fun {ε} hε_pos hε_lt => ?_
  rcases h_realize hε_pos hε_lt with ⟨C_cfg, q₁, R₀, hpair⟩
  refine ⟨max q₁ C_cfg.primeThreshold, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hpair W u hu (le_trans (le_max_left _ _) hq) hscale hlt_p hsurp with ⟨P⟩
  exact ⟨canonicalCMFunctionalPair_constructs_digitCircuitTower hu
    (le_trans (le_max_right _ _) hq) P⟩

/-- **End-to-End Canonical Four-Law CM-Shtuka Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**. -/
theorem single_hypothesis_canonicalCMFunctional_implies_standalone_betaGRH
    (h_realize :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (C_cfg : CanonicalCMShtukaFunctionalConfig) (q₁ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₁ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CanonicalCMShtukaFunctionalPair C_cfg W u)) :
    IntrinsicBetaCompletedRH := by
  refine single_hypothesis_cmDigitCircuit_implies_standalone_betaGRH fun {ε} hε_pos hε_lt => ?_
  rcases h_realize hε_pos hε_lt with ⟨C_cfg, q₁, R₀, hpair⟩
  refine ⟨max q₁ C_cfg.primeThreshold, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hpair W u hu (le_trans (le_max_left _ _) hq) hscale hlt_p hsurp with ⟨P⟩
  exact ⟨canonicalCMFunctionalPair_constructs_digitCircuitTower hu
    (le_trans (le_max_right _ _) hq) P⟩

/-- **End-to-End Canonical Four-Law CM-Shtuka Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem single_hypothesis_canonicalCMFunctional_implies_standalone_zetaRH
    (h_realize :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (C_cfg : CanonicalCMShtukaFunctionalConfig) (q₁ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₁ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CanonicalCMShtukaFunctionalPair C_cfg W u)) :
    RiemannHypothesis := by
  refine single_hypothesis_cmDigitCircuit_implies_standalone_zetaRH fun {ε} hε_pos hε_lt => ?_
  rcases h_realize hε_pos hε_lt with ⟨C_cfg, q₁, R₀, hpair⟩
  refine ⟨max q₁ C_cfg.primeThreshold, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hpair W u hu (le_trans (le_max_left _ _) hq) hscale hlt_p hsurp with ⟨P⟩
  exact ⟨canonicalCMFunctionalPair_constructs_digitCircuitTower hu
    (le_trans (le_max_right _ _) hq) P⟩

end
end F1.ThetaLinkModel
