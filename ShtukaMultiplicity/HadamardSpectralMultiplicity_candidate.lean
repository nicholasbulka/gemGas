import ShtukaMultiplicity.ArtinHasseBellTelescopingChain_candidate
import ShtukaMultiplicity.ShtukaLocalToGlobalEndgame_candidate

/-!
# Loewner Spectral-Hadamard Isometries, Lemniscatic `F₄^{\otimes L}` Base-`4` Multiplicity, Paley–Jacobsthal Conference Matrices, & the Weil Explicit-Formula Positivity Bridge

> **STATUS: ACTIVE FRONTIER (Loewner PSD Partial-Hadamard Spectral Steps, `F₄^{\otimes L}` Base-`4` Balanced-Degree Multiplicity, Paley–Jacobsthal `C_{q+1}` Orthogonality, & Weil Explicit-Formula Positivity Symbiosis — Zero Tensor Vocabulary)**

Building on `ShtukaLocalToGlobalEndgame_candidate` and `ArtinHasseBellTelescopingChain_candidate`,
this active-frontier module establishes five interlocking results advancing the Track I GRH
multiplicity endgame and clarifying its exact relationship to Weil explicit-formula Hermitian
positivity / Hilbert–Pólya spectral frequencies:

1. **Loewner PSD Spectral-Dominance Gram Bounds & Compressing Rectangular Partial-Hadamard Theorem
   (Section 1)**:
   - Formalizes `IsLoewnerSpectralBounded g Λ` (`(Λ : ℂ) • 1_L = g_ℂᵀ (g_ℂᵀ)ᴴ + D Dᴴ`, `0 < Λ`)
     and proves `loewnerSpectralBounded_gram_and_arakelov_le`:
     `-euclideanArakelovDegree (M * gᵀ) ≤ -euclideanArakelovDegree M + (r / 2) * Real.log Λ`.
   - Proves strict subsumption of `ℓ¹-ℓ^∞` Schur bounds (`loewnerSpectralBounded_of_schur_l1`),
     exact zero-slack isometric expansion for column-orthogonal blocks `gᴴ * g = d • 1_L`
     (`loewnerSpectralBounded_of_partialHadamard_colOrthogonal`), and the **Compressing Rectangular
     Partial-Hadamard Theorem** (`loewnerSpectralBounded_of_partialHadamard_rowOrthogonal`):
     whenever `g : Matrix (Fin L') (Fin L) ℤ[i]` (`L' ≤ L`) satisfies `g * gᴴ = d • 1_{L'}`,
     the projection identity `(d I_L - gᵀ conj(g))² = d (d I_L - gᵀ conj(g))` yields an explicit
     algebraic sum-of-squares defect `D Dᴴ` certifying `IsLoewnerSpectralBounded g d` (beating the
     dense Schur cost `(1 / 2) log (L' * L)` down to `(1 / 2) log d`).

2. **Native `ℤ[i]` Hadamard Hierarchy (`H₂`, Walsh `W₄`, Lemniscatic Cyclic-`4` Fourier `F₄`,
   Row-Slices, Kronecker Towers `F₄^{\otimes L}`) & Universal Paley–Jacobsthal Conference Matrices
   `C_{q+1}` at Every Split CM Prime `q ≡ 1 (mod 4)` (Section 2)**:
   - Formalizes `cmHadamard2`, `cmWalshHadamard4`, and `cmLemniscateFourier4` over `ℤ[i]` with
     entries exclusively in Buium's constant units `μ₄ = {±1, ±i}` (`cmHadamard2_W4_F4_exact_orthogonality`),
     injective rectangular row-slice closure with strict Schur gain
     (`partialHadamardRowSlice_rowOrthogonal_and_strict_schur_gain`), and Kronecker block-product
     closure (`gaussianMatrixKronecker_rowOrthogonal`, `cmLemniscateFourierTower`).
   - Constructs the `(q + 1) × (q + 1)` **Paley–Jacobsthal Conference Matrix**
     `paleyConferenceMatrix hq` (`entries ∈ {-1, 0, 1} ⊂ ℤ`, zero cyclotomic field extension) and
     proves **universally for every prime `q ≡ 1 (mod 4)`**
     (`paleyConferenceMatrix_symmetric_orthogonal_and_modQ_nilpotent`):
     `C_{q+1}ᵀ = C_{q+1}`, **`C_{q+1} * C_{q+1}ᵀ = q • 1_{q+1}`**,
     `IsLoewnerSpectralBounded (paleyConferenceGaussian hq) q`, and **`(C_{q+1} mod q)² = 0`**
     (`2`-step nilpotency over `𝔽_q`).

3. **`F₄^{\otimes L}` Base-`4` Exponent Kronecker Isolation, Prime-Uniform `m`-Fold Multiplicity,
   & Worked `3 × 4` Partial-Hadamard Benchmark (Section 3)**:
   - Proves exact `μ₄` cyclic-`4` orthogonality (`cmMu4_orthogonality`) and `m = 1 → m = 2`
     balanced Fermat–Legendre `p²` isolation (`lemniscateFourier4_balanced_fermat_pSq_dvd`,
     contrasted with the unfiltered `p = 7, (y₁, y₂) = (2, 3)` failure).
   - Proves **`lemniscateFourierTower_base4_delta`**: twisting base-`4` power digits solely by
     `μ₄ = {±1, ±i} ⊂ ℤ[i]` (zero `4^L`-th roots of unity!) turns `F₄^{\otimes L}` into an exact
     Kronecker delta `(4 : ℤ[i])^L · δ_{j, r}` across all `0 ≤ r, j < 4^L`, isolating prime-uniform
     `m`-fold Artin–Hasse Bell products with exact valuation `≥ m * u * (W.q - 1)` across every
     shell prime `ℓ ∈ W.primes` simultaneously (`lemniscateFourierTower_primeUniform_bell_mFold_multiplicity`).
   - Verifies a concrete `3 × 4` compressing partial-Hadamard `F₄` benchmark
     (`concrete_partialHadamard_F4_compress_benchmark`).

4. **Spectral-Hadamard Raw Shtuka Chain Endgame Reducers (`CMSpectralHadamardChainWitness`,
   Section 4)**:
   - Upgrades `rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound` and
     `CMRawLocalDetectorChainWitness` from `ℓ¹-ℓ^∞` Schur costs `(1 / 2) log (R_max t * C_max t)`
     to Loewner spectral costs `(1 / 2) log (Λ_max t)`, proving zero-loss embedding from
     `CMRawLocalDetectorChainWitness` and polylog-loss reducers for standalone `β`-GRH, standalone
     `ζ`-RH, and coupled `ζ_ℚ(i)`-GRH.

5. **Weil Explicit-Formula Hermitian Positivity & Hilbert–Pólya Symbiosis Bridge (Section 5)**:
   - Proves `criticalLine_iff_weilExplicitZeroPairing_hermitian_psd`: a complex point `ρ` lies on
     `Re ρ = 1 / 2` iff its Hilbert–Pólya frequency `-i (ρ - 1 / 2)` is real iff the discrete Weil
     explicit-formula pairing `weilExplicitZeroPairing ρ c t` is Hermitian positive-semidefinite
     for all finite Dirac packets `(c, t)`.
   - Proves `weilExplicitPositivity_and_hilbertPolya_symbiosis_bridge`: establishes exact logical
     equivalence `WeilExplicitZetaPositivity ↔ RiemannHypothesis` and
     `WeilExplicitBetaPositivity ↔ IntrinsicBetaCompletedRH`, and proves that the Spectral-Hadamard
     shtuka multiplicity route discharges both GRH and Weil explicit-formula Hermitian positivity /
     real Hilbert–Pólya frequencies **without** assuming any prior spectral zero-capture operator.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Loewner PSD Spectral-Dominance Gram Bounds & Rectangular Partial-Hadamard Compression -/

private lemma toComplex_star_eq (z : GaussianInt) :
    GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := by
  rw [Complex.star_def]
  apply Complex.ext
  · rw [Complex.conj_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_re]
    rfl
  · rw [Complex.conj_im, ← GaussianInt.intCast_im, ← GaussianInt.intCast_im]
    change ((-z.im : ℤ) : ℝ) = -((z.im : ℤ) : ℝ)
    push_cast
    ring

private lemma map_toComplex_conjTranspose_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) GaussianInt) :
    A.conjTranspose.map GaussianInt.toComplex =
      (A.map GaussianInt.toComplex).conjTranspose :=
  Matrix.ext fun i j => toComplex_star_eq (A j i)

private lemma map_toComplex_natSmul_one {n : ℕ} (d : ℕ) :
    ((d : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt)).map GaussianInt.toComplex =
      (d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **Loewner PSD Spectral-Dominance Step Bound**:
A rectangular Gaussian-integer correspondence `g : Matrix (Fin L') (Fin L) GaussianInt` has
Loewner spectral bound `Λ > 0` if `(Λ : ℂ) • 1_L - g_ℂᵀ * (g_ℂᵀ)ᴴ = D * Dᴴ` for some finite complex
defect matrix `D : Matrix (Fin L) (Fin N_D) ℂ` (equivalently `g_ℂᵀ * conj(g_ℂ) ≼ Λ I_L`). -/
def IsLoewnerSpectralBounded {L L' : ℕ}
    (g : Matrix (Fin L') (Fin L) GaussianInt) (Λ : ℝ) : Prop :=
  0 < Λ ∧
    ∃ (N_D : ℕ) (D : Matrix (Fin L) (Fin N_D) ℂ),
      (Λ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) =
        (g.map GaussianInt.toComplex).transpose *
          (g.map GaussianInt.toComplex).transpose.conjTranspose +
        D * D.conjTranspose

/-- **Subsumption of Schur `ℓ¹-ℓ^∞` Step Bounds**:
Every correspondence `g` with column `ℓ¹`-norm `≤ R_max` and row `ℓ¹`-norm `≤ C_max`
(`0 < R_max`, `0 < C_max`) satisfies `IsLoewnerSpectralBounded g (R_max * C_max)`. -/
theorem loewnerSpectralBounded_of_schur_l1 {L L' : ℕ}
    (g : Matrix (Fin L') (Fin L) GaussianInt) {R_max C_max : ℝ}
    (hR : 0 < R_max) (hC : 0 < C_max)
    (hcol : ∀ i : Fin L, (∑ j : Fin L', ‖GaussianInt.toComplex (g j i)‖) ≤ R_max)
    (hrow : ∀ j : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (g j i)‖) ≤ C_max) :
    IsLoewnerSpectralBounded g (R_max * C_max) := by
  refine ⟨mul_pos hR hC, ?_⟩
  exact (complex_gram_schur_operator_det_le (g.map GaussianInt.toComplex) hR.le hC.le hcol hrow).1

/-- **Loewner Spectral-Dominance Gram Determinant & Euclidean Arakelov Degree Inequality**:
Whenever `IsLoewnerSpectralBounded g Λ`, every `M : Matrix (Fin r) (Fin L) GaussianInt` satisfies
`(((M * gᵀ)_ℂ * (M * gᵀ)_ℂᴴ).det).re ≤ Λ ^ r * ((M_ℂ * M_ℂᴴ).det).re`, and whenever both `M` and
`M * gᵀ` are nonsingular over `ℂ`,
`-euclideanArakelovDegree (M * gᵀ) ≤ -euclideanArakelovDegree M + (r / 2) * Real.log Λ`. -/
theorem loewnerSpectralBounded_gram_and_arakelov_le {L L' : ℕ}
    {g : Matrix (Fin L') (Fin L) GaussianInt} {Λ : ℝ}
    (hspec : IsLoewnerSpectralBounded g Λ) :
    (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
      (((((M * g.transpose).map GaussianInt.toComplex) *
        ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) ≤
      Λ ^ r * ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re)) ∧
    (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < (((((M * g.transpose).map GaussianInt.toComplex) *
        ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) →
      -euclideanArakelovDegree (M * g.transpose) ≤
        -euclideanArakelovDegree M + ((r : ℝ) / 2) * Real.log Λ) := by
  rcases hspec with ⟨hΛ_pos, N_D, D, hΛ_eq⟩
  let G_C : Matrix (Fin L') (Fin L) ℂ := g.map GaussianInt.toComplex
  have hdet_bound :
      ∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) ≤
        Λ ^ r * ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) := by
    intro r M
    let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
    have hmap_mul : (M * g.transpose).map GaussianInt.toComplex = M_C * G_C.transpose := by
      dsimp [M_C, G_C]
      rw [Matrix.map_mul]
      rfl
    let Mg : Matrix (Fin r) (Fin L') ℂ := M_C * G_C.transpose
    let MD : Matrix (Fin r) (Fin N_D) ℂ := M_C * D
    have hinner :
        G_C.transpose * G_C.transpose.conjTranspose + D * D.conjTranspose =
          (Λ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := hΛ_eq.symm
    have hsum :
        Mg * Mg.conjTranspose + MD * MD.conjTranspose =
          (Λ : ℂ) • (M_C * M_C.conjTranspose) := by
      calc Mg * Mg.conjTranspose + MD * MD.conjTranspose
          = M_C * (G_C.transpose * G_C.transpose.conjTranspose) * M_C.conjTranspose +
              M_C * (D * D.conjTranspose) * M_C.conjTranspose := by
              dsimp [Mg, MD]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = M_C * (G_C.transpose * G_C.transpose.conjTranspose + D * D.conjTranspose) *
              M_C.conjTranspose := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = M_C * ((Λ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * M_C.conjTranspose := by
              rw [hinner]
        _ = (Λ : ℂ) • (M_C * M_C.conjTranspose) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hmono := (complex_gram_add_psd_det_ge Mg MD).2
    rw [hsum, Matrix.det_smul, Fintype.card_fin] at hmono
    have hpow : (Λ : ℂ) ^ r = ((Λ ^ r : ℝ) : ℂ) := (Complex.ofReal_pow Λ r).symm
    rw [hpow] at hmono
    have hre :
        ((((Λ ^ r : ℝ) : ℂ) * (M_C * M_C.conjTranspose).det)).re =
          Λ ^ r * ((M_C * M_C.conjTranspose).det).re := by
      let z := (M_C * M_C.conjTranspose).det
      change (((Λ ^ r : ℝ) : ℂ) * z).re = (Λ ^ r) * z.re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre] at hmono
    rwa [hmap_mul]
  refine ⟨hdet_bound, ?_⟩
  intro r M hposM hposMg
  have hle := hdet_bound M
  have hlog := Real.log_le_log hposMg hle
  rw [Real.log_mul (pow_pos hΛ_pos r).ne' hposM.ne', Real.log_pow] at hlog
  unfold euclideanArakelovDegree
  linarith

/-- **Compressing Rectangular Partial-Hadamard Spectral Theorem (`g * gᴴ = d • 1_{L'}`)**:
For **any** rectangular matrix `g : Matrix (Fin L') (Fin L) GaussianInt` (including compressing
row-slices `L' < L` as well as square Hadamard matrices `L' = L`) satisfying
`g * g.conjTranspose = (d : GaussianInt) • 1` (`1 ≤ d`), the Hermitian operator
`K = g_ℂᵀ * (g_ℂᵀ)ᴴ` satisfies `K² = d • K`, giving the explicit algebraic sum-of-squares defect
`D = (1 / √d) • (d • 1_L - K)` with `(d : ℂ) • 1_L = K + D * Dᴴ`.
Consequently `IsLoewnerSpectralBounded g (d : ℝ)` holds unconditionally! -/
theorem loewnerSpectralBounded_of_partialHadamard_rowOrthogonal {L L' : ℕ}
    (g : Matrix (Fin L') (Fin L) GaussianInt) {d : ℕ} (hd : 1 ≤ d)
    (horth : g * g.conjTranspose = (d : GaussianInt) • (1 : Matrix (Fin L') (Fin L') GaussianInt)) :
    IsLoewnerSpectralBounded g (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  refine ⟨hd_pos, L, ?_⟩
  let G : Matrix (Fin L') (Fin L) ℂ := g.map GaussianInt.toComplex
  have hGG : G * G.conjTranspose = (d : ℂ) • (1 : Matrix (Fin L') (Fin L') ℂ) := by
    have hmap := congrArg (fun X => X.map GaussianInt.toComplex) horth
    dsimp only at hmap
    rw [Matrix.map_mul, map_toComplex_conjTranspose_eq, map_toComplex_natSmul_one] at hmap
    exact hmap
  have hGtG :
      G.transpose.conjTranspose * G.transpose =
        (d : ℂ) • (1 : Matrix (Fin L') (Fin L') ℂ) := by
    have h1 := congrArg (fun X => X.transpose.conjTranspose) hGG
    dsimp only at h1
    have h2 : (G * G.conjTranspose).transpose.conjTranspose =
        G.transpose.conjTranspose * G.transpose := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    have h3 : (((d : ℂ) • (1 : Matrix (Fin L') (Fin L') ℂ)).transpose).conjTranspose =
        (d : ℂ) • (1 : Matrix (Fin L') (Fin L') ℂ) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h2, h3] at h1
    exact h1
  let K : Matrix (Fin L) (Fin L) ℂ := G.transpose * G.transpose.conjTranspose
  have hK_herm : K.conjTranspose = K := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hK_sq : K * K = (d : ℂ) • K := by
    dsimp [K]
    calc (G.transpose * G.transpose.conjTranspose) * (G.transpose * G.transpose.conjTranspose)
        = G.transpose * (G.transpose.conjTranspose * G.transpose) *
            G.transpose.conjTranspose := by
            simp only [Matrix.mul_assoc]
      _ = G.transpose * ((d : ℂ) • (1 : Matrix (Fin L') (Fin L') ℂ)) *
            G.transpose.conjTranspose := by
            rw [hGtG]
      _ = (d : ℂ) • (G.transpose * G.transpose.conjTranspose) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  let S : Matrix (Fin L) (Fin L) ℂ := (d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - K
  have hS_herm : S.conjTranspose = S := by
    dsimp [S]
    rw [Matrix.conjTranspose_sub, hK_herm]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  have hS_sq : S * S = (d : ℂ) • S := by
    dsimp [S]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hK_sq]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let c : ℂ := ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)
  let D : Matrix (Fin L) (Fin L) ℂ := c • S
  refine ⟨D, ?_⟩
  have hc_star : star c = c := by
    rw [Complex.star_def]
    exact Complex.conj_ofReal _
  have hc_sq_d : (c * c) * (d : ℂ) = 1 := by
    dsimp [c]
    have hcast : ((d : ℝ) : ℂ) = (d : ℂ) := Complex.ofReal_natCast d
    rw [← hcast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hreal : (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) * (d : ℝ) = 1 := by
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      have hne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hne]
      linarith
    rw [hreal, Complex.ofReal_one]
  have hDD : D * D.conjTranspose = S := by
    dsimp [D]
    rw [Matrix.conjTranspose_smul, hc_star, hS_herm, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hS_sq, smul_smul, hc_sq_d, one_smul]
  rw [hDD]
  dsimp [S, K, G]
  abel

/-- **Expanding / Square Partial-Hadamard Exact Isometric Theorem (`gᴴ * g = d • 1_L`)**:
Whenever `g.conjTranspose * g = (d : GaussianInt) • 1` (`1 ≤ d`), `IsLoewnerSpectralBounded g d`
holds with zero defect (`D = 0`), and every nonsingular `M : Matrix (Fin r) (Fin L) GaussianInt`
satisfies **exact zero-slack isometric scaling**:
`euclideanArakelovDegree (M * gᵀ) = euclideanArakelovDegree M - (r / 2) * Real.log d`. -/
theorem loewnerSpectralBounded_of_partialHadamard_colOrthogonal {L L' : ℕ}
    (g : Matrix (Fin L') (Fin L) GaussianInt) {d : ℕ} (hd : 1 ≤ d)
    (horth : g.conjTranspose * g = (d : GaussianInt) • (1 : Matrix (Fin L) (Fin L) GaussianInt)) :
    IsLoewnerSpectralBounded g (d : ℝ) ∧
      (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        0 < ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) →
        0 < (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) ∧
        euclideanArakelovDegree (M * g.transpose) =
          euclideanArakelovDegree M - ((r : ℝ) / 2) * Real.log (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  let G : Matrix (Fin L') (Fin L) ℂ := g.map GaussianInt.toComplex
  have hGt :
      G.transpose * G.transpose.conjTranspose =
        (d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    have hmap := congrArg (fun X => (X.map GaussianInt.toComplex).transpose) horth
    dsimp only at hmap
    rw [Matrix.map_mul, map_toComplex_conjTranspose_eq, map_toComplex_natSmul_one] at hmap
    have h1 : (G.conjTranspose * G).transpose = G.transpose * G.transpose.conjTranspose := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    have h2 : ((d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).transpose =
        (d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    rw [h1, h2] at hmap
    exact hmap
  have hspec : IsLoewnerSpectralBounded g (d : ℝ) := by
    refine ⟨hd_pos, 0, 0, ?_⟩
    have h0 : (0 : Matrix (Fin L) (Fin 0) ℂ) * (0 : Matrix (Fin L) (Fin 0) ℂ).conjTranspose = 0 := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply]
    rw [h0, add_zero]
    exact hGt.symm
  refine ⟨hspec, ?_⟩
  intro r M hposM
  let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
  have hmap_mul : (M * g.transpose).map GaussianInt.toComplex = M_C * G.transpose := by
    dsimp [M_C, G]
    rw [Matrix.map_mul]
    rfl
  have hgram :
      (M_C * G.transpose) * (M_C * G.transpose).conjTranspose =
        (d : ℂ) • (M_C * M_C.conjTranspose) := by
    calc (M_C * G.transpose) * (M_C * G.transpose).conjTranspose
        = M_C * (G.transpose * G.transpose.conjTranspose) * M_C.conjTranspose := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M_C * ((d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * M_C.conjTranspose := by
            rw [hGt]
      _ = (d : ℂ) • (M_C * M_C.conjTranspose) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hdet_re :
      ((((M_C * G.transpose) * (M_C * G.transpose).conjTranspose).det).re) =
        ((d : ℝ) ^ r) * ((M_C * M_C.conjTranspose).det).re := by
    rw [hgram, Matrix.det_smul, Fintype.card_fin]
    have hpow : (d : ℂ) ^ r = (((d : ℝ) ^ r : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hpow]
    let z := (M_C * M_C.conjTranspose).det
    change ((((d : ℝ) ^ r : ℝ) : ℂ) * z).re = ((d : ℝ) ^ r) * z.re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hposMg :
      0 < (((((M * g.transpose).map GaussianInt.toComplex) *
        ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) := by
    rw [hmap_mul, hdet_re]
    exact mul_pos (pow_pos hd_pos r) hposM
  refine ⟨hposMg, ?_⟩
  unfold euclideanArakelovDegree
  rw [hmap_mul, hdet_re, Real.log_mul (pow_pos hd_pos r).ne' hposM.ne', Real.log_pow]
  ring

/-! ## Section 2. Native `ℤ[i]` Hadamard Hierarchy & Paley–Jacobsthal Conference Matrices `C_{q+1}` -/

/-- **`2 × 2` Sylvester–Hurwitz Hadamard Gate** (`H₂ H₂ᴴ = 2 I₂`, decoupling `ζ ± β`). -/
def cmHadamard2 : Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![![1, 1], ![1, -1]]

/-- **`4 × 4` Kronecker Walsh–Hadamard Gate** (`W₄ = H₂ ⊗ H₂`, `W₄ W₄ᴴ = 4 I₄`, `(ℤ/2)²` parity). -/
def cmWalshHadamard4 : Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![![1, 1, 1, 1],
    ![1, -1, 1, -1],
    ![1, 1, -1, -1],
    ![1, -1, -1, 1]]

/-- **`4 × 4` Lemniscatic Cyclic-`4` Fourier Hadamard Gate** (`F₄ = (i^(a b))_{0 ≤ a, b < 4}`,
`F₄ F₄ᴴ = 4 I₄`, entries exclusively in Buium's constant units `μ₄ = {1, -1, i, -i} ⊂ ℤ[i]`). -/
def cmLemniscateFourier4 : Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![![1, 1, 1, 1],
    ![1, ⟨0, 1⟩, -1, ⟨0, -1⟩],
    ![1, -1, 1, -1],
    ![1, ⟨0, -1⟩, -1, ⟨0, 1⟩]]

/-- **Exact Orthogonality & Unit-Norm Entries of `H₂`, `W₄`, and Lemniscatic `F₄`**:
`H₂`, `W₄`, and `F₄` are two-sided orthogonal at scales `2`, `4`, `4` over `ℤ[i]`, every entry has
unit Gaussian norm `1`, and `W₄ ≠ F₄` (two non-equal `4 × 4` unit-entry Hadamard gates over `ℤ[i]`). -/
theorem cmHadamard2_W4_F4_exact_orthogonality :
    (cmHadamard2 * cmHadamard2.conjTranspose = (2 : GaussianInt) • 1 ∧
      cmHadamard2.conjTranspose * cmHadamard2 = (2 : GaussianInt) • 1) ∧
    (cmWalshHadamard4 * cmWalshHadamard4.conjTranspose = (4 : GaussianInt) • 1 ∧
      cmWalshHadamard4.conjTranspose * cmWalshHadamard4 = (4 : GaussianInt) • 1) ∧
    (cmLemniscateFourier4 * cmLemniscateFourier4.conjTranspose = (4 : GaussianInt) • 1 ∧
      cmLemniscateFourier4.conjTranspose * cmLemniscateFourier4 = (4 : GaussianInt) • 1) ∧
    cmWalshHadamard4 ≠ cmLemniscateFourier4 ∧
    (∀ a b : Fin 4, Zsqrtd.norm (cmLemniscateFourier4 a b) = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
  · intro h
    have h11 := congrArg (fun M => (M 1 1).im) h
    dsimp [cmWalshHadamard4, cmLemniscateFourier4] at h11
    omega
  · intro a b; fin_cases a <;> fin_cases b <;> decide

/-- **Rectangular Partial-Hadamard Row-Slice** (`k × L` submatrix selected by `sel : Fin k → Fin L'`). -/
def partialHadamardRowSlice {k L' L : ℕ}
    (sel : Fin k → Fin L') (G : Matrix (Fin L') (Fin L) GaussianInt) :
    Matrix (Fin k) (Fin L) GaussianInt :=
  Matrix.of fun a b => G (sel a) b

/-- **Injective Partial-Hadamard Row-Slice Closure & Strict Improvement over Schur `ℓ¹-ℓ^∞`**:
If `sel : Fin k → Fin L'` is injective and `G * Gᴴ = d • 1_{L'}` (`1 ≤ d`), then:
1. `G_sel = partialHadamardRowSlice sel G` satisfies `G_sel * G_selᴴ = d • 1_k` and
   `IsLoewnerSpectralBounded G_sel d`;
2. Whenever `2 ≤ k`, `d ≤ L`, and every entry of `G` has unit Gaussian norm `1`, the exact Schur
   `ℓ¹-ℓ^∞` log-cost `(1 / 2) log (k * L)` is **strictly larger** than the Partial-Hadamard
   spectral log-cost `(1 / 2) log d` (saving at least `(1 / 2) log 2 > 0` per step). -/
theorem partialHadamardRowSlice_rowOrthogonal_and_strict_schur_gain
    {k L' L d : ℕ} (hd : 1 ≤ d) (sel : Fin k → Fin L') (hsel : Function.Injective sel)
    (G : Matrix (Fin L') (Fin L) GaussianInt)
    (horth : G * G.conjTranspose = (d : GaussianInt) • (1 : Matrix (Fin L') (Fin L') GaussianInt)) :
    let G_sel := partialHadamardRowSlice sel G
    G_sel * G_sel.conjTranspose = (d : GaussianInt) • (1 : Matrix (Fin k) (Fin k) GaussianInt) ∧
      IsLoewnerSpectralBounded G_sel (d : ℝ) ∧
      (2 ≤ k → d ≤ L →
        (1 / 2 : ℝ) * Real.log (d : ℝ) < (1 / 2 : ℝ) * Real.log ((k : ℝ) * (L : ℝ))) := by
  intro G_sel
  have hrow_orth :
      G_sel * G_sel.conjTranspose = (d : GaussianInt) • (1 : Matrix (Fin k) (Fin k) GaussianInt) := by
    refine Matrix.ext fun a₁ a₂ => ?_
    have hentry := congrArg (fun M => M (sel a₁) (sel a₂)) horth
    simp only [G_sel, partialHadamardRowSlice, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] at hentry ⊢
    rw [hentry]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · have hne : sel a₁ ≠ sel a₂ := fun h => ha (hsel h)
      simp [ha, hne]
  refine ⟨hrow_orth, loewnerSpectralBounded_of_partialHadamard_rowOrthogonal G_sel hd hrow_orth, ?_⟩
  intro hk2 hdL
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hlt : (d : ℝ) < (k : ℝ) * (L : ℝ) := by
    have hk_R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hdL_R : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdL
    nlinarith
  have hlog_lt := Real.log_lt_log hd_pos hlt
  linarith

/-- **Kronecker Block-Product of Gaussian-Integer Matrices** (`(m₁ * m₂) × (n₁ * n₂)`). -/
def gaussianMatrixKronecker {m₁ n₁ m₂ n₂ : ℕ}
    (G₁ : Matrix (Fin m₁) (Fin n₁) GaussianInt)
    (G₂ : Matrix (Fin m₂) (Fin n₂) GaussianInt) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) GaussianInt :=
  Matrix.of fun i j =>
    G₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      G₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- **Kronecker Nesting Closure of Partial-Hadamard Row-Orthogonality**:
If `G₁ * G₁ᴴ = d₁ • 1` (`1 ≤ d₁`) and `G₂ * G₂ᴴ = d₂ • 1` (`1 ≤ d₂`), then
`(G₁ ⊗ G₂) * (G₁ ⊗ G₂)ᴴ = (d₁ * d₂) • 1` and `IsLoewnerSpectralBounded (G₁ ⊗ G₂) (d₁ * d₂)`. -/
theorem gaussianMatrixKronecker_rowOrthogonal {m₁ n₁ m₂ n₂ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (G₁ : Matrix (Fin m₁) (Fin n₁) GaussianInt)
    (G₂ : Matrix (Fin m₂) (Fin n₂) GaussianInt)
    (h₁ : G₁ * G₁.conjTranspose = (d₁ : GaussianInt) • (1 : Matrix (Fin m₁) (Fin m₁) GaussianInt))
    (h₂ : G₂ * G₂.conjTranspose = (d₂ : GaussianInt) • (1 : Matrix (Fin m₂) (Fin m₂) GaussianInt)) :
    let GK := gaussianMatrixKronecker G₁ G₂
    GK * GK.conjTranspose =
        ((d₁ * d₂ : ℕ) : GaussianInt) • (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) GaussianInt) ∧
      IsLoewnerSpectralBounded GK ((d₁ * d₂ : ℕ) : ℝ) := by
  intro GK
  have horth :
      GK * GK.conjTranspose =
        ((d₁ * d₂ : ℕ) : GaussianInt) • (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) GaussianInt) := by
    refine Matrix.ext fun i i' => ?_
    let p := finProdFinEquiv.symm i
    let p' := finProdFinEquiv.symm i'
    have hsum_equiv :
        (∑ j : Fin (n₁ * n₂), GK i j * star (GK i' j)) =
          ∑ q : Fin n₁ × Fin n₂,
            (G₁ p.1 q.1 * G₂ p.2 q.2) * star (G₁ p'.1 q.1 * G₂ p'.2 q.2) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [GK, gaussianMatrixKronecker, Matrix.of_apply, Equiv.symm_apply_apply, p, p']
    have hfactor :
        (∑ q : Fin n₁ × Fin n₂,
            (G₁ p.1 q.1 * G₂ p.2 q.2) * star (G₁ p'.1 q.1 * G₂ p'.2 q.2)) =
          (G₁ * G₁.conjTranspose) p.1 p'.1 * (G₂ * G₂.conjTranspose) p.2 p'.2 := by
      rw [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      simp only [Matrix.conjTranspose_apply, star_mul']
      ring
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum_equiv, hfactor, h₁, h₂]
    by_cases hii : i = i'
    · subst hii
      simp [p, p', Nat.cast_mul]
    · have hp_ne : p ≠ p' := fun h => hii (finProdFinEquiv.symm.injective h)
      by_cases h1_eq : p.1 = p'.1
      · have h2_ne : p.2 ≠ p'.2 := fun h2_eq => hp_ne (Prod.ext h1_eq h2_eq)
        simp [hii, h1_eq, h2_ne]
      · simp [hii, h1_eq]
  refine ⟨horth,
    loewnerSpectralBounded_of_partialHadamard_rowOrthogonal GK (Nat.mul_le_mul hd₁ hd₂) horth⟩

/-- **`L`-Fold Nested Lemniscatic Cyclic-`4` Fourier Tower** (`F₄^{\otimes L}`, `4^L × 4^L` over `ℤ[i]`). -/
def cmLemniscateFourierTower : ∀ (L : ℕ), Matrix (Fin (4 ^ L)) (Fin (4 ^ L)) GaussianInt
  | 0 => 1
  | L + 1 =>
      Matrix.reindex (Equiv.refl _) (Equiv.refl _)
        (by
          have hpow : 4 ^ L * 4 = 4 ^ (L + 1) := by ring
          exact hpow ▸ gaussianMatrixKronecker (cmLemniscateFourierTower L) cmLemniscateFourier4)

private def finToZModEquiv {q : ℕ} (hq : 0 < q) : Fin q ≃ ZMod q :=
  haveI : NeZero q := ⟨hq.ne'⟩
  { toFun := fun u => (u.1 : ZMod q)
    invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
    left_inv := fun u => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt u.2])
    right_inv := fun x => ZMod.natCast_zmod_val x }

/-- **`(q + 1) × (q + 1)` Paley–Jacobsthal Quadratic-Character Conference Matrix**:
Entries lie purely in `{-1, 0, 1} ⊂ ℤ` (zero cyclotomic roots of unity): row/column `0` has `0` at
`(0, 0)` and `1` elsewhere, and the lower-right `q × q` block is the Jacobsthal matrix
`χ_q(u - v)` on `ZMod q`. -/
def paleyConferenceMatrix {q : ℕ} (hq : Nat.Prime q) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ :=
  letI : Fact q.Prime := ⟨hq⟩
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (0 : ℤ) (fun _ => (1 : ℤ)) j)
      (fun u =>
        Fin.cases (1 : ℤ)
          (fun v => quadraticChar (ZMod q) ((u.1 : ZMod q) - (v.1 : ZMod q))) j)
      i

/-- Gaussian-integer embedding of `paleyConferenceMatrix hq`. -/
def paleyConferenceGaussian {q : ℕ} (hq : Nat.Prime q) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) GaussianInt :=
  (paleyConferenceMatrix hq).map (Int.castRingHom GaussianInt)

private lemma quadraticChar_autocorrelation {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2) :
    letI : Fact q.Prime := ⟨hq⟩
    (∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) x = (q : ℤ) - 1) ∧
    (∀ a : ZMod q, a ≠ 0 →
      ∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + a) = -1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  have hsq1 : ∀ {x : ZMod q}, x ≠ 0 →
      quadraticChar (ZMod q) x * quadraticChar (ZMod q) x = 1 := by
    intro x hx
    rw [← map_mul (quadraticChar (ZMod q)), ← sq]
    exact quadraticChar_sq_one' hx
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (0 : ZMod q))
      (fun x => quadraticChar (ZMod q) x * quadraticChar (ZMod q) x)]
    have h0 : quadraticChar (ZMod q) 0 * quadraticChar (ZMod q) 0 = 0 := by
      rw [quadraticChar_zero, zero_mul]
    have hrest :
        ∑ x ∈ Finset.univ \ {(0 : ZMod q)},
            quadraticChar (ZMod q) x * quadraticChar (ZMod q) x =
          ∑ _x ∈ Finset.univ \ {(0 : ZMod q)}, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      exact hsq1 hx.2
    have hones :
        (q : ℤ) = (1 : ℤ) + ∑ _x ∈ Finset.univ \ {(0 : ZMod q)}, (1 : ℤ) := by
      have htot : (∑ _x : ZMod q, (1 : ℤ)) = (q : ℤ) := by
        simp [Finset.sum_const, ZMod.card q]
      rw [← htot]
      exact Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (0 : ZMod q))
        (fun _ => (1 : ℤ))
    rw [h0, zero_add, hrest]
    omega
  · intro a ha
    rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (0 : ZMod q))
      (fun x => quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + a))]
    have h0 : quadraticChar (ZMod q) 0 * quadraticChar (ZMod q) (0 + a) = 0 := by
      rw [quadraticChar_zero, zero_mul]
    rw [h0, zero_add]
    let s₀ : Finset (ZMod q) := Finset.univ \ {(0 : ZMod q)}
    let t₁ : Finset (ZMod q) := Finset.univ \ {(1 : ZMod q)}
    have hrewrite :
        ∑ x ∈ s₀, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + a) =
          ∑ x ∈ s₀, quadraticChar (ZMod q) (1 + a * x⁻¹) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 : x ≠ 0 := by
        dsimp [s₀] at hx
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
        exact hx.2
      have hfac : x + a = x * (1 + a * x⁻¹) := by
        rw [mul_add, mul_one, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
      rw [hfac, map_mul (quadraticChar (ZMod q)), ← mul_assoc, hsq1 hx0, one_mul]
    have hbij :
        ∑ x ∈ s₀, quadraticChar (ZMod q) (1 + a * x⁻¹) =
          ∑ y ∈ t₁, quadraticChar (ZMod q) y := by
      refine Finset.sum_bij (fun x _ => 1 + a * x⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        have hx0 : x ≠ 0 := by
          dsimp [s₀] at hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx; exact hx.2
        dsimp [t₁]
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro heq
        have hmul0 : a * x⁻¹ = 0 := by linear_combination heq
        exact mul_ne_zero ha (inv_ne_zero hx0) hmul0
      · intro x₁ _ x₂ _ heq
        have h1 : a * x₁⁻¹ = a * x₂⁻¹ := by linear_combination heq
        exact inv_inj.mp (mul_left_cancel₀ ha h1)
      · intro y hy
        have hy1 : y ≠ 1 := by
          dsimp [t₁] at hy; rw [Finset.mem_sdiff, Finset.mem_singleton] at hy; exact hy.2
        have hsub0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
        let x : ZMod q := a * (y - 1)⁻¹
        have hx0 : x ≠ 0 := mul_ne_zero ha (inv_ne_zero hsub0)
        refine ⟨x, ?_, ?_⟩
        · dsimp [s₀]; rw [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨Finset.mem_univ _, hx0⟩
        · dsimp [x]
          rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_comm a (y - 1),
            mul_assoc (y - 1) a a⁻¹, mul_inv_cancel₀ ha, mul_one]
          ring
      · intros; rfl
    have hsum_all : (0 : ℤ) = quadraticChar (ZMod q) 1 + ∑ y ∈ t₁, quadraticChar (ZMod q) y := by
      have hz : ∑ y : ZMod q, quadraticChar (ZMod q) y = 0 := quadraticChar_sum_zero hchar
      rw [← hz]
      exact Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (1 : ZMod q))
        (quadraticChar (ZMod q))
    have hχ1 : quadraticChar (ZMod q) 1 = 1 := map_one (quadraticChar (ZMod q))
    change ∑ x ∈ s₀, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + a) = -1
    rw [hrewrite, hbij]
    omega

/-- **Universal Paley–Jacobsthal Conference Orthogonality & Mod-`q` `2`-Step Nilpotency Theorem**:
For **every** split CM prime `q` (`Nat.Prime q` and `q % 4 = 1`):
1. Every entry of `C_{q+1} = paleyConferenceMatrix hq` lies in `{-1, 0, 1} ⊂ ℤ`;
2. `C_{q+1}ᵀ = C_{q+1}` (symmetric);
3. **`C_{q+1} * C_{q+1}ᵀ = (q : ℤ) • 1_{q+1}`** (and over `ℤ[i]`,
   `paleyConferenceGaussian hq * (paleyConferenceGaussian hq)ᴴ = (q : ℤ[i]) • 1_{q+1}` and
   `IsLoewnerSpectralBounded (paleyConferenceGaussian hq) q` — exact scale-`q` Hadamard orthogonality
   with **zero** cyclotomic roots of unity!);
4. Modulo `q`, `((C_{q+1}).map (Int.castRingHom (ZMod q))) ^ 2 = 0` (`2`-step nilpotency over `𝔽_q`). -/
theorem paleyConferenceMatrix_symmetric_orthogonal_and_modQ_nilpotent
    {q : ℕ} (hq : Nat.Prime q) (hmod4 : q % 4 = 1) :
    (∀ i j : Fin (q + 1),
      paleyConferenceMatrix hq i j = -1 ∨
        paleyConferenceMatrix hq i j = 0 ∨
        paleyConferenceMatrix hq i j = 1) ∧
    (paleyConferenceMatrix hq).transpose = paleyConferenceMatrix hq ∧
    paleyConferenceMatrix hq * (paleyConferenceMatrix hq).transpose =
      (q : ℤ) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ) ∧
    paleyConferenceGaussian hq * (paleyConferenceGaussian hq).conjTranspose =
      (q : GaussianInt) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) GaussianInt) ∧
    IsLoewnerSpectralBounded (paleyConferenceGaussian hq) (q : ℝ) ∧
    ((paleyConferenceMatrix hq).map (Int.castRingHom (ZMod q))) ^ 2 = 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hq2
  have hχ_neg1 : quadraticChar (ZMod q) (-1) = 1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card q, ZMod.χ₄_nat_mod_four, hmod4]
    decide
  have hχ_even : ∀ x : ZMod q, quadraticChar (ZMod q) (-x) = quadraticChar (ZMod q) x := by
    intro x
    have h1 : -x = (-1 : ZMod q) * x := by ring
    rw [h1, map_mul (quadraticChar (ZMod q)), hχ_neg1, one_mul]
  have hentries :
      ∀ i j : Fin (q + 1),
        paleyConferenceMatrix hq i j = -1 ∨
          paleyConferenceMatrix hq i j = 0 ∨
          paleyConferenceMatrix hq i j = 1 := by
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun _ => ?_) j
      · right; left; simp [paleyConferenceMatrix]
      · right; right; simp [paleyConferenceMatrix]
    · refine Fin.cases ?_ (fun v => ?_) j
      · right; right; simp [paleyConferenceMatrix]
      · simp only [paleyConferenceMatrix, Matrix.of_apply, Fin.cases_succ]
        let x : ZMod q := (u.1 : ZMod q) - (v.1 : ZMod q)
        change quadraticChar (ZMod q) x = -1 ∨
          quadraticChar (ZMod q) x = 0 ∨
          quadraticChar (ZMod q) x = 1
        by_cases hx : x = 0
        · right; left
          rw [hx]; exact quadraticChar_zero
        · have hsq : (quadraticChar (ZMod q) x) ^ 2 = 1 := by
            rw [sq, ← map_mul (quadraticChar (ZMod q)), ← sq]
            exact quadraticChar_sq_one' hx
          have hfac : (quadraticChar (ZMod q) x - 1) * (quadraticChar (ZMod q) x + 1) = 0 := by
            linear_combination hsq
          rcases mul_eq_zero.mp hfac with hpos | hneg
          · right; right; exact sub_eq_zero.mp hpos
          · left; exact eq_neg_of_add_eq_zero_left hneg
  have hsymm : (paleyConferenceMatrix hq).transpose = paleyConferenceMatrix hq := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simp [paleyConferenceMatrix]
      · simp [paleyConferenceMatrix]
    · refine Fin.cases ?_ (fun v => ?_) j
      · simp [paleyConferenceMatrix]
      · simp only [Matrix.transpose_apply, paleyConferenceMatrix, Matrix.of_apply, Fin.cases_succ]
        have hneg : (v.1 : ZMod q) - (u.1 : ZMod q) = -((u.1 : ZMod q) - (v.1 : ZMod q)) := by ring
        rw [hneg, hχ_even]
  let e_fin : Fin q ≃ ZMod q := finToZModEquiv hq.pos
  rcases quadraticChar_autocorrelation hq hq2 with ⟨hauto0, hauto_ne⟩
  have horth_Z :
      paleyConferenceMatrix hq * (paleyConferenceMatrix hq).transpose =
        (q : ℤ) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun v => ?_) j
      · simp [paleyConferenceMatrix]
      · have h0v : (0 : Fin (q + 1)) ≠ v.succ := (Fin.succ_ne_zero v).symm
        simp only [paleyConferenceMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          zero_mul, zero_add, one_mul, Matrix.smul_apply, Matrix.one_apply,
          h0v, if_false, smul_zero]
        have hsum_zmod :
            (∑ k : Fin q, quadraticChar (ZMod q) ((k.1 : ZMod q) - (v.1 : ZMod q))) =
              ∑ x : ZMod q, quadraticChar (ZMod q) (x - (v.1 : ZMod q)) := by
          rw [← Equiv.sum_comp e_fin]
          rfl
        have hshift :
            (∑ x : ZMod q, quadraticChar (ZMod q) (x - (v.1 : ZMod q))) =
              ∑ y : ZMod q, quadraticChar (ZMod q) y := by
          rw [← Equiv.sum_comp (Equiv.addRight (v.1 : ZMod q))]
          simp
        have hflip :
            (∑ k : Fin q, quadraticChar (ZMod q) ((v.1 : ZMod q) - (k.1 : ZMod q))) =
              ∑ k : Fin q, quadraticChar (ZMod q) ((k.1 : ZMod q) - (v.1 : ZMod q)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hn : (v.1 : ZMod q) - (k.1 : ZMod q) = -((k.1 : ZMod q) - (v.1 : ZMod q)) := by ring
          rw [hn, hχ_even]
        rw [hflip, hsum_zmod, hshift]
        exact quadraticChar_sum_zero hchar
    · refine Fin.cases ?_ (fun v => ?_) j
      · simp only [paleyConferenceMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_add, mul_one, Matrix.smul_apply, Matrix.one_apply,
          Fin.succ_ne_zero, if_false, smul_zero]
        have hsum_zmod :
            (∑ k : Fin q, quadraticChar (ZMod q) ((u.1 : ZMod q) - (k.1 : ZMod q))) =
              ∑ x : ZMod q, quadraticChar (ZMod q) ((u.1 : ZMod q) - x) := by
          rw [← Equiv.sum_comp e_fin]
          rfl
        have hshift :
            (∑ x : ZMod q, quadraticChar (ZMod q) ((u.1 : ZMod q) - x)) =
              ∑ y : ZMod q, quadraticChar (ZMod q) y := by
          rw [← Equiv.sum_comp (Equiv.subLeft (u.1 : ZMod q))]
          simp
        rw [hsum_zmod, hshift]
        exact quadraticChar_sum_zero hchar
      · simp only [paleyConferenceMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_one, Matrix.smul_apply, Matrix.one_apply, Fin.succ_inj]
        have hsum_zmod :
            (∑ k : Fin q, quadraticChar (ZMod q) ((u.1 : ZMod q) - (k.1 : ZMod q)) *
                quadraticChar (ZMod q) ((v.1 : ZMod q) - (k.1 : ZMod q))) =
              ∑ w : ZMod q, quadraticChar (ZMod q) ((u.1 : ZMod q) - w) *
                quadraticChar (ZMod q) ((v.1 : ZMod q) - w) := by
          rw [← Equiv.sum_comp e_fin]
          rfl
        have hshift :
            (∑ w : ZMod q, quadraticChar (ZMod q) ((u.1 : ZMod q) - w) *
                quadraticChar (ZMod q) ((v.1 : ZMod q) - w)) =
              ∑ x : ZMod q, quadraticChar (ZMod q) x *
                quadraticChar (ZMod q) (x + ((v.1 : ZMod q) - (u.1 : ZMod q))) := by
          rw [← Equiv.sum_comp (Equiv.subLeft (u.1 : ZMod q))]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [Equiv.subLeft]
          have h1 : (u.1 : ZMod q) - ((u.1 : ZMod q) - x) = x := by ring
          have h2 : (v.1 : ZMod q) - ((u.1 : ZMod q) - x) =
              x + ((v.1 : ZMod q) - (u.1 : ZMod q)) := by
            ring
          rw [h1, h2]
        rw [hsum_zmod, hshift]
        by_cases huv : u = v
        · subst huv
          simp only [sub_self, add_zero, if_true, smul_eq_mul, mul_one]
          rw [hauto0]
          ring
        · simp only [huv, if_false, smul_zero]
          have hne_zmod : (v.1 : ZMod q) - (u.1 : ZMod q) ≠ 0 := by
            intro h0
            have heq_e : e_fin v = e_fin u := sub_eq_zero.mp h0
            exact huv (e_fin.injective heq_e).symm
          rw [hauto_ne _ hne_zmod]
          ring
  have horth_gauss :
      paleyConferenceGaussian hq * (paleyConferenceGaussian hq).conjTranspose =
        (q : GaussianInt) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) GaussianInt) := by
    have hconj_eq :
        (paleyConferenceGaussian hq).conjTranspose =
          ((paleyConferenceMatrix hq).transpose).map (Int.castRingHom GaussianInt) := by
      refine Matrix.ext fun i j => ?_
      apply Zsqrtd.ext <;>
        simp [paleyConferenceGaussian, Matrix.conjTranspose_apply, Matrix.transpose_apply, star]
    rw [hconj_eq]
    dsimp only [paleyConferenceGaussian]
    rw [← Matrix.map_mul, horth_Z]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hnilp_modQ : ((paleyConferenceMatrix hq).map (Int.castRingHom (ZMod q))) ^ 2 = 0 := by
    let C_mod := (paleyConferenceMatrix hq).map (Int.castRingHom (ZMod q))
    have hmul_symm :
        paleyConferenceMatrix hq * paleyConferenceMatrix hq =
          paleyConferenceMatrix hq * (paleyConferenceMatrix hq).transpose := by
      exact congrArg (fun M => paleyConferenceMatrix hq * M) hsymm.symm
    have hsq_eq : C_mod ^ 2 =
        (paleyConferenceMatrix hq * (paleyConferenceMatrix hq).transpose).map
          (Int.castRingHom (ZMod q)) := by
      dsimp only [C_mod]
      rw [sq, ← Matrix.map_mul, hmul_symm]
    change C_mod ^ 2 = 0
    rw [hsq_eq, horth_Z]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.zero_apply]
    split_ifs <;> simp
  exact ⟨hentries, hsymm, horth_Z, horth_gauss,
    loewnerSpectralBounded_of_partialHadamard_rowOrthogonal (paleyConferenceGaussian hq) hq.pos
      horth_gauss,
    hnilp_modQ⟩

/-! ## Section 3. `F₄^{\otimes L}` Base-`4` Kronecker Exponent Isolation, `p^m` Multiplicity, & Benchmark -/

/-- The four Lemniscatic Buium-constant roots of unity `μ₄ = {1, i, -1, -i} ⊂ ℤ[i]`. -/
def cmMu4 (a : Fin 4) : GaussianInt :=
  (⟨0, 1⟩ : GaussianInt) ^ (a : ℕ)

private lemma cmMu4_orthogonality_fin (r4 j4 : Fin 4) :
    (∑ a : Fin 4,
      star ((⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (r4 : ℕ))) *
        (⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (j4 : ℕ))) =
      if (j4 : ℕ) = (r4 : ℕ) then (4 : GaussianInt) else 0 := by
  fin_cases r4 <;> fin_cases j4 <;> decide

/-- **Exact Cyclic-`4` Lemniscatic `μ₄` Mode Orthogonality in `ℤ[i]`**:
For any target residue `r : ℕ` and exponent `j : ℕ`,
`∑ a : Fin 4, star ((cmMu4 a)^r) * (cmMu4 a)^j = 4` if `j % 4 = r % 4` and `0` otherwise
(purely in `ℤ[i]` with zero division by `4`). -/
theorem cmMu4_orthogonality (r j : ℕ) :
    (∑ a : Fin 4, star ((cmMu4 a) ^ r) * (cmMu4 a) ^ j) =
      if j % 4 = r % 4 then (4 : GaussianInt) else 0 := by
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  have hpow_mod : ∀ n : ℕ, (⟨0, 1⟩ : GaussianInt) ^ n = (⟨0, 1⟩ : GaussianInt) ^ (n % 4) := by
    intro n
    have hdiv := (Nat.div_add_mod n 4).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, hi4, one_pow, one_mul]
  let r4 : Fin 4 := ⟨r % 4, Nat.mod_lt r (by decide)⟩
  let j4 : Fin 4 := ⟨j % 4, Nat.mod_lt j (by decide)⟩
  have hterm :
      ∀ a : Fin 4,
        (cmMu4 a) ^ r = (⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (r4 : ℕ)) ∧
          (cmMu4 a) ^ j = (⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (j4 : ℕ)) := by
    intro a
    dsimp [cmMu4, r4, j4]
    constructor
    · rw [← pow_mul, hpow_mod ((a : ℕ) * r), Nat.mul_mod, Nat.mod_eq_of_lt a.2,
        ← hpow_mod ((a : ℕ) * (r % 4))]
    · rw [← pow_mul, hpow_mod ((a : ℕ) * j), Nat.mul_mod, Nat.mod_eq_of_lt a.2,
        ← hpow_mod ((a : ℕ) * (j % 4))]
  have hsum :
      (∑ a : Fin 4, star ((cmMu4 a) ^ r) * (cmMu4 a) ^ j) =
        ∑ a : Fin 4,
          star ((⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (r4 : ℕ))) *
            (⟨0, 1⟩ : GaussianInt) ^ ((a : ℕ) * (j4 : ℕ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hterm a).1, (hterm a).2]
  rw [hsum, cmMu4_orthogonality_fin r4 j4]

/-- Fermat–Legendre basis term `φ_{p, j}(y) = y^(j % p) * (y^p - y)^(j / p) ∈ ℤ`. -/
def fermatLegendreBasis (p j : ℕ) (y : ℤ) : ℤ :=
  y ^ (j % p) * (y ^ p - y) ^ (j / p)

/-- **`m = 1 → m = 2` Balanced-Degree Fermat–Legendre `p²` Isolation via Lemniscatic `F₄`**:
At total degree `2 p` across two Fermat–Legendre factors truncated at `p + 1`
(competing window `j ∈ {p - 1, p, p + 1}` of width `3 < 4`):
1. The unfiltered `3`-term convolution fails `p²`-divisibility (explicitly witnessed at
   `p = 7, y₁ = 2, y₂ = 3`, where `¬(49 ∣ ∑_{j ∈ {6, 7, 8}} φ_{7, 14 - j}(2) φ_{7, j}(3))`);
2. Applying the unnormalized `F₄` mode-`(p % 4)` Hadamard filter across `μ₄ = {1, i, -1, -i}`
   **identically annihilates** `j = p - 1` and `j = p + 1`, isolates `4 (y₁^p - y₁)(y₂^p - y₂)`,
   and is **universally divisible by `(p : GaussianInt) ^ 2`** for every prime `p` (`2 ≤ p`) and
   every `(y₁, y₂) ∈ ℤ²`! -/
theorem lemniscateFourier4_balanced_fermat_pSq_dvd :
    (¬((49 : ℤ) ∣
      (fermatLegendreBasis 7 8 2 * fermatLegendreBasis 7 6 3 +
        fermatLegendreBasis 7 7 2 * fermatLegendreBasis 7 7 3 +
        fermatLegendreBasis 7 6 2 * fermatLegendreBasis 7 8 3))) ∧
    (∀ {p : ℕ}, Nat.Prime p → ∀ y₁ y₂ : ℤ,
      let term : ℕ → GaussianInt := fun j =>
        ((fermatLegendreBasis p (2 * p - j) y₁ * fermatLegendreBasis p j y₂ : ℤ) : GaussianInt)
      let filtered : GaussianInt :=
        ∑ a : Fin 4,
          star ((cmMu4 a) ^ p) *
            (term (p - 1) * (cmMu4 a) ^ (p - 1) +
              term p * (cmMu4 a) ^ p +
              term (p + 1) * (cmMu4 a) ^ (p + 1))
      filtered = (4 : GaussianInt) * (((y₁ ^ p - y₁) * (y₂ ^ p - y₂) : ℤ) : GaussianInt) ∧
        (p : GaussianInt) ^ 2 ∣ filtered) := by
  refine ⟨?_, ?_⟩
  · unfold fermatLegendreBasis
    decide
  · intro p hp y₁ y₂ term filtered
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hrearrange :
        filtered =
          term (p - 1) * (∑ a : Fin 4, star ((cmMu4 a) ^ p) * (cmMu4 a) ^ (p - 1)) +
          term p * (∑ a : Fin 4, star ((cmMu4 a) ^ p) * (cmMu4 a) ^ p) +
          term (p + 1) * (∑ a : Fin 4, star ((cmMu4 a) ^ p) * (cmMu4 a) ^ (p + 1)) := by
      dsimp [filtered]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hm_prev : (p - 1) % 4 ≠ p % 4 := by omega
    have hm_next : (p + 1) % 4 ≠ p % 4 := by omega
    rw [hrearrange, cmMu4_orthogonality p (p - 1), cmMu4_orthogonality p p,
      cmMu4_orthogonality p (p + 1), if_neg hm_prev, if_pos rfl, if_neg hm_next,
      mul_zero, zero_add, mul_zero, add_zero]
    have hphi_p : ∀ y : ℤ, fermatLegendreBasis p p y = y ^ p - y := by
      intro y
      unfold fermatLegendreBasis
      rw [Nat.mod_self, pow_zero, one_mul, Nat.div_self hp.pos, pow_one]
    have hterm_p : term p = (((y₁ ^ p - y₁) * (y₂ ^ p - y₂) : ℤ) : GaussianInt) := by
      dsimp [term]
      have hsub : 2 * p - p = p := by omega
      rw [hsub, hphi_p y₁, hphi_p y₂]
    rw [hterm_p]
    have heq :
        (((y₁ ^ p - y₁) * (y₂ ^ p - y₂) : ℤ) : GaussianInt) * (4 : GaussianInt) =
          (4 : GaussianInt) * (((y₁ ^ p - y₁) * (y₂ ^ p - y₂) : ℤ) : GaussianInt) := mul_comm _ _
    refine ⟨heq, ?_⟩
    rw [heq]
    haveI : Fact p.Prime := ⟨hp⟩
    have hdvd1 : (p : ℤ) ∣ y₁ ^ p - y₁ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
    have hdvd2 : (p : ℤ) ∣ y₂ ^ p - y₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
    rcases hdvd1 with ⟨k₁, hk₁⟩
    rcases hdvd2 with ⟨k₂, hk₂⟩
    refine ⟨(4 : GaussianInt) * ((k₁ * k₂ : ℤ) : GaussianInt), ?_⟩
    rw [hk₁, hk₂]
    push_cast
    ring

/-- The `s`-th base-`4` digit `(x / 4^s) % 4` of a natural number `x`. -/
def base4Digit (x s : ℕ) : ℕ :=
  (x / 4 ^ s) % 4

private lemma eq_of_base4Digit_eq :
    ∀ (L : ℕ) {r j : ℕ}, r < 4 ^ L → j < 4 ^ L →
      (∀ s : Fin L, base4Digit j s.1 = base4Digit r s.1) → j = r := by
  intro L
  induction L with
  | zero =>
      intro r j hr hj _
      simp at hr hj
      omega
  | succ L ih =>
      intro r j hr hj hdig
      have h0 : j % 4 = r % 4 := by
        simpa [base4Digit] using hdig 0
      have hr_div : r / 4 < 4 ^ L := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
        simpa [pow_succ] using hr
      have hj_div : j / 4 < 4 ^ L := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
        simpa [pow_succ] using hj
      have hdiv_eq : j / 4 = r / 4 := by
        refine ih hr_div hj_div fun s => ?_
        have hs := hdig s.succ
        simp only [base4Digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hs
        exact hs
      have hdecomp_j := Nat.div_add_mod j 4
      have hdecomp_r := Nat.div_add_mod r 4
      omega

/-- **`F₄^{\otimes L}` Base-`4` Exact Exponent Kronecker-Delta Isolation Theorem**:
Using **only** Buium's `4` constant units `μ₄ = {1, i, -1, -i} ⊂ ℤ[i]` (zero `4^L`-th cyclotomic
roots of unity!), twisting the `L` base-`4` digits of any two exponents `r, j < 4 ^ L` across
`α : Fin L → Fin 4` yields the exact Kronecker delta `(4 : GaussianInt) ^ L · δ_{j, r}`. -/
theorem lemniscateFourierTower_base4_delta (L : ℕ) {r j : ℕ}
    (hr : r < 4 ^ L) (hj : j < 4 ^ L) :
    (∑ α : Fin L → Fin 4,
      ∏ s : Fin L,
        star ((cmMu4 (α s)) ^ (base4Digit r s.1)) *
          (cmMu4 (α s)) ^ (base4Digit j s.1)) =
      if j = r then (4 : GaussianInt) ^ L else 0 := by
  have hprod_sum :=
    (Fintype.prod_sum (fun (s : Fin L) (a : Fin 4) =>
      star ((cmMu4 a) ^ (base4Digit r s.1)) *
        (cmMu4 a) ^ (base4Digit j s.1))).symm
  rw [hprod_sum]
  have hprod :
      (∏ s : Fin L, ∑ a : Fin 4,
          star ((cmMu4 a) ^ (base4Digit r s.1)) * (cmMu4 a) ^ (base4Digit j s.1)) =
        ∏ s : Fin L,
          if base4Digit j s.1 = base4Digit r s.1 then (4 : GaussianInt) else 0 := by
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [cmMu4_orthogonality]
    have hjr : (base4Digit j s.1) % 4 = base4Digit j s.1 :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hrr : (base4Digit r s.1) % 4 = base4Digit r s.1 :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hjr, hrr]
  rw [hprod]
  by_cases heq : j = r
  · subst heq
    simp
  · rw [if_neg heq]
    have hex : ∃ s : Fin L, base4Digit j s.1 ≠ base4Digit r s.1 := by
      by_contra hall
      push_neg at hall
      exact heq (eq_of_base4Digit_eq L hr hj hall)
    rcases hex with ⟨s₀, hs₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    simp [hs₀]

/-- **Prime-Uniform `F₄^{\otimes L}`-Filtered `m`-Fold Artin–Hasse Bell Multiplicity Theorem**:
Let `(W, u)` be any calibrated CM shtuka shell (`∀ ℓ ∈ W.primes, W.q ^ u < ℓ`), `m : ℕ`, `L : ℕ`,
and `r < 4 ^ L` a target index inside any `4^L`-term packet `packet : Fin (4 ^ L) → GaussianInt`
whose `r`-th slot carries the prime-independent `m`-fold Artin–Hasse Bell product
`∏_{b < m} P_{W.q, W.q^u - 1}(X b)` (with arbitrary polluting terms in all `4^L - 1` slots `j ≠ r`).
Then the unnormalized `F₄^{\otimes L}` base-`4` Hadamard filter annihilates every polluting slot
`j ≠ r` identically to `0`, and for **every** shell prime `ℓ ∈ W.primes` with
`∀ b : Fin m, X b ≠ 0 ∧ (ℓ : ℤ) ∣ X b`, the filtered output is nonzero and has **exact** `ℓ`-adic
valuation
`padicValNat ℓ filtered.re.natAbs = ∑ b : Fin m, u * (W.q - 1) * padicValNat ℓ (X b).natAbs ≥ m * u * (W.q - 1)`! -/
theorem lemniscateFourierTower_primeUniform_bell_mFold_multiplicity
    (W : ScaleCalibratedCMShtukaWindow) (u m L : ℕ)
    (hlt_p : ∀ ℓ ∈ W.primes, W.q ^ u < ℓ)
    (r : Fin (4 ^ L)) (X : Fin m → ℤ)
    (noise : Fin (4 ^ L) → GaussianInt) :
    let P_bell := artinHasseBellPoly W.q (W.q ^ u - 1) u
    let packet : Fin (4 ^ L) → GaussianInt := fun j =>
      if j = r then ((∏ b : Fin m, P_bell.eval (X b) : ℤ) : GaussianInt) else noise j
    let filtered : GaussianInt :=
      ∑ α : Fin L → Fin 4,
        ∑ j : Fin (4 ^ L),
          packet j *
            ∏ s : Fin L,
              star ((cmMu4 (α s)) ^ (base4Digit r.1 s.1)) *
                (cmMu4 (α s)) ^ (base4Digit j.1 s.1)
    filtered = (((4 ^ L : ℤ) * ∏ b : Fin m, P_bell.eval (X b) : ℤ) : GaussianInt) ∧
      (∀ ℓ ∈ W.primes, (∀ b : Fin m, X b ≠ 0 ∧ (ℓ : ℤ) ∣ X b) →
        filtered ≠ 0 ∧
        padicValNat ℓ filtered.re.natAbs =
          ∑ b : Fin m, u * (W.q - 1) * padicValNat ℓ (X b).natAbs ∧
        m * (u * (W.q - 1)) ≤ padicValNat ℓ filtered.re.natAbs) := by
  intro P_bell packet filtered
  have hswap :
      filtered =
        ∑ j : Fin (4 ^ L),
          packet j *
            (∑ α : Fin L → Fin 4,
              ∏ s : Fin L,
                star ((cmMu4 (α s)) ^ (base4Digit r.1 s.1)) *
                  (cmMu4 (α s)) ^ (base4Digit j.1 s.1)) := by
    dsimp [filtered]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hcollapse :
      filtered = packet r * (4 : GaussianInt) ^ L := by
    rw [hswap, Finset.sum_eq_single r]
    · rw [lemniscateFourierTower_base4_delta L r.2 r.2, if_pos rfl]
    · intro j _ hjr
      rw [lemniscateFourierTower_base4_delta L r.2 j.2,
        if_neg (fun h => hjr (Fin.ext h)), mul_zero]
    · intro hr_abs; exact (hr_abs (Finset.mem_univ r)).elim
  have hval_eq :
      filtered = (((4 ^ L : ℤ) * ∏ b : Fin m, P_bell.eval (X b) : ℤ) : GaussianInt) := by
    rw [hcollapse]
    simp only [packet, if_true, mul_comm _ ((4 : GaussianInt) ^ L)]
    push_cast
    rfl
  refine ⟨hval_eq, ?_⟩
  intro ℓ hℓ hX
  have hℓ_pr : Nat.Prime ℓ := (W.primes_split_gt ℓ hℓ).1
  have hℓ_mod4 : ℓ % 4 = 1 := (W.primes_split_gt ℓ hℓ).2.1
  haveI : Fact ℓ.Prime := ⟨hℓ_pr⟩
  have hfac_peak :
      ∀ b : Fin m,
        P_bell.eval (X b) ≠ 0 ∧
          padicValNat ℓ (P_bell.eval (X b)).natAbs =
            u * (W.q - 1) * padicValNat ℓ (X b).natAbs :=
    fun b => (artinHasseBellPoly_cmShell_repdigit_peak W u hlt_p).2 ℓ hℓ (hX b).1 (hX b).2
  have hfac_ne : ∀ b : Fin m, P_bell.eval (X b) ≠ 0 := fun b => (hfac_peak b).1
  have hprod_ne : (∏ b : Fin m, P_bell.eval (X b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => hfac_ne b
  have h4L_ne : (4 ^ L : ℤ) ≠ 0 := pow_ne_zero L (by decide)
  have hint_ne : ((4 ^ L : ℤ) * ∏ b : Fin m, P_bell.eval (X b)) ≠ 0 :=
    mul_ne_zero h4L_ne hprod_ne
  have hfilt_ne : filtered ≠ 0 := by
    rw [hval_eq]
    intro h0
    have hre0 := congrArg (fun z : GaussianInt => z.re) h0
    exact hint_ne hre0
  have hnatAbs_prod :
      ∀ (s : Finset (Fin m)) (f : Fin m → ℤ),
        (∏ b ∈ s, f b).natAbs = ∏ b ∈ s, (f b).natAbs := by
    intro s f
    refine Finset.induction_on s (by simp) ?_
    intro a s' ha ih
    rw [Finset.prod_insert ha, Int.natAbs_mul, Finset.prod_insert ha, ih]
  have hre_eq :
      filtered.re.natAbs = 4 ^ L * (∏ b : Fin m, (P_bell.eval (X b)).natAbs) := by
    rw [hval_eq]
    have h1 : (((((4 ^ L : ℤ) * ∏ b : Fin m, P_bell.eval (X b) : ℤ) : GaussianInt)).re) =
        (4 ^ L : ℤ) * ∏ b : Fin m, P_bell.eval (X b) := rfl
    have h4L_abs : (4 ^ L : ℤ).natAbs = 4 ^ L := by
      rw [Int.natAbs_pow]; rfl
    rw [h1, Int.natAbs_mul, h4L_abs, hnatAbs_prod Finset.univ (fun b => P_bell.eval (X b))]
  have hval_4L : padicValNat ℓ (4 ^ L) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hℓ_dvd4 : ℓ ∣ 4 := hℓ_pr.dvd_of_dvd_pow hdvd
    have hle : ℓ ≤ 4 := Nat.le_of_dvd (by decide) hℓ_dvd4
    have hℓ_ge2 : 2 ≤ ℓ := hℓ_pr.two_le
    omega
  have hprod_nat_ne : (∏ b : Fin m, (P_bell.eval (X b)).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => Int.natAbs_ne_zero.mpr (hfac_ne b)
  have hval_prod_set :
      ∀ (s : Finset (Fin m)),
        padicValNat ℓ (∏ b ∈ s, (P_bell.eval (X b)).natAbs) =
          ∑ b ∈ s, padicValNat ℓ (P_bell.eval (X b)).natAbs := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s' ha ih
    have ha_ne : (P_bell.eval (X a)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hfac_ne a)
    have hs_ne : (∏ b ∈ s', (P_bell.eval (X b)).natAbs) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => Int.natAbs_ne_zero.mpr (hfac_ne b)
    rw [Finset.prod_insert ha, padicValNat.mul ha_ne hs_ne, Finset.sum_insert ha, ih]
  have hval_tot :
      padicValNat ℓ filtered.re.natAbs =
        ∑ b : Fin m, u * (W.q - 1) * padicValNat ℓ (X b).natAbs := by
    rw [hre_eq, padicValNat.mul (pow_ne_zero L (by decide)) hprod_nat_ne,
      hval_4L, zero_add, hval_prod_set Finset.univ]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (hfac_peak b).2
  have hlower :
      m * (u * (W.q - 1)) ≤ padicValNat ℓ filtered.re.natAbs := by
    rw [hval_tot]
    have hge1 : ∀ b : Fin m, 1 ≤ padicValNat ℓ (X b).natAbs := by
      intro b
      have hdvd_nat : ℓ ∣ (X b).natAbs := Int.natCast_dvd.mp (hX b).2
      exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr (hX b).1) hdvd_nat
    calc m * (u * (W.q - 1))
        = ∑ _b : Fin m, u * (W.q - 1) * 1 := by
            simp [Finset.sum_const, mul_one]
      _ ≤ ∑ b : Fin m, u * (W.q - 1) * padicValNat ℓ (X b).natAbs := by
            refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ (hge1 b)
  exact ⟨hfilt_ne, hval_tot, hlower⟩

/-- **Worked `3 × 4` Compressing Partial-Hadamard `F₄` Benchmark**:
Selecting the first `3` Fourier modes of `cmLemniscateFourier4` produces a `3 × 4` partial-Hadamard
correspondence `G₃₄` (`G₃₄ * G₃₄ᴴ = 4 • 1₃`, `IsLoewnerSpectralBounded G₃₄ 4`) whose spectral
log-cost `(1 / 2) log 4` is **strictly smaller** than its Schur `ℓ¹-ℓ^∞` log-cost `(1 / 2) log 12`,
and compressing `M₀ = ![![1, 2, 0, 0], ![0, 1, 2, 1]] : Matrix (Fin 2) (Fin 4) ℤ[i]` (`Gram det = 26`)
into `M₀ * G₃₄ᵀ : Matrix (Fin 2) (Fin 3) ℤ[i]` (`Gram det = 184 ≤ 16 * 26 = 416`) satisfies
`-euclideanArakelovDegree (M₀ * G₃₄ᵀ) ≤ -euclideanArakelovDegree M₀ + Real.log 4`. -/
theorem concrete_partialHadamard_F4_compress_benchmark :
    let sel : Fin 3 → Fin 4 := Fin.castSucc
    let G₃₄ : Matrix (Fin 3) (Fin 4) GaussianInt :=
      partialHadamardRowSlice sel cmLemniscateFourier4
    let M₀ : Matrix (Fin 2) (Fin 4) GaussianInt :=
      ![![1, 2, 0, 0], ![0, 1, 2, 1]]
    G₃₄ * G₃₄.conjTranspose = (4 : GaussianInt) • (1 : Matrix (Fin 3) (Fin 3) GaussianInt) ∧
    IsLoewnerSpectralBounded G₃₄ 4 ∧
    (1 / 2 : ℝ) * Real.log 4 < (1 / 2 : ℝ) * Real.log 12 ∧
    gaussianIntGramDetNat M₀ = 26 ∧
    gaussianIntGramDetNat (M₀ * G₃₄.transpose) = 184 ∧
    -euclideanArakelovDegree (M₀ * G₃₄.transpose) ≤
      -euclideanArakelovDegree M₀ + Real.log 4 := by
  intro sel G₃₄ M₀
  have hinj : Function.Injective sel := Fin.castSucc_injective 3
  rcases partialHadamardRowSlice_rowOrthogonal_and_strict_schur_gain (by decide : 1 ≤ 4)
    sel hinj cmLemniscateFourier4 cmHadamard2_W4_F4_exact_orthogonality.2.2.1.1 with
    ⟨horth, hspec, hstrict⟩
  have hspec4 : IsLoewnerSpectralBounded G₃₄ 4 := by simpa using hspec
  have hlt12 : (1 / 2 : ℝ) * Real.log 4 < (1 / 2 : ℝ) * Real.log 12 := by
    have h1 := hstrict (by decide : 2 ≤ 3) (by decide : 4 ≤ 4)
    norm_num at h1 ⊢
    exact h1
  have hgram0 : gaussianIntGramDetNat M₀ = 26 := by
    dsimp only [M₀]; decide
  have hgram1 : gaussianIntGramDetNat (M₀ * G₃₄.transpose) = 184 := by
    dsimp only [M₀, G₃₄, sel, partialHadamardRowSlice, cmLemniscateFourier4]; decide
  have hpos0 :
      0 < ((((M₀.map GaussianInt.toComplex) *
        (M₀.map GaussianInt.toComplex).conjTranspose).det).re) :=
    (gaussianIntGramDetNat_cast_eq_re M₀).2.mp (by rw [hgram0]; decide)
  have hpos1 :
      0 < (((((M₀ * G₃₄.transpose).map GaussianInt.toComplex) *
        ((M₀ * G₃₄.transpose).map GaussianInt.toComplex).conjTranspose).det).re) :=
    (gaussianIntGramDetNat_cast_eq_re (M₀ * G₃₄.transpose)).2.mp (by rw [hgram1]; decide)
  have harak :
      -euclideanArakelovDegree (M₀ * G₃₄.transpose) ≤
        -euclideanArakelovDegree M₀ + Real.log 4 := by
    have hstep := (loewnerSpectralBounded_gram_and_arakelov_le hspec4).2 M₀ hpos0 hpos1
    have hcoeff : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hcoeff, one_mul] at hstep
    exact hstep
  exact ⟨horth, hspec4, hlt12, hgram0, hgram1, harak⟩

/-! ## Section 4. Spectral-Hadamard Raw Shtuka Chain Master Bound & Polylog-Loss GRH Reducers -/

/-- **Unfactored Raw `k`-Step Loewner Spectral-Hadamard & Local-to-Global Mod-`α` Master Bound**:
Upgrades `rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound` by replacing `ℓ¹-ℓ^∞`
row/column Schur hypotheses `(R_max t, C_max t)` with `IsLoewnerSpectralBounded (g t) (Λ_max t)`. -/
theorem rawShtukaChainEval_loewnerSpectral_and_localToGlobal_modAlpha_bound
    {r k : ℕ} (hr : 1 ≤ r) {L : Fin (k + 1) → ℕ}
    (M₀ : Matrix (Fin r) (Fin (L 0)) GaussianInt)
    (g : ∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt)
    (Λ_max : Fin k → ℝ)
    (hspec : ∀ t : Fin k, IsLoewnerSpectralBounded (g t) (Λ_max t))
    (hpos_end :
      0 < (((((rawShtukaChainEval M₀ g).map GaussianInt.toComplex) *
        ((rawShtukaChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re)) :
    let A_raw := rawShtukaChainEval M₀ g
    (0 < ((((M₀.map GaussianInt.toComplex) *
        (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
      -euclideanArakelovDegree A_raw ≤
        -euclideanArakelovDegree M₀ +
          ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (Λ_max t) ∧
      (∀ {H_seed : ℝ}, 0 < H_seed →
        (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
        -euclideanArakelovDegree A_raw ≤
          (r : ℝ) * Real.log H_seed +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (Λ_max t))) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ (L_p : ℕ → Matrix (Fin r) (Fin r) GaussianInt)
        (R_p : ℕ → Matrix (Fin (L (Fin.last k))) (Fin (L (Fin.last k))) GaussianInt)
        (e : ℕ → Fin r → ℕ),
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L_p p).det).natAbs) →
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs) →
        (∀ p ∈ S, ∀ (i : Fin r) (l : Fin (L (Fin.last k))),
          (p : GaussianInt) ^ (e p i) ∣ ((L_p p) * A_raw * (R_p p)) i l) →
        ∀ {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
          (hnorm : Zsqrtd.norm α = (q : ℤ)), q ∉ S →
          ∀ {H_seed : ℝ}, 0 < H_seed →
          (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
          (∑ p ∈ S, ((∑ i : Fin r, (e p i : ℝ)) / (r : ℝ)) * Real.log (p : ℝ)) +
            ((((r - cmModAlphaRank hq hq2 hnorm A_raw) +
              (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) / (r : ℝ)) *
              (Real.log (q : ℝ) / 2) ≤
            Real.log H_seed +
              ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (Λ_max t)) := by
  intro A_raw
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hchain :
      0 < ((((M₀.map GaussianInt.toComplex) *
          (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
        -euclideanArakelovDegree A_raw ≤
          -euclideanArakelovDegree M₀ +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (Λ_max t) := by
    dsimp [A_raw]
    induction k with
    | zero =>
        refine ⟨hpos_end, ?_⟩
        simp [rawShtukaChainEval]
    | succ k ih =>
        let A_prev :=
          rawShtukaChainEval (k := k) (L := fun s => L s.castSucc) M₀ (fun t : Fin k => g t.castSucc)
        let g_last := g (Fin.last k)
        have hsp_last := loewnerSpectralBounded_gram_and_arakelov_le (hspec (Fin.last k))
        have hdet_step := hsp_last.1 A_prev
        have hprev_nn :
            0 ≤ ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) :=
          (complex_rectangular_gram_hadamard_bound (A_prev.map GaussianInt.toComplex)).2.1
        have hpos_prev :
            0 < ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) := by
          rcases lt_or_eq_of_le hprev_nn with hlt | heq
          · exact hlt
          · exfalso
            have h0 :
                (((((rawShtukaChainEval M₀ g).map GaussianInt.toComplex) *
                  ((rawShtukaChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re) ≤
                (Λ_max (Fin.last k)) ^ r * 0 := by
              rw [heq]
              exact hdet_step
            linarith
        rcases @ih (fun s => L s.castSucc) M₀ (fun t => g t.castSucc)
          (fun t => Λ_max t.castSucc) (fun t => hspec t.castSucc) hpos_prev with
          ⟨hpos0, hdeg_prev⟩
        have harak_step := hsp_last.2 A_prev hpos_prev hpos_end
        refine ⟨hpos0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        change -euclideanArakelovDegree (A_prev * (g (Fin.last k)).transpose) ≤ _
        linarith [hdeg_prev, harak_step]
  have hseed_fn :
      ∀ {H_seed : ℝ}, 0 < H_seed →
        (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
        -euclideanArakelovDegree A_raw ≤
          (r : ℝ) * Real.log H_seed +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (Λ_max t) := by
    intro H_seed hH_pos hrows
    have hhad := (complex_rectangular_gram_hadamard_bound (M₀.map GaussianInt.toComplex)).2.2
    have hprod_le :
        (∏ i : Fin r, ∑ j : Fin (L 0), ‖(M₀.map GaussianInt.toComplex) i j‖ ^ 2) ≤
          (H_seed ^ 2) ^ r := by
      calc (∏ i : Fin r, ∑ j : Fin (L 0), ‖(M₀.map GaussianInt.toComplex) i j‖ ^ 2)
          ≤ ∏ _i : Fin r, (H_seed ^ 2) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (fun i _ => by simpa [Matrix.map_apply] using hrows i)
        _ = (H_seed ^ 2) ^ r := by simp
    have hdet0_le :
        ((((M₀.map GaussianInt.toComplex) *
          (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ≤ (H_seed ^ (2 * r)) := by
      calc ((((M₀.map GaussianInt.toComplex) *
            (M₀.map GaussianInt.toComplex).conjTranspose).det).re)
          ≤ (H_seed ^ 2) ^ r := hhad.trans hprod_le
        _ = H_seed ^ (2 * r) := (pow_mul H_seed 2 r).symm
    have hlog0 := Real.log_le_log hchain.1 hdet0_le
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_two] at hlog0
    have hdeg0 : -euclideanArakelovDegree M₀ ≤ (r : ℝ) * Real.log H_seed := by
      unfold euclideanArakelovDegree
      linarith
    linarith [hchain.2, hdeg0]
  refine ⟨⟨hchain.1, hchain.2, hseed_fn⟩, ?_⟩
  intro S hprimes L_p R_p e hcopL hcopR hdvd α q hq hq2 hnorm hq_not_S H_seed hH_pos hrows
  rcases gaussianInt_allPrimes_rectangular_localToGlobal_saturation A_raw S hprimes L_p R_p e
    hcopL hcopR hdvd with ⟨_, _, _, _, _, hmod_fn⟩
  rcases (hmod_fn hq hq2 hnorm hq_not_S).2 hpos_end with ⟨_, _, hlow_deg⟩
  have hup_deg := hseed_fn hH_pos hrows
  have hcomb := hlow_deg.trans hup_deg
  have hdiv := div_le_div_of_nonneg_right hcomb hr_pos.le
  have hlhs :
      ((∑ p ∈ S, (∑ i : Fin r, (e p i : ℝ)) * Real.log (p : ℝ)) +
        (((r - cmModAlphaRank hq hq2 hnorm A_raw) +
          (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) /
        (r : ℝ) =
      (∑ p ∈ S, ((∑ i : Fin r, (e p i : ℝ)) / (r : ℝ)) * Real.log (p : ℝ)) +
        ((((r - cmModAlphaRank hq hq2 hnorm A_raw) +
          (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) / (r : ℝ)) *
          (Real.log (q : ℝ) / 2) := by
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have hrhs :
      ((r : ℝ) * Real.log H_seed +
        ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (Λ_max t)) / (r : ℝ) =
      Real.log H_seed + ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (Λ_max t) := by
    rw [add_div, mul_div_cancel_left₀ _ hr_pos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hr_pos.ne']
  rwa [hlhs, hrhs] at hdiv

/-- **Unfactored Raw `W.q^u`-Step Loewner Spectral-Hadamard Shtuka Chain Witness on `(W, u)`**:
Upgrades `CMRawLocalDetectorChainWitness W u` by replacing `ℓ¹-ℓ^∞` Schur costs
`(1 / 2) log (R_max t * C_max t)` with sharp Loewner PSD / Partial-Hadamard spectral costs
`(1 / 2) log (Λ_max t)` (`IsLoewnerSpectralBounded (g t) (Λ_max t)`). -/
structure CMSpectralHadamardChainWitness
    (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  r_rank : ℕ
  r_rank_pos : 1 ≤ r_rank
  L : Fin (W.q ^ u + 1) → ℕ
  M₀ : Matrix (Fin r_rank) (Fin (L 0)) GaussianInt
  g : ∀ t : Fin (W.q ^ u), Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt
  Λ_max : Fin (W.q ^ u) → ℝ
  spectral_le : ∀ t : Fin (W.q ^ u), IsLoewnerSpectralBounded (g t) (Λ_max t)
  terminal_gram_pos :
    0 < (((((rawShtukaChainEval M₀ g).map GaussianInt.toComplex) *
      ((rawShtukaChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re)
  H_seed : ℝ
  H_seed_ge_one : 1 ≤ H_seed
  seed_row_l2_le :
    ∀ i : Fin r_rank,
      (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2
  L_p : ℕ → Matrix (Fin r_rank) (Fin r_rank) GaussianInt
  R_p : ℕ → Matrix (Fin (L (Fin.last (W.q ^ u)))) (Fin (L (Fin.last (W.q ^ u)))) GaussianInt
  e : ℕ → Fin r_rank → ℕ
  coprime_L : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (L_p p).det).natAbs
  coprime_R : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs
  local_shell_dvd :
    ∀ p ∈ W.primes, ∀ (i : Fin r_rank) (l : Fin (L (Fin.last (W.q ^ u)))),
      (p : GaussianInt) ^ (e p i) ∣ ((L_p p) * (rawShtukaChainEval M₀ g) * (R_p p)) i l
  slopeDeficit : ℝ
  spectralExcess : ℝ
  slope_lower :
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slopeDeficit ≤
      ∑ p ∈ W.primes, ((∑ i : Fin r_rank, (e p i : ℝ)) / (r_rank : ℝ)) * Real.log (p : ℝ)
  net_spectral_budget :
    let hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
    let A_raw := rawShtukaChainEval M₀ g
    (∑ t : Fin (W.q ^ u), (1 / 2 : ℝ) * Real.log (Λ_max t)) -
      ((((r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_raw) +
        (r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_raw) : ℕ) : ℝ) /
          (r_rank : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + spectralExcess

/-- Net one-time seed + slope deficit + net spectral excess of `CMSpectralHadamardChainWitness`. -/
def CMSpectralHadamardChainWitness.netLoss
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMSpectralHadamardChainWitness W u) : ℝ :=
  Real.log D.H_seed + D.slopeDeficit + D.spectralExcess

/-- **Zero-Loss Canonical Embedding `CMRawLocalDetectorChainWitness → CMSpectralHadamardChainWitness`**. -/
def cmRawLocalDetectorChain_to_spectralHadamardChain
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMRawLocalDetectorChainWitness W u) :
    CMSpectralHadamardChainWitness W u where
  r_rank := D.r_rank
  r_rank_pos := D.r_rank_pos
  L := D.L
  M₀ := D.M₀
  g := D.g
  Λ_max := fun t => D.R_max t * D.C_max t
  spectral_le := fun t =>
    loewnerSpectralBounded_of_schur_l1 (D.g t) (D.R_max_pos t) (D.C_max_pos t)
      (D.col_l1_le t) (D.row_l1_le t)
  terminal_gram_pos := D.terminal_gram_pos
  H_seed := D.H_seed
  H_seed_ge_one := D.H_seed_ge_one
  seed_row_l2_le := D.seed_row_l2_le
  L_p := D.L_p
  R_p := D.R_p
  e := D.e
  coprime_L := D.coprime_L
  coprime_R := D.coprime_R
  local_shell_dvd := D.local_shell_dvd
  slopeDeficit := D.slopeDeficit
  spectralExcess := D.schurExcess
  slope_lower := D.slope_lower
  net_spectral_budget := D.net_schur_budget

/-- **Spectral-Hadamard Shtuka Chain Margin Inequality**:
Every `D : CMSpectralHadamardChainWitness W u` forces `((W.q ^ u : ℕ) : ℝ) * W.margin ≤ D.netLoss`. -/
theorem cmSpectralHadamardChain_margin_bound
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMSpectralHadamardChainWitness W u) :
    ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ D.netLoss := by
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
  have hq_not_S : W.q ∉ W.primes := fun hmem =>
    Nat.lt_irrefl W.q (W.primes_split_gt W.q hmem).2.2
  have hH_pos : 0 < D.H_seed := lt_of_lt_of_le zero_lt_one D.H_seed_ge_one
  have hmaster :=
    (rawShtukaChainEval_loewnerSpectral_and_localToGlobal_modAlpha_bound D.r_rank_pos D.M₀ D.g
      D.Λ_max D.spectral_le D.terminal_gram_pos).2
      W.primes hprimes D.L_p D.R_p D.e D.coprime_L D.coprime_R D.local_shell_dvd
      W.q_prime hq2 W.cmEndo_norm hq_not_S hH_pos D.seed_row_l2_le
  have hspec := D.net_spectral_budget
  dsimp only at hspec
  have hdwork :
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (Nat.cast_nonneg _)
  unfold CMSpectralHadamardChainWitness.netLoss
  linarith [D.slope_lower, hmaster, hspec, hdwork]

/-- **Polylog-Loss Spectral-Hadamard Shtuka Chain Reducer for Standalone Dirichlet `β`-GRH**. -/
theorem polylog_spectralHadamardChain_implies_standalone_betaGRH
    (h_spec :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMSpectralHadamardChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_spec hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmSpectralHadamardChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Polylog-Loss Spectral-Hadamard Shtuka Chain Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem polylog_spectralHadamardChain_implies_standalone_zetaRH
    (h_spec :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMSpectralHadamardChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_spec hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmSpectralHadamardChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Polylog-Loss Spectral-Hadamard Shtuka Chain Reducer for Coupled Dedekind `ζ_ℚ(i)`-GRH**. -/
theorem polylog_spectralHadamardChain_implies_RH_and_betaGRH
    (h_spec :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMSpectralHadamardChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  ⟨polylog_spectralHadamardChain_implies_standalone_zetaRH h_spec,
    polylog_spectralHadamardChain_implies_standalone_betaGRH h_spec⟩

/-! ## Section 5. Weil Explicit-Formula Hermitian Positivity & Hilbert–Pólya Symbiosis Bridge -/

/-- **Hilbert–Pólya Spectral Frequency** `γ_ρ = -i (ρ - 1 / 2)` (`ρ = 1 / 2 + i γ_ρ`). -/
def hilbertPolyaFrequency (ρ : ℂ) : ℂ :=
  -Complex.I * (ρ - (1 / 2 : ℂ))

/-- **Discrete Weil Explicit-Formula Zero-Pairing** `ĝ(ρ) · conj(ĝ(1 - conj ρ))` evaluated on any
finite `n`-point Dirac test packet `(c : Fin n → ℂ, t : Fin n → ℝ)`. -/
def weilExplicitZeroPairing {n : ℕ} (ρ : ℂ) (c : Fin n → ℂ) (t : Fin n → ℝ) : ℂ :=
  (∑ a : Fin n, c a * Complex.exp ((ρ - (1 / 2 : ℂ)) * (t a : ℂ))) *
    star (∑ b : Fin n, c b * Complex.exp (((1 - star ρ) - (1 / 2 : ℂ)) * (t b : ℂ)))

/-- **Fundamental Pointwise Equivalence: Critical Line `↔` Real Hilbert–Pólya Frequency `↔`
Hermitian Positive-Semidefinite Weil Explicit-Formula Pairing**:
For every complex point `ρ : ℂ`:
1. `ρ.re = 1 / 2` iff `(hilbertPolyaFrequency ρ).im = 0`;
2. `ρ.re = 1 / 2` iff for every finite packet `(c, t)`, `weilExplicitZeroPairing ρ c t` is real and
   nonnegative (`= ‖∑_a c_a exp(i γ_ρ t_a)‖² ≥ 0`), whereas every off-line point `σ = ρ.re - 1 / 2 ≠ 0`
   violates positivity on the `2`-point packet `t = ![0, 1], c = ![1, -exp(-i Im ρ)]` with exact
   negative value `-(exp(σ / 2) - exp(-σ / 2))² < 0`. -/
theorem criticalLine_iff_weilExplicitZeroPairing_hermitian_psd (ρ : ℂ) :
    (ρ.re = 1 / 2 ↔ (hilbertPolyaFrequency ρ).im = 0) ∧
    (ρ.re = 1 / 2 ↔
      ∀ (n : ℕ) (c : Fin n → ℂ) (t : Fin n → ℝ),
        (weilExplicitZeroPairing ρ c t).im = 0 ∧ 0 ≤ (weilExplicitZeroPairing ρ c t).re) := by
  have hfreq : ρ.re = 1 / 2 ↔ (hilbertPolyaFrequency ρ).im = 0 := by
    unfold hilbertPolyaFrequency
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, Complex.sub_re, zero_add]
    have h12 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    constructor <;> intro h <;> linarith
  refine ⟨hfreq, ?_⟩
  constructor
  · intro hre n c t
    have hsymm : (1 - star ρ) - (1 / 2 : ℂ) = ρ - (1 / 2 : ℂ) := by
      rw [Complex.star_def]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
        have h12 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
        rw [h12]; linarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
        have h12 : ((1 / 2 : ℂ)).im = 0 := by norm_num
        rw [h12]; ring
    unfold weilExplicitZeroPairing
    rw [hsymm]
    let z : ℂ := ∑ a : Fin n, c a * Complex.exp ((ρ - (1 / 2 : ℂ)) * (t a : ℂ))
    change (z * star z).im = 0 ∧ 0 ≤ (z * star z).re
    rw [Complex.star_def, Complex.mul_conj]
    exact ⟨Complex.ofReal_im _, by simpa using Complex.normSq_nonneg z⟩
  · intro hpsd
    let σ : ℝ := ρ.re - 1 / 2
    let γ : ℝ := ρ.im
    let c : Fin 2 → ℂ := ![1, -Complex.exp (-(Complex.I * (γ : ℂ)))]
    let t : Fin 2 → ℝ := ![0, 1]
    have h12_re : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    have h12_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    have hρ_sub : ρ - (1 / 2 : ℂ) = (σ : ℂ) + Complex.I * (γ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.sub_re, h12_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, σ]
        ring
      · simp only [Complex.sub_im, h12_im, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, γ]
        ring
    have hρ_dual : (1 - star ρ) - (1 / 2 : ℂ) = ((-σ : ℝ) : ℂ) + Complex.I * (γ : ℂ) := by
      rw [Complex.star_def]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, h12_re, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, σ]
        ring
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, h12_im, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, γ]
        ring
    have hsum1 :
        (∑ a : Fin 2, c a * Complex.exp ((ρ - (1 / 2 : ℂ)) * (t a : ℂ))) =
          ((1 - Real.exp σ : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two, hρ_sub]
      simp only [c, t, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        Complex.ofReal_one, neg_mul, ← Complex.exp_add]
      have hexp_cancel : -(Complex.I * (γ : ℂ)) + ((σ : ℂ) + Complex.I * (γ : ℂ)) = (σ : ℂ) := by
        ring
      rw [hexp_cancel, ← Complex.ofReal_exp]
      push_cast
      ring
    have hsum2 :
        (∑ b : Fin 2, c b * Complex.exp (((1 - star ρ) - (1 / 2 : ℂ)) * (t b : ℂ))) =
          ((1 - Real.exp (-σ) : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two, hρ_dual]
      simp only [c, t, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        Complex.ofReal_one, neg_mul, ← Complex.exp_add]
      have hexp_cancel :
          -(Complex.I * (γ : ℂ)) + (((-σ : ℝ) : ℂ) + Complex.I * (γ : ℂ)) = ((-σ : ℝ) : ℂ) := by
        ring
      rw [hexp_cancel, ← Complex.ofReal_exp]
      push_cast
      ring
    have hval :
        (weilExplicitZeroPairing ρ c t).re = (1 - Real.exp σ) * (1 - Real.exp (-σ)) := by
      unfold weilExplicitZeroPairing
      rw [hsum1, hsum2, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hnn : 0 ≤ (1 - Real.exp σ) * (1 - Real.exp (-σ)) := by
      rw [← hval]
      exact (hpsd 2 c t).2
    have hsq_id :
        (1 - Real.exp σ) * (1 - Real.exp (-σ)) +
          (Real.exp (σ / 2) - Real.exp (-(σ / 2))) ^ 2 = 0 := by
      have he1 : Real.exp (σ / 2) * Real.exp (σ / 2) = Real.exp σ := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(σ / 2)) * Real.exp (-(σ / 2)) = Real.exp (-σ) := by
        rw [← Real.exp_add]; ring_nf
      have he12 : Real.exp (σ / 2) * Real.exp (-(σ / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hsq_le : (Real.exp (σ / 2) - Real.exp (-(σ / 2))) ^ 2 ≤ 0 := by linarith
    have hsq_zero : (Real.exp (σ / 2) - Real.exp (-(σ / 2))) ^ 2 = 0 :=
      le_antisymm hsq_le (sq_nonneg _)
    have hexp_eq : Real.exp (σ / 2) = Real.exp (-(σ / 2)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hσ_eq := Real.exp_injective hexp_eq
    dsimp [σ] at hσ_eq
    linarith

/-- **Weil Explicit-Formula Hermitian Positivity for Non-Trivial Zeros of `ζ(s)`**. -/
def WeilExplicitZetaPositivity : Prop :=
  ∀ (ρ : ℂ), riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (↑n + 1)) → ρ ≠ 1 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (t : Fin n → ℝ),
      (weilExplicitZeroPairing ρ c t).im = 0 ∧ 0 ≤ (weilExplicitZeroPairing ρ c t).re

/-- **Weil Explicit-Formula Hermitian Positivity for Completed Zeros of Dirichlet `β(s)`**. -/
def WeilExplicitBetaPositivity : Prop :=
  ∀ (ρ : ℂ), intrinsicCompletedBetaL ρ = 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (t : Fin n → ℝ),
      (weilExplicitZeroPairing ρ c t).im = 0 ∧ 0 ≤ (weilExplicitZeroPairing ρ c t).re

/-- **Real Hilbert–Pólya Spectral Frequencies across Non-Trivial Zeros of `ζ(s)` and `β(s)`**. -/
def HilbertPolyaRealFrequencies : Prop :=
  (∀ (ρ : ℂ), riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (↑n + 1)) → ρ ≠ 1 →
    (hilbertPolyaFrequency ρ).im = 0) ∧
  (∀ (ρ : ℂ), intrinsicCompletedBetaL ρ = 0 → (hilbertPolyaFrequency ρ).im = 0)

/-- **Symbiosis & Route-Independence Bridge Between Shtuka Multiplicity and Hilbert–Pólya / Weil
Explicit-Formula Positivity**:
1. `WeilExplicitZetaPositivity ↔ RiemannHypothesis` and
   `WeilExplicitBetaPositivity ↔ IntrinsicBetaCompletedRH`;
2. `(WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity) ↔ HilbertPolyaRealFrequencies`;
3. **Route Independence + Corollary Symbiosis**: Constructing a polylog-loss
   `CMSpectralHadamardChainWitness` family (using integer/Arakelov multiplicity alone, with **zero**
   prior Hilbert–Pólya zero-capture operator) unconditionally establishes **all three**:
   `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`,
   `WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity`, and
   `HilbertPolyaRealFrequencies`! -/
theorem weilExplicitPositivity_and_hilbertPolya_symbiosis_bridge :
    (WeilExplicitZetaPositivity ↔ RiemannHypothesis) ∧
    (WeilExplicitBetaPositivity ↔ IntrinsicBetaCompletedRH) ∧
    ((WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity) ↔ HilbertPolyaRealFrequencies) ∧
    ((∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMSpectralHadamardChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) →
      (RiemannHypothesis ∧ IntrinsicBetaCompletedRH) ∧
        (WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity) ∧
        HilbertPolyaRealFrequencies) := by
  have hzeta : WeilExplicitZetaPositivity ↔ RiemannHypothesis := by
    unfold WeilExplicitZetaPositivity RiemannHypothesis
    constructor
    · intro hw ρ h0 hnt h1
      exact (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).2.mpr (hw ρ h0 hnt h1)
    · intro hrh ρ h0 hnt h1
      exact (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).2.mp (hrh ρ h0 hnt h1)
  have hbeta : WeilExplicitBetaPositivity ↔ IntrinsicBetaCompletedRH := by
    unfold WeilExplicitBetaPositivity IntrinsicBetaCompletedRH
    constructor
    · intro hw ρ h0
      exact (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).2.mpr (hw ρ h0)
    · intro hrh ρ h0
      exact (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).2.mp (hrh ρ h0)
  have hhp : (WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity) ↔
      HilbertPolyaRealFrequencies := by
    rw [hzeta, hbeta]
    unfold HilbertPolyaRealFrequencies RiemannHypothesis IntrinsicBetaCompletedRH
    constructor
    · rintro ⟨hz, hb⟩
      refine ⟨fun ρ h0 hnt h1 =>
        (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).1.mp (hz ρ h0 hnt h1),
        fun ρ h0 =>
          (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).1.mp (hb ρ h0)⟩
    · rintro ⟨hz, hb⟩
      refine ⟨fun ρ h0 hnt h1 =>
        (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).1.mpr (hz ρ h0 hnt h1),
        fun ρ h0 =>
          (criticalLine_iff_weilExplicitZeroPairing_hermitian_psd ρ).1.mpr (hb ρ h0)⟩
  refine ⟨hzeta, hbeta, hhp, ?_⟩
  intro h_spec
  have hboth := polylog_spectralHadamardChain_implies_RH_and_betaGRH h_spec
  have hweil : WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity :=
    ⟨hzeta.mpr hboth.1, hbeta.mpr hboth.2⟩
  exact ⟨hboth, hweil, hhp.mp hweil⟩

end
end F1.ThetaLinkModel
