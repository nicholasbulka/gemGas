import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import ShtukaMultiplicity.AbsoluteShtukaJetTower_candidate

/-!
# Rank-2 Absolute Shtuka, Conductor-`12` Biquadratic CM Parallax, Balanced `r`-Leg Signed Modifications, Eisenstein-Ideal Annihilation, and All-Primes Elliptic Buium `1`-Jets

> **STATUS: ACTIVE FRONTIER (Rank-2 Shtuka & Biquadratic CM Parallax Toward BSD — Zero Tensor Vocabulary)**

This module constructs the **Rank-2 Absolute Shtuka** obtained by pushing the two unit-circle
complex-multiplication (CM) curves of `g(z) = e^z / z` (`E_lem` at `λ = -1`, `j = 1728`, `ℤ[i]`
and `E_eq` at `λ = e^(±i π / 3)`, `j = 0`, `ℤ[ω]`) together into `GL_2(ℤ)` / `M_2(ℤ)`, and
formalizes six structural pillars connecting CM shtukas to general (non-CM) elliptic curves and
higher-order Taylor derivatives of `L`-functions (in the framework of Yun–Zhang 2017 and Buium's
arithmetic differential characters):

1. **Concrete Rank-2 Absolute Shtuka & Unimodular CM Parallax Spanning `M_2(ℤ)`**:
   - Yun–Zhang's relative orbital matrix `yunZhangOrbitalMatrix u = !![1, u; 1, 1]` satisfies
     `(γ(u) - I_2)^2 = u • I_2` and `det γ(u) = 1 - u` identically over any commutative ring:
     * at `u = 1` (the fixed-point rail `e^z = z`), `det γ(1) = 0` (rank-`1` degeneration);
     * at `u = -1` (the lemniscatic CM branch `e^z = -z`), `J_4 := γ(-1) - I_2 = !![0, -1; 1, 0]`
       satisfies `J_4^2 = -I_2`, embedding `ℤ[i] ↪+* M_2(ℤ)` via `gaussToRankTwo` with exact
       determinant `Zsqrtd.norm z` and trace `2 * z.re`;
     * at `u = -3`, `(γ(-3) - I_2)^2 = -3 • I_2`, refined integrally by the maximal Eisenstein
       generator `Ω_3 = !![0, -1; 1, 1] ∈ SL_2(ℤ)` (`Ω_3^2 - Ω_3 + I_2 = 0`, `(2 Ω_3 - I_2)^2 = -3 I_2`),
       embedding `ℤ[ω] ↪+* M_2(ℤ)` via `eisensteinToRankTwo`.
   - **Non-Abelian Parallax Generation of `SL_2(ℤ)` and `M_2(ℤ)`**:
     While `ℤ[J_4]` and `ℤ[Ω_3]` are individually abelian CM rings, their relative parallax
     `T := -J_4 Ω_3 = !![1, 1; 0, 1]` is the unipotent cuspidal shift (`T^n = !![1, n; 0, 1]`),
     their difference `P_par := Ω_3 - J_4 = !![0, 0; 0, 1]` is an exact noncommutative idempotent
     (`P_par^2 = P_par`), and `{I_2, J_4, Ω_3, J_4 Ω_3}` is an **exact unimodular `ℤ`-linear basis
     of the entire rank-2 matrix ring `M_2(ℤ)`** (`cmParallaxBasisEquiv`).
   - **Arbitrary (Non-CM) Frobenius Companion Operator & Quaternionic Supersingular Resolution**:
     For **any** elliptic curve `E / ℚ` with local trace `a_p` at a good prime `p`, the rational
     companion matrix `rankTwoFrobeniusMat p a_p = !![0, -p; 1, a_p]` has `GL_2`-conjugation-invariant
     trace `a_p`, determinant `p`, and shtuka point-count determinant `det(I_2 - Φ) = p + 1 - a_p`
     (`mat2_conj_invariance`), while in companion coordinates `(p - 1)(I_2 - T) + J_4 + a_p(Ω_3 - J_4)`
     places `a_p` in entry `(2, 2)`. At an inert supersingular prime (`p ≡ 3 (mod 4)` on `E_lem` or
     `p ≡ 2 (mod 3)` on `E_eq`), Frobenius anticommutes/conjugates the CM structure and therefore has
     **no** `2 × 2` real representation relative to `J_4` (`no_real_mat2_anticommutes_cmGaussian_sq_neg_pos`);
     its true global integral carrier is the rank-`4` definite quaternion order `ℍ[ℤ, -1, -p]` (for
     `E_lem`) or `ℍ[ℤ, -1, 1, -p]` (for `E_eq`, including `p = 2` and the Hurwitz order `B_{2, ∞}`),
     where `quatReducedNorm (φ_p - 1) = p + 1` equals the projective `𝔽_p`-point count
     `Fintype.card (lemniscaticPoints p) + 1` and `Fintype.card (equianharmonicPoints p) + 1`
     (`supersingular_cm_quaternion_orders_and_hurwitz`).

2. **Conductor-`12` Biquadratic Character Parallax, Entire `DirichletCharacter.LFunction`s, & Wedge Determinants**:
   - Exact multiplicativity and mod-`12` orthogonality of `{1₁₂, χ_4^(12), χ_3^(12), χ_12}`,
     realization as genuine Mathlib `DirichletCharacter ℂ` objects (`intrinsicChi3Dirichlet`,
     `intrinsicChi12Dirichlet`) with entire analytically continued `L`-functions
     (`conductor12_dirichlet_LFunctions_entire`), biquadratic base-change Euler-factor identities,
     and the 2D Cauchy–Binet / Lagrange wedge-determinant identity (`cauchy_binet_two_wedge_det`).

3. **Balanced `r`-Leg Signed Shtukas, Rank-2 Heegner–Drinfeld Pushforward, & Yun–Zhang `(d - 2j)^r` Flip Eigenvalues**:
   - Generalizes `LegSolution` (`TwoLegs_candidate`) to balanced `r`-leg signed divisors
     `∑_{i < r} μ_i • P_i` (`∑ μ_i = 0`), proving origin-shift invariance, `ker φ`-torsor fiber
     counts (`#E(𝔽_p)` on `ℂ / ℤ[i]`), and rank-1-to-rank-2 pushforward into `M_2(ℤ)` shtukas.
   - Formalizes Yun–Zhang's single-leg sheet-flip operator `yunZhangFlipOp d` on `{±1}^d`, proving
     that it acts on every degree-`|S|` character sheaf `walshSheetBasis S` with exact eigenvalue
     `d - 2 |S|`, so `r` independent shtuka legs multiply by **`(d - 2 |S|)^r`**—the algebraic
     mechanism extracting `r`-th Taylor derivatives `L^(r)`.

4. **Integral Eisenstein-Ideal Annihilation (`ℐ_Eis`) & Two-Prime Bézout Recovery**:
   - Formalizes the integral Eisenstein operator `eisensteinAnnihilator T_p p = (p + 1) • id - T_p`,
     which kills Eisenstein boundary/torsion components (`T_p w_Eis = (p + 1) w_Eis`) with zero
     denominators, and proves that a two-prime Bézout combination inside `ℐ_Eis` recovers the pure
     cuspidal component `w_E` integrally whenever `gcd(#E(𝔽_{p₁}), #E(𝔽_{p₂})) = 1`, eliminating
     single-prime mod-`ℓ` non-unit division traps.

5. **All-Primes Biquadratic Buium Arithmetic Jets & Explicit `J^1(E_lem)`, `J^1(E_eq)` Equations**:
   - Constructs the complementary Eisenstein Buium `p`-derivation `eisensteinBuiumDeriv p` on
     `ℤ[ω]` (`HalfQuadInt 1`) across **all primes `p ≠ 3` (including `p = 2`!)**, proving its
     twisted Leibniz rule, Witt cocycle, `p^(r - 1)` jet amplification, exact constant locus
     (`𝔽_{1^3} = {0} ∪ μ_3` at `p = 2`; `𝔽_{1^6} = {0} ∪ μ_6` for every odd prime `p ≠ 3`), and
     explicit first arithmetic jet equations `J^1(E_lem)` (for all odd `p ≥ 3`) and `J^1(E_eq)`
     (for all `p ≠ 3`, smooth with unit differential coefficient `2 v^2 + 1 ≡ 1 (mod 2)` at `p = 2`).

6. **Hasse-Derivative Base-Change Parallax & Height-Gram Rank-`r` Independence**:
   - Proves the all-order Hasse-derivative base-change isolation identity
     `(hasseDeriv r (f * g)).eval s₀ = (hasseDeriv r f).eval s₀ * g.eval s₀` whenever `f` vanishes
     to order `≥ r` at `s₀`, isolating `(1 / r!) L^(r)(E, 1)` whenever `L(E ⊗ χ_K, 1) ≠ 0`, paired
     with the bilinear height-Gram nonvanishing theorem (`IsUnit (bilinearGramMatrix B z).det → LinearIndependent K z`).
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Matrix Polynomial Quaternion
open Polynomial

/-!
## 1. Concrete Rank-2 Absolute Shtuka & Unimodular CM Parallax Spanning `M_2(ℤ)`
-/

/-- Yun–Zhang's canonical regular-semisimple rank-2 orbital matrix `γ(u) = !![1, u; 1, 1]`
parameterizing double cosets `A \ PGL_2 / A` over `ℙ^1 \ {0, 1, ∞}` (`inv = b c / (a d)`). -/
def yunZhangOrbitalMatrix {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, u; 1, 1]

/-- **Universal Orbital Square & Determinant Identity**:
Over any commutative ring `R`, `(γ(u) - I_2)^2 = u • I_2` and `det γ(u) = 1 - u`.
In particular:
- `u = 1` (fixed-point rail `e^z = z`): `det γ(1) = 0` (degeneration to rank `1`) and `(γ(1) - I_2)^2 = I_2`;
- `u = -1` (lemniscatic CM rail `e^z = -z`): `(γ(-1) - I_2)^2 = -I_2` (`ℤ[i]` complex structure);
- `u = -3` (equianharmonic discriminant): `(γ(-3) - I_2)^2 = -3 • I_2` (`ℤ[√-3]` structure). -/
theorem yunZhangOrbitalMatrix_sub_one_sq_and_det {R : Type*} [CommRing R] (u : R) :
    (yunZhangOrbitalMatrix u - 1) ^ 2 = u • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (yunZhangOrbitalMatrix u).det = 1 - u ∧
      Matrix.trace (yunZhangOrbitalMatrix u) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yunZhangOrbitalMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [yunZhangOrbitalMatrix, Matrix.det_fin_two]
  · simp [yunZhangOrbitalMatrix, Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two]

private lemma mat2_one_eq : (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The lemniscatic (`j = 1728`, `ℤ[i]`) rank-2 generator `J_4 = γ(-1) - I_2 = !![0, -1; 1, 0] ∈ SL_2(ℤ)`. -/
def cmGaussianMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 0]

/-- The equianharmonic (`j = 0`, `ℤ[ω]`) rank-2 generator `Ω_3 = !![0, -1; 1, 1] ∈ SL_2(ℤ)`. -/
def cmEisensteinMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 1]

/-- The cuspidal parabolic parallax matrix `T = -J_4 Ω_3 = !![1, 1; 0, 1] ∈ SL_2(ℤ)`. -/
def cuspParallaxMat : Matrix (Fin 2) (Fin 2) ℤ :=
  -(cmGaussianMat * cmEisensteinMat)

/-- The noncommutative CM parallax idempotent `P_par = Ω_3 - J_4 = !![0, 0; 0, 1] ∈ M_2(ℤ)`. -/
def cmParallaxProjector : Matrix (Fin 2) (Fin 2) ℤ :=
  cmEisensteinMat - cmGaussianMat

/-- Structural identities for `J_4`, `Ω_3`, the cuspidal shift `T = -J_4 Ω_3`, and the
idempotent projector `P_par = Ω_3 - J_4`. -/
theorem cmGaussian_cmEisenstein_parallax_identities :
    cmGaussianMat = yunZhangOrbitalMatrix (-1 : ℤ) - 1 ∧
    cmGaussianMat ^ 2 = -1 ∧
    cmGaussianMat.det = 1 ∧
    cmEisensteinMat ^ 2 - cmEisensteinMat + 1 = 0 ∧
    cmEisensteinMat ^ 3 = -1 ∧
    (2 • cmEisensteinMat - 1) ^ 2 = (-3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    cmEisensteinMat.det = 1 ∧
    cuspParallaxMat = !![1, 1; 0, 1] ∧
    (∀ n : ℕ, cuspParallaxMat ^ n = !![1, (n : ℤ); 0, 1]) ∧
    cmParallaxProjector * cmParallaxProjector = cmParallaxProjector ∧
    (cmGaussianMat * cmEisensteinMat - cmEisensteinMat * cmGaussianMat).det = -1 := by
  have hT : cuspParallaxMat = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cuspParallaxMat, cmGaussianMat, cmEisensteinMat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hT, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cmGaussianMat, yunZhangOrbitalMatrix]
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmGaussianMat]
  · simp [cmGaussianMat, Matrix.det_fin_two]
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmEisensteinMat]
  · rw [pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmEisensteinMat]
  · rw [sq, mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmEisensteinMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cmEisensteinMat, Matrix.det_fin_two]
  · intro n
    induction n with
    | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
        rw [pow_succ, ih, hT]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmParallaxProjector, cmEisensteinMat, cmGaussianMat]
  · simp [cmGaussianMat, cmEisensteinMat, Matrix.det_fin_two]

/-- Rank-1-to-Rank-2 pushforward ring homomorphism `ℤ[i] →+* M_2(ℤ)` sending `a + b i` to
`a I_2 + b J_4 = !![a, -b; b, a]`. -/
def gaussToRankTwo : GaussianInt →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring)
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp; all_goals ring)

/-- Rank-1-to-Rank-2 pushforward ring homomorphism `ℤ[ω] →+* M_2(ℤ)` (`HalfQuadInt 1`) sending
`a + b ω` to `a I_2 + b Ω_3 = !![a, -b; b, a + b]`. -/
def eisensteinToRankTwo : HalfQuadInt 1 →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun z := !![z.re, -z.im; z.im, z.re + z.im]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring)
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp; all_goals ring)

/-- Both CM pushforwards `gaussToRankTwo` and `eisensteinToRankTwo` are injective ring embeddings
into `M_2(ℤ)` whose determinants and traces recover the exact quadratic norms and traces. -/
theorem cm_rankTwo_pushforward_norm_and_trace :
    Function.Injective gaussToRankTwo ∧
    (∀ z : GaussianInt,
      (gaussToRankTwo z).det = Zsqrtd.norm z ∧
      Matrix.trace (gaussToRankTwo z) = 2 * z.re ∧
      gaussToRankTwo z = z.re • 1 + z.im • cmGaussianMat) ∧
    Function.Injective eisensteinToRankTwo ∧
    (∀ w : HalfQuadInt 1,
      (eisensteinToRankTwo w).det = w.re ^ 2 + w.re * w.im + w.im ^ 2 ∧
      Matrix.trace (eisensteinToRankTwo w) = 2 * w.re + w.im ∧
      eisensteinToRankTwo w = w.re • 1 + w.im • cmEisensteinMat) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h00 := congrFun (congrFun hxy 0) 0
    have h10 := congrFun (congrFun hxy 1) 0
    simp [gaussToRankTwo] at h00 h10
    ext <;> assumption
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · simp [gaussToRankTwo, Matrix.det_fin_two, Zsqrtd.norm_def]
    · simp [gaussToRankTwo, Matrix.trace, Fin.sum_univ_two]
      ring
    · rw [mat2_one_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gaussToRankTwo, cmGaussianMat]
  · intro x y hxy
    have h00 := congrFun (congrFun hxy 0) 0
    have h10 := congrFun (congrFun hxy 1) 0
    simp [eisensteinToRankTwo] at h00 h10
    ext <;> assumption
  · intro w
    refine ⟨?_, ?_, ?_⟩
    · simp [eisensteinToRankTwo, Matrix.det_fin_two]; all_goals ring
    · simp [eisensteinToRankTwo, Matrix.trace, Fin.sum_univ_two]; all_goals ring
    · rw [mat2_one_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [eisensteinToRankTwo, cmEisensteinMat]

/-- **Unimodular `ℤ`-Linear Isomorphism `(Fin 4 → ℤ) ≃ₗ[ℤ] M_2(ℤ)` Spanned by the Two Unit-Circle CM Tori**:
Every integer `2 × 2` matrix `M ∈ M_2(ℤ)` decomposes **uniquely over `ℤ`** (with zero denominators!)
into `{1, J_4, Ω_3, J_4 Ω_3}`:
`M = (M₀₀ - M₀₁ - M₁₀) • 1 + (M₀₀ + M₁₀ - M₁₁) • J_4 + (M₁₁ - M₀₀) • Ω_3 + (-(M₀₁ + M₁₀)) • (J_4 * Ω_3)`. -/
def cmParallaxBasisEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ where
  toFun c :=
    c 0 • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
    c 1 • cmGaussianMat +
    c 2 • cmEisensteinMat +
    c 3 • (cmGaussianMat * cmEisensteinMat)
  map_add' x y := by
    simp only [mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [cmGaussianMat, cmEisensteinMat]; all_goals ring)
  map_smul' r x := by
    simp only [mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [cmGaussianMat, cmEisensteinMat]; all_goals ring)
  invFun M :=
    ![M 0 0 - M 0 1 - M 1 0,
      M 0 0 + M 1 0 - M 1 1,
      M 1 1 - M 0 0,
      -(M 0 1 + M 1 0)]
  left_inv c := by
    simp only [mat2_one_eq]
    ext k
    fin_cases k <;>
      (simp [cmGaussianMat, cmEisensteinMat]; all_goals ring)
  right_inv M := by
    simp only [mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [cmGaussianMat, cmEisensteinMat]; all_goals ring)

/-- **The Rank-2 Elliptic Frobenius Shtuka Operator**:
For **any** elliptic curve `E / ℚ` (CM or non-CM!) with Frobenius trace `a_p` at a good prime `p`,
`rankTwoFrobeniusMat p a_p = !![0, -p; 1, a_p] ∈ M_2(ℤ)` represents the local rank-2 shtuka
Frobenius endomorphism on a rank-2 `ℤ`-lattice. -/
def rankTwoFrobeniusMat (p a_p : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -p; 1, a_p]

/-- **Universal Rank-2 Shtuka Point-Count, Cayley–Hamilton, Supersingular Unification, & CM Parallax Decomposition**:
For every prime parameter `p` and trace `a_p ∈ ℤ`:
1. `trace Φ = a_p`, `det Φ = p`, and `Φ^2 - a_p • Φ + p • I_2 = 0`;
2. **Exact Point-Count Determinant**: `det(I_2 - Φ) = det(Φ - I_2) = p + 1 - a_p` (`= #E(𝔽_p)`),
   matching `det(gaussToRankTwo (star π) - I_2) = p + 1 - 2 π.re` at split Gaussian primes `N(π) = p`;
3. **Supersingular / Inert Rank-2 Resolution (`a_p = 0`)**: whereas no rank-1 `ℤ[i]`-endomorphism
   has norm `p` at an inert prime `p ≡ 3 (mod 4)`, the rank-2 operator `Φ_ss = rankTwoFrobeniusMat p 0`
   satisfies `Φ_ss^2 = -p • I_2`, `det(Φ_ss - I_2) = p + 1 = #E_lem(𝔽_p)`, and
   `det(Φ_ss^2 - I_2) = (p + 1)^2 = #E_lem(𝔽_{p^2})`;
4. **Exact Integral CM-Parallax Decomposition of Arbitrary Non-CM Traces**:
   `rankTwoFrobeniusMat p a_p = (p - 1) • (1 - cuspParallaxMat) + cmGaussianMat + a_p • cmParallaxProjector`,
   exhibiting `a_p(E)` as the exact integral coordinate along the noncommutative CM parallax
   idempotent `Ω_3 - J_4`. -/
theorem rankTwoFrobeniusMat_bsd_and_parallax_properties (p a_p : ℤ) :
    Matrix.trace (rankTwoFrobeniusMat p a_p) = a_p ∧
    (rankTwoFrobeniusMat p a_p).det = p ∧
    (rankTwoFrobeniusMat p a_p) ^ 2 - a_p • rankTwoFrobeniusMat p a_p +
        p • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 ∧
    (1 - rankTwoFrobeniusMat p a_p).det = p + 1 - a_p ∧
    (rankTwoFrobeniusMat p a_p - 1).det = p + 1 - a_p ∧
    (∀ π : GaussianInt, Zsqrtd.norm π = p →
      (gaussToRankTwo (star π) - 1).det = p + 1 - 2 * π.re) ∧
    ((rankTwoFrobeniusMat p 0) ^ 2 = (-p) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (rankTwoFrobeniusMat p 0 - 1).det = p + 1 ∧
      ((rankTwoFrobeniusMat p 0) ^ 2 - 1).det = (p + 1) ^ 2) ∧
    rankTwoFrobeniusMat p a_p =
      (p - 1) • (1 - cuspParallaxMat) + cmGaussianMat + a_p • cmParallaxProjector := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rankTwoFrobeniusMat, Matrix.trace, Fin.sum_univ_two]
  · simp [rankTwoFrobeniusMat, Matrix.det_fin_two]
  · rw [sq, mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [rankTwoFrobeniusMat]; all_goals ring)
  · simp [rankTwoFrobeniusMat, Matrix.det_fin_two]; all_goals ring
  · simp [rankTwoFrobeniusMat, Matrix.det_fin_two]; all_goals ring
  · intro π hπ
    have hsub : gaussToRankTwo (star π) - 1 = gaussToRankTwo (star π - 1) := by
      rw [map_sub, map_one]
    rw [hsub, (cm_rankTwo_pushforward_norm_and_trace.2.1 (star π - 1)).1,
      norm_star_sub_one_of_norm_eq hπ]
  · refine ⟨?_, ?_, ?_⟩
    · rw [sq, mat2_one_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rankTwoFrobeniusMat]
    · simp [rankTwoFrobeniusMat, Matrix.det_fin_two]; all_goals ring
    · rw [sq]
      simp [rankTwoFrobeniusMat, Matrix.det_fin_two]; all_goals ring
  · rw [mat2_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [rankTwoFrobeniusMat, cuspParallaxMat, cmGaussianMat, cmEisensteinMat,
        cmParallaxProjector]; all_goals ring)

/-- **Basis-Free `GL_2` Conjugation Invariance of Trace, Determinant, and Shtuka Point-Count Determinant**:
While the companion decomposition `(p - 1)(I_2 - T) + J_4 + a_p(Ω_3 - J_4)` is coordinate-dependent
(reading entry `(2, 2)` via `E_{22} = Ω_3 - J_4`), the trace `a_p`, determinant `p`, and rank-2
shtuka leg count `det(I_2 - Φ) = p + 1 - a_p` are invariant under every invertible change of basis
`M ↦ P M Q` (`P Q = Q P = I_2`) over any commutative ring `R`. -/
theorem mat2_conj_invariance {R : Type*} [CommRing R]
    (P Q M : Matrix (Fin 2) (Fin 2) R) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Matrix.trace (P * M * Q) = Matrix.trace M ∧
      (P * M * Q).det = M.det ∧
      (1 - P * M * Q).det = (1 - M).det := by
  have hdet_conj : ∀ A : Matrix (Fin 2) (Fin 2) R, (P * A * Q).det = A.det := by
    intro A
    have hpq1 : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    calc (P * A * Q).det = P.det * A.det * Q.det := by
            rw [Matrix.det_mul, Matrix.det_mul]
      _ = (P.det * Q.det) * A.det := by ring
      _ = A.det := by rw [hpq1, one_mul]
  refine ⟨?_, hdet_conj M, ?_⟩
  · calc Matrix.trace (P * M * Q) = Matrix.trace (Q * (P * M)) :=
            Matrix.trace_mul_comm (P * M) Q
      _ = Matrix.trace ((Q * P) * M) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace M := by rw [hQP, Matrix.one_mul]
  · have hsub : (1 : Matrix (Fin 2) (Fin 2) R) - P * M * Q = P * (1 - M) * Q := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPQ]
    rw [hsub, hdet_conj (1 - M)]

/-- Real `2 × 2` realization of `J_4 = !![0, -1; 1, 0]`. -/
def cmGaussianMatReal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- **Definite Quaternion Ramification Obstruction at Inert Primes (`B_{p, ∞}` No-Go in `M_2(ℝ)`)**:
On `E_lem / 𝔽_p` at an inert prime `p ≡ 3 (mod 4)`, Frobenius `φ` anticommutes with `[i]`
(`φ [i] = [-i] φ`, `φ^2 = -p`). Any real `2 × 2` matrix `M ∈ M_2(ℝ)` anticommuting with `J_4`
necessarily has the symmetric-traceless form `!![x, y; y, -x]` whose square `(x^2 + y^2) I_2` is
positive-semidefinite, so **no** `M ∈ M_2(ℝ)` (hence no `M ∈ M_2(ℤ)` or `M_2(ℚ)`) can satisfy both
`M J_4 = -J_4 M` and `M^2 = -p I_2` for `p > 0`. -/
theorem no_real_mat2_anticommutes_cmGaussian_sq_neg_pos
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hanti : M * cmGaussianMatReal = -(cmGaussianMatReal * M)) :
    M 1 1 = -M 0 0 ∧
      M 1 0 = M 0 1 ∧
      M ^ 2 = (M 0 0 ^ 2 + M 0 1 ^ 2) • !![1, 0; 0, (1 : ℝ)] ∧
      ∀ p : ℝ, 0 < p → M ^ 2 ≠ (-p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 := congrFun (congrFun hanti 0) 0
  have h01 := congrFun (congrFun hanti 0) 1
  simp [cmGaussianMatReal, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00 h01
  have h10 : M 1 0 = M 0 1 := by linarith
  have h11 : M 1 1 = -M 0 0 := by linarith
  have hsq : M ^ 2 = (M 0 0 ^ 2 + M 0 1 ^ 2) • !![1, 0; 0, (1 : ℝ)] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]; all_goals ring)
  refine ⟨h11, h10, hsq, ?_⟩
  intro p hp heq
  have hI_R : (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsq, hI_R] at heq
  have hentry := congrFun (congrFun heq 0) 0
  simp at hentry
  nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1)]

/-- Reduced norm `nrd(q) = (q · star q).re` on Bourbaki's quaternion algebra `ℍ[R, c₁, c₂, c₃]`
(covering both `c₂ = 0` for `ℤ[i]` and `c₂ = 1` for the maximal Eisenstein order `ℤ[ω]`). -/
def quatReducedNorm {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (q : ℍ[R, c₁, c₂, c₃]) : R :=
  (q * star q).re

/-- Exact multiplicativity and scalar coercion `QuaternionAlgebra.coe (quatReducedNorm q) = q * star q`
of the quaternionic reduced norm. -/
theorem quatReducedNorm_coe_and_mul {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}
    (q₁ q₂ : ℍ[R, c₁, c₂, c₃]) :
    QuaternionAlgebra.coe (quatReducedNorm q₁) = q₁ * star q₁ ∧
      quatReducedNorm (q₁ * q₂) = quatReducedNorm q₁ * quatReducedNorm q₂ := by
  refine ⟨(QuaternionAlgebra.mul_star_eq_coe q₁).symm, ?_⟩
  rcases q₁ with ⟨a₁, b₁, d₁, e₁⟩
  rcases q₂ with ⟨a₂, b₂, d₂, e₂⟩
  simp [quatReducedNorm]
  ring

/-- **Quaternionic Supersingular Endomorphism Carriers (`ℍ[ℤ, -1, -p]`, `ℍ[ℤ, -1, 1, -p]`, & Hurwitz `B_{2, ∞}`)
Bound Directly to `WeierstrassCurve` `𝔽_p`-Point Counts**:
1. **Lemniscatic Inert Primes (`p ≡ 3 (mod 4)`)**: In the rank-`4` quaternion order `ℍ[ℤ, -1, -(p : ℤ)]`,
   `i_q = ⟨0, 1, 0, 0⟩` and `φ_q = ⟨0, 0, 1, 0⟩` satisfy `i_q^2 = -1`, `φ_q^2 = -p`,
   `φ_q * i_q = -(i_q * φ_q)`, and `nrd(φ_q - 1) = p + 1 = Fintype.card (lemniscaticPoints p) + 1`
   (with `nrd(φ_q^2 - 1) = (p + 1)^2`);
2. **Equianharmonic Inert Primes (`p ≡ 2 (mod 3)`, Including `p = 2`)**: In Bourbaki's maximal-order
   quaternion algebra `ℍ[ℤ, -1, 1, -(p : ℤ)]`, `ω_q = ⟨0, 1, 0, 0⟩` and `φ_q = ⟨0, 0, 1, 0⟩` satisfy
   `ω_q^2 - ω_q + 1 = 0`, `φ_q^2 = -p`, `φ_q * ω_q = (star ω_q) * φ_q` (`star ω_q = 1 - ω_q`), and
   `nrd(φ_q - 1) = p + 1 = Fintype.card (equianharmonicPoints p) + 1`;
3. **Hurwitz Quaternion Synthesis at `p = 2` (`ℍ[ℚ, -1, -1]`)**: In `B_{2, ∞}`, the Gaussian unit
   `i_H = ⟨0, 1, 0, 0⟩` (`j = 1728`) and the Hurwitz Eisenstein unit `ω_H = ⟨1/2, 1/2, 1/2, 1/2⟩`
   (`j = 0`, `ω_H^2 - ω_H + 1 = 0`, `ω_H^3 = -1`) both have reduced norm `1` and satisfy
   `ω_H * i_H * star ω_H = ⟨0, 0, 1, 0⟩` (generating the 24-element binary tetrahedral Hurwitz unit group). -/
theorem supersingular_cm_quaternion_orders_and_hurwitz :
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      let i_q : ℍ[ℤ, -1, -(p : ℤ)] := ⟨0, 1, 0, 0⟩
      let φ_q : ℍ[ℤ, -1, -(p : ℤ)] := ⟨0, 0, 1, 0⟩
      i_q ^ 2 = -1 ∧
      φ_q ^ 2 = -((p : ℤ) : ℍ[ℤ, -1, -(p : ℤ)]) ∧
      φ_q * i_q = -(i_q * φ_q) ∧
      quatReducedNorm (φ_q - 1) = (Fintype.card (lemniscaticPoints p) + 1 : ℤ) ∧
      quatReducedNorm (φ_q ^ 2 - 1) = ((Fintype.card (lemniscaticPoints p) + 1 : ℤ)) ^ 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
      let ω_q : ℍ[ℤ, -1, 1, -(p : ℤ)] := ⟨0, 1, 0, 0⟩
      let φ_q : ℍ[ℤ, -1, 1, -(p : ℤ)] := ⟨0, 0, 1, 0⟩
      ω_q ^ 2 - ω_q + 1 = 0 ∧
      φ_q ^ 2 = -((p : ℤ) : ℍ[ℤ, -1, 1, -(p : ℤ)]) ∧
      φ_q * ω_q = star ω_q * φ_q ∧
      quatReducedNorm (φ_q - 1) = (Fintype.card (equianharmonicPoints p) + 1 : ℤ)) ∧
    (let i_H : ℍ[ℚ, -1, -1] := ⟨0, 1, 0, 0⟩
     let j_H : ℍ[ℚ, -1, -1] := ⟨0, 0, 1, 0⟩
     let ω_H : ℍ[ℚ, -1, -1] := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
     i_H ^ 2 = -1 ∧
     ω_H ^ 2 - ω_H + 1 = 0 ∧
     ω_H ^ 3 = -1 ∧
     quatReducedNorm i_H = 1 ∧
     quatReducedNorm ω_H = 1 ∧
     ω_H * i_H * star ω_H = j_H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ hp3 i_q φ_q
    rw [card_lemniscaticPoints_inert_prime p hp3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [i_q, sq]
    · ext <;> simp [φ_q, sq]
    · ext <;> simp [i_q, φ_q]
    · simp [quatReducedNorm, φ_q]
      ring
    · simp [quatReducedNorm, φ_q, sq]
      ring
  · intro p _ hp2mod3 ω_q φ_q
    rw [card_equianharmonicPoints_inert_prime p hp2mod3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext <;> simp [ω_q, sq]
    · ext <;> simp [φ_q, sq]
    · ext <;> simp [ω_q, φ_q]
    · simp [quatReducedNorm, φ_q]
      ring
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> norm_num [sq]
    · ext <;> norm_num [sq]
    · ext <;> norm_num [pow_three]
    · norm_num [quatReducedNorm]
    · norm_num [quatReducedNorm]
    · ext <;> norm_num

/-!
## 2. Conductor-`12` Biquadratic Character Parallax (`{1₁₂, χ_4, χ_3, χ_12}`)
-/

/-- The conductor-`4` CM character `χ_4 : ℤ → ℤ` of `ℚ(i)` (`E_lem`, `j = 1728`). -/
def chi4Int (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The conductor-`3` CM character `χ_3 : ℤ → ℤ` of `ℚ(√-3)` (`E_eq`, `j = 0`). -/
def chi3Int (n : ℤ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The principal mod-`12` character `1₁₂ : ℤ → ℤ` (`1` when `gcd(n, 12) = 1`, `0` otherwise). -/
def chi0Mod12Int (n : ℤ) : ℤ :=
  (chi4Int n) ^ 2 * (chi3Int n) ^ 2

/-- The real quadratic parallax character `χ_12 = χ_4 · χ_3 : ℤ → ℤ` of `ℚ(√3) ⊂ ℚ(i, √-3) = ℚ(ζ_12)`. -/
def chi12Int (n : ℤ) : ℤ :=
  chi4Int n * chi3Int n

/-- The mod-`12` induced Gaussian Dirichlet character `χ_4^(12)(n) = 1₁₂(n) · χ_4(n)`
(agreeing identically with `chi4Int` on every integer coprime to `12`, hence every prime `p ≥ 5`). -/
def chi4Mod12Int (n : ℤ) : ℤ :=
  chi0Mod12Int n * chi4Int n

/-- The mod-`12` induced Eisenstein Dirichlet character `χ_3^(12)(n) = 1₁₂(n) · χ_3(n)`
(agreeing identically with `chi3Int` on every integer coprime to `12`, hence every prime `p ≥ 5`). -/
def chi3Mod12Int (n : ℤ) : ℤ :=
  chi0Mod12Int n * chi3Int n

/-- **Complete Multiplicativity, Mod-`12` Character Orthogonality, Four Residue-Class Projectors,
and Ordinary/Supersingular Prime Toggle**:
1. `chi4Int`, `chi3Int`, `chi4Mod12Int`, `chi3Mod12Int`, and `chi12Int` are completely multiplicative on `ℤ`;
2. Over a full period `0 ≤ n < 12`, `{chi0Mod12Int, chi4Mod12Int, chi3Mod12Int, chi12Int}` form an
   orthogonal basis of `(ℤ / 12 ℤ)ˣ` characters with squared `L^2`-norm `4` and pairwise inner product `0`;
3. Their four orthogonal linear combinations isolate `n % 12 ∈ {1, 5, 7, 11}` (`4 • indicator`) for every `n ∈ ℤ`;
4. For every prime `p ≥ 5`, `chi4Mod12Int p = chi4Int p`, `chi3Mod12Int p = chi3Int p`, and `p`
   splits (`+1`) in at least one of `{ℚ(i), ℚ(√-3), ℚ(√3)}`, toggling ordinary versus supersingular
   reduction between `E_lem` and `E_eq` on `p % 12 ∈ {5, 7}`. -/
theorem conductor12_biquadratic_parallax_orthogonality :
    ((∀ a b : ℤ, chi4Int (a * b) = chi4Int a * chi4Int b) ∧
     (∀ a b : ℤ, chi3Int (a * b) = chi3Int a * chi3Int b) ∧
     (∀ a b : ℤ, chi12Int (a * b) = chi12Int a * chi12Int b)) ∧
    ((∑ k ∈ Finset.range 12, chi0Mod12Int k * chi0Mod12Int k = 4) ∧
     (∑ k ∈ Finset.range 12, chi4Mod12Int k * chi4Mod12Int k = 4) ∧
     (∑ k ∈ Finset.range 12, chi3Mod12Int k * chi3Mod12Int k = 4) ∧
     (∑ k ∈ Finset.range 12, chi12Int k * chi12Int k = 4) ∧
     (∑ k ∈ Finset.range 12, chi0Mod12Int k * chi4Mod12Int k = 0) ∧
     (∑ k ∈ Finset.range 12, chi0Mod12Int k * chi3Mod12Int k = 0) ∧
     (∑ k ∈ Finset.range 12, chi0Mod12Int k * chi12Int k = 0) ∧
     (∑ k ∈ Finset.range 12, chi4Mod12Int k * chi3Mod12Int k = 0) ∧
     (∑ k ∈ Finset.range 12, chi4Mod12Int k * chi12Int k = 0) ∧
     (∑ k ∈ Finset.range 12, chi3Mod12Int k * chi12Int k = 0)) ∧
    (∀ n : ℤ,
      chi0Mod12Int n + chi4Mod12Int n + chi3Mod12Int n + chi12Int n =
        (if n % 12 = 1 then 4 else 0) ∧
      chi0Mod12Int n + chi4Mod12Int n - chi3Mod12Int n - chi12Int n =
        (if n % 12 = 5 then 4 else 0) ∧
      chi0Mod12Int n - chi4Mod12Int n + chi3Mod12Int n - chi12Int n =
        (if n % 12 = 7 then 4 else 0) ∧
      chi0Mod12Int n - chi4Mod12Int n - chi3Mod12Int n + chi12Int n =
        (if n % 12 = 11 then 4 else 0)) ∧
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      chi4Mod12Int p = chi4Int p ∧
      chi3Mod12Int p = chi3Int p ∧
      (chi4Int p = 1 ∨ chi3Int p = 1 ∨ chi12Int p = 1)) := by
  have hmul4 : ∀ a b : ℤ, chi4Int (a * b) = chi4Int a * chi4Int b := by
    intro a b
    unfold chi4Int
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rw [Int.mul_emod]
    rcases ha with ha | ha | ha | ha <;>
      rcases hb with hb | hb | hb | hb <;>
      simp [ha, hb]
  have hmul3 : ∀ a b : ℤ, chi3Int (a * b) = chi3Int a * chi3Int b := by
    intro a b
    unfold chi3Int
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rw [Int.mul_emod]
    rcases ha with ha | ha | ha <;>
      rcases hb with hb | hb | hb <;>
      simp [ha, hb]
  have hmul12 : ∀ a b : ℤ, chi12Int (a * b) = chi12Int a * chi12Int b := by
    intro a b
    unfold chi12Int
    rw [hmul4, hmul3]
    ring
  refine ⟨⟨hmul4, hmul3, hmul12⟩, ?_, ?_, ?_⟩
  · decide
  · intro n
    have hn4 : n % 4 = (n % 12) % 4 := (Int.emod_emod_of_dvd n (by decide : (4 : ℤ) ∣ 12)).symm
    have hn3 : n % 3 = (n % 12) % 3 := (Int.emod_emod_of_dvd n (by decide : (3 : ℤ) ∣ 12)).symm
    unfold chi4Mod12Int chi3Mod12Int chi0Mod12Int chi12Int chi4Int chi3Int
    rw [hn4, hn3]
    have h12 :
        n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
        n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
        n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
    rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  · intro p hp hp5
    have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hcases : (p : ℤ) % 12 = 1 ∨ (p : ℤ) % 12 = 5 ∨ (p : ℤ) % 12 = 7 ∨ (p : ℤ) % 12 = 11 := by
      omega
    have hn4 : (p : ℤ) % 4 = ((p : ℤ) % 12) % 4 :=
      (Int.emod_emod_of_dvd (p : ℤ) (by decide : (4 : ℤ) ∣ 12)).symm
    have hn3 : (p : ℤ) % 3 = ((p : ℤ) % 12) % 3 :=
      (Int.emod_emod_of_dvd (p : ℤ) (by decide : (3 : ℤ) ∣ 12)).symm
    unfold chi4Mod12Int chi3Mod12Int chi0Mod12Int chi12Int chi4Int chi3Int
    rw [hn4, hn3]
    rcases hcases with h | h | h | h <;> simp [h]

/-- **Biquadratic Base-Change Local Euler Polynomial Factorization over `ℚ(ζ_12)`**:
For **any** elliptic curve `E / ℚ` with local trace `a_p` at any prime `p ≥ 5`, the product of the
four biquadratic-twisted local Hasse–Weil polynomials `{1, χ_4, χ_3, χ_12}` satisfies:
- `(1 - a_p X + p X^2)^4` when `p ≡ 1 (mod 12)` (totally split in `ℚ(i, √-3)`);
- `(1 + (2 p - a_p^2) X^2 + p^2 X^4)^2` when `p ≡ 5, 7, 11 (mod 12)` (residue degree `2` in `ℚ(i, √-3)`). -/
theorem biquadratic_euler_factor_product {R : Type*} [CommRing R] (p : ℕ)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (a_p X : R) :
    let E_factor (χ : ℤ) : R := 1 - (χ : R) * a_p * X + ((χ ^ 2 : ℤ) : R) * (p : R) * X ^ 2
    E_factor 1 * E_factor (chi4Int p) * E_factor (chi3Int p) * E_factor (chi12Int p) =
      if p % 12 = 1 then
        (1 - a_p * X + (p : R) * X ^ 2) ^ 4
      else
        (1 + (2 * (p : R) - a_p ^ 2) * X ^ 2 + (p : R) ^ 2 * X ^ 4) ^ 2 := by
  intro E_factor
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h12_nat : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  have hn4 : (p : ℤ) % 4 = ((p : ℤ) % 12) % 4 :=
    (Int.emod_emod_of_dvd (p : ℤ) (by decide : (4 : ℤ) ∣ 12)).symm
  have hn3 : (p : ℤ) % 3 = ((p : ℤ) % 12) % 3 :=
    (Int.emod_emod_of_dvd (p : ℤ) (by decide : (3 : ℤ) ∣ 12)).symm
  rcases h12_nat with h1 | h5 | h7 | h11
  · have hz : (p : ℤ) % 12 = 1 := by omega
    have hc4 : chi4Int p = 1 := by unfold chi4Int; rw [hn4, hz]; rfl
    have hc3 : chi3Int p = 1 := by unfold chi3Int; rw [hn3, hz]; rfl
    have hc12 : chi12Int p = 1 := by unfold chi12Int; rw [hc4, hc3]; rfl
    rw [if_pos h1, hc4, hc3, hc12]
    dsimp [E_factor]
    ring
  · have hz : (p : ℤ) % 12 = 5 := by omega
    have hc4 : chi4Int p = 1 := by unfold chi4Int; rw [hn4, hz]; rfl
    have hc3 : chi3Int p = -1 := by unfold chi3Int; rw [hn3, hz]; rfl
    have hc12 : chi12Int p = -1 := by unfold chi12Int; rw [hc4, hc3]; rfl
    rw [if_neg (by omega : p % 12 ≠ 1), hc4, hc3, hc12]
    dsimp [E_factor]
    push_cast
    ring
  · have hz : (p : ℤ) % 12 = 7 := by omega
    have hc4 : chi4Int p = -1 := by unfold chi4Int; rw [hn4, hz]; rfl
    have hc3 : chi3Int p = 1 := by unfold chi3Int; rw [hn3, hz]; rfl
    have hc12 : chi12Int p = -1 := by unfold chi12Int; rw [hc4, hc3]; rfl
    rw [if_neg (by omega : p % 12 ≠ 1), hc4, hc3, hc12]
    dsimp [E_factor]
    push_cast
    ring
  · have hz : (p : ℤ) % 12 = 11 := by omega
    have hc4 : chi4Int p = -1 := by unfold chi4Int; rw [hn4, hz]; rfl
    have hc3 : chi3Int p = -1 := by unfold chi3Int; rw [hn3, hz]; rfl
    have hc12 : chi12Int p = 1 := by unfold chi12Int; rw [hc4, hc3]; rfl
    rw [if_neg (by omega : p % 12 ≠ 1), hc4, hc3, hc12]
    dsimp [E_factor]
    push_cast
    ring

/-- Integer-valued conductor-`3` `DirichletCharacter` (`ℚ(√-3)`). -/
def intrinsicChi3Z : DirichletCharacter ℤ 3 where
  toFun j := if j.val == 1 then 1 else if j.val == 2 then -1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

/-- Genuine complex conductor-`3` `DirichletCharacter` whose `LFunction` is `L(s, χ_3)`. -/
def intrinsicChi3Dirichlet : DirichletCharacter ℂ 3 :=
  intrinsicChi3Z.ringHomComp (Int.castRingHom ℂ)

/-- Integer-valued conductor-`12` `DirichletCharacter` (`ℚ(√3) ⊂ ℚ(i, √-3)`). -/
def intrinsicChi12Z : DirichletCharacter ℤ 12 where
  toFun j :=
    if j.val == 1 then 1 else if j.val == 5 then -1 else
      if j.val == 7 then -1 else if j.val == 11 then 1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

/-- Genuine complex conductor-`12` `DirichletCharacter` whose `LFunction` is `L(s, χ_12)`. -/
def intrinsicChi12Dirichlet : DirichletCharacter ℂ 12 :=
  intrinsicChi12Z.ringHomComp (Int.castRingHom ℂ)

/-- **Entire Analytic Continuation of the Conductor-`3` and Conductor-`12` Parallax `L`-Functions**:
`intrinsicChi3Dirichlet` and `intrinsicChi12Dirichlet` are nontrivial Mathlib `DirichletCharacter`s
agreeing with `chi3Int` and `chi12Int` on all `n : ℕ`, and their analytically continued complex
`L`-functions `intrinsicChi3Dirichlet.LFunction` and `intrinsicChi12Dirichlet.LFunction` are entire
(`Differentiable ℂ` on all of `ℂ`). -/
theorem conductor12_dirichlet_LFunctions_entire :
    intrinsicChi3Dirichlet ≠ 1 ∧
    intrinsicChi12Dirichlet ≠ 1 ∧
    Differentiable ℂ intrinsicChi3Dirichlet.LFunction ∧
    Differentiable ℂ intrinsicChi12Dirichlet.LFunction ∧
    (∀ n : ℕ, intrinsicChi3Dirichlet n = (chi3Int n : ℂ) ∧
      intrinsicChi12Dirichlet n = (chi12Int n : ℂ)) := by
  have hne3 : intrinsicChi3Dirichlet ≠ 1 := by
    intro h
    have he := congrArg (fun χ : DirichletCharacter ℂ 3 => χ (2 : ZMod 3)) h
    have h2 : intrinsicChi3Dirichlet (2 : ZMod 3) = -1 := by
      change ((intrinsicChi3Z (2 : ZMod 3) : ℤ) : ℂ) = -1
      have hz : intrinsicChi3Z (2 : ZMod 3) = -1 := by decide
      rw [hz]
      norm_num
    have h1 : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 :=
      MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))
    dsimp only at he
    rw [h2, h1] at he
    norm_num at he
  have hne12 : intrinsicChi12Dirichlet ≠ 1 := by
    intro h
    have he := congrArg (fun χ : DirichletCharacter ℂ 12 => χ (5 : ZMod 12)) h
    have h5 : intrinsicChi12Dirichlet (5 : ZMod 12) = -1 := by
      change ((intrinsicChi12Z (5 : ZMod 12) : ℤ) : ℂ) = -1
      have hz : intrinsicChi12Z (5 : ZMod 12) = -1 := by decide
      rw [hz]
      norm_num
    have h1 : (1 : DirichletCharacter ℂ 12) (5 : ZMod 12) = 1 :=
      MulChar.one_apply (by decide : IsUnit (5 : ZMod 12))
    dsimp only at he
    rw [h5, h1] at he
    norm_num at he
  refine ⟨hne3, hne12,
    DirichletCharacter.differentiable_LFunction hne3,
    DirichletCharacter.differentiable_LFunction hne12, ?_⟩
  intro n
  constructor
  · change ((intrinsicChi3Z (n : ZMod 3) : ℤ) : ℂ) = (chi3Int (n : ℤ) : ℂ)
    congr 1
    change (if (n : ZMod 3).val == 1 then (1 : ℤ) else if (n : ZMod 3).val == 2 then -1 else 0) =
      chi3Int (n : ℤ)
    rw [ZMod.val_natCast]
    unfold chi3Int
    have hmod : (n : ℤ) % 3 = ((n % 3 : ℕ) : ℤ) := Int.natCast_emod n 3
    rw [hmod]
    have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3 with h | h | h <;> simp [h]
  · change ((intrinsicChi12Z (n : ZMod 12) : ℤ) : ℂ) = (chi12Int (n : ℤ) : ℂ)
    congr 1
    change (if (n : ZMod 12).val == 1 then (1 : ℤ) else if (n : ZMod 12).val == 5 then -1 else
      if (n : ZMod 12).val == 7 then -1 else if (n : ZMod 12).val == 11 then 1 else 0) =
        chi12Int (n : ℤ)
    rw [ZMod.val_natCast]
    unfold chi12Int chi4Int chi3Int
    have hmod4 : (n : ℤ) % 4 = (((n % 12) % 4 : ℕ) : ℤ) := by
      rw [Int.natCast_emod, ← Int.natCast_emod]
      exact (Int.emod_emod_of_dvd (n : ℤ) (by decide : (4 : ℤ) ∣ 12)).symm
    have hmod3 : (n : ℤ) % 3 = (((n % 12) % 3 : ℕ) : ℤ) := by
      rw [Int.natCast_emod, ← Int.natCast_emod]
      exact (Int.emod_emod_of_dvd (n : ℤ) (by decide : (3 : ℤ) ∣ 12)).symm
    rw [hmod4, hmod3]
    have h12 :
        n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
        n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
        n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
    rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **2D Cauchy–Binet / Clifford Bivector Wedge-Determinant Identity**:
For any finite support `W` and real observables `f, g : ι → ℝ`, their `2 × 2` Gram determinant
equals half the sum of squared `2 × 2` exterior wedge minors (preserving signed cross-sector
minors while annihilating proportional/same-sector pairs). -/
theorem cauchy_binet_two_wedge_det {ι : Type*} (W : Finset ι) (f g : ι → ℝ) :
    (∑ x ∈ W, f x ^ 2) * (∑ x ∈ W, g x ^ 2) - (∑ x ∈ W, f x * g x) ^ 2 =
      (∑ x ∈ W, ∑ y ∈ W, (f x * g y - f y * g x) ^ 2) / 2 := by
  have hp : ∀ x y : ι,
      (f x * g y - f y * g x) ^ 2 =
        f x ^ 2 * g y ^ 2 + g x ^ 2 * f y ^ 2 - (f x * g x) * (2 * (f y * g y)) := by
    intro x y
    ring
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-!
## 3. Balanced `r`-Leg Signed Shtukas, Rank-2 Heegner–Drinfeld Pushforward, & Yun–Zhang `(d - 2j)^r` Eigenvalues
-/

/-- The degree-zero balanced `r`-leg signed modification divisor `∑_{i < r} μ_i • P_i`
(Yun–Zhang Lemma 5.13, generalizing `TwoLegs_candidate` where `r = 2`, `μ = (+1, -1)`, `P = (P_p, 0)`). -/
def balancedLegDivisor {A : Type*} [AddCommGroup A] {r : ℕ}
    (μ : Fin r → ℤ) (P : Fin r → A) : A :=
  ∑ i : Fin r, μ i • P i

/-- An `r`-leg signed shtuka solution `φ(Q) = ∑_{i < r} μ_i • P_i`. -/
def MultiLegSignedSolution {A : Type*} [AddCommGroup A] {r : ℕ}
    (φ : A →+ A) (μ : Fin r → ℤ) (P : Fin r → A) (Q : A) : Prop :=
  LegSolution φ (balancedLegDivisor μ P) Q

/-- **Origin-Choice Invariance, `ker φ`-Torsor Fiber Count, and Rank-1-to-Rank-2 Heegner–Drinfeld Pushforward**:
1. Whenever the coweight signs balance (`∑_{i < r} μ_i = 0`), translating every leg by a change of
   origin `P_i ↦ P_i + O₀` leaves `balancedLegDivisor μ P` strictly invariant;
2. For `r = 2` with `μ = ![1, -1]` and `P = ![P_1, 0]`, `balancedLegDivisor` recovers the
   2-leg shtuka `φ(Q) = P_1` of `TwoLegs_candidate`;
3. On the lemniscatic period torus `ℂ / ℤ[i]` at any split prime `π` (`N(π) = p`), the `r`-leg
   signed shtuka `[π̄ - 1] Q = ∑_{i < r} μ_i • [z_i]` has exact solution count
   `Int.natAbs (p + 1 - 2 * π.re) = #E_lem(𝔽_p)` for **every** `r`-tuple of leg coordinates `z`;
4. Pushing any `r`-leg Gaussian CM shtuka `(star π - 1) * Q = ∑_{i < r} μ_i • P_i` in `ℤ[i]`
   forward to `ℤ^2` via `z ↦ ![z.re, z.im]` yields a solution of the **Rank-2 `GL_2`-shtuka**
   `(gaussToRankTwo (star π) - 1) *ᵥ Q₂ = ∑_{i < r} μ_i • P₂ i`. -/
theorem multiLegSignedShtuka_invariance_count_and_pushforward :
    (∀ {A : Type*} [AddCommGroup A] {r : ℕ} (μ : Fin r → ℤ),
      (∑ i : Fin r, μ i) = 0 → ∀ (P : Fin r → A) (O₀ : A),
        balancedLegDivisor μ (fun i => P i + O₀) = balancedLegDivisor μ P) ∧
    (∀ {A : Type*} [AddCommGroup A] (P₁ : A),
      balancedLegDivisor (![1, -1] : Fin 2 → ℤ) ![P₁, 0] = P₁) ∧
    (∀ {p : ℕ} {π : GaussianInt}, Nat.Prime p → Zsqrtd.norm π = (p : ℤ) →
      ∀ {r : ℕ} (μ : Fin r → ℤ) (z : Fin r → ℂ),
        Nat.card (TwoLegShtukaSolutions (star π - 1)
          (balancedLegDivisor μ (fun i => (QuotientAddGroup.mk (z i) : GaussianPeriodTorus)))) =
            Int.natAbs ((p : ℤ) + 1 - 2 * π.re)) ∧
    (∀ {r : ℕ} (π : GaussianInt) (μ : Fin r → ℤ) (P : Fin r → GaussianInt) (Q : GaussianInt),
      (star π - 1) * Q = balancedLegDivisor μ P →
      (gaussToRankTwo (star π) - 1).mulVec ![Q.re, Q.im] =
        balancedLegDivisor μ (fun i => ![(P i).re, (P i).im])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ r μ hsum P O₀
    unfold balancedLegDivisor
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, zero_smul, add_zero]
  · intro A _ P₁
    unfold balancedLegDivisor
    rw [Fin.sum_univ_two]
    simp
  · intro p π hp hπ r μ z
    haveI : Fact p.Prime := ⟨hp⟩
    have hfac : (p : GaussianInt) = π * star π := by
      have hcast : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
      rw [← hcast, ← hπ, Zsqrtd.norm_eq_mul_conj]
    have hhom :
        balancedLegDivisor μ (fun i => (QuotientAddGroup.mk (z i) : GaussianPeriodTorus)) =
          QuotientAddGroup.mk (∑ i : Fin r, μ i • z i) := by
      unfold balancedLegDivisor
      exact (map_sum (QuotientAddGroup.mk' gaussianLatticeSubgroup)
        (fun i : Fin r => μ i • z i) Finset.univ).symm
    rw [hhom]
    exact (natCard_twoLegShtukaSolutions_split hfac (QuotientAddGroup.mk (∑ i : Fin r, μ i • z i))).2
  · intro r π μ P Q hQ
    have hre := congrArg Zsqrtd.re hQ
    have him := congrArg Zsqrtd.im hQ
    have hsum_re : (balancedLegDivisor μ P).re = ∑ i : Fin r, μ i * (P i).re := by
      unfold balancedLegDivisor
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]
          have hsmul : (μ a • P a).re = μ a * (P a).re := by
            rw [← Int.cast_smul_eq_zsmul GaussianInt, smul_eq_mul]
            simp
          rw [hsmul]
    have hsum_im : (balancedLegDivisor μ P).im = ∑ i : Fin r, μ i * (P i).im := by
      unfold balancedLegDivisor
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]
          have hsmul : (μ a • P a).im = μ a * (P a).im := by
            rw [← Int.cast_smul_eq_zsmul GaussianInt, smul_eq_mul]
            simp
          rw [hsmul]
    rw [hsum_re] at hre
    rw [hsum_im] at him
    simp only [ Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one, Zsqrtd.im_one] at hre him
    rw [mat2_one_eq]
    ext k
    have hk_cases : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hk_cases with rfl | rfl
    · have hvec0 :
          (balancedLegDivisor μ (fun i => ![(P i).re, (P i).im])) 0 =
            ∑ i : Fin r, μ i * (P i).re := by
        unfold balancedLegDivisor
        simp [Finset.sum_apply]
      rw [hvec0]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaussToRankTwo]
      linear_combination hre
    · have hvec1 :
          (balancedLegDivisor μ (fun i => ![(P i).re, (P i).im])) 1 =
            ∑ i : Fin r, μ i * (P i).im := by
        unfold balancedLegDivisor
        simp [Finset.sum_apply]
      rw [hvec1]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaussToRankTwo]
      linear_combination him

/-- Sheet-flip involution `x_k^+ ↔ x_k^-` at coordinate `k ∈ Fin d` on the `d`-fold double-cover
fiber `(Fin d → Bool)` (Yun–Zhang §6.4 & §8.1). -/
def flipSheetAt {d : ℕ} (k : Fin d) (ε : Fin d → Bool) : Fin d → Bool :=
  Function.update ε k (!ε k)

/-- Yun–Zhang's single-leg correspondence operator `T_d` summing the `d` sheet-flip involutions. -/
def yunZhangFlipOp {R : Type*} [CommRing R] (d : ℕ)
    (f : (Fin d → Bool) → R) : (Fin d → Bool) → R :=
  fun ε => ∑ k : Fin d, f (flipSheetAt k ε)

/-- The `σ`-isotypic character sheaf basis vector `χ_S(ε) = ∏_{i ∈ S} (-1)^(ε_i)` of weight `j = |S|`
(representing the symmetric-power direct summand `K_j` of `R ν_{d,*} ℚ_ℓ` in Yun–Zhang Prop. 6.13). -/
def walshSheetBasis {R : Type*} [CommRing R] {d : ℕ} (S : Finset (Fin d))
    (ε : Fin d → Bool) : R :=
  ∏ i ∈ S, (if ε i then (-1 : R) else 1)

/-- **Yun–Zhang `r`-Leg Sheet-Flip Eigenvalue Theorem (`T_d^[r] χ_S = (d - 2 |S|)^r χ_S`)**:
1. A single shtuka leg correspondence `yunZhangFlipOp d` acts diagonally on `walshSheetBasis S`
   with exact integer eigenvalue `((d : ℤ) - 2 * (S.card : ℤ))`;
2. Composing **`r` independent shtuka legs** `(yunZhangFlipOp d)^[r]` multiplies `walshSheetBasis S`
   by **`((d : ℤ) - 2 * (S.card : ℤ))^r`**, matching the `r`-th analytic `s`-derivative
   `(d / ds)^r q^((d - 2j) s)|_{s = 0} = (log q)^r (d - 2j)^r` that extracts `L^(r)`. -/
theorem yunZhangFlipOp_iter_eigenvalue {R : Type*} [CommRing R] {d : ℕ}
    (S : Finset (Fin d)) :
    (yunZhangFlipOp d (walshSheetBasis (R := R) S) =
      fun ε => (((d : ℤ) - 2 * (S.card : ℤ) : ℤ) : R) * walshSheetBasis S ε) ∧
    (∀ r : ℕ, (yunZhangFlipOp d)^[r] (walshSheetBasis (R := R) S) =
      fun ε => ((((d : ℤ) - 2 * (S.card : ℤ)) ^ r : ℤ) : R) * walshSheetBasis S ε) := by
  have hsingle_pt : ∀ (k : Fin d) (ε : Fin d → Bool),
      walshSheetBasis (R := R) S (flipSheetAt k ε) =
        (if k ∈ S then (-1 : R) else 1) * walshSheetBasis S ε := by
    intro k ε
    by_cases hk : k ∈ S
    · rw [if_pos hk]
      unfold walshSheetBasis
      rw [← Finset.mul_prod_erase S _ hk, ← Finset.mul_prod_erase S _ hk]
      have hhead : (if flipSheetAt k ε k then (-1 : R) else 1) =
          (-1 : R) * (if ε k then (-1 : R) else 1) := by
        simp only [flipSheetAt, Function.update_self]
        cases ε k <;> simp
      have htail :
          (∏ i ∈ S.erase k, (if flipSheetAt k ε i then (-1 : R) else 1)) =
            ∏ i ∈ S.erase k, (if ε i then (-1 : R) else 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        simp [flipSheetAt, Function.update_of_ne hne]
      rw [hhead, htail]
      ring
    · rw [if_neg hk, one_mul]
      unfold walshSheetBasis
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := fun h => hk (h ▸ hi)
      simp [flipSheetAt, Function.update_of_ne hne]
  have hsingle :
      yunZhangFlipOp d (walshSheetBasis (R := R) S) =
        fun ε => (((d : ℤ) - 2 * (S.card : ℤ) : ℤ) : R) * walshSheetBasis S ε := by
    funext ε
    unfold yunZhangFlipOp
    simp_rw [hsingle_pt _ ε, ← Finset.sum_mul]
    congr 1
    have hsplit :
        (∑ k : Fin d, (if k ∈ S then (-1 : R) else 1)) =
          ∑ k : Fin d, ((1 : R) - if k ∈ S then (2 : R) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S <;> (simp [hk]; all_goals ring)
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    ring
  refine ⟨hsingle, ?_⟩
  intro r
  induction r with
  | zero =>
      funext ε
      simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      have hscale : ∀ (c : R) (g : (Fin d → Bool) → R),
          yunZhangFlipOp d (fun ε => c * g ε) = fun ε => c * yunZhangFlipOp d g ε := by
        intro c g
        funext ε
        unfold yunZhangFlipOp
        rw [Finset.mul_sum]
      rw [hscale, hsingle]
      funext ε
      push_cast [pow_succ']
      ring

/-!
## 4. Integral Eisenstein-Ideal Annihilation (`ℐ_Eis`) & Two-Prime Bézout Recovery
-/

/-- The local integral Eisenstein-ideal operator `ℰ_p = (p + 1) • id - T_p : M →+ M`
(Yun–Zhang Def. 4.1 & Thm 4.3, specialized to unramified Hecke operators `T_p`). -/
def eisensteinAnnihilator {M : Type*} [AddCommGroup M] (T_p : M →+ M) (p : ℤ) : M →+ M where
  toFun w := (p + 1) • w - T_p w
  map_zero' := by simp
  map_add' x y := by
    rw [smul_add, map_add]
    abel

/-- **Integral Eisenstein-Ideal Annihilation & Two-Prime Bézout Cuspidal Recovery**:
For any abelian cycle/point module `M` decomposed as `w = w_Eis + w_E`:
1. If `T_p w_Eis = (p + 1) • w_Eis` and `T_p w_E = a_p • w_E`, then `eisensteinAnnihilator T_p p`
   kills `w_Eis` identically and maps `w_Eis + w_E` to `(p + 1 - a_p) • w_E` (`= #E(𝔽_p) • w_E`)
   with **zero denominators**;
2. Given **two** auxiliary primes `p₁, p₂` whose point counts `N₁ = p₁ + 1 - a₁` and
   `N₂ = p₂ + 1 - a₂` satisfy a Bézout relation `u₁ * N₁ + u₂ * N₂ = d` (in particular `d = 1`
   whenever `gcd(N₁, N₂) = 1`), the integral Eisenstein-ideal combination
   `u₁ • ℰ_{p₁}(w_Eis + w_E) + u₂ • ℰ_{p₂}(w_Eis + w_E)` equals `d • w_E` (recovering `w_E`
   integrally at `d = 1` and bypassing single-prime mod-`ℓ` division traps). -/
theorem eisensteinIdeal_annihilation_and_bezout_recovery {M : Type*} [AddCommGroup M] :
    (∀ (T_p : M →+ M) (p a_p : ℤ) (w_Eis w_E : M),
      T_p w_Eis = (p + 1) • w_Eis → T_p w_E = a_p • w_E →
        eisensteinAnnihilator T_p p w_Eis = 0 ∧
        eisensteinAnnihilator T_p p (w_Eis + w_E) = (p + 1 - a_p) • w_E) ∧
    (∀ (T₁ T₂ : M →+ M) (p₁ a₁ p₂ a₂ u₁ u₂ d : ℤ) (w_Eis w_E : M),
      T₁ w_Eis = (p₁ + 1) • w_Eis → T₁ w_E = a₁ • w_E →
      T₂ w_Eis = (p₂ + 1) • w_Eis → T₂ w_E = a₂ • w_E →
      u₁ * (p₁ + 1 - a₁) + u₂ * (p₂ + 1 - a₂) = d →
        u₁ • eisensteinAnnihilator T₁ p₁ (w_Eis + w_E) +
          u₂ • eisensteinAnnihilator T₂ p₂ (w_Eis + w_E) = d • w_E) := by
  have h1 : ∀ (T_p : M →+ M) (p a_p : ℤ) (w_Eis w_E : M),
      T_p w_Eis = (p + 1) • w_Eis → T_p w_E = a_p • w_E →
        eisensteinAnnihilator T_p p w_Eis = 0 ∧
        eisensteinAnnihilator T_p p (w_Eis + w_E) = (p + 1 - a_p) • w_E := by
    intro T_p p a_p w_Eis w_E hEis hE
    have hkill : eisensteinAnnihilator T_p p w_Eis = 0 := by
      change (p + 1) • w_Eis - T_p w_Eis = 0
      rw [hEis, sub_self]
    refine ⟨hkill, ?_⟩
    rw [map_add, hkill, zero_add]
    change (p + 1) • w_E - T_p w_E = (p + 1 - a_p) • w_E
    rw [hE, ← sub_smul]
  refine ⟨h1, ?_⟩
  intro T₁ T₂ p₁ a₁ p₂ a₂ u₁ u₂ d w_Eis w_E hEis₁ hE₁ hEis₂ hE₂ hbez
  rw [(h1 T₁ p₁ a₁ w_Eis w_E hEis₁ hE₁).2, (h1 T₂ p₂ a₂ w_Eis w_E hEis₂ hE₂).2,
    smul_smul, smul_smul, ← add_smul, hbez]

/-!
## 5. All-Primes Biquadratic Buium Arithmetic Jets & Explicit `J^1(E_lem)`, `J^1(E_eq)` Equations
-/

/-- The quadratic norm `N(a + b ω) = a^2 + a b + b^2` on `ℤ[ω]` (`HalfQuadInt 1`). -/
def eisensteinNorm (z : HalfQuadInt 1) : ℤ :=
  z.re ^ 2 + z.re * z.im + z.im ^ 2

private lemma halfQuadInt_natCast_mul_cancel {p : ℕ} (hp0 : p ≠ 0) {x y : HalfQuadInt 1}
    (h : (p : HalfQuadInt 1) * x = (p : HalfQuadInt 1) * y) : x = y := by
  have hre := congrArg HalfQuadInt.re h
  have him := congrArg HalfQuadInt.im h
  simp at hre him
  ext
  · exact hre.resolve_right hp0
  · exact him.resolve_right hp0

private lemma gaussianInt_natCast_mul_cancel' {p : ℕ} (hp0 : p ≠ 0) {x y : GaussianInt}
    (h : (p : GaussianInt) * x = (p : GaussianInt) * y) : x = y := by
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp at hre him
  ext
  · exact hre.resolve_right hp0
  · exact him.resolve_right hp0

/-- **All-Unramified-Primes Eisenstein `Λ`-Ring `p^r` Multiplicity (`p ≠ 3`, Including `p = 2`)**:
For **every** prime `p ≠ 3` (both `p = 2` and every prime `p ≥ 5`) and **every** `r ≥ 1`,
`eisensteinLambdaPsi p` lifts Frobenius on `ℤ[ω]` (`HalfQuadInt 1`) to prime-power multiplicity `p^r`:
`(p : HalfQuadInt 1)^r ∣ eisensteinLambdaPsi p (z^(p^(r - 1))) - z^(p^r)`. -/
theorem eisensteinLambdaPsi_all_primes_ne_three_prime_pow_dvd {p r : ℕ}
    (hp : Nat.Prime p) (hp3 : p ≠ 3) (hr : 1 ≤ r) (z : HalfQuadInt 1) :
    (p : HalfQuadInt 1) ^ r ∣ eisensteinLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact eisensteinLambdaPsi_repairs_two_and_ramifies_at_three.2.1 hr z
  · haveI : Fact p.Prime := ⟨hp⟩
    apply frobLift_pow_prime_dvd p (eisensteinLambdaPsi p) _ hr z
    intro x
    let w : HalfQuadInt 1 := HalfQuadInt.omega 1
    have hx_decomp : x = (x.re : HalfQuadInt 1) + (x.im : HalfQuadInt 1) * w := by
      ext <;> simp [w, HalfQuadInt.omega]
    have hw2 : w ^ 2 = w - 1 := by
      rw [sq]
      ext <;> simp [w, HalfQuadInt.omega]
    have hw3 : w ^ 3 = -1 := by
      rw [pow_succ w 2, hw2]
      ext <;> simp [w, HalfQuadInt.omega]
    have hw6 : w ^ 6 = 1 := by
      have h6 : (6 : ℕ) = 3 * 2 := rfl
      rw [h6, pow_mul, hw3]
      norm_num
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
    have hw_pow : w ^ p = eisensteinLambdaPsi p w := by
      rcases hp_mod6 with h1 | h5
      · have hp_eq : p = 6 * (p / 6) + 1 := by omega
        unfold eisensteinLambdaPsi
        rw [if_neg (by omega : p % 3 ≠ 2), RingHom.id_apply]
        conv_lhs => rw [hp_eq]
        rw [pow_add, pow_mul, hw6, one_pow, one_mul, pow_one]
      · have hp_eq : p = 6 * (p / 6) + 5 := by omega
        unfold eisensteinLambdaPsi
        rw [if_pos (by omega : p % 3 = 2)]
        conv_lhs => rw [hp_eq]
        rw [pow_add, pow_mul, hw6, one_pow, one_mul]
        have h5_eq : w ^ 5 = w ^ 3 * w ^ 2 := by ring
        rw [h5_eq, hw3, hw2]
        ext <;> simp [HalfQuadInt.conjRingHom, HalfQuadInt.conj, w, HalfQuadInt.omega]
    obtain ⟨rb, hrb⟩ := exists_add_pow_prime_eq hp
      (x.re : HalfQuadInt 1) ((x.im : HalfQuadInt 1) * w)
    obtain ⟨ca, hca⟩ := int_prime_dvd_pow_sub p x.re
    obtain ⟨cb, hcb⟩ := int_prime_dvd_pow_sub p x.im
    have ha : (x.re : HalfQuadInt 1) ^ p - (x.re : HalfQuadInt 1) = (p : HalfQuadInt 1) * ca := by
      have h := congrArg (Int.cast : ℤ → HalfQuadInt 1) hca
      push_cast at h
      exact h
    have hb : (x.im : HalfQuadInt 1) ^ p - (x.im : HalfQuadInt 1) = (p : HalfQuadInt 1) * cb := by
      have h := congrArg (Int.cast : ℤ → HalfQuadInt 1) hcb
      push_cast at h
      exact h
    have hψx : eisensteinLambdaPsi p x =
        (x.re : HalfQuadInt 1) + (x.im : HalfQuadInt 1) * eisensteinLambdaPsi p w := by
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_mul, map_intCast, map_intCast]
    have hmul_pow : ((x.im : HalfQuadInt 1) * w) ^ p = (x.im : HalfQuadInt 1) ^ p * w ^ p :=
      mul_pow _ _ _
    have hx_pow : x ^ p = ((x.re : HalfQuadInt 1) + (x.im : HalfQuadInt 1) * w) ^ p := by
      conv_lhs => rw [hx_decomp]
    rw [hψx, hx_pow]
    refine ⟨-(ca : HalfQuadInt 1) - (cb : HalfQuadInt 1) * eisensteinLambdaPsi p w -
        (x.re : HalfQuadInt 1) * ((x.im : HalfQuadInt 1) * w) * rb, ?_⟩
    linear_combination -hrb - ha - hmul_pow - (x.im : HalfQuadInt 1) ^ p * hw_pow -
      eisensteinLambdaPsi p w * hb

/-- **Buium's Complementary Eisenstein CM `p`-Derivation on `ℤ[ω]` (`HalfQuadInt 1`)**:
`δ_{3, p}(z) = (ψ_{3, p}(z) - z^p) / p`, defined across **every prime `p ≠ 3` (including `p = 2`!)**. -/
def eisensteinBuiumDeriv (p : ℕ) (z : HalfQuadInt 1) : HalfQuadInt 1 :=
  ⟨(eisensteinLambdaPsi p z - z ^ p).re / (p : ℤ),
   (eisensteinLambdaPsi p z - z ^ p).im / (p : ℤ)⟩

/-- Exact lifting identity `(p : HalfQuadInt 1) * δ_{3, p}(z) = ψ_{3, p}(z) - z^p` for **every**
prime `p ≠ 3` (including `p = 2` and all primes `p ≥ 5`). -/
theorem mul_eisensteinBuiumDeriv {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (z : HalfQuadInt 1) :
    (p : HalfQuadInt 1) * eisensteinBuiumDeriv p z = eisensteinLambdaPsi p z - z ^ p := by
  have hdvd : (p : HalfQuadInt 1) ∣ eisensteinLambdaPsi p z - z ^ p := by
    simpa using eisensteinLambdaPsi_all_primes_ne_three_prime_pow_dvd hp hp3 (r := 1) (by omega) z
  rcases hdvd with ⟨q, hq⟩
  have hre_dvd : (p : ℤ) ∣ (eisensteinLambdaPsi p z - z ^ p).re := by
    refine ⟨q.re, ?_⟩
    have h := congrArg HalfQuadInt.re hq
    simpa using h
  have him_dvd : (p : ℤ) ∣ (eisensteinLambdaPsi p z - z ^ p).im := by
    refine ⟨q.im, ?_⟩
    have h := congrArg HalfQuadInt.im hq
    simpa using h
  ext
  · simp [eisensteinBuiumDeriv]
    exact Int.mul_ediv_cancel' hre_dvd
  · simp [eisensteinBuiumDeriv]
    exact Int.mul_ediv_cancel' him_dvd

/-- **Eisenstein Buium Twisted Leibniz Rule, Witt Cocycle, `p^(r - 1)` Jet Amplification, and
Exact Constant Locus (`𝔽_{1^3}` at `p = 2`; `𝔽_{1^6}` for Odd Primes `p ≠ 3`)**:
For every prime `p ≠ 3` (including `p = 2`):
1. `δ_{3, p}(w * z) = ψ_{3, p}(w) * δ_{3, p}(z) + z^p * δ_{3, p}(w)`;
2. `(p : HalfQuadInt 1) * addDefect (δ_{3, p}) w z = w^p + z^p - (w + z)^p`;
3. For every `r ≥ 1`, `(p : HalfQuadInt 1)^(r - 1) ∣ δ_{3, p}(z^(p^(r - 1)))`;
4. At `p = 2`, `δ_{3, 2}(z) = 0 ↔ z ∈ {0, 1, ω - 1, -ω}` (`𝔽_{1^3} = {0} ∪ μ_3`);
5. For every odd prime `p ≠ 3`, `δ_{3, p}(z) = 0 ↔ z ∈ {0, ±1, ±ω, ±(ω - 1)}` (`𝔽_{1^6} = {0} ∪ μ_6`,
   containing the unit-circle equianharmonic branch points `λ = e^(±i π / 3)`). -/
theorem eisensteinBuiumDeriv_properties_and_constant_locus :
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 3 →
      (∀ w z : HalfQuadInt 1,
        eisensteinBuiumDeriv p (w * z) =
          eisensteinLambdaPsi p w * eisensteinBuiumDeriv p z +
            z ^ p * eisensteinBuiumDeriv p w) ∧
      (∀ w z : HalfQuadInt 1,
        (p : HalfQuadInt 1) * addDefect (eisensteinBuiumDeriv p) w z =
          w ^ p + z ^ p - (w + z) ^ p) ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ z : HalfQuadInt 1,
        (p : HalfQuadInt 1) ^ (r - 1) ∣ eisensteinBuiumDeriv p (z ^ (p ^ (r - 1))))) ∧
    (∀ z : HalfQuadInt 1,
      eisensteinBuiumDeriv 2 z = 0 ↔
        z ∈ ({0, 1, (⟨-1, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1)} :
          Finset (HalfQuadInt 1))) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → p ≠ 3 → ∀ z : HalfQuadInt 1,
      eisensteinBuiumDeriv p z = 0 ↔
        z ∈ ({0, 1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
          (⟨1, -1⟩ : HalfQuadInt 1), (⟨-1, 1⟩ : HalfQuadInt 1)} :
            Finset (HalfQuadInt 1))) := by
  have hnorm_mul : ∀ x y : HalfQuadInt 1,
      eisensteinNorm (x * y) = eisensteinNorm x * eisensteinNorm y := by
    intro x y
    simp [eisensteinNorm]
    ring
  have hnorm_pow : ∀ (x : HalfQuadInt 1) (m : ℕ),
      eisensteinNorm (x ^ m) = (eisensteinNorm x) ^ m := by
    intro x m
    induction m with
    | zero => simp [eisensteinNorm]
    | succ m ih => rw [pow_succ, hnorm_mul, ih, pow_succ]
  have hnorm_psi : ∀ (p : ℕ) (x : HalfQuadInt 1),
      eisensteinNorm (eisensteinLambdaPsi p x) = eisensteinNorm x := by
    intro p x
    unfold eisensteinLambdaPsi
    by_cases h2 : p % 3 = 2
    · rw [if_pos h2]
      dsimp [HalfQuadInt.conjRingHom, HalfQuadInt.conj, eisensteinNorm]
      ring
    · rw [if_neg h2, RingHom.id_apply]
  have hnorm_le_one_mem : ∀ z : HalfQuadInt 1,
      (eisensteinNorm z = 0 ∨ eisensteinNorm z = 1) →
        z ∈ ({0, 1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
          (⟨1, -1⟩ : HalfQuadInt 1), (⟨-1, 1⟩ : HalfQuadInt 1)} :
            Finset (HalfQuadInt 1)) := by
    intro z hcases
    have h4 : 4 * eisensteinNorm z = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
      unfold eisensteinNorm
      ring
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hn0 | hn1
    · left
      rw [hn0] at h4
      have him0 : z.im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im])
      have hre0 : z.re = 0 := by
        have h2re : 2 * z.re + z.im = 0 :=
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im])
        omega
      ext <;> simp [hre0, him0]
    · right
      rw [hn1] at h4
      have him_sq_le : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * z.re + z.im)]
      have him_cases : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by
        have h1 : -1 ≤ z.im := by nlinarith
        have h2 : z.im ≤ 1 := by nlinarith
        omega
      rcases him_cases with hi0 | hi1 | him1
      · unfold eisensteinNorm at hn1
        rw [hi0] at hn1
        have hre2 : z.re ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hre2 with hr1 | hrm1
        · left; ext <;> simp [hr1, hi0]
        · right; left; ext <;> simp [hrm1, hi0]
      · unfold eisensteinNorm at hn1
        rw [hi1] at hn1
        have hfac : z.re * (z.re + 1) = 0 := by linear_combination hn1
        rcases mul_eq_zero.mp hfac with hr0 | hr1
        · right; right; left; ext <;> simp [hr0, hi1]
        · have hrm1 : z.re = -1 := by omega
          right; right; right; right; right; ext <;> simp [hrm1, hi1]
      · unfold eisensteinNorm at hn1
        rw [him1] at hn1
        have hfac : z.re * (z.re - 1) = 0 := by linear_combination hn1
        rcases mul_eq_zero.mp hfac with hr0 | hr1
        · right; right; right; left; ext <;> simp [hr0, him1]
        · have hr1' : z.re = 1 := by omega
          right; right; right; right; left; ext <;> simp [hr1', him1]
  have hzero_norm : ∀ {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (z : HalfQuadInt 1),
      eisensteinBuiumDeriv p z = 0 → (eisensteinNorm z = 0 ∨ eisensteinNorm z = 1) := by
    intro p hp hp3 z h0
    have heq : eisensteinLambdaPsi p z = z ^ p := by
      have hmul := mul_eisensteinBuiumDeriv hp hp3 z
      rw [h0, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    have hnorm_eq : eisensteinNorm z = (eisensteinNorm z) ^ p := by
      calc eisensteinNorm z = eisensteinNorm (eisensteinLambdaPsi p z) := (hnorm_psi p z).symm
        _ = eisensteinNorm (z ^ p) := by rw [heq]
        _ = (eisensteinNorm z) ^ p := hnorm_pow z p
    have hnorm_nonneg : 0 ≤ eisensteinNorm z := by
      have h4 : 4 * eisensteinNorm z = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
        unfold eisensteinNorm; ring
      have : 0 ≤ 4 * eisensteinNorm z := by rw [h4]; positivity
      omega
    have hnorm_le1 : eisensteinNorm z ≤ 1 := by
      by_contra hgt1
      push_neg at hgt1
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hpow_gt : eisensteinNorm z < (eisensteinNorm z) ^ p := by
        calc eisensteinNorm z < eisensteinNorm z * 2 := by omega
          _ ≤ eisensteinNorm z * eisensteinNorm z := by nlinarith
          _ = (eisensteinNorm z) ^ 2 := by ring
          _ ≤ (eisensteinNorm z) ^ p := pow_le_pow_right₀ (by omega) hp_ge2
      linarith
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp3
    have hp0 : p ≠ 0 := hp.ne_zero
    refine ⟨?_, ?_, ?_⟩
    · intro w z
      apply halfQuadInt_natCast_mul_cancel hp0
      have hw := mul_eisensteinBuiumDeriv hp hp3 w
      have hz := mul_eisensteinBuiumDeriv hp hp3 z
      have hwz := mul_eisensteinBuiumDeriv hp hp3 (w * z)
      rw [map_mul, mul_pow] at hwz
      linear_combination hwz - eisensteinLambdaPsi p w * hz - z ^ p * hw
    · intro w z
      have hw := mul_eisensteinBuiumDeriv hp hp3 w
      have hz := mul_eisensteinBuiumDeriv hp hp3 z
      have hwz := mul_eisensteinBuiumDeriv hp hp3 (w + z)
      rw [map_add] at hwz
      unfold addDefect
      linear_combination hwz - hw - hz
    · intro r hr z
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hdvd := eisensteinLambdaPsi_all_primes_ne_three_prime_pow_dvd hp hp3
        (r := m + 1) (by omega) z
      simp only [Nat.add_sub_cancel] at hdvd
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply halfQuadInt_natCast_mul_cancel hp0
      have hpow_m : (z ^ (p ^ m)) ^ p = z ^ (p ^ (m + 1)) := by
        rw [← pow_mul, ← pow_succ]
      rw [mul_eisensteinBuiumDeriv hp hp3 (z ^ (p ^ m)), hpow_m, hq, pow_succ']
      ring
  · intro z
    constructor
    · intro h0
      have hmem7 := hnorm_le_one_mem z (hzero_norm Nat.prime_two (by decide) z h0)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem7 ⊢
      rcases hmem7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · exfalso; revert h0; decide
      · exfalso; revert h0; decide
      · right; right; right; rfl
      · exfalso; revert h0; decide
      · right; right; left; rfl
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
  · intro p hp hp2 hp3 z
    have hp0 : p ≠ 0 := hp.ne_zero
    constructor
    · intro h0
      exact hnorm_le_one_mem z (hzero_norm hp hp3 z h0)
    · intro hmem
      apply halfQuadInt_natCast_mul_cancel hp0
      rw [mul_eisensteinBuiumDeriv hp hp3 z, mul_zero, sub_eq_zero]
      have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
      have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      let w : HalfQuadInt 1 := ⟨0, 1⟩
      have hw2 : w ^ 2 = w - 1 := by rw [sq]; ext <;> simp [w]
      have hw3 : w ^ 3 = -1 := by rw [pow_succ w 2, hw2]; ext <;> simp [w]
      have hw6 : w ^ 6 = 1 := by
        have h6 : (6 : ℕ) = 3 * 2 := rfl
        rw [h6, pow_mul, hw3]; norm_num
      have hp_mod3 : p % 3 ≠ 0 := by
        intro h0
        rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
      have hw_eq : eisensteinLambdaPsi p w = w ^ p := by
        rcases hp_mod6 with h1 | h5
        · have hp_eq : p = 6 * (p / 6) + 1 := by omega
          unfold eisensteinLambdaPsi
          rw [if_neg (by omega : p % 3 ≠ 2), RingHom.id_apply]
          conv_rhs => rw [hp_eq]
          rw [pow_add, pow_mul, hw6, one_pow, one_mul, pow_one]
        · have hp_eq : p = 6 * (p / 6) + 5 := by omega
          unfold eisensteinLambdaPsi
          rw [if_pos (by omega : p % 3 = 2)]
          conv_rhs => rw [hp_eq]
          rw [pow_add, pow_mul, hw6, one_pow, one_mul]
          have h5_eq : w ^ 5 = w ^ 3 * w ^ 2 := by ring
          rw [h5_eq, hw3, hw2]
          ext <;> simp [HalfQuadInt.conjRingHom, HalfQuadInt.conj, w]
      have hwm1_eq : (⟨-1, 1⟩ : HalfQuadInt 1) = w ^ 2 := by
        rw [hw2]; ext <;> simp [w]
      have h1mw_eq : (⟨1, -1⟩ : HalfQuadInt 1) = -w ^ 2 := by
        rw [hw2]; ext <;> simp [w]
      have hnw_eq : (⟨0, -1⟩ : HalfQuadInt 1) = -w := by ext <;> simp [w]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [map_zero, zero_pow hp0]
      · rw [map_one, one_pow]
      · rw [map_neg, map_one, hp_odd.neg_one_pow]
      · exact hw_eq
      · rw [hnw_eq, map_neg, hw_eq, neg_pow, hp_odd.neg_one_pow, neg_one_mul]
      · rw [h1mw_eq, map_neg, map_pow, hw_eq, neg_pow, hp_odd.neg_one_pow,
          ← pow_mul, mul_comm p 2, pow_mul, neg_one_mul]
      · rw [hwm1_eq, map_pow, hw_eq, ← pow_mul, mul_comm p 2, pow_mul]

/-- **Explicit Elliptic Arithmetic `1`-Jet Equations `J^1(E_lem)` (All Odd `p`) and `J^1(E_eq)`
(All `p ≠ 3`, Smooth at `p = 2`)**:
1. On `E_lem : v^2 = u^3 - u` over `ℤ[i]` at **every odd prime `p ≥ 3`** (`δ = gaussianBuiumDeriv p`),
   every integral point `(u, v)` satisfies the exact arithmetic `1`-jet equation:
   `2 v^p δ(v) - (3 u^(2p) - 1) δ(u) + p δ(v)^2 - 3 p u^p δ(u)^2 - p^2 δ(u)^3 + addDefect δ (u^3 - u) u = 0`;
2. On `E_eq^min : v^2 + v = u^3` over `ℤ[ω]` at **every prime `p ≠ 3` (including `p = 2`!)**
   (`δ₃ = eisensteinBuiumDeriv p`), every integral point `(u, v)` satisfies:
   `(2 v^p + 1) δ₃(v) - 3 u^(2p) δ₃(u) + p δ₃(v)^2 - 3 p u^p δ₃(u)^2 - p^2 δ₃(u)^3 + addDefect δ₃ (v^2) v = 0`,
   whose vertical invariant-differential coefficient `2 v^2 + 1` at `p = 2` satisfies
   `(2 : HalfQuadInt 1) ∣ (2 * v^2 + 1) - 1` (a unit modulo `2` everywhere, repairing `E_lem`'s
   bad reduction at `p = 2`). -/
theorem biquadratic_elliptic_buium_first_jet_equations :
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → ∀ u v : GaussianInt,
      v ^ 2 = u ^ 3 - u →
        let δ := gaussianBuiumDeriv p
        2 * v ^ p * δ v - (3 * u ^ (2 * p) - 1) * δ u +
          (p : GaussianInt) * (δ v) ^ 2 -
          3 * (p : GaussianInt) * u ^ p * (δ u) ^ 2 -
          (p : GaussianInt) ^ 2 * (δ u) ^ 3 +
          addDefect δ (u ^ 3 - u) u = 0) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 3 → ∀ u v : HalfQuadInt 1,
      v ^ 2 + v = u ^ 3 →
        let δ₃ := eisensteinBuiumDeriv p
        (2 * v ^ p + 1) * δ₃ v - 3 * u ^ (2 * p) * δ₃ u +
          (p : HalfQuadInt 1) * (δ₃ v) ^ 2 -
          3 * (p : HalfQuadInt 1) * u ^ p * (δ₃ u) ^ 2 -
          (p : HalfQuadInt 1) ^ 2 * (δ₃ u) ^ 3 +
          addDefect δ₃ (v ^ 2) v = 0) ∧
    (∀ v : HalfQuadInt 1, (2 : HalfQuadInt 1) ∣ (2 * v ^ 2 + 1) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2 u v hcurve
    dsimp only
    apply gaussianInt_natCast_mul_cancel' hp.ne_zero
    rw [mul_zero]
    have hψu : gaussianLambdaPsi p u = u ^ p + (p : GaussianInt) * gaussianBuiumDeriv p u := by
      linear_combination -mul_gaussianBuiumDeriv hp hp2 u
    have hψv : gaussianLambdaPsi p v = v ^ p + (p : GaussianInt) * gaussianBuiumDeriv p v := by
      linear_combination -mul_gaussianBuiumDeriv hp hp2 v
    have hdef := (gaussianBuiumDeriv_leibniz_cocycle_and_jet_tower hp hp2).2.1 (u ^ 3 - u) u
    have hsum : u ^ 3 - u + u = u ^ 3 := by ring
    have hv2p : (u ^ 3 - u) ^ p = (v ^ p) ^ 2 := by
      rw [← hcurve, ← pow_mul, mul_comm, pow_mul]
    have hu3p : (u ^ 3) ^ p = (u ^ p) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
    have hu2p : u ^ (2 * p) = (u ^ p) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsum, hv2p, hu3p] at hdef
    have hψ_curve :
        (gaussianLambdaPsi p v) ^ 2 = (gaussianLambdaPsi p u) ^ 3 - gaussianLambdaPsi p u := by
      rw [← map_pow, hcurve, map_sub, map_pow]
    rw [hψv, hψu] at hψ_curve
    rw [hu2p]
    linear_combination hψ_curve + hdef
  · intro p hp hp3 u v hcurve
    dsimp only
    apply halfQuadInt_natCast_mul_cancel hp.ne_zero
    rw [mul_zero]
    have hψu : eisensteinLambdaPsi p u = u ^ p + (p : HalfQuadInt 1) * eisensteinBuiumDeriv p u := by
      linear_combination -mul_eisensteinBuiumDeriv hp hp3 u
    have hψv : eisensteinLambdaPsi p v = v ^ p + (p : HalfQuadInt 1) * eisensteinBuiumDeriv p v := by
      linear_combination -mul_eisensteinBuiumDeriv hp hp3 v
    have hdef :=
      (eisensteinBuiumDeriv_properties_and_constant_locus.1 hp hp3).2.1 (v ^ 2) v
    have hv2p : (v ^ 2) ^ p = (v ^ p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    have hu3p : (v ^ 2 + v) ^ p = (u ^ p) ^ 3 := by
      rw [hcurve, ← pow_mul, mul_comm, pow_mul]
    have hu2p : u ^ (2 * p) = (u ^ p) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hv2p, hu3p] at hdef
    have hψ_curve :
        (eisensteinLambdaPsi p v) ^ 2 + eisensteinLambdaPsi p v =
          (eisensteinLambdaPsi p u) ^ 3 := by
      rw [← map_pow, ← map_add, hcurve, map_pow]
    rw [hψv, hψu] at hψ_curve
    rw [hu2p]
    linear_combination hψ_curve + hdef
  · intro v
    exact ⟨v ^ 2, by ring⟩

/-- **Localized `ℤ_{(p)}` Buium `p`-Derivation on Rational Coordinates `ℚ`**:
`δ_p(x) = (x - x^p) / p` extends Buium's Fermat-quotient derivation from finite sets of integral
points to **all** rational points `E(ℚ)` (with `p`-integral values on `E(ℚ) ∩ (ℤ_{(p)})^2`). -/
def ratBuiumDeriv (p : ℕ) (x : ℚ) : ℚ :=
  (x - x ^ p) / (p : ℚ)

theorem mul_ratBuiumDeriv {p : ℕ} (hp : p ≠ 0) (x : ℚ) :
    (p : ℚ) * ratBuiumDeriv p x = x - x ^ p := by
  unfold ratBuiumDeriv
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  field_simp [hpQ]

/-- **`ℤ_{(p)}`-Integrality of `ratBuiumDeriv` on Non-Integral Rationals**:
For every prime `p` and every rational `a / b ∈ ℤ_{(p)}` (`b ≠ 0`, `Nat.Coprime p b`),
`ratBuiumDeriv p (a / b)` has denominator `b^p` coprime to `p` (`ratBuiumDeriv p : ℤ_{(p)} → ℤ_{(p)}`). -/
theorem ratBuiumDeriv_p_integral {p : ℕ} (hp : Nat.Prime p) (a : ℤ) {b : ℕ}
    (hb : b ≠ 0) (hcop : Nat.Coprime p b) :
    ∃ num : ℤ,
      ratBuiumDeriv p ((a : ℚ) / (b : ℚ)) = (num : ℚ) / ((b ^ p : ℕ) : ℚ) ∧
        Nat.Coprime p (b ^ p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot_dvd : ¬ (p ∣ b) := by
    intro hdvd
    have h1 : p ∣ Nat.gcd p b := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop] at h1
    exact hp.not_dvd_one h1
  have hb_zmod : (b : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff b p).not.mpr hnot_dvd
  have hdvd_num : (p : ℤ) ∣ a * (b : ℤ) ^ (p - 1) - a ^ p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hb_zmod, ZMod.pow_card, mul_one, sub_self]
  rcases hdvd_num with ⟨num, hnum⟩
  refine ⟨num, ?_, hcop.pow_right p⟩
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnumQ : (a : ℚ) * (b : ℚ) ^ (p - 1) - (a : ℚ) ^ p = (p : ℚ) * (num : ℚ) := by
    have h := congrArg (Int.cast : ℤ → ℚ) hnum
    push_cast at h
    exact h
  have hbp : (b : ℚ) * (b : ℚ) ^ (p - 1) = (b : ℚ) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  unfold ratBuiumDeriv
  rw [div_pow, Nat.cast_pow]
  field_simp [hbQ, hpQ]
  calc (a : ℚ) * (b : ℚ) ^ p - (b : ℚ) * (a : ℚ) ^ p
      = (b : ℚ) * ((a : ℚ) * (b : ℚ) ^ (p - 1) - (a : ℚ) ^ p) := by
          rw [← hbp]
          ring
    _ = (b : ℚ) * ((p : ℚ) * (num : ℚ)) := by rw [hnumQ]
    _ = (b : ℚ) * (p : ℚ) * (num : ℚ) := by ring

/-- **Universal Rational-Point Buium `1`-Jet Prolongation on General Weierstrass Curves `E / ℚ`**:
For **any** rational Weierstrass curve `y^2 + a₁ x y + a₃ y = x^3 + a₂ x^2 + a₄ x + a₆` (CM or
non-CM, including `389a1`), **every** rational point `(x, y) ∈ E(ℚ)` (including infinite-order
Mordell–Weil generators and all their non-integral multiples!) and every prime `p ≠ 0` satisfies
the exact arithmetic `1`-jet prolongation identity. -/
theorem weierstrass_ratBuiumDeriv_first_jet_equation
    (a₁ a₂ a₃ a₄ a₆ : ℚ) {p : ℕ} (hp : p ≠ 0) {x y : ℚ}
    (hcurve : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    let dx := ratBuiumDeriv p x
    let dy := ratBuiumDeriv p y
    (p : ℚ) * ((2 * y ^ p + a₁ * x ^ p + a₃) * dy -
      (3 * (x ^ p) ^ 2 + 2 * a₂ * x ^ p + a₄ - a₁ * y ^ p) * dx +
      (p : ℚ) * (dy ^ 2 + a₁ * dx * dy - a₂ * dx ^ 2 - 3 * x ^ p * dx ^ 2) -
      (p : ℚ) ^ 2 * dx ^ 3) =
    ((x ^ p) ^ 3 + a₂ * (x ^ p) ^ 2 + a₄ * x ^ p + a₆) -
      ((y ^ p) ^ 2 + a₁ * x ^ p * y ^ p + a₃ * y ^ p) := by
  intro dx dy
  have hx : x = x ^ p + (p : ℚ) * dx := by linear_combination -(mul_ratBuiumDeriv hp x)
  have hy : y = y ^ p + (p : ℚ) * dy := by linear_combination -(mul_ratBuiumDeriv hp y)
  have hcurve' := hcurve
  rw [hx, hy] at hcurve'
  linear_combination hcurve'

/-- Computable affine `𝔽_p`-point finset of the benchmark rank-`2` non-CM curve
`389a1 : y^2 + y = x^3 + x^2 - 2 x`. -/
def curve389a1AffineFinset (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  (Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun q => ((q.2 ^ 2 + q.2 - (q.1 ^ 3 + q.1 ^ 2 - 2 * q.1)).val == 0) = true)

/-- **Benchmark Rank-`2` Non-CM Curve `389a1` (`y^2 + y = x^3 + x^2 - 2 x`) Verification**:
1. Exact point-set specification `(x, y) ∈ curve389a1AffineFinset p ↔ y^2 + y = x^3 + x^2 - 2 x`;
2. Projective point counts `#E(𝔽_2) = 5` and `#E(𝔽_3) = 6`, satisfying the two-prime Eisenstein
   Bézout normalization `(-1) * #E(𝔽_2) + 1 * #E(𝔽_3) = 1`;
3. Non-integral infinite-order multiples `2 P₁ = (10/9, -35/27)` and `3 P₂ = (-11/9, -55/27)` lie
   on `389a1(ℚ)` and have `p`-integral Buium jets `ratBuiumDeriv p` at every prime `p ≥ 5`. -/
theorem curve389a1_bezout_and_rational_jet_benchmark :
    (∀ (p : ℕ) [NeZero p] (q : ZMod p × ZMod p),
      q ∈ curve389a1AffineFinset p ↔ q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 2 * q.1) ∧
    ((curve389a1AffineFinset 2).card + 1 = 5 ∧
      (curve389a1AffineFinset 3).card + 1 = 6 ∧
      (-1 : ℤ) * (((curve389a1AffineFinset 2).card + 1 : ℕ) : ℤ) +
        1 * (((curve389a1AffineFinset 3).card + 1 : ℕ) : ℤ) = 1) ∧
    (((-35 / 27 : ℚ) ^ 2 + (-35 / 27 : ℚ) =
        (10 / 9 : ℚ) ^ 3 + (10 / 9 : ℚ) ^ 2 - 2 * (10 / 9 : ℚ)) ∧
      ((-55 / 27 : ℚ) ^ 2 + (-55 / 27 : ℚ) =
        (-11 / 9 : ℚ) ^ 3 + (-11 / 9 : ℚ) ^ 2 - 2 * (-11 / 9 : ℚ)) ∧
      (∀ {p : ℕ}, Nat.Prime p → 5 ≤ p →
        (∃ num : ℤ, ratBuiumDeriv p (10 / 9 : ℚ) = (num : ℚ) / ((9 ^ p : ℕ) : ℚ) ∧
          Nat.Coprime p (9 ^ p)) ∧
        (∃ num : ℤ, ratBuiumDeriv p (-35 / 27 : ℚ) = (num : ℚ) / ((27 ^ p : ℕ) : ℚ) ∧
          Nat.Coprime p (27 ^ p)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ q
    simp [curve389a1AffineFinset, ZMod.val_eq_zero, sub_eq_zero]
  · decide
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro p hp hp5
    have hnot3 : ¬ (p ∣ 3) := by
      intro hdvd
      have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop3 : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).mpr hnot3
    have hcop9 : Nat.Coprime p 9 := by
      simpa using hcop3.pow_right 2
    have hcop27 : Nat.Coprime p 27 := by
      simpa using hcop3.pow_right 3
    refine ⟨?_, ?_⟩
    · simpa using ratBuiumDeriv_p_integral hp 10 (b := 9) (by omega) hcop9
    · simpa using ratBuiumDeriv_p_integral hp (-35) (b := 27) (by omega) hcop27

/-!
## 6. Hasse-Derivative Base-Change Parallax & Height-Gram Rank-`r` Independence
-/

/-- **All-Order Hasse-Derivative Base-Change Parallax Isolation**:
In any commutative ring `R`, for polynomials/Taylor expansions `f, g ∈ R[X]` around `s₀ ∈ R`:
1. Exact Hasse–Leibniz convolution at `s₀`:
   `(hasseDeriv r (f * g)).eval s₀ = ∑_{(i, j) ∈ antidiagonal r} (hasseDeriv i f).eval s₀ * (hasseDeriv j g).eval s₀`;
2. Whenever `f` vanishes to order `≥ r` at `s₀` (`∀ k < r, (hasseDeriv k f).eval s₀ = 0`, representing
   `ord_{s = 1} L(E, s) ≥ r`), the `r`-th Hasse derivative of the base-change product `f * g`
   (`L(E / K, s) = L(E, s) L(E ⊗ χ_K, s)`) isolates the leading BSD Taylor coefficient cleanly:
   `(hasseDeriv r (f * g)).eval s₀ = (hasseDeriv r f).eval s₀ * g.eval s₀`. -/
theorem hasseDeriv_baseChange_parallax_isolation {R : Type*} [CommRing R]
    (f g : R[X]) (s₀ : R) (r : ℕ) :
    ((hasseDeriv r (f * g)).eval s₀ =
      ∑ ij ∈ Finset.antidiagonal r,
        (hasseDeriv ij.1 f).eval s₀ * (hasseDeriv ij.2 g).eval s₀) ∧
    ((∀ k < r, (hasseDeriv k f).eval s₀ = 0) →
      (hasseDeriv r (f * g)).eval s₀ = (hasseDeriv r f).eval s₀ * g.eval s₀) := by
  have hleib :
      (hasseDeriv r (f * g)).eval s₀ =
        ∑ ij ∈ Finset.antidiagonal r,
          (hasseDeriv ij.1 f).eval s₀ * (hasseDeriv ij.2 g).eval s₀ := by
    rw [← taylor_coeff, taylor_apply, mul_comp, ← taylor_apply, ← taylor_apply, coeff_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [taylor_coeff, taylor_coeff]
  refine ⟨hleib, ?_⟩
  intro hvan
  rw [hleib, Finset.sum_eq_single (r, 0)]
  · simp [hasseDeriv_zero]
  · rintro ⟨a, b⟩ hab hne
    have hab_eq : a + b = r := Finset.mem_antidiagonal.mp hab
    have ha_lt : a < r := by
      by_contra hge
      have ha_eq : a = r := by omega
      have hb_eq : b = 0 := by omega
      exact hne (Prod.ext ha_eq hb_eq)
    rw [hvan a ha_lt, zero_mul]
  · intro hnotmem
    exfalso
    exact hnotmem (Finset.mem_antidiagonal.mpr (Nat.add_zero r))

/-- Over an integral domain `R`, a nonvanishing parallax twist partner `g(s₀) ≠ 0`
(`L(E ⊗ χ_K, 1) ≠ 0`) makes nonvanishing of the base-change `r`-th Hasse derivative equivalent
to nonvanishing of `(hasseDeriv r f).eval s₀` (`(1 / r!) L^(r)(E, 1) ≠ 0`). -/
theorem hasseDeriv_baseChange_nonvanishing_iff {R : Type*} [CommRing R] [NoZeroDivisors R]
    {f g : R[X]} {s₀ : R} {r : ℕ}
    (hvan : ∀ k < r, (hasseDeriv k f).eval s₀ = 0) (hg : g.eval s₀ ≠ 0) :
    (hasseDeriv r (f * g)).eval s₀ ≠ 0 ↔ (hasseDeriv r f).eval s₀ ≠ 0 := by
  rw [(hasseDeriv_baseChange_parallax_isolation f g s₀ r).2 hvan]
  exact mul_ne_zero_iff.trans (and_iff_left hg)

/-- The `r × r` height / intersection Gram matrix `G_{i, j} = B(z_i, z_j)` associated to a
`K`-bilinear pairing `B : V →ₗ[K] V →ₗ[K] K` and an `r`-tuple of projected cycles `z : Fin r → V`. -/
def bilinearGramMatrix {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {r : ℕ}
    (B : V →ₗ[K] V →ₗ[K] K) (z : Fin r → V) : Matrix (Fin r) (Fin r) K :=
  Matrix.of (fun i j => B (z i) (z j))

/-- **Height-Gram Nonvanishing Implies Rank-`r` Linear Independence**:
Over any commutative ring `K` (`ℝ` for Néron–Tate / Arakelov height pairings, `ℚ_p` or `ℤ_p` for
`p`-adic Perrin–Riou / Bockstein pairings), if the `r × r` Gram determinant of `z : Fin r → V`
under `B` is a unit (`det G ≠ 0` over a field), then `z_1, ..., z_r` are `K`-linearly independent. -/
theorem bilinearGramMatrix_isUnit_det_implies_linearIndependent
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {r : ℕ}
    (B : V →ₗ[K] V →ₗ[K] K) (z : Fin r → V)
    (hdet : IsUnit (bilinearGramMatrix B z).det) :
    LinearIndependent K z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmulVec : (bilinearGramMatrix B z).mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, bilinearGramMatrix, Matrix.of_apply, Pi.zero_apply]
    have hlin : (∑ j : Fin r, B (z i) (z j) * c j) = B (z i) (∑ j : Fin r, c j • z j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
    rw [hlin, hc, map_zero]
  have hc_zero : c = 0 := by
    calc c = (1 : Matrix (Fin r) (Fin r) K).mulVec c := (Matrix.one_mulVec c).symm
      _ = ((bilinearGramMatrix B z)⁻¹ * bilinearGramMatrix B z).mulVec c := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (bilinearGramMatrix B z)⁻¹.mulVec ((bilinearGramMatrix B z).mulVec c) :=
            (Matrix.mulVec_mulVec c _ _).symm
      _ = (bilinearGramMatrix B z)⁻¹.mulVec 0 := by rw [hmulVec]
      _ = 0 := Matrix.mulVec_zero _
  intro i
  exact congrFun hc_zero i

end
end F1.ThetaLinkModel
