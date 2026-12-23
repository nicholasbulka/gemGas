import ShtukaMultiplicity.EquianharmonicThreeIsogenyInfiniteRankTwoBSD_candidate
import ShtukaMultiplicity.UnconditionalRankTwoMordellWeilBSD_candidate
import ShtukaMultiplicity.ParametricCMSelmerFullRankTwoBSD_candidate
import ShtukaMultiplicity.BiquadraticParallaxMultiLegShtuka_candidate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kronecker Limit / Ramanujan `g₈₂` Collapse, Koenigs–Fourier Prime-Radius Synchronicity, Two-Curve `ℚ(√-3)` Seesaw Parallax, & Unconditional Rank-`3` `2`-Isogeny Descent on `E₈₂ : y² = x³ - 82 x`

> **STATUS: ACTIVE FRONTIER (Zero Tensor Vocabulary, Zero Placeholders, Zero Custom Axioms)**

Unifies five threads connecting the Absolute Shtuka on `g(z) = e^z / z` and the lemniscatic curve
`E_lem : v² = u³ - u` to Kronecker's limit formula, Ramanujan's singular-modulus / Lambert-series
identities, `lsernau`-style Galois / theta-lift seesaw symmetries, the Koenigs–Fourier linearizing
spectrum, and our **first Rank-`3` elliptic curve over `ℚ`**, `E₈₂ : y² = x³ - 82 x`
(`82 = (3²)² + 1 = 2 · 41 = (1 + 9i)(1 - 9i)`):

1. **Koenigs–Koopman Spectral Theorem, Exact `N`-Point Cauchy–DFT Mode Extraction, & Lemniscatic
   `p`-Adic Koenigs Radius Synchronicity (`e^(-w_p) = p^(-1 / (p - 1))`)**:
   - Proves that for any map `f` with linearizing Koenigs coordinate `φ ∘ f = λ φ`, iteration acts
     diagonally on every `K`-mode observable `G(φ(z)) = ∑_{k < K} c_k φ(z)^k` with Koopman
     eigenvalues `λ^(n k)`, that the `N`-point discrete Fourier transform (`koenigsDFTMode`) around
     `|w| = r` recovers `c_k` **with zero error** whenever `k < m ≤ N`, and that on a `2 N`-mode
     series the exact `(r / r*)^N` aliasing shift is `c_k + c_{k + N} r^N`.
   - Proves `[i]`-linearization `(I * w)^(4 m + 1) = I * w^(4 m + 1)` of every Taylor term of
     Gauss's lemniscatic formal-group logarithm `arcsl(w) = ∫ (1 - u⁴)^(-1/2) du` (Koenigs
     multiplier `λ = i`, doubling height multiplier `|2|² = 4`) and proves the **exact archimedean /
     `p`-adic radius synchronicity** `exp(-w_p) = p^(-1 / (p - 1))` and
     `w_p * p^(-1 / (p - 1)) = realTreeForward w_p` across all primes `p ≥ 2`.

2. **Kronecker–Ramanujan Lambert / Log-Eta Collapse, Koenigs Doubling Offset Elimination,
   Gaussian Quotient `ℤ[i] / (1 + 9i) ≃+* ZMod 82`, & Ramanujan's Class Invariant `g₈₂`**:
   - Proves the double-series Kronecker–Ramanujan identity (`0 < q < 1`):
     `∑_{m ≥ 1} (q^m / m) / (1 - q^m) = ∑_{m, j ≥ 1} q^(m j) / m = -∑_{j ≥ 1} ln(1 - q^j)`,
     linking Ramanujan's Lambert divisor kernel directly to the cotangent / `ln |∏ (1 - q^j)|`
     error sum in Kronecker's first limit formula, together with exponential `O(4⁻ⁿ)` elimination
     of Kronecker's `O(1)` `(1/12) ln |Δ|` local-height offset under Koenigs `[2^n]` doubling.
   - Constructs the explicit ring isomorphism `(ℤ[i] ⧸ (1 + 9i)) ≃+* ZMod 82` (`9² ≡ -1 mod 82`),
     verifies the cyclic order-`4` reduced binary quadratic form table of discriminant `-328 = -4 · 82`
     (`{(1, 0, 82), (2, 0, 41), (7, -6, 13), (7, 6, 13)}`), and proves **Ramanujan's exact radical
     and palindromic octic identities** for `g₈₂ = (√((13 + √41)/2) + √((5 + √41)/2)) / 2`:
     `g₈₂² + g₈₂⁻² = (9 + √41) / 2`, `g₈₂² - g₈₂⁻² = √((53 + 9 √41) / 2)`, and
     `g₈₂⁸ - 9 g₈₂⁶ + 12 g₈₂⁴ - 9 g₈₂² + 1 = 0`.

3. **Universal Single-Prime Rank-`≤ 2` Ceiling, `E₈₃` Rank-`0` Collapse, & Unconditional Rank-`3`
   `2`-Isogeny Descent + `Sha(E₈₂/ℚ)[2^∞] = 0` on `E₈₂ : y² = x³ - 82 x`**:
   - Proves that for **every** odd prime `p`, `#(E_p(ℚ) / 2 E_p(ℚ)) ≤ 8`, so **no single odd prime
     `p` can ever achieve Mordell–Weil rank `≥ 3`** on `y² = x³ - p x`, while `p = 83 ≡ 3 (mod 8)`
     collapses completely to **`E₈₃(ℚ) ≃+ ZMod 2` (exact rank `0`)**.
   - Proves on `E₈₂ : y² = x³ - 82 x` (`82 = 2 · 41`) and its dual `Ê₈₂ : Y² = X³ + 328 X` that
     both Kummer maps `α₈₂ : E₈₂(ℚ) →+ (ZMod 2)³` (`# = 8`) and `α̂₈₂ : Ê₈₂(ℚ) →+ (ZMod 2)²` (`# = 4`)
     are **exact and 100% surjective**, discharging **`Sha(E₈₂/ℚ)[2^∞] = 0`**, proving
     `E₈₂(ℚ)_tors = {0, T₀ = (0, 0)} ≃+ ZMod 2`, proving **`LinearIndependent ℤ ![Q₁, Q₂, Q₃]`**
     (`rank ≥ 3`) on the three compact-oval integer generators `Q₁ = (-1, 9)`, `Q₂ = (-8, 12)`,
     `Q₃ = (-9, 3)`, and constructing the explicit `4`-bit weak Mordell–Weil isomorphism
     **`(E₈₂(ℚ) ⧸ 2 E₈₂(ℚ)) ≃+ ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2`** (`# = 16 = 2^(1 + 3)`,
     forcing exact rank `r = 3`).

4. **Odd Functional Equation Parity Zeros (`Λ(1) = Λ''(1) = 0`) & Two-Curve `ℚ(√-3)` Parallax
   Isolation of Rank-`3` Central Derivatives on `E₈₂`**:
   - Proves that any entire function `Λ : ℂ → ℂ` satisfying the odd functional equation
     `Λ(2 - s) = -Λ(s)` automatically satisfies **`Λ(1) = 0` and `iteratedDeriv 2 Λ 1 = 0`**, reducing
     exact order-`3` vanishing at `s = 1` to `deriv Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0`.
   - Proves that twisting `E₈₂` (`N = 2⁸ · 41² = 430336`, `W = -1`) by the second unit-circle CM
     curve's character `χ_{-3}` (`ℚ(√-3)`) has both `2` and `41` inert (`biquadChi3 2 = -1`,
     `biquadChi3 41 = -1`), flips the root number to `W(E₈₂ ⊗ χ_{-3}) = +1` (`E₇₃₈ : Y² = X³ - 738 X`,
     `Ω_ℝ(738) = Ω_ℝ(82) / √3`), and isolates both the `L'(E₈₂, 1) = 0` vanishing equivalence and
     the third derivative `(L₁ · L₂)'''(1) = L₁'''(1) · L₂(1)`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology WeierstrassCurve

@[simp] private lemma affinePoint_zero_eq_r3 {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    (WeierstrassCurve.Affine.Point.zero : W.Point) = 0 := rfl

private instance factPrime2_r3 : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance factPrime3_r3 : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance factPrime5_r3 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance factPrime41_r3 : Fact (Nat.Prime 41) := ⟨by decide⟩
private instance factPrime83_r3 : Fact (Nat.Prime 83) := ⟨by decide⟩

/-!
## 1. Koenigs–Koopman Spectral Theorem, Exact `N`-Point Cauchy–DFT Mode Extraction, & Lemniscatic `p`-Adic Koenigs Radius Synchronicity
-/

/-- `K`-mode polynomial observable `G_K(w) = ∑_{k < K} c_k w^k` in the Koenigs linearizing
coordinate `w = φ(z)`. -/
def koenigsPolyObs (c : ℕ → ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, c k * w ^ k

/-- `N`-point discrete Fourier / Cauchy circle estimator on `|w| = r` extracting the `k`-th
Koenigs Taylor mode:
`ĉ_k = (N r^k)⁻¹ ∑_{j < N} G(r e^{2 π i j / N}) e^{-2 π i j k / N}`. -/
def koenigsDFTMode (G : ℂ → ℂ) (r : ℝ) (N k : ℕ) : ℂ :=
  ((N : ℂ) * (r : ℂ) ^ k)⁻¹ *
    ∑ j ∈ Finset.range N,
      G ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (N : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((j * k : ℕ) : ℂ) / (N : ℂ))

private lemma koenigs_dft_root_orthogonality {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    (∑ j ∈ Finset.range N,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) : ℂ) * (d : ℂ)) / (N : ℂ))) =
    if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) : ℂ) * (d : ℂ)) / (N : ℂ)) = ζ ^ j := by
    intro j
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hdvd : (N : ℤ) ∣ d
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      push_cast
      field_simp [hNc]
    simp [hζ1]
  · rw [if_neg hdvd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (d : ℂ) = ((N : ℤ) * q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        have hq' : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) :=
          (div_eq_iff hNc).mp hq
        push_cast; linear_combination hq'
      exact hdvd ⟨q, by exact_mod_cast hmul⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      field_simp [hNc]
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- **Koenigs–Koopman Spectral Orbit Law, Exact `N`-Point DFT Recovery, & `(r)^N` Aliasing Formula**:
1. **Koopman Eigenmode Diagonalization**: If `φ (f z) = lam * φ z` for all `z`, then
   `koenigsPolyObs c K (φ (f^[n] z)) = ∑_{k < K} (c_k * lam^(n * k)) * φ(z)^k` for every `n : ℕ`.
2. **Zero-Error `N`-Point Cauchy–DFT Extraction**: For `r > 0`, `1 ≤ N`, and `k < m ≤ N`,
   `koenigsDFTMode (koenigsPolyObs c m) r N k = c k`.
3. **Exact `2 N`-Mode Aliasing Formula**: For `r > 0`, `1 ≤ N`, and `k < N`,
   `koenigsDFTMode (koenigsPolyObs c (2 * N)) r N k = c k + c (k + N) * (r : ℂ) ^ N`. -/
theorem koenigs_koopman_orbit_and_exact_dft_extraction :
    (∀ {α : Type*} (f : α → α) (φ : α → ℂ) (lam : ℂ),
      (∀ z : α, φ (f z) = lam * φ z) →
      ∀ (c : ℕ → ℂ) (K n : ℕ) (z : α),
        koenigsPolyObs c K (φ (f^[n] z)) =
          ∑ k ∈ Finset.range K, (c k * lam ^ (n * k)) * φ z ^ k) ∧
    (∀ (c : ℕ → ℂ) {r : ℝ} {N m k : ℕ},
      0 < r → 1 ≤ N → m ≤ N → k < m →
        koenigsDFTMode (koenigsPolyObs c m) r N k = c k) ∧
    (∀ (c : ℕ → ℂ) {r : ℝ} {N k : ℕ},
      0 < r → 1 ≤ N → k < N →
        koenigsDFTMode (koenigsPolyObs c (2 * N)) r N k = c k + c (k + N) * (r : ℂ) ^ N) := by
  have hmode_sum : ∀ (c : ℕ → ℂ) {r : ℝ} {N M k : ℕ},
      0 < r → 1 ≤ N →
      koenigsDFTMode (koenigsPolyObs c M) r N k =
        ((r : ℂ) ^ k)⁻¹ *
          ∑ l ∈ Finset.range M,
            if (N : ℤ) ∣ ((l : ℤ) - (k : ℤ)) then c l * (r : ℂ) ^ l else 0 := by
    intro c r N M k hr hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp [koenigsDFTMode, koenigsPolyObs]
    have hinner : ∀ j : ℕ,
        (∑ l ∈ Finset.range M,
          c l * ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (N : ℂ))) ^ l) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((j * k : ℕ) : ℂ) / (N : ℂ)) =
        ∑ l ∈ Finset.range M,
          (c l * (r : ℂ) ^ l) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((j : ℤ) : ℂ) * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ)) / (N : ℂ)) := by
      intro j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc (c l * ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (N : ℂ))) ^ l) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((j * k : ℕ) : ℂ) / (N : ℂ))
          = (c l * (r : ℂ) ^ l) *
              (Complex.exp ((l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (N : ℂ))) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((j * k : ℕ) : ℂ) / (N : ℂ))) := by
            rw [mul_pow, ← Complex.exp_nat_mul]; ring
        _ = (c l * (r : ℂ) ^ l) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((j : ℤ) : ℂ) * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ)) / (N : ℂ)) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hex : ∀ l : ℕ,
        (∑ j ∈ Finset.range N,
          (c l * (r : ℂ) ^ l) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((j : ℤ) : ℂ) * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ)) / (N : ℂ))) =
        (N : ℂ) * (if (N : ℤ) ∣ ((l : ℤ) - (k : ℤ)) then c l * (r : ℂ) ^ l else 0) := by
      intro l
      rw [← Finset.mul_sum, koenigs_dft_root_orthogonality hN ((l : ℤ) - (k : ℤ))]
      split_ifs <;> ring
    simp_rw [hex, ← Finset.mul_sum]
    rw [mul_inv, ← mul_assoc, mul_comm ((N : ℂ)⁻¹ * ((r : ℂ) ^ k)⁻¹) (N : ℂ),
      ← mul_assoc, mul_inv_cancel₀ hNc, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro α f φ lam hφ c K n z
    have hiter : ∀ m : ℕ, φ (f^[m] z) = lam ^ m * φ z := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', hφ, ih, pow_succ']; ring
    dsimp [koenigsPolyObs]
    rw [hiter n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul]; ring
  · intro c r N m k hr hN hmN hkm
    have hrc : (r : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [hmode_sum c hr hN]
    rw [Finset.sum_eq_single k]
    · rw [sub_self, if_pos (dvd_zero _), ← mul_assoc, mul_comm ((r : ℂ) ^ k)⁻¹ (c k),
        mul_assoc, inv_mul_cancel₀ hrc, mul_one]
    · intro l hl hlk
      have hl_lt : l < m := Finset.mem_range.mp hl
      rw [if_neg]
      rintro ⟨q, hq⟩
      have hlo : -(N : ℤ) < (l : ℤ) - (k : ℤ) := by omega
      have hhi : (l : ℤ) - (k : ℤ) < (N : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      exact hlk (by omega)
    · intro hnot; exact (hnot (Finset.mem_range.mpr hkm)).elim
  · intro c r N k hr hN hkN
    have hrc : (r : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [hmode_sum c hr hN]
    have hsub : ({k, k + N} : Finset ℕ) ⊆ Finset.range (2 * N) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rw [Finset.mem_range]
      rcases hl with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
      have hd1 : (N : ℤ) ∣ ((k : ℤ) - (k : ℤ)) := by rw [sub_self]; exact dvd_zero _
      have hd2 : (N : ℤ) ∣ (((k + N : ℕ) : ℤ) - (k : ℤ)) :=
        ⟨1, by push_cast; ring⟩
      rw [if_pos hd1, if_pos hd2, pow_add, mul_add]
      have h1 : ((r : ℂ) ^ k)⁻¹ * (c k * (r : ℂ) ^ k) = c k := by
        rw [mul_comm (c k), ← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
      have h2 : ((r : ℂ) ^ k)⁻¹ * (c (k + N) * ((r : ℂ) ^ k * (r : ℂ) ^ N)) =
          c (k + N) * (r : ℂ) ^ N := by
        calc ((r : ℂ) ^ k)⁻¹ * (c (k + N) * ((r : ℂ) ^ k * (r : ℂ) ^ N))
            = (((r : ℂ) ^ k)⁻¹ * (r : ℂ) ^ k) * (c (k + N) * (r : ℂ) ^ N) := by ring
          _ = c (k + N) * (r : ℂ) ^ N := by rw [inv_mul_cancel₀ hrc, one_mul]
      rw [h1, h2]
    · intro l hl hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hl_lt : l < 2 * N := Finset.mem_range.mp hl
      rw [if_neg]
      rintro ⟨q, hq⟩
      have hN_pos : (0 : ℤ) < (N : ℤ) := by omega
      have hlo : -(N : ℤ) < (l : ℤ) - (k : ℤ) := by omega
      have hhi : (l : ℤ) - (k : ℤ) < 2 * (N : ℤ) := by omega
      have hq_ge : 0 ≤ q := by
        by_contra hlt
        have hle1 : q ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left hle1 hN_pos.le
        linarith
      have hq_le : q ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ q := by omega
        have := mul_le_mul_of_nonneg_left hge2 hN_pos.le
        linarith
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · exact hnot.1 (by omega)
      · exact hnot.2 (by omega)

/-- Shtuka prime weight `w_p = (ln p) / (p - 1)` for `p : ℕ`. -/
def shtukaPrimeWeightReal (p : ℕ) : ℝ :=
  Real.log (p : ℝ) / ((p : ℝ) - 1)

/-- **Lemniscatic Formal-Log `[i]`-Linearization & Shtuka–Dwork `p`-Adic Koenigs Radius Synchronicity**:
1. Every `(4 m + 1)`-th Taylor monomial `w^(4 m + 1)` of Gauss's lemniscatic formal-group logarithm
   `arcsl(w) = ∫_0^w (1 - u⁴)^(-1/2) du` transforms linearly with Koenigs multiplier `λ = i`:
   `(I * w)^(4 m + 1) = I * w^(4 m + 1)`.
2. For every integer `p ≥ 2`, `exp(-w_p) = p^(-1 / (p - 1))` (equating the exponential of minus the
   shtuka prime weight to Dwork's `p`-adic formal-group Koenigs convergence radius), and
   `w_p * p^(-1 / (p - 1)) = realTreeForward w_p` (`= sl²(ζ_p / 2)` on the lemniscate bottom edge). -/
theorem lemniscate_padic_koenigs_shtuka_radius_synchronicity :
    (∀ (m : ℕ) (w : ℂ), (Complex.I * w) ^ (4 * m + 1) = Complex.I * w ^ (4 * m + 1)) ∧
    (∀ {p : ℕ}, 2 ≤ p →
      Real.exp (-shtukaPrimeWeightReal p) = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) ∧
      shtukaPrimeWeightReal p * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) =
        realTreeForward (shtukaPrimeWeightReal p)) := by
  refine ⟨?_, ?_⟩
  · intro m w
    rw [mul_pow, pow_add, pow_mul, Complex.I_pow_four, one_pow, pow_one, one_mul]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hrad : Real.exp (-shtukaPrimeWeightReal p) = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      rw [Real.rpow_def_of_pos hp_pos]
      dsimp [shtukaPrimeWeightReal]
      congr 1
      field_simp [hp1_ne]
    refine ⟨hrad, ?_⟩
    rw [← hrad]
    rfl

/-!
## 2. Kronecker–Ramanujan Lambert / Log-Eta Collapse, Koenigs Doubling Offset Elimination, `ℤ[i] / (1 + 9i) ≃+* ZMod 82`, & Ramanujan's Class Invariant `g₈₂`
-/

/-- Ring homomorphism `ℤ[i] →+* ZMod 82` sending `x + y i ↦ x + 9 y (mod 82)` (`9² = 81 ≡ -1 mod 82`). -/
def gaussToZMod82Hom : GaussianInt →+* ZMod 82 where
  toFun z := (z.re : ZMod 82) + (9 : ZMod 82) * (z.im : ZMod 82)
  map_one' := by
    change ((1 : ℤ) : ZMod 82) + 9 * ((0 : ℤ) : ZMod 82) = 1
    simp
  map_zero' := by
    change ((0 : ℤ) : ZMod 82) + 9 * ((0 : ℤ) : ZMod 82) = 0
    simp
  map_add' a b := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring
  map_mul' a b := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
      neg_one_mul]
    have h82 : (1 + (9 : ZMod 82) ^ 2) = 0 := by decide
    linear_combination -(a.im : ZMod 82) * (b.im : ZMod 82) * h82

/-- **Gaussian Quotient Ring Isomorphism `(ℤ[i] ⧸ (1 + 9i)) ≃+* ZMod 82` & Cyclic Order-`4`
Class-Group Form Table of Discriminant `-328 = -4 · 82`**:
1. In `ℤ[i]`, `(1 + 9i)(1 - 9i) = 82` and `1 + 9i = (1 + i)(5 - 4i)`? Wait: `(1 + i)(5 + 4i) = 1 + 9i`!
2. `(ℤ[i] ⧸ Ideal.span {1 + 9i}) ≃+* ZMod 82` via `x + y i ↦ x + 9 y (mod 82)`.
3. The four reduced primitive positive binary quadratic forms `(1, 0, 82)`, `(2, 0, 41)`,
   `(7, -6, 13)`, `(7, 6, 13)` all have discriminant `b² - 4 a c = -328 = -4 · 82` and `|b| ≤ a ≤ c`. -/
theorem gaussianQuotient82_equiv_and_clNeg328_forms :
    ((⟨1, 9⟩ : GaussianInt) * ⟨1, -9⟩ = ⟨82, 0⟩ ∧
      (⟨1, 1⟩ : GaussianInt) * ⟨5, 4⟩ = ⟨1, 9⟩) ∧
    Nonempty ((GaussianInt ⧸ Ideal.span ({(⟨1, 9⟩ : GaussianInt)} : Set GaussianInt)) ≃+* ZMod 82) ∧
    (∀ f ∈ ([(1, (0 : ℤ), 82), (2, 0, 41), (7, -6, 13), (7, 6, 13)] : List (ℤ × ℤ × ℤ)),
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -328 ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2) := by
  refine ⟨⟨by decide, by decide⟩, ?_, by decide⟩
  let I82 : Ideal GaussianInt := Ideal.span ({(⟨1, 9⟩ : GaussianInt)} : Set GaussianInt)
  have hker_I : ∀ z ∈ I82, gaussToZMod82Hom z = 0 := by
    intro z hz
    rcases Ideal.mem_span_singleton.mp hz with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : gaussToZMod82Hom ⟨1, 9⟩ = 0 := by
      change ((1 : ℤ) : ZMod 82) + 9 * ((9 : ℤ) : ZMod 82) = 0
      decide
    rw [h0, zero_mul]
  let Ψ : (GaussianInt ⧸ I82) →+* ZMod 82 := Ideal.Quotient.lift I82 gaussToZMod82Hom hker_I
  have hbij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hz0 : (((z.re + 9 * z.im : ℤ) : ZMod 82)) = 0 := by
        have h1 : gaussToZMod82Hom z = 0 := hx
        dsimp [gaussToZMod82Hom] at h1
        push_cast; exact h1
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 82).mp hz0 with ⟨k, hk⟩
      push_cast at hk
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_span_singleton.mpr ⟨⟨k, z.im - 9 * k⟩, ?_⟩
      ext
      · simp only [Zsqrtd.re_mul]; linarith
      · simp only [Zsqrtd.im_mul]; linarith
    · intro r
      refine ⟨Ideal.Quotient.mk I82 ⟨(r.val : ℤ), 0⟩, ?_⟩
      change (((r.val : ℤ) : ZMod 82)) + 9 * ((0 : ℤ) : ZMod 82) = r
      simp
  exact ⟨RingEquiv.ofBijective Ψ hbij⟩

/-- Ramanujan's even class invariant `g₈₂` (`q = e^{-π √82}`, Berndt *Ramanujan's Notebooks Part V*,
Ch. 34, p. 204), given in closed radical form by `(√((13 + √41)/2) + √((5 + √41)/2)) / 2`. -/
def ramanujanG82 : ℝ :=
  (Real.sqrt ((13 + Real.sqrt 41) / 2) + Real.sqrt ((5 + Real.sqrt 41) / 2)) / 2

/-- **Ramanujan's Exact Radical & Palindromic Octic Identities for `g₈₂`**:
1. `0 < ramanujanG82` and `ramanujanG82⁻¹ = (√((13 + √41)/2) - √((5 + √41)/2)) / 2`,
2. `ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2 = (9 + √41) / 2`,
3. `ramanujanG82 ^ 2 - ramanujanG82⁻¹ ^ 2 = √((53 + 9 √41) / 2)`,
4. `ramanujanG82 ^ 8 - 9 * ramanujanG82 ^ 6 + 12 * ramanujanG82 ^ 4 - 9 * ramanujanG82 ^ 2 + 1 = 0`. -/
theorem ramanujanClassInvariant82_identities :
    0 < ramanujanG82 ∧
    ramanujanG82⁻¹ =
      (Real.sqrt ((13 + Real.sqrt 41) / 2) - Real.sqrt ((5 + Real.sqrt 41) / 2)) / 2 ∧
    ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2 = (9 + Real.sqrt 41) / 2 ∧
    ramanujanG82 ^ 2 - ramanujanG82⁻¹ ^ 2 = Real.sqrt ((53 + 9 * Real.sqrt 41) / 2) ∧
    ramanujanG82 ^ 8 - 9 * ramanujanG82 ^ 6 + 12 * ramanujanG82 ^ 4 -
      9 * ramanujanG82 ^ 2 + 1 = 0 := by
  let a : ℝ := (13 + Real.sqrt 41) / 2
  let b : ℝ := (5 + Real.sqrt 41) / 2
  have hs41_pos : 0 < Real.sqrt 41 := Real.sqrt_pos.mpr (by norm_num)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let u : ℝ := Real.sqrt a
  let v : ℝ := Real.sqrt b
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ha_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hb_pos
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hv2 : v ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hg_pos : 0 < ramanujanG82 := by
    change 0 < (u + v) / 2; positivity
  have hprod1 : ramanujanG82 * ((u - v) / 2) = 1 := by
    change ((u + v) / 2) * ((u - v) / 2) = 1
    have hdiff : u ^ 2 - v ^ 2 = 4 := by rw [hu2, hv2]; dsimp [a, b]; ring
    linarith [show ((u + v) / 2) * ((u - v) / 2) = (u ^ 2 - v ^ 2) / 4 by ring]
  have hinv : ramanujanG82⁻¹ = (u - v) / 2 :=
    inv_eq_of_mul_eq_one_right hprod1
  have hsum_sq : ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2 = (9 + Real.sqrt 41) / 2 := by
    rw [hinv]
    change ((u + v) / 2) ^ 2 + ((u - v) / 2) ^ 2 = (9 + Real.sqrt 41) / 2
    have halg : ((u + v) / 2) ^ 2 + ((u - v) / 2) ^ 2 = (u ^ 2 + v ^ 2) / 2 := by ring
    rw [halg, hu2, hv2]; dsimp [a, b]; ring
  have hdiff_sq : ramanujanG82 ^ 2 - ramanujanG82⁻¹ ^ 2 = Real.sqrt ((53 + 9 * Real.sqrt 41) / 2) := by
    rw [hinv]
    change ((u + v) / 2) ^ 2 - ((u - v) / 2) ^ 2 = Real.sqrt ((53 + 9 * Real.sqrt 41) / 2)
    have halg : ((u + v) / 2) ^ 2 - ((u - v) / 2) ^ 2 = u * v := by ring
    rw [halg]
    dsimp [u, v]
    rw [← Real.sqrt_mul ha_pos.le]
    congr 1
    dsimp [a, b]
    have hs41_sq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hoctic :
      ramanujanG82 ^ 8 - 9 * ramanujanG82 ^ 6 + 12 * ramanujanG82 ^ 4 -
        9 * ramanujanG82 ^ 2 + 1 = 0 := by
    have hg_ne : ramanujanG82 ≠ 0 := hg_pos.ne'
    have hg4_ne : ramanujanG82 ^ 4 ≠ 0 := pow_ne_zero 4 hg_ne
    have hgi : ramanujanG82 * ramanujanG82⁻¹ = 1 := mul_inv_cancel₀ hg_ne
    have hquad : (ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2) ^ 2 -
        9 * (ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2) + 10 = 0 := by
      rw [hsum_sq]
      have hs41_sq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hmul :
        ramanujanG82 ^ 8 - 9 * ramanujanG82 ^ 6 + 12 * ramanujanG82 ^ 4 -
          9 * ramanujanG82 ^ 2 + 1 =
        ramanujanG82 ^ 4 * ((ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2) ^ 2 -
          9 * (ramanujanG82 ^ 2 + ramanujanG82⁻¹ ^ 2) + 10) := by
      have hg2i : ramanujanG82 ^ 2 * ramanujanG82⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, hgi, one_pow]
      have hg4i : ramanujanG82 ^ 4 * (ramanujanG82⁻¹ ^ 2) ^ 2 = 1 := by
        calc ramanujanG82 ^ 4 * (ramanujanG82⁻¹ ^ 2) ^ 2
            = (ramanujanG82 ^ 2 * ramanujanG82⁻¹ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hg2i, one_pow]
      linear_combination (-2 * ramanujanG82 ^ 4 + 9 * ramanujanG82 ^ 2) * hg2i - hg4i
    rw [hmul, hquad, mul_zero]
  exact ⟨hg_pos, hinv, hsum_sq, hdiff_sq, hoctic⟩

/-- **Kronecker–Ramanujan Lambert-Series to Log-Eta Double-Sum Identity (`0 < q < 1`)**:
1. The double Kronecker–Fourier series `c(m, j) = q^((m + 1)(j + 1)) / (m + 1)` is absolutely
   summable on `ℕ × ℕ`;
2. Summing rows first yields Ramanujan's Lambert series
   `∑' m : ℕ, (q^(m + 1) / (m + 1)) / (1 - q^(m + 1))`;
3. Summing columns first yields Kronecker's first-limit-formula log-eta series
   `-∑' j : ℕ, Real.log (1 - q^(j + 1))`, proving exact equality between the two! -/
theorem kronecker_ramanujan_lambert_logEta_identity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let c : ℕ × ℕ → ℝ := fun p => q ^ ((p.1 + 1) * (p.2 + 1)) / ((p.1 + 1 : ℕ) : ℝ)
    Summable c ∧
    (∑' m : ℕ, (q ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (1 - q ^ (m + 1))) = ∑' p : ℕ × ℕ, c p ∧
    (∑' m : ℕ, (q ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (1 - q ^ (m + 1))) =
      -∑' j : ℕ, Real.log (1 - q ^ (j + 1)) := by
  intro c
  have hdom1 : Summable (fun m : ℕ => q * q ^ m) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left q
  have hdom2 : Summable (fun j : ℕ => q ^ j) :=
    summable_geometric_of_lt_one hq0.le hq1
  have hdom_prod : Summable (fun p : ℕ × ℕ => (q * q ^ p.1) * q ^ p.2) :=
    Summable.mul_of_nonneg hdom1 hdom2 (fun _ => by positivity) (fun _ => by positivity)
  have hc_sum : Summable c := by
    refine Summable.of_nonneg_of_le (fun p => by dsimp [c]; positivity) (fun p => ?_) hdom_prod
    dsimp [c]
    have hexp_ge : p.1 + p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
    have hpow_le : q ^ ((p.1 + 1) * (p.2 + 1)) ≤ q ^ (p.1 + p.2 + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le hexp_ge
    have hden_ge1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + 1)
    calc q ^ ((p.1 + 1) * (p.2 + 1)) / ((p.1 + 1 : ℕ) : ℝ)
        ≤ q ^ ((p.1 + 1) * (p.2 + 1)) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg hq0.le _) zero_lt_one hden_ge1
      _ ≤ q ^ (p.1 + p.2 + 1) := by rw [div_one]; exact hpow_le
      _ = (q * q ^ p.1) * q ^ p.2 := by ring
  have hrow : ∀ m : ℕ,
      (∑' j : ℕ, c (m, j)) = (q ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (1 - q ^ (m + 1)) := by
    intro m
    let r : ℝ := q ^ (m + 1)
    have hr0 : 0 ≤ r := pow_nonneg hq0.le _
    have hr1 : r < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
    have hhs := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r / ((m + 1 : ℕ) : ℝ))
    have hrew : (fun j : ℕ => (r / ((m + 1 : ℕ) : ℝ)) * r ^ j) = (fun j : ℕ => c (m, j)) := by
      ext j; dsimp [c, r]
      rw [pow_mul, pow_succ']; ring
    rw [hrew] at hhs
    rw [hhs.tsum_eq, div_eq_mul_inv ((r / ((m + 1 : ℕ) : ℝ))) (1 - r)]
  have hcol : ∀ j : ℕ,
      (∑' m : ℕ, c (m, j)) = -Real.log (1 - q ^ (j + 1)) := by
    intro j
    let x : ℝ := q ^ (j + 1)
    have hx_abs : |x| < 1 := by
      rw [abs_of_pos (pow_pos hq0 _)]
      exact pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
    have hhs := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
    have hrew : (fun m : ℕ => x ^ (m + 1) / ((m : ℝ) + 1)) = (fun m : ℕ => c (m, j)) := by
      ext m; dsimp [c, x]
      rw [mul_comm (m + 1) (j + 1), pow_mul, Nat.cast_add, Nat.cast_one]
    rw [hrew] at hhs
    exact hhs.tsum_eq
  have hlambert :
      (∑' m : ℕ, (q ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (1 - q ^ (m + 1))) = ∑' p : ℕ × ℕ, c p := by
    rw [hc_sum.tsum_prod]
    exact tsum_congr fun m => (hrow m).symm
  have hlog :
      (∑' p : ℕ × ℕ, c p) = -∑' j : ℕ, Real.log (1 - q ^ (j + 1)) := by
    have hc_swap : Summable (fun p : ℕ × ℕ => c (Equiv.prodComm ℕ ℕ p)) :=
      hc_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq c, hc_swap.tsum_prod]
    dsimp [Equiv.prodComm]
    simp_rw [hcol]
    exact tsum_neg
  exact ⟨hc_sum, hlambert, hlambert.trans hlog⟩

/-- **Kronecker–Koenigs Doubling Elimination of `O(1)` Local-Height / Discriminant Offsets**:
If a local or naive height `lamLoc : G → ℝ` differs from a quadratic canonical height `hHat : G → ℝ`
(`hHat(2 • P) = 4 * hHat(P)`) by a uniformly bounded offset `|lamLoc(Q) - hHat(Q)| ≤ C` (such as
Kronecker's `(1 / 12) ln |Δ|` constant), then Koenigs doubling `4⁻ⁿ lamLoc((2^n) • P)` converges to
`hHat(P)` at geometric rate `C / 4^n`. -/
theorem kronecker_koenigs_doubling_eliminates_offset
    {G : Type*} [AddCommMonoid G] (lamLoc hHat : G → ℝ) {C : ℝ}
    (hquad : ∀ Q : G, hHat ((2 : ℕ) • Q) = 4 * hHat Q)
    (hbound : ∀ Q : G, |lamLoc Q - hHat Q| ≤ C) (P : G) :
    (∀ n : ℕ, |lamLoc ((2 ^ n) • P) / (4 : ℝ) ^ n - hHat P| ≤ C * (1 / 4 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => lamLoc ((2 ^ n) • P) / (4 : ℝ) ^ n) atTop (𝓝 (hHat P)) := by
  have hiter : ∀ n : ℕ, hHat ((2 ^ n) • P) = (4 : ℝ) ^ n * hHat P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_nsmul', hquad ((2 ^ n) • P), ih, pow_succ']; ring
  have herr : ∀ n : ℕ, |lamLoc ((2 ^ n) • P) / (4 : ℝ) ^ n - hHat P| ≤ C * (1 / 4 : ℝ) ^ n := by
    intro n
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
    have hrew : lamLoc ((2 ^ n) • P) / (4 : ℝ) ^ n - hHat P =
        (lamLoc ((2 ^ n) • P) - hHat ((2 ^ n) • P)) / (4 : ℝ) ^ n := by
      rw [hiter n]; field_simp [h4pos.ne']
    rw [hrew, abs_div, abs_of_pos h4pos, one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hbound ((2 ^ n) • P)) h4pos.le
  refine ⟨herr, ?_⟩
  have hzero : Tendsto (fun n : ℕ => lamLoc ((2 ^ n) • P) / (4 : ℝ) ^ n - hHat P) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun n : ℕ => C * (1 / 4 : ℝ) ^ n)
        (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact herr n) ?_)
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
  have hadd := hzero.add (tendsto_const_nhds (x := hHat P))
  rw [zero_add] at hadd
  exact hadd.congr fun n => sub_add_cancel _ _

/-!
## 3. Universal Single-Prime Rank-`≤ 2` Ceiling, `E₈₃` Rank-`0` Collapse, & Unconditional Rank-`3` `2`-Isogeny Descent + `Sha(E₈₂/ℚ)[2^∞] = 0` on `E₈₂ : y² = x³ - 82 x`
-/

/-- **Universal Single-Odd-Prime Weak Mordell–Weil Ceiling `#(E_p(ℚ) / 2 E_p(ℚ)) ≤ 8` & Rank `≤ 2`**:
1. For **every** odd prime `p`, `Nat.card (E_lem^(p)(ℚ) ⧸ 2 E_lem^(p)(ℚ)) ≤ 8`;
2. Consequently, in **every** structural decomposition `(ZMod 2 × (Fin r → ℤ)) ≃+ E_lem^(p)(ℚ)`,
   **`r ≤ 2`** (proving no single odd prime `p` can ever achieve Mordell–Weil rank `≥ 3` on
   `y² = x³ - p x`).
3. Instantiated at `p = 83 = ((3²)² + 1) + 1 ≡ 3 (mod 8)`, `E₈₃(ℚ) ≃+ ZMod 2` has **exact rank `0`**. -/
theorem single_odd_prime_weakMordellWeil_le_eight_and_E83_rank_zero :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nat.card ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) ≤ 8 ∧
      ∀ (r : ℕ),
        Nonempty ((ZMod 2 × (Fin r → ℤ)) ≃+ (lemniscaticTwistCurve (p : ℚ)).toAffine.Point) →
          r ≤ 2) ∧
    (Nonempty ((lemniscaticTwistCurve (83 : ℚ)).toAffine.Point ≃+ ZMod 2) ∧
      Nat.card (lemniscaticTwistCurve (83 : ℚ)).toAffine.Point = 2) := by
  refine ⟨?_, ?_⟩
  · intro p hp hp_odd
    classical
    have hp_ne : (p : ℚ) ≠ 0 := prime_rat_ne_zero p
    have hd_ne : dualParamPrime p ≠ 0 := dualParamPrime_ne_zero p
    rcases parametric_kummer_exactness_odd_prime p hp_odd with
      ⟨h2_E, _, hexact_E, hexact_Ehat, _⟩
    let T0_dual := cmTwoTorsionPt hd_ne
    have hker_dual := (cmTwoIsogeny_dual_comp_ker_and_image (p : ℚ) hp_ne).2.2.2.1
    have hT_dual_ker : dualPhiPrimeHom p T0_dual = 0 := (hker_dual T0_dual).mpr (Or.inr rfl)
    -- Representative lift `rep : ZMod 2 × ZMod 2 → E_p(ℚ)` with `α_p(rep c) = c` on `range(α_p)`
    let rep : ZMod 2 × ZMod 2 → (lemniscaticTwistCurve (p : ℚ)).toAffine.Point :=
      fun c => if h : ∃ P, kummerAlphaPrime p P = c then Classical.choose h else 0
    have hrep_spec : ∀ P, kummerAlphaPrime p (P - rep (kummerAlphaPrime p P)) = 0 := by
      intro P
      have hex : ∃ R, kummerAlphaPrime p R = kummerAlphaPrime p P := ⟨P, rfl⟩
      have hch : kummerAlphaPrime p (rep (kummerAlphaPrime p P)) = kummerAlphaPrime p P := by
        dsimp [rep]; rw [dif_pos hex]; exact Classical.choose_spec hex
      rw [map_sub, hch, sub_self]
    have hwd_fst : ∀ {Q₁ Q₂}, dualPhiPrimeHom p Q₁ = dualPhiPrimeHom p Q₂ →
        (kummerDualAlphaPrime p Q₁).1 = (kummerDualAlphaPrime p Q₂).1 := by
      intro Q₁ Q₂ h12
      have hsub0 : dualPhiPrimeHom p (Q₁ - Q₂) = 0 := by rw [map_sub, h12, sub_self]
      rcases (hker_dual (Q₁ - Q₂)).mp hsub0 with h0 | hT
      · rw [sub_eq_zero.mp h0]
      · have hm := congr_arg (fun v => v.1) (congr_arg (kummerDualAlphaPrime p) hT)
        rw [map_sub, kummerDualAlphaPrime_torsion p hp_odd] at hm
        dsimp at hm
        exact sub_eq_zero.mp hm
    let rawTag : (lemniscaticTwistCurve (p : ℚ)).toAffine.Point → (ZMod 2 × ZMod 2) × ZMod 2 :=
      fun P =>
        let hQ := (hexact_E (P - rep (kummerAlphaPrime p P))).mp (hrep_spec P)
        (kummerAlphaPrime p P, (kummerDualAlphaPrime p (Classical.choose hQ)).1)
    have htag_rel : ∀ P₁ P₂, rawTag P₁ = rawTag P₂ ↔ P₁ - P₂ ∈ twoDoublesSubgroupPrime p := by
      intro P₁ P₂
      let hQ₁ := (hexact_E (P₁ - rep (kummerAlphaPrime p P₁))).mp (hrep_spec P₁)
      let hQ₂ := (hexact_E (P₂ - rep (kummerAlphaPrime p P₂))).mp (hrep_spec P₂)
      let Q₁ := Classical.choose hQ₁
      let Q₂ := Classical.choose hQ₂
      have hQ₁_eq : dualPhiPrimeHom p Q₁ = P₁ - rep (kummerAlphaPrime p P₁) := Classical.choose_spec hQ₁
      have hQ₂_eq : dualPhiPrimeHom p Q₂ = P₂ - rep (kummerAlphaPrime p P₂) := Classical.choose_spec hQ₂
      constructor
      · intro hEq
        have hα_eq : kummerAlphaPrime p P₁ = kummerAlphaPrime p P₂ := congr_arg Prod.fst hEq
        have hfst_eq : (kummerDualAlphaPrime p Q₁).1 = (kummerDualAlphaPrime p Q₂).1 :=
          congr_arg Prod.snd hEq
        have hdiff_phi : dualPhiPrimeHom p (Q₁ - Q₂) = P₁ - P₂ := by
          rw [map_sub, hQ₁_eq, hQ₂_eq, hα_eq]; abel
        have hfst0 : (kummerDualAlphaPrime p (Q₁ - Q₂)).1 = 0 := by
          rw [map_sub]; change (kummerDualAlphaPrime p Q₁).1 - (kummerDualAlphaPrime p Q₂).1 = 0
          rw [hfst_eq, sub_self]
        let Q' := if (kummerDualAlphaPrime p (Q₁ - Q₂)).2 = 0 then Q₁ - Q₂ else (Q₁ - Q₂) + T0_dual
        have hQ'_0 : kummerDualAlphaPrime p Q' = 0 := by
          dsimp [Q']
          by_cases hb2 : (kummerDualAlphaPrime p (Q₁ - Q₂)).2 = 0
          · rw [if_pos hb2]; exact Prod.ext hfst0 hb2
          · have hb2_1 : (kummerDualAlphaPrime p (Q₁ - Q₂)).2 = 1 := by
              rcases zmod2_eq_zero_or_one (kummerDualAlphaPrime p (Q₁ - Q₂)).2 with h0 | h1
              · exact (hb2 h0).elim
              · exact h1
            rw [if_neg hb2, map_add, kummerDualAlphaPrime_torsion p hp_odd]
            exact Prod.ext (by change (kummerDualAlphaPrime p (Q₁ - Q₂)).1 + 0 = 0; rw [hfst0, add_zero])
              (by change (kummerDualAlphaPrime p (Q₁ - Q₂)).2 + 1 = 0; rw [hb2_1]; decide)
        have hQ'_phi : dualPhiPrimeHom p Q' = P₁ - P₂ := by
          dsimp [Q']
          split_ifs
          · exact hdiff_phi
          · rw [map_add, hdiff_phi, hT_dual_ker, add_zero]
        rcases (hexact_Ehat Q').mp hQ'_0 with ⟨R, hR⟩
        exact ⟨R, by rw [← h2_E R, hR, hQ'_phi]⟩
      · rintro ⟨R, hR⟩
        have hα_sub : kummerAlphaPrime p (P₁ - P₂) = 0 := by
          rw [← hR, map_add]; exact zmod2_prod_add_self _
        have hα_eq : kummerAlphaPrime p P₁ = kummerAlphaPrime p P₂ := by
          have h1 := hα_sub; rw [map_sub] at h1; exact sub_eq_zero.mp h1
        have hphi_eq : dualPhiPrimeHom p Q₁ = dualPhiPrimeHom p (Q₂ + phiPrimeHom p R) := by
          rw [map_add, h2_E R, hQ₁_eq, hQ₂_eq, hα_eq, hR]; abel
        have hfst_eq := hwd_fst hphi_eq
        have hphi_R0 : kummerDualAlphaPrime p (phiPrimeHom p R) = 0 :=
          (hexact_Ehat (phiPrimeHom p R)).mpr ⟨R, rfl⟩
        rw [map_add, hphi_R0, add_zero] at hfst_eq
        exact Prod.ext hα_eq hfst_eq
    let qTag : ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) →
        (ZMod 2 × ZMod 2) × ZMod 2 :=
      Quotient.lift rawTag (fun a b hab => (htag_rel a b).mpr (by
        have hmem : -a + b ∈ twoDoublesSubgroupPrime p :=
          (QuotientAddGroup.leftRel_apply).mp hab
        rcases hmem with ⟨R, hR⟩
        refine ⟨-R, ?_⟩
        calc (-R) + (-R) = -(R + R) := by abel
          _ = -(-a + b) := by rw [hR]
          _ = a - b := by abel))
    have hqTag_inj : Function.Injective qTag := by
      intro x y hxy
      obtain ⟨Px, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨Py, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact (htag_rel Px Py).mp hxy
    have hle8 : Nat.card ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) ≤ 8 := by
      have hle := Nat.card_le_card_of_injective qTag hqTag_inj
      have hc8 : Nat.card ((ZMod 2 × ZMod 2) × ZMod 2) = 8 := by
        rw [Nat.card_eq_fintype_card]; decide
      omega
    refine ⟨hle8, fun r ⟨e⟩ => ?_⟩
    -- Project `ZMod 2 × (Fin r → ℤ)` onto `ZMod 2 × (Fin r → ZMod 2)` (size `2^(r + 1)`) via `e⁻¹`!
    let π_mod2 : (lemniscaticTwistCurve (p : ℚ)).toAffine.Point →+ ZMod 2 × (Fin r → ZMod 2) :=
      { toFun := fun P =>
          let v := e.symm P
          (v.1, fun i => (v.2 i : ZMod 2))
        map_zero' := by
          simp only [map_zero]
          exact Prod.ext rfl (funext fun _ => Int.cast_zero)
        map_add' := fun P₁ P₂ => by
          simp only [map_add]
          exact Prod.ext rfl (funext fun i => Int.cast_add _ _) }
    have hπ_van : ∀ P ∈ twoDoublesSubgroupPrime p, π_mod2 P = 0 := by
      rintro P ⟨R, rfl⟩
      rw [map_add]
      ext
      · exact zmod2_add_self _
      · exact zmod2_add_self _
    let π_quot : ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) →+
        ZMod 2 × (Fin r → ZMod 2) :=
      QuotientAddGroup.lift (twoDoublesSubgroupPrime p) π_mod2 hπ_van
    have hπ_surj : Function.Surjective π_quot := by
      rintro ⟨b₀, f⟩
      let P : (lemniscaticTwistCurve (p : ℚ)).toAffine.Point :=
        e (b₀, fun i => (f i).val)
      refine ⟨QuotientAddGroup.mk P, ?_⟩
      dsimp [π_quot, π_mod2, P]
      rw [e.symm_apply_apply]
      ext
      · rfl
      · dsimp; exact ZMod.natCast_zmod_val (f _)
    haveI hfin_q : Finite ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) :=
      Finite.of_injective qTag hqTag_inj
    have hcard_ge : Nat.card (ZMod 2 × (Fin r → ZMod 2)) ≤
        Nat.card ((lemniscaticTwistCurve (p : ℚ)).toAffine.Point ⧸ twoDoublesSubgroupPrime p) :=
      Nat.card_le_card_of_surjective π_quot hπ_surj
    have hcard_pow : Nat.card (ZMod 2 × (Fin r → ZMod 2)) = 2 * 2 ^ r := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hle_pow : 2 * 2 ^ r ≤ 8 := by omega
    by_contra hgt
    have hr3 : 3 ≤ r := by omega
    have hpow8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr3
    omega
  · rcases lemniscaticTwistPrime_mod8_three_rank_zero_mordellWeil 83 (by decide) with ⟨_, h2, h3⟩
    exact ⟨h2, h3⟩

/-- Dual parameter `-4 * 82 = -328` (`Ê₈₂ : Y² = X³ + 328 X`) for `E₈₂ : y² = x³ - 82 x`. -/
abbrev dualParam82 : ℚ := -4 * 82

/-- Degree-`2` CM isogeny `φ₈₂ : E₈₂(ℚ) →+ Ê₈₂(ℚ)`. -/
def phi82Hom :
    (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point →+
      (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  cmTwoIsogenyHom 82 (by norm_num)

/-- Dual degree-`2` CM isogeny `φ̂₈₂ : Ê₈₂(ℚ) →+ E₈₂(ℚ)`. -/
def dualPhi82Hom :
    (lemniscaticTwistCurve dualParam82).toAffine.Point →+
      (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  cmDualTwoIsogenyHom 82 (by norm_num)

/-- `3`-bit Kummer connecting homomorphism `α₈₂ : E₈₂(ℚ) →+ (ZMod 2 × ZMod 2) × ZMod 2`,
tracking `⟨-1, 2, 41⟩ ≤ ℚˣ / (ℚˣ)²` (`T₀ = (0, 0) ↦ ((1, 1), 1)`). -/
def kummerAlpha82 :
    (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point →+ (ZMod 2 × ZMod 2) × ZMod 2 :=
  (kummerConnectingHom 82 (by norm_num)
    (fun q => (ratNegBit q, ratPrimeParity 2 q))
    (fun hq hr => Prod.ext (ratNegBit_mul hq hr) (ratPrimeParity_mul 2 hq hr))
    (fun hq => Prod.ext (ratNegBit_sq hq) (ratPrimeParity_sq 2 hq))).prod
  ((AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp
    (kummerConnectingHom 82 (by norm_num)
      (fun q => (ratPrimeParity 41 q, 0))
      (fun hq hr => Prod.ext (ratPrimeParity_mul 41 hq hr) (by simp))
      (fun hq => Prod.ext (ratPrimeParity_sq 41 hq) rfl)))

/-- `2`-bit dual Kummer connecting homomorphism `α̂₈₂ : Ê₈₂(ℚ) →+ ZMod 2 × ZMod 2`,
tracking `⟨2, 41⟩ ≤ ℚˣ / (ℚˣ)²` (`T̂₀ = (0, 0) ↦ (1, 1)` since `328 = 2³ · 41`). -/
def kummerDualAlpha82 :
    (lemniscaticTwistCurve dualParam82).toAffine.Point →+ ZMod 2 × ZMod 2 :=
  kummerConnectingHom dualParam82 (by norm_num)
    (fun q => (ratPrimeParity 2 q, ratPrimeParity 41 q))
    (fun hq hr => Prod.ext (ratPrimeParity_mul 2 hq hr) (ratPrimeParity_mul 41 hq hr))
    (fun hq => Prod.ext (ratPrimeParity_sq 2 hq) (ratPrimeParity_sq 41 hq))

lemma kummerAlpha82_some {x y : ℚ}
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y) :
    kummerAlpha82 (.some hP) =
      if x = 0 then
        ((ratNegBit (-82), ratPrimeParity 2 (-82)), ratPrimeParity 41 (-82))
      else
        ((ratNegBit x, ratPrimeParity 2 x), ratPrimeParity 41 x) := by
  dsimp [kummerAlpha82, kummerConnectingHom, kummerConnectingFun]
  split_ifs <;> rfl

lemma kummerDualAlpha82_some {X Y : ℚ}
    (hQ : (lemniscaticTwistCurve dualParam82).toAffine.Nonsingular X Y) :
    kummerDualAlpha82 (.some hQ) =
      if X = 0 then (ratPrimeParity 2 328, ratPrimeParity 41 328)
      else (ratPrimeParity 2 X, ratPrimeParity 41 X) := by
  dsimp [kummerDualAlpha82, kummerConnectingHom, kummerConnectingFun, dualParam82]
  norm_num

private lemma ratPrimeParity_zero_implies_even_num {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq_den : Even (padicValNat p q.den))
    (hpar0 : ratPrimeParity p q = 0) :
    Even (padicValNat p q.num.natAbs) := by
  unfold ratPrimeParity padicValRat at hpar0
  have hval_int : padicValInt p q.num = (padicValNat p q.num.natAbs : ℤ) := rfl
  rw [hval_int] at hpar0
  have hdvd2 : (2 : ℤ) ∣ ((padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hpar0
  rcases hdvd2 with ⟨k, hk⟩
  rcases hq_den with ⟨m, hm⟩
  have ha_eq : (padicValNat p q.num.natAbs : ℤ) = 2 * (k + (m : ℤ)) := by
    rw [hm, Nat.cast_add] at hk; linarith
  have hnn : (0 : ℤ) ≤ (padicValNat p q.num.natAbs : ℤ) := Nat.cast_nonneg _
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ k + (m : ℤ))
  refine ⟨r, ?_⟩
  have hr2 : (padicValNat p q.num.natAbs : ℤ) = ((r + r : ℕ) : ℤ) := by
    rw [Nat.cast_add]; linarith
  exact Nat.cast_injective hr2

private lemma nat_isSquare_of_all_even_r3 :
    ∀ (n : ℕ), n ≠ 0 → (∀ q : ℕ, Nat.Prime q → Even (padicValNat q n)) →
      ∃ m : ℕ, n = m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn0 heven
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨1, by ring⟩
      · let q := n.minFac
        have hq : Nat.Prime q := Nat.minFac_prime hn1
        haveI : Fact q.Prime := ⟨hq⟩
        have hqdvd : q ∣ n := Nat.minFac_dvd n
        have hpos_val : 1 ≤ padicValNat q n := by
          rw [← padicValNat_dvd_iff_le hn0, pow_one]; exact hqdvd
        rcases heven q hq with ⟨k, hk⟩
        have h2_val : 2 ≤ padicValNat q n := by omega
        rcases (padicValNat_dvd_iff_le hn0).mpr h2_val with ⟨n', hn'⟩
        have hn'0 : n' ≠ 0 := by intro h0; rw [h0, mul_zero] at hn'; exact hn0 hn'
        have hn'_lt : n' < n := by
          have hq4 : 4 ≤ q ^ 2 := by have := hq.two_le; nlinarith
          have hmul4 : 4 * n' ≤ q ^ 2 * n' := Nat.mul_le_mul_right n' hq4
          have : 1 ≤ n' := Nat.pos_of_ne_zero hn'0
          omega
        have heven' : ∀ r : ℕ, Nat.Prime r → Even (padicValNat r n') := by
          intro r hr
          haveI : Fact r.Prime := ⟨hr⟩
          have hmul : padicValNat r n = padicValNat r (q ^ 2) + padicValNat r n' := by
            rw [hn']; exact padicValNat.mul (pow_ne_zero 2 hq.ne_zero) hn'0
          have hpow : padicValNat r (q ^ 2) = 2 * padicValNat r q := padicValNat.pow 2 hq.ne_zero
          rcases heven r hr with ⟨s, hs⟩
          exact ⟨s - padicValNat r q, by omega⟩
        rcases ih n' hn'_lt hn'0 heven' with ⟨m', hm'⟩
        exact ⟨q * m', by rw [hn', hm']; ring⟩

private lemma rat_isSquare_of_pos_all_even_r3 {q : ℚ} (hq_pos : 0 < q)
    (hden : ∀ r : ℕ, Nat.Prime r → Even (padicValNat r q.den))
    (hnum : ∀ r : ℕ, Nat.Prime r → Even (padicValNat r q.num.natAbs)) :
    ∃ t : ℚ, t ≠ 0 ∧ q = t ^ 2 := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hn_ne0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_pos.ne'
  rcases nat_isSquare_of_all_even_r3 q.num.natAbs hn_ne0 hnum with ⟨a, ha⟩
  rcases nat_isSquare_of_all_even_r3 q.den q.pos.ne' hden with ⟨b, hb⟩
  have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha; exact hn_ne0 (by simp [ha])
  have hb0 : b ≠ 0 := by intro h0; rw [h0] at hb; exact q.pos.ne' (by simp [hb])
  have hnum_eq : q.num = (a : ℤ) ^ 2 := by
    have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [← h1, ha]; push_cast; rfl
  refine ⟨(a : ℚ) / (b : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0), ?_⟩
  conv_lhs => rw [← q.num_div_den, hnum_eq, hb]
  push_cast; ring

/-- Three compact-oval integer generators `Q₁ = (-1, 9)`, `Q₂ = (-8, 12)`, `Q₃ = (-9, 3)`
of `E₈₂ : y² = x³ - 82 x` inside `(-√82, 0)`. -/
def lem82Q1 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (-1) 9).mpr (by norm_num))

def lem82Q2 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (-8) 12).mpr (by norm_num))

def lem82Q3 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (-9) 3).mpr (by norm_num))

/-- Auxiliary standard-basis rational points `U₂ = (18, 66)` and `U₃ = (41/4, 123/8)` on `E₈₂`
carrying pure Kummer classes `((0, 1), 0)` and `((0, 0), 1)`, plus dual basis points
`R̂₁ = (8, 56)` and `R̂₂ = (41, 287)` on `Ê₈₂ : Y² = X³ + 328 X`. -/
def lem82U2 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 18 66).mpr (by norm_num))

def lem82U3 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (41 / 4) (123 / 8)).mpr (by norm_num))

def dualLem82R1 : (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 8 56).mpr (by norm_num))

def dualLem82R2 : (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 41 287).mpr (by norm_num))

lemma kummer82_basis_values :
    kummerAlpha82 (cmTwoTorsionPt (by norm_num : (82 : ℚ) ≠ 0)) = ((1, 1), 1) ∧
    kummerAlpha82 lem82Q1 = ((1, 0), 0) ∧
    kummerAlpha82 lem82Q2 = ((1, 1), 0) ∧
    kummerAlpha82 lem82Q3 = ((1, 0), 0) ∧
    kummerAlpha82 lem82U2 = ((0, 1), 0) ∧
    kummerAlpha82 lem82U3 = ((0, 0), 1) ∧
    kummerDualAlpha82 (cmTwoTorsionPt (by norm_num : dualParam82 ≠ 0)) = (1, 1) ∧
    kummerDualAlpha82 dualLem82R1 = (1, 0) ∧
    kummerDualAlpha82 dualLem82R2 = (0, 1) := by
  have hpar2_2 : ratPrimeParity 2 (2 : ℚ) = 1 := by
    simpa using ratPrimeParity_self 2
  have hpar2_41 : ratPrimeParity 2 (41 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 2 41 (by decide)
  have hpar41_41 : ratPrimeParity 41 (41 : ℚ) = 1 := by
    simpa using ratPrimeParity_self 41
  have hpar41_2 : ratPrimeParity 41 (2 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 41 2 (by decide)
  have hpar2_1 : ratPrimeParity 2 (1 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 2 1 (by decide)
  have hpar41_1 : ratPrimeParity 41 (1 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 41 1 (by decide)
  have hpar2_3 : ratPrimeParity 2 (3 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 2 3 (by decide)
  have hpar41_3 : ratPrimeParity 41 (3 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 41 3 (by decide)
  have hpar2_8 : ratPrimeParity 2 (8 : ℚ) = 1 := by
    rw [show (8 : ℚ) = 2 * (2 : ℚ) ^ 2 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num), hpar2_2,
      ratPrimeParity_sq 2 (by norm_num), add_zero]
  have hpar41_8 : ratPrimeParity 41 (8 : ℚ) = 0 := by
    rw [show (8 : ℚ) = 2 * (2 : ℚ) ^ 2 by norm_num,
      ratPrimeParity_mul 41 (by norm_num) (by norm_num), hpar41_2,
      ratPrimeParity_sq 41 (by norm_num), add_zero]
  have hpar2_9 : ratPrimeParity 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, ratPrimeParity_sq 2 (by norm_num)]
  have hpar41_9 : ratPrimeParity 41 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, ratPrimeParity_sq 41 (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [cmTwoTorsionPt]
    rw [kummerAlpha82_some, if_pos rfl, ratPrimeParity_neg, ratPrimeParity_neg,
      show (82 : ℚ) = 2 * 41 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num),
      ratPrimeParity_mul 41 (by norm_num) (by norm_num),
      hpar2_2, hpar2_41, hpar41_2, hpar41_41]
    unfold ratNegBit; norm_num
  · dsimp [lem82Q1]
    rw [kummerAlpha82_some, if_neg (by norm_num), ratPrimeParity_neg, ratPrimeParity_neg,
      hpar2_1, hpar41_1]
    unfold ratNegBit; norm_num
  · dsimp [lem82Q2]
    rw [kummerAlpha82_some, if_neg (by norm_num), ratPrimeParity_neg, ratPrimeParity_neg,
      hpar2_8, hpar41_8]
    unfold ratNegBit; norm_num
  · dsimp [lem82Q3]
    rw [kummerAlpha82_some, if_neg (by norm_num), ratPrimeParity_neg, ratPrimeParity_neg,
      hpar2_9, hpar41_9]
    unfold ratNegBit; norm_num
  · dsimp [lem82U2]
    rw [kummerAlpha82_some, if_neg (by norm_num), show (18 : ℚ) = 2 * 9 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num),
      ratPrimeParity_mul 41 (by norm_num) (by norm_num),
      hpar2_2, hpar2_9, hpar41_2, hpar41_9]
    unfold ratNegBit; norm_num
  · dsimp [lem82U3]
    rw [kummerAlpha82_some, if_neg (by norm_num),
      show (41 / 4 : ℚ) = 41 * (1 / 2 : ℚ) ^ 2 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num),
      ratPrimeParity_mul 41 (by norm_num) (by norm_num),
      ratPrimeParity_sq 2 (by norm_num), ratPrimeParity_sq 41 (by norm_num),
      hpar2_41, hpar41_41]
    unfold ratNegBit; norm_num
  · dsimp [cmTwoTorsionPt]
    rw [kummerDualAlpha82_some, if_pos rfl, show (328 : ℚ) = 8 * 41 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num),
      ratPrimeParity_mul 41 (by norm_num) (by norm_num),
      hpar2_8, hpar2_41, hpar41_8, hpar41_41, add_zero, zero_add]
  · dsimp [dualLem82R1]
    rw [kummerDualAlpha82_some, if_neg (by norm_num), hpar2_8, hpar41_8]
  · dsimp [dualLem82R2]
    rw [kummerDualAlpha82_some, if_neg (by norm_num), hpar2_41, hpar41_41]

/-- **Unconditional `2`-Isogeny Kummer Exactness & Full `8 × 4` Selmer Surjectivity on `E₈₂`**:
1. `dualPhi82Hom (phi82Hom P) = P + P` and `phi82Hom (dualPhi82Hom Q) = Q + Q`,
2. `kummerAlpha82 P = 0 ↔ ∃ Q, dualPhi82Hom Q = P` (`ker α₈₂ = im φ̂₈₂`),
3. `Function.Surjective kummerAlpha82` (all **`8`** classes in `⟨-1, 2, 41⟩` hit globally!),
4. `kummerDualAlpha82 Q = 0 ↔ ∃ P, phi82Hom P = Q` (`ker α̂₈₂ = im φ₈₂`),
5. `Function.Surjective kummerDualAlpha82` (all **`4`** positive classes in `⟨2, 41⟩` hit globally,
   certifying **`Sha(E₈₂/ℚ)[2^∞] = 0`** via `sha_twoPrimary_tower_zero_of_isogeny_selmer_surjective`). -/
theorem kummer82_exactness_and_full_selmer_surjectivity :
    (∀ P, dualPhi82Hom (phi82Hom P) = P + P) ∧
    (∀ Q, phi82Hom (dualPhi82Hom Q) = Q + Q) ∧
    (∀ P, kummerAlpha82 P = 0 ↔ ∃ Q, dualPhi82Hom Q = P) ∧
    Function.Surjective kummerAlpha82 ∧
    (∀ Q, kummerDualAlpha82 Q = 0 ↔ ∃ P, phi82Hom P = Q) ∧
    Function.Surjective kummerDualAlpha82 := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hd328 : dualParam82 ≠ 0 := by norm_num
  rcases cmTwoIsogeny_dual_comp_ker_and_image 82 hd82 with
    ⟨hc1, hc2, hker1, hker2, him_dual, him_phi⟩
  rcases kummer82_basis_values with
    ⟨hT0, hQ1, _, _, hU2, hU3, hTd0, hR1, hR2⟩
  have hexact_E : ∀ P, kummerAlpha82 P = 0 ↔ ∃ Q, dualPhi82Hom Q = P := by
    intro P
    constructor
    · intro h0
      cases P with
      | zero => exact ⟨0, map_zero _⟩
      | @some x y hP =>
          by_cases hx : x = 0
          · exfalso
            have hy : y = 0 := by
              have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
              rw [hx] at heq; nlinarith
            have hPT : (WeierstrassCurve.Affine.Point.some hP :
                (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) = cmTwoTorsionPt hd82 := by
              dsimp [cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
            rw [hPT, hT0] at h0; cases h0
          · rw [kummerAlpha82_some, if_neg hx] at h0
            have hneg0 : ratNegBit x = 0 := congr_arg (fun v => v.1.1) h0
            have h2_0 : ratPrimeParity 2 x = 0 := congr_arg (fun v => v.1.2) h0
            have h41_0 : ratPrimeParity 41 x = 0 := congr_arg Prod.snd h0
            have hx_pos : 0 < x := by
              unfold ratNegBit at hneg0
              by_cases hlt : x < 0
              · rw [if_pos hlt] at hneg0; cases hneg0
              · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)
            have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
            have heq_int : y ^ 2 = x ^ 3 - ((82 : ℤ) : ℚ) * x := by push_cast; exact heq
            rcases lemniscaticTwist_rat_abscissa_even_padicVal (d := 82) heq_int hx with
              ⟨hden_ev, hnum_unram⟩
            have hnum_ev : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p x.num.natAbs) := by
              intro p hp
              by_cases hp2 : p = 2
              · subst hp2; exact ratPrimeParity_zero_implies_even_num (hden_ev 2 hp) h2_0
              · by_cases hp41 : p = 41
                · subst hp41; exact ratPrimeParity_zero_implies_even_num (hden_ev 41 hp) h41_0
                · have hnd : ¬ (p ∣ (82 : ℤ).natAbs) := by
                    change ¬ (p ∣ 82)
                    intro hdvd
                    rw [show (82 : ℕ) = 2 * 41 by decide] at hdvd
                    rcases hp.dvd_mul.mp hdvd with hd2 | hd41
                    · exact hp2 ((Nat.dvd_prime (by decide)).mp hd2 |>.resolve_left hp.ne_one)
                    · exact hp41 ((Nat.dvd_prime (by decide)).mp hd41 |>.resolve_left hp.ne_one)
                  exact hnum_unram p hp hnd
            rcases rat_isSquare_of_pos_all_even_r3 hx_pos hden_ev hnum_ev with ⟨t, ht, hxt⟩
            exact (him_dual hP hx).mpr ⟨t, ht, hxt⟩
    · rintro ⟨Q, rfl⟩
      cases Q with
      | zero => rw [affinePoint_zero_eq_r3, map_zero, map_zero]
      | @some X Y hQ =>
          dsimp [dualPhi82Hom]
          rw [cmDualTwoIsogenyHom_apply_some hd82 hQ]
          by_cases hX : X = 0
          · simp only [dif_pos hX, map_zero]
          · simp only [dif_neg hX]
            have hY : Y ≠ 0 := by
              intro hY0
              have heq := (lemniscaticTwist_nonsingular_iff hd328 X Y).mp hQ
              rw [hY0] at heq
              have hfac : X * (X ^ 2 + 328) = 0 := by dsimp [dualParam82] at heq; linarith
              have hpos : 0 < X ^ 2 + 328 := by positivity
              linarith [(mul_eq_zero.mp hfac).resolve_left hX]
            have hne : Y ^ 2 / (4 * X ^ 2) ≠ 0 :=
              div_ne_zero (pow_ne_zero 2 hY) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
            rw [kummerAlpha82_some, if_neg hne]
            have hsq : Y ^ 2 / (4 * X ^ 2) = (Y / (2 * X)) ^ 2 := by ring
            have harg_ne : Y / (2 * X) ≠ 0 := div_ne_zero hY (mul_ne_zero (by norm_num) hX)
            rw [hsq, ratNegBit_sq harg_ne, ratPrimeParity_sq 2 harg_ne, ratPrimeParity_sq 41 harg_ne]
            rfl
  have hsurj_E : Function.Surjective kummerAlpha82 := by
    rintro ⟨⟨b₁, b₂⟩, b₃⟩
    let P := (if b₁ = 1 then lem82Q1 else 0) +
      (if b₂ = 1 then lem82U2 else 0) +
      (if b₃ = 1 then lem82U3 else 0)
    refine ⟨P, ?_⟩
    dsimp [P]
    rw [map_add, map_add]
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₃ with rfl | rfl <;>
      simp [hQ1, hU2, hU3]
    rfl
  have hexact_Ehat : ∀ Q, kummerDualAlpha82 Q = 0 ↔ ∃ P, phi82Hom P = Q := by
    intro Q
    constructor
    · intro h0
      cases Q with
      | zero => exact ⟨0, map_zero _⟩
      | @some X Y hQ =>
          by_cases hX : X = 0
          · exfalso
            have hY : Y = 0 := by
              have heq := (lemniscaticTwist_nonsingular_iff hd328 X Y).mp hQ
              rw [hX] at heq; nlinarith
            have hQT : (WeierstrassCurve.Affine.Point.some hQ :
                (lemniscaticTwistCurve dualParam82).toAffine.Point) = cmTwoTorsionPt hd328 := by
              dsimp [cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hX, hY⟩
            rw [hQT, hTd0] at h0; cases h0
          · rw [kummerDualAlpha82_some, if_neg hX] at h0
            have h2_0 : ratPrimeParity 2 X = 0 := congr_arg Prod.fst h0
            have h41_0 : ratPrimeParity 41 X = 0 := congr_arg Prod.snd h0
            have heq := (lemniscaticTwist_nonsingular_iff hd328 X Y).mp hQ
            have hX_pos : 0 < X := by
              have hsq_nn : 0 ≤ Y ^ 2 := sq_nonneg Y
              have hfac : Y ^ 2 = X * (X ^ 2 + 328) := by dsimp [dualParam82] at heq; linarith
              have hsum_pos : 0 < X ^ 2 + 328 := by positivity
              by_contra hnot
              have hX_neg : X < 0 := lt_of_le_of_ne (not_lt.mp hnot) hX
              linarith [mul_neg_of_neg_of_pos hX_neg hsum_pos]
            have heq_int : Y ^ 2 = X ^ 3 - ((-328 : ℤ) : ℚ) * X := by
              dsimp [dualParam82] at heq; push_cast; linarith
            rcases lemniscaticTwist_rat_abscissa_even_padicVal (d := -328) heq_int hX with
              ⟨hden_ev, hnum_unram⟩
            have hnum_ev : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p X.num.natAbs) := by
              intro p hp
              by_cases hp2 : p = 2
              · subst hp2; exact ratPrimeParity_zero_implies_even_num (hden_ev 2 hp) h2_0
              · by_cases hp41 : p = 41
                · subst hp41; exact ratPrimeParity_zero_implies_even_num (hden_ev 41 hp) h41_0
                · have hnd : ¬ (p ∣ (-328 : ℤ).natAbs) := by
                    change ¬ (p ∣ 328)
                    intro hdvd
                    rw [show (328 : ℕ) = 2 ^ 3 * 41 by decide] at hdvd
                    rcases hp.dvd_mul.mp hdvd with hd2 | hd41
                    · exact hp2 ((Nat.dvd_prime (by decide)).mp (hp.dvd_of_dvd_pow hd2) |>.resolve_left hp.ne_one)
                    · exact hp41 ((Nat.dvd_prime (by decide)).mp hd41 |>.resolve_left hp.ne_one)
                  exact hnum_unram p hp hnd
            rcases rat_isSquare_of_pos_all_even_r3 hX_pos hden_ev hnum_ev with ⟨T, hT, hXT⟩
            exact (him_phi hQ hX).mpr ⟨T, hT, hXT⟩
    · rintro ⟨P, rfl⟩
      cases P with
      | zero => rw [affinePoint_zero_eq_r3, map_zero, map_zero]
      | @some x y hP =>
          have hφ : phi82Hom (.some hP) = cmTwoIsogenyFun 82 hd82 (.some hP) := rfl
          rw [hφ]
          by_cases hx : x = 0
          · simp only [cmTwoIsogenyFun, dif_pos hx, map_zero]
          · have hy : y ≠ 0 := by
              intro hy0
              have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
              rw [hy0] at heq
              have hx2 : x ^ 2 = 82 := by
                have hfac : x * (x ^ 2 - 82) = 0 := by linarith
                linarith [(mul_eq_zero.mp hfac).resolve_left hx]
              have hv : padicValRat 2 (x ^ 2) = padicValRat 2 82 := by rw [hx2]
              have hr : ratPrimeParity 2 (x ^ 2) = ratPrimeParity 2 82 :=
                congr_arg (fun n : ℤ => (n : ZMod 2)) hv
              rw [ratPrimeParity_sq 2 hx, show (82 : ℚ) = 2 * 41 by norm_num,
                ratPrimeParity_mul 2 (by norm_num) (by norm_num),
                show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ratPrimeParity_self 2,
                show (41 : ℚ) = ((41 : ℕ) : ℚ) by norm_num,
                ratPrimeParity_nat_not_dvd 2 41 (by decide), add_zero] at hr
              cases hr
            simp only [cmTwoIsogenyFun, dif_neg hx]
            have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
            rw [kummerDualAlpha82_some, if_neg hX_ne]
            have hsq : y ^ 2 / x ^ 2 = (y / x) ^ 2 := by ring
            rw [hsq, ratPrimeParity_sq 2 (div_ne_zero hy hx),
              ratPrimeParity_sq 41 (div_ne_zero hy hx)]
            rfl
  have hsurj_Ehat : Function.Surjective kummerDualAlpha82 := by
    rintro ⟨b₁, b₂⟩
    let Q := (if b₁ = 1 then dualLem82R1 else 0) + (if b₂ = 1 then dualLem82R2 else 0)
    refine ⟨Q, ?_⟩
    dsimp [Q]
    rw [map_add]
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
      simp [hR1, hR2]
    rfl
  exact ⟨hc1, hc2, hexact_E, hsurj_E, hexact_Ehat, hsurj_Ehat⟩

/-- **Unconditional Rational Torsion Subgroup `E₈₂(ℚ)_tors = {0, T₀ = (0, 0)} ≃+ ZMod 2`**:
Proved via `#E₈₂(𝔽₃) = 4`, `#E₈₂(𝔽₅) = 10` (`3 · 4 - 10 = 2`), and formal-group torsion-freeness
`formalGroupKernel_torsionFree_of_a1_zero` at `p = 3` and `p = 5`. -/
theorem lemniscaticTwist82_torsion_eq_twoTorsion :
    ∀ T : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) ↔ T = 0 ∨ T = cmTwoTorsionPt (by norm_num : (82 : ℚ) ≠ 0) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hmap_Q : (lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom ℚ) =
      lemniscaticTwistCurve (82 : ℚ) := by
    ext <;> simp [lemniscaticTwistCurve, WeierstrassCurve.map]
  have hΔ3 : (((lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom (ZMod 3))).Δ) ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet.1.1 (82 : ℤ)]
    decide
  have hΔ5 : (((lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom (ZMod 5))).Δ) ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet.1.1 (82 : ℤ)]
    decide
  have hcard3 : Nat.card (((lemniscaticTwistCurve (82 : ℤ)).map
      (Int.castRingHom (ZMod 3))).toAffine.Point) = 4 := by
    have heq3 : { q : ZMod 3 × ZMod 3 //
        ((lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom (ZMod 3))).toAffine.Equation q.1 q.2 } ≃
        { q : ZMod 3 × ZMod 3 // q.2 ^ 2 = q.1 ^ 3 - ((82 : ℤ) : ZMod 3) * q.1 } := by
      refine Equiv.subtypeEquivRight fun q => ?_
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.map]
      constructor <;> intro h <;> linear_combination h
    rw [natCard_weierstrassZModPoint _ hΔ3, Nat.card_congr heq3, Nat.card_eq_fintype_card]; decide
  have hcard5 : Nat.card (((lemniscaticTwistCurve (82 : ℤ)).map
      (Int.castRingHom (ZMod 5))).toAffine.Point) = 10 := by
    have heq5 : { q : ZMod 5 × ZMod 5 //
        ((lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom (ZMod 5))).toAffine.Equation q.1 q.2 } ≃
        { q : ZMod 5 × ZMod 5 // q.2 ^ 2 = q.1 ^ 3 - ((82 : ℤ) : ZMod 5) * q.1 } := by
      refine Equiv.subtypeEquivRight fun q => ?_
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.map]
      constructor <;> intro h <;> linear_combination h
    rw [natCard_weierstrassZModPoint _ hΔ5, Nat.card_congr heq5, Nat.card_eq_fintype_card]; decide
  have htwo_tors : ∀ P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      P + P = 0 ↔ P = 0 ∨ P = cmTwoTorsionPt hd82 := by
    intro P
    constructor
    · intro h2P
      cases P with
      | zero => exact Or.inl rfl
      | @some x y hP =>
          have hy_neg : y = (lemniscaticTwistCurve (82 : ℚ)).toAffine.negY x y := by
            by_contra hne
            have hadd := WeierstrassCurve.Affine.Point.add_some (h₁ := hP) (h₂ := hP) (fun h => hne h.2)
            rw [h2P] at hadd; cases hadd
          have hy0 : y = 0 := by
            dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hy_neg; linarith
          have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
          rw [hy0] at heq
          by_cases hx : x = 0
          · right; dsimp [cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx, hy0⟩
          · exfalso
            have hx2 : x ^ 2 = 82 := by
              have hfac : x * (x ^ 2 - 82) = 0 := by linarith
              linarith [(mul_eq_zero.mp hfac).resolve_left hx]
            have hr : ratPrimeParity 2 (x ^ 2) = ratPrimeParity 2 82 :=
              congr_arg (fun n : ℤ => (n : ZMod 2)) (by rw [hx2] : padicValRat 2 (x ^ 2) = padicValRat 2 82)
            rw [ratPrimeParity_sq 2 hx, show (82 : ℚ) = 2 * 41 by norm_num,
              ratPrimeParity_mul 2 (by norm_num) (by norm_num),
              show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ratPrimeParity_self 2,
              show (41 : ℚ) = ((41 : ℕ) : ℚ) by norm_num,
              ratPrimeParity_nat_not_dvd 2 41 (by decide), add_zero] at hr
            cases hr
    · rintro (rfl | rfl)
      · exact add_zero 0
      · exact cmTwoTorsionPt_add_self hd82
  intro T
  constructor
  · intro htors
    have ht_int : ∀ T' : ((lemniscaticTwistCurve (82 : ℤ)).map (Int.castRingHom ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (2 : ℕ) • T' = 0 := by
      intro T' ⟨n, hn0, hnT'⟩
      have hker3 : weierstrassGoodReductionHom (lemniscaticTwistCurve (82 : ℤ)) 3 hΔ3 ((4 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hcard3, card_nsmul_eq_zero']
      have h4T' : (4 : ℕ) • T' = 0 :=
        formalGroupKernel_torsionFree_of_a1_zero (lemniscaticTwistCurve (82 : ℤ)) 3 hΔ3 rfl hker3
          ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      have hker5 : weierstrassGoodReductionHom (lemniscaticTwistCurve (82 : ℤ)) 5 hΔ5 ((10 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hcard5, card_nsmul_eq_zero']
      have h10T' : (10 : ℕ) • T' = 0 :=
        formalGroupKernel_torsionFree_of_a1_zero (lemniscaticTwistCurve (82 : ℤ)) 5 hΔ5 rfl hker5
          ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      have h12T' : (12 : ℕ) • T' = 0 := by
        rw [show (12 : ℕ) = 3 * 4 by decide, mul_nsmul', h4T', nsmul_zero]
      calc (2 : ℕ) • T' = (12 : ℕ) • T' - (10 : ℕ) • T' := by
            rw [show (12 : ℕ) = 10 + 2 by decide, add_nsmul]; abel
        _ = 0 := by rw [h12T', h10T', sub_self]
    have h2T : (2 : ℕ) • T = 0 := by
      cases hmap_Q; exact ht_int T htors
    rw [two_nsmul] at h2T
    exact (htwo_tors T).mp h2T
  · rintro (rfl | rfl)
    · exact ⟨1, one_ne_zero, one_nsmul 0⟩
    · exact ⟨2, by decide, by rw [two_nsmul]; exact cmTwoTorsionPt_add_self hd82⟩

/-- `8`-element coset representative lift `(ZMod 2 × ZMod 2) × ZMod 2 → E₈₂(ℚ)` of `kummerAlpha82`. -/
def alpha82CosetRep (c : (ZMod 2 × ZMod 2) × ZMod 2) :
    (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  (if c.1.1 = 1 then lem82Q1 else 0) +
    (if c.1.2 = 1 then lem82U2 else 0) +
    (if c.2 = 1 then lem82U3 else 0)

private lemma kummerAlpha82_cosetRep (c : (ZMod 2 × ZMod 2) × ZMod 2) :
    kummerAlpha82 (alpha82CosetRep c) = c := by
  rcases kummer82_basis_values with ⟨_, hQ1, _, _, hU2, hU3, _, _, _⟩
  rcases c with ⟨⟨b₁, b₂⟩, b₃⟩
  dsimp [alpha82CosetRep]
  rw [map_add, map_add]
  rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₃ with rfl | rfl <;>
    simp [hQ1, hU2, hU3]
  rfl

private lemma zmod2_ite_sub_double_r3 {G : Type*} [AddCommGroup G] (a b : ZMod 2) (P : G) :
    ∃ R : G,
      (if a = 1 then P else 0) + (if b = 1 then P else 0) -
        (if a + b = 1 then P else 0) = R + R := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · refine ⟨P, ?_⟩
    have h11 : ((1 : ZMod 2) + 1) ≠ 1 := by decide
    simp [h11]

private lemma alpha82CosetRep_add_sub_mem_two (c₁ c₂ : (ZMod 2 × ZMod 2) × ZMod 2) :
    ∃ R : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      alpha82CosetRep c₁ + alpha82CosetRep c₂ - alpha82CosetRep (c₁ + c₂) = R + R := by
  rcases zmod2_ite_sub_double_r3 c₁.1.1 c₂.1.1 lem82Q1 with ⟨R₁, hR₁⟩
  rcases zmod2_ite_sub_double_r3 c₁.1.2 c₂.1.2 lem82U2 with ⟨R₂, hR₂⟩
  rcases zmod2_ite_sub_double_r3 c₁.2 c₂.2 lem82U3 with ⟨R₃, hR₃⟩
  refine ⟨R₁ + R₂ + R₃, ?_⟩
  dsimp [alpha82CosetRep]
  calc ((if c₁.1.1 = 1 then lem82Q1 else 0) + (if c₁.1.2 = 1 then lem82U2 else 0) +
          (if c₁.2 = 1 then lem82U3 else 0)) +
        ((if c₂.1.1 = 1 then lem82Q1 else 0) + (if c₂.1.2 = 1 then lem82U2 else 0) +
          (if c₂.2 = 1 then lem82U3 else 0)) -
        ((if c₁.1.1 + c₂.1.1 = 1 then lem82Q1 else 0) +
          (if c₁.1.2 + c₂.1.2 = 1 then lem82U2 else 0) +
          (if c₁.2 + c₂.2 = 1 then lem82U3 else 0))
      = ((if c₁.1.1 = 1 then lem82Q1 else 0) + (if c₂.1.1 = 1 then lem82Q1 else 0) -
          (if c₁.1.1 + c₂.1.1 = 1 then lem82Q1 else 0)) +
        ((if c₁.1.2 = 1 then lem82U2 else 0) + (if c₂.1.2 = 1 then lem82U2 else 0) -
          (if c₁.1.2 + c₂.1.2 = 1 then lem82U2 else 0)) +
        ((if c₁.2 = 1 then lem82U3 else 0) + (if c₂.2 = 1 then lem82U3 else 0) -
          (if c₁.2 + c₂.2 = 1 then lem82U3 else 0)) := by abel
    _ = (R₁ + R₁) + (R₂ + R₂) + (R₃ + R₃) := by rw [hR₁, hR₂, hR₃]
    _ = (R₁ + R₂ + R₃) + (R₁ + R₂ + R₃) := by abel

/-- Doubles subgroup `2 • E₈₂(ℚ) = {P : ∃ R, R + R = P}` on `E₈₂(ℚ)`. -/
def twoDoublesSubgroup82 : AddSubgroup (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point where
  carrier := { P | ∃ R, R + R = P }
  zero_mem' := ⟨0, add_zero 0⟩
  add_mem' := by
    rintro _ _ ⟨R₁, rfl⟩ ⟨R₂, rfl⟩
    exact ⟨R₁ + R₂, by abel⟩
  neg_mem' := by
    rintro _ ⟨R, rfl⟩
    exact ⟨-R, by abel⟩

/-- Quotient parity functional `(b.1 + b.2)` on `ZMod 2 × ZMod 2` killing `α̂₈₂(T̂₀) = (1, 1)`. -/
private def dualParitySum82 (b : ZMod 2 × ZMod 2) : ZMod 2 :=
  b.1 + b.2

private lemma dualParitySum82_wd {Q₁ Q₂ : (lemniscaticTwistCurve dualParam82).toAffine.Point}
    (h12 : dualPhi82Hom Q₁ = dualPhi82Hom Q₂) :
    dualParitySum82 (kummerDualAlpha82 Q₁) = dualParitySum82 (kummerDualAlpha82 Q₂) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hsub : dualPhi82Hom (Q₁ - Q₂) = 0 := by rw [map_sub, h12, sub_self]
  rcases ((cmTwoIsogeny_dual_comp_ker_and_image 82 hd82).2.2.2.1 (Q₁ - Q₂)).mp hsub with h0 | hT
  · rw [sub_eq_zero.mp h0]
  · have hm := congr_arg kummerDualAlpha82 hT
    rw [map_sub, kummer82_basis_values.2.2.2.2.2.2.1] at hm
    have h1 : (kummerDualAlpha82 Q₁).1 - (kummerDualAlpha82 Q₂).1 = 1 := congr_arg Prod.fst hm
    have h2 : (kummerDualAlpha82 Q₁).2 - (kummerDualAlpha82 Q₂).2 = 1 := congr_arg Prod.snd hm
    dsimp [dualParitySum82]
    have hd : ((kummerDualAlpha82 Q₁).1 + (kummerDualAlpha82 Q₁).2) -
        ((kummerDualAlpha82 Q₂).1 + (kummerDualAlpha82 Q₂).2) = 0 := by
      calc ((kummerDualAlpha82 Q₁).1 + (kummerDualAlpha82 Q₁).2) -
            ((kummerDualAlpha82 Q₂).1 + (kummerDualAlpha82 Q₂).2)
          = ((kummerDualAlpha82 Q₁).1 - (kummerDualAlpha82 Q₂).1) +
            ((kummerDualAlpha82 Q₁).2 - (kummerDualAlpha82 Q₂).2) := by ring
        _ = 1 + 1 := by rw [h1, h2]
        _ = 0 := by decide
    exact sub_eq_zero.mp hd

/-- Complete `4`-bit weak Mordell–Weil homomorphism
`Ψ₈₂ : E₈₂(ℚ) →+ ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2` with `ker Ψ₈₂ = 2 • E₈₂(ℚ)`. -/
def weakMordellWeilHom82 :
    (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point →+
      ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2 where
  toFun P :=
    let hkern : kummerAlpha82 (P - alpha82CosetRep (kummerAlpha82 P)) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    let Q := Classical.choose ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hkern)
    (kummerAlpha82 P, dualParitySum82 (kummerDualAlpha82 Q))
  map_zero' := by
    have hrep0 : alpha82CosetRep (kummerAlpha82 0) = 0 := by
      rw [map_zero]; dsimp [alpha82CosetRep]; simp
    have hkern0 : kummerAlpha82 ((0 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) -
        alpha82CosetRep (kummerAlpha82 0)) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    let Q := Classical.choose ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hkern0)
    have hQ : dualPhi82Hom Q = 0 - alpha82CosetRep (kummerAlpha82 0) :=
      Classical.choose_spec ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hkern0)
    rw [hrep0, sub_zero, ← map_zero dualPhi82Hom] at hQ
    have hd0 : dualParitySum82 (kummerDualAlpha82 Q) = 0 := by
      rw [dualParitySum82_wd hQ, map_zero]; rfl
    exact Prod.ext (map_zero kummerAlpha82) hd0
  map_add' P₁ P₂ := by
    rcases kummer82_exactness_and_full_selmer_surjectivity with
      ⟨hc1, _, hexact_E, _, hexact_Ehat, _⟩
    have hk1 : kummerAlpha82 (P₁ - alpha82CosetRep (kummerAlpha82 P₁)) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    have hk2 : kummerAlpha82 (P₂ - alpha82CosetRep (kummerAlpha82 P₂)) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    have hk12 : kummerAlpha82 ((P₁ + P₂) - alpha82CosetRep (kummerAlpha82 (P₁ + P₂))) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    let Q₁ := Classical.choose ((hexact_E _).mp hk1)
    let Q₂ := Classical.choose ((hexact_E _).mp hk2)
    let Q₁₂ := Classical.choose ((hexact_E _).mp hk12)
    have hQ₁ : dualPhi82Hom Q₁ = P₁ - alpha82CosetRep (kummerAlpha82 P₁) :=
      Classical.choose_spec ((hexact_E _).mp hk1)
    have hQ₂ : dualPhi82Hom Q₂ = P₂ - alpha82CosetRep (kummerAlpha82 P₂) :=
      Classical.choose_spec ((hexact_E _).mp hk2)
    have hQ₁₂ : dualPhi82Hom Q₁₂ = (P₁ + P₂) - alpha82CosetRep (kummerAlpha82 (P₁ + P₂)) :=
      Classical.choose_spec ((hexact_E _).mp hk12)
    rcases alpha82CosetRep_add_sub_mem_two (kummerAlpha82 P₁) (kummerAlpha82 P₂) with ⟨R, hR⟩
    have hphi_eq : dualPhi82Hom Q₁₂ = dualPhi82Hom (Q₁ + Q₂ + phi82Hom R) := by
      rw [map_add, map_add, hQ₁, hQ₂, hc1 R, hQ₁₂, map_add kummerAlpha82 P₁ P₂, ← hR]
      abel
    have hd_eq := dualParitySum82_wd hphi_eq
    have hR0 : kummerDualAlpha82 (phi82Hom R) = 0 := (hexact_Ehat _).mpr ⟨R, rfl⟩
    rw [map_add, map_add, hR0, add_zero] at hd_eq
    refine Prod.ext (map_add kummerAlpha82 P₁ P₂) ?_
    change dualParitySum82 (kummerDualAlpha82 Q₁₂) =
      dualParitySum82 (kummerDualAlpha82 Q₁) + dualParitySum82 (kummerDualAlpha82 Q₂)
    rw [hd_eq]; dsimp [dualParitySum82]; ring

private lemma rank_eq_three_of_doubles_quot_equiv {G : Type*} [AddCommGroup G]
    (D : AddSubgroup G) (hD : ∀ g : G, g ∈ D ↔ ∃ u : G, u + u = g)
    (e_quot : (G ⧸ D) ≃+ ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2)
    (r : ℕ) (e : (ZMod 2 × (Fin r → ℤ)) ≃+ G) : r = 3 := by
  let π : G →+ ZMod 2 × (Fin r → ZMod 2) :=
    { toFun := fun g => ((e.symm g).1, fun i => ((e.symm g).2 i : ZMod 2))
      map_zero' := by
        simp only [map_zero]; exact Prod.ext rfl (funext fun _ => Int.cast_zero)
      map_add' := fun g₁ g₂ => by
        simp only [map_add]; exact Prod.ext rfl (funext fun _ => Int.cast_add _ _) }
  have hπ_ker : ∀ g : G, π g = 0 ↔ g ∈ D := by
    intro g
    rw [hD]
    constructor
    · intro h0
      have hb0 : (e.symm g).1 = 0 := congr_arg Prod.fst h0
      have hf0 : ∀ i, ((e.symm g).2 i : ZMod 2) = 0 := fun i =>
        congr_fun (congr_arg Prod.snd h0) i
      let h : Fin r → ℤ := fun i => (e.symm g).2 i / 2
      have hh : ∀ i, h i + h i = (e.symm g).2 i := by
        intro i
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hf0 i) with ⟨k, hk⟩
        dsimp [h]; push_cast at hk; omega
      refine ⟨e (0, h), ?_⟩
      rw [← map_add]
      have hpair : ((0 : ZMod 2), h) + (0, h) = e.symm g := by
        ext
        · change (0 : ZMod 2) + 0 = (e.symm g).1; rw [hb0, add_zero]
        · exact hh _
      rw [hpair, e.apply_symm_apply]
    · rintro ⟨u, rfl⟩
      rw [map_add]; ext <;> exact zmod2_add_self _
  let π_q := QuotientAddGroup.lift D π (fun g hg => (hπ_ker g).mpr hg)
  have hbij : Function.Bijective π_q := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨gx, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨gy, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hsub : π (gx - gy) = 0 := by
        change π_q (QuotientAddGroup.mk gx) = π_q (QuotientAddGroup.mk gy) at hxy
        dsimp [π_q] at hxy; rw [map_sub, hxy, sub_self]
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact (hπ_ker (gx - gy)).mp hsub
    · rintro ⟨b₀, f⟩
      refine ⟨QuotientAddGroup.mk (e (b₀, fun i => (f i).val)), ?_⟩
      dsimp [π_q, π]
      rw [e.symm_apply_apply]
      ext
      · rfl
      · dsimp; exact ZMod.natCast_zmod_val (f _)
  let e_mod2 : (G ⧸ D) ≃+ ZMod 2 × (Fin r → ZMod 2) := AddEquiv.ofBijective π_q hbij
  have hcard16 : Fintype.card (ZMod 2 × (Fin r → ZMod 2)) = 16 := by
    have hc1 := Fintype.card_congr (e_quot.symm.toEquiv.trans e_mod2.toEquiv)
    have hc2 : Fintype.card (((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2) = 16 := by decide
    omega
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard16
  have hpow : 2 ^ r = 8 := by omega
  by_contra hne3
  rcases lt_trichotomy r 3 with hlt | rfl | hgt
  · have : 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact hne3 rfl
  · have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **Unconditional Rank-`3` Weak Mordell–Weil Isomorphism `(E₈₂(ℚ) ⧸ 2 E₈₂(ℚ)) ≃+ (ZMod 2)⁴` &
`ℤ`-Linear Independence of `Q₁ = (-1, 9)`, `Q₂ = (-8, 12)`, `Q₃ = (-9, 3)`**:
1. `ker weakMordellWeilHom82 = twoDoublesSubgroup82` (`Ψ₈₂(P) = 0 ↔ P ∈ 2 • E₈₂(ℚ)`),
2. `weakMordellWeilHom82` is surjective onto all **`16 = 2^(1 + 3)`** elements of `(ZMod 2)⁴`,
   inducing `(E₈₂(ℚ) ⧸ 2 E₈₂(ℚ)) ≃+ ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2`,
3. The three compact-oval integer points `Q₁ = (-1, 9)`, `Q₂ = (-8, 12)`, `Q₃ = (-9, 3)` satisfy
   **`LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3]`** (unconditional rational Mordell–Weil
   rank `≥ 3`!),
4. In **every** structural decomposition `(ZMod 2 × (Fin r → ℤ)) ≃+ E₈₂(ℚ)`, **`r = 3`** identically. -/
theorem weakMordellWeil82_equiv_and_rational_rank_three :
    (∀ P, weakMordellWeilHom82 P = 0 ↔ P ∈ twoDoublesSubgroup82) ∧
    Function.Surjective weakMordellWeilHom82 ∧
    Nonempty (((lemniscaticTwistCurve (82 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup82) ≃+
      ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2) ∧
    LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3] ∧
    (∀ r : ℕ,
      Nonempty ((ZMod 2 × (Fin r → ℤ)) ≃+ (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) →
        r = 3) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hd328 : dualParam82 ≠ 0 := by norm_num
  rcases kummer82_exactness_and_full_selmer_surjectivity with
    ⟨hc1, _, hexact_E, _, hexact_Ehat, _⟩
  rcases kummer82_basis_values with
    ⟨hT0, hQ1_α, hQ2_α, hQ3_α, _, _, hTd0, hR1_α, _⟩
  -- Key chord identity: `Q₁ - Q₃ = (49 / 4, -231 / 8) = dualPhi82Hom (8, 56)`!
  have hQ1_sub_Q3 : lem82Q1 - lem82Q3 = dualPhi82Hom dualLem82R1 := by
    have hP49 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular (49 / 4) (-231 / 8) :=
      (lemniscaticTwist_nonsingular_iff hd82 (49 / 4) (-231 / 8)).mpr (by norm_num)
    have hrhs : dualPhi82Hom dualLem82R1 = .some hP49 := by
      dsimp [dualPhi82Hom, dualLem82R1]
      rw [cmDualTwoIsogenyHom_apply_some hd82]
      rw [dif_neg (by norm_num), WeierstrassCurve.Affine.Point.some.injEq]
      norm_num
    have hlhs : lem82Q1 - lem82Q3 = .some hP49 := by
      have hQ1_ns : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular (-1) 9 :=
        (lemniscaticTwist_nonsingular_iff hd82 (-1) 9).mpr (by norm_num)
      have hQ3_ns : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular (-9) 3 :=
        (lemniscaticTwist_nonsingular_iff hd82 (-9) 3).mpr (by norm_num)
      have hQ3_neg_ns : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular (-9) (-3) :=
        (lemniscaticTwist_nonsingular_iff hd82 (-9) (-3)).mpr (by norm_num)
      have hneg : -lem82Q3 = .some hQ3_neg_ns := by
        change -(WeierstrassCurve.Affine.Point.some hQ3_ns :
            (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) = .some hQ3_neg_ns
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
      rw [sub_eq_add_neg, hneg]
      change (WeierstrassCurve.Affine.Point.some hQ1_ns : _) + .some hQ3_neg_ns = .some hP49
      have hxne : (-1 : ℚ) ≠ -9 := by norm_num
      have hxy : ¬ ((-1 : ℚ) = -9 ∧
          (9 : ℚ) = (lemniscaticTwistCurve (82 : ℚ)).toAffine.negY (-9) (-3)) :=
        fun h => hxne h.1
      rw [WeierstrassCurve.Affine.Point.add_some hxy,
        WeierstrassCurve.Affine.Point.some.injEq,
        WeierstrassCurve.Affine.slope_of_X_ne hxne]
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
      norm_num
    exact hlhs.trans hrhs.symm
  -- Evaluate `weakMordellWeilHom82` at `Q₁` and `Q₁ - Q₃`!
  have hΨ_Q1 : weakMordellWeilHom82 lem82Q1 = (((1, 0), 0), 0) := by
    dsimp [weakMordellWeilHom82]
    have hk : kummerAlpha82 (lem82Q1 - alpha82CosetRep (kummerAlpha82 lem82Q1)) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    let Q := Classical.choose ((hexact_E _).mp hk)
    have hQ : dualPhi82Hom Q = lem82Q1 - alpha82CosetRep (kummerAlpha82 lem82Q1) :=
      Classical.choose_spec ((hexact_E _).mp hk)
    have hrep : alpha82CosetRep (kummerAlpha82 lem82Q1) = lem82Q1 := by
      rw [hQ1_α]; dsimp [alpha82CosetRep]; simp
    rw [hrep, sub_self, ← map_zero dualPhi82Hom] at hQ
    have hd0 : dualParitySum82 (kummerDualAlpha82 Q) = 0 := by
      rw [dualParitySum82_wd hQ, map_zero]; rfl
    exact Prod.ext hQ1_α hd0
  have hΨ_diff13 : weakMordellWeilHom82 (lem82Q1 - lem82Q3) = (((0, 0), 0), 1) := by
    rw [hQ1_sub_Q3]
    dsimp [weakMordellWeilHom82]
    have hα0 : kummerAlpha82 (dualPhi82Hom dualLem82R1) = 0 :=
      (hexact_E _).mpr ⟨dualLem82R1, rfl⟩
    have hk : kummerAlpha82 (dualPhi82Hom dualLem82R1 -
        alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1))) = 0 := by
      rw [map_sub, kummerAlpha82_cosetRep, sub_self]
    let Q := Classical.choose ((hexact_E _).mp hk)
    have hQ : dualPhi82Hom Q = dualPhi82Hom dualLem82R1 -
        alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1)) :=
      Classical.choose_spec ((hexact_E _).mp hk)
    have hrep0 : alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1)) = 0 := by
      rw [hα0]; dsimp [alpha82CosetRep]; simp
    rw [hrep0, sub_zero] at hQ
    have hd1 : dualParitySum82 (kummerDualAlpha82 Q) = 1 := by
      rw [dualParitySum82_wd hQ, hR1_α]; rfl
    exact Prod.ext hα0 hd1
  have hΨ_Q3 : weakMordellWeilHom82 lem82Q3 = (((1, 0), 0), 1) := by
    have hsub := map_sub weakMordellWeilHom82 lem82Q1 lem82Q3
    rw [hΨ_diff13, hΨ_Q1] at hsub
    have hEq : weakMordellWeilHom82 lem82Q3 =
        (((1, 0), 0), 0) - (((0, 0), 0), 1) := by
      calc weakMordellWeilHom82 lem82Q3
          = (((1, 0), 0), 0) - ((((1, 0), 0), 0) - weakMordellWeilHom82 lem82Q3) := by abel
        _ = (((1, 0), 0), 0) - (((0, 0), 0), 1) := by rw [← hsub]
    rw [hEq]; decide
  -- 1. Kernel = `twoDoublesSubgroup82`
  have hker_eq : ∀ P, weakMordellWeilHom82 P = 0 ↔ P ∈ twoDoublesSubgroup82 := by
    intro P
    constructor
    · intro h0
      have hα0 : kummerAlpha82 P = 0 := congr_arg Prod.fst h0
      have hk : kummerAlpha82 (P - alpha82CosetRep (kummerAlpha82 P)) = 0 := by
        rw [map_sub, kummerAlpha82_cosetRep, sub_self]
      let Q := Classical.choose ((hexact_E _).mp hk)
      have hQ : dualPhi82Hom Q = P - alpha82CosetRep (kummerAlpha82 P) :=
        Classical.choose_spec ((hexact_E _).mp hk)
      have hrep0 : alpha82CosetRep (kummerAlpha82 P) = 0 := by
        rw [hα0]; dsimp [alpha82CosetRep]; simp
      rw [hrep0, sub_zero] at hQ
      have hd0 : dualParitySum82 (kummerDualAlpha82 Q) = 0 := congr_arg Prod.snd h0
      let T0_dual := cmTwoTorsionPt hd328
      have hT_dual_ker : dualPhi82Hom T0_dual = 0 :=
        ((cmTwoIsogeny_dual_comp_ker_and_image 82 hd82).2.2.2.1 T0_dual).mpr (Or.inr rfl)
      let Q' := if (kummerDualAlpha82 Q).1 = 0 then Q else Q + T0_dual
      have hQ'_0 : kummerDualAlpha82 Q' = 0 := by
        dsimp [Q']
        rcases hq : kummerDualAlpha82 Q with ⟨b₁, b₂⟩
        have hb12 : b₁ + b₂ = 0 := by dsimp [dualParitySum82] at hd0; rw [hq] at hd0; exact hd0
        rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
        · dsimp; rw [hq]; rfl
        · cases hb12
        · cases hb12
        · dsimp
          rw [map_add, hq, hTd0]; decide
      have hQ'_phi : dualPhi82Hom Q' = P := by
        dsimp [Q']
        split_ifs
        · exact hQ
        · rw [map_add, hQ, hT_dual_ker, add_zero]
      rcases (hexact_Ehat Q').mp hQ'_0 with ⟨R, hR⟩
      exact ⟨R, by rw [← hc1 R, hR, hQ'_phi]⟩
    · rintro ⟨R, rfl⟩
      rw [map_add]
      rcases hΨ : weakMordellWeilHom82 R with ⟨⟨⟨b₁, b₂⟩, b₃⟩, b₄⟩
      ext <;> exact zmod2_add_self _
  -- 2. Surjectivity via `{T₀, Q₁, Q₂, Q₃}` (triangular pivot basis of `(ZMod 2)⁴`)!
  let T₀ := cmTwoTorsionPt hd82
  have hΨ_Q2_fst : (weakMordellWeilHom82 lem82Q2).1 = ((1, 1), 0) := hQ2_α
  have hΨ_T0_fst : (weakMordellWeilHom82 T₀).1 = ((1, 1), 1) := hT0
  have hsurj : Function.Surjective weakMordellWeilHom82 := by
    rintro ⟨⟨⟨t₁, t₂⟩, t₃⟩, t₄⟩
    -- Solve triangularly over `ZMod 2`:
    -- 1) `c_T := t₃` matches bit 3 (`T₀` has bit 3 = `1`, others `0`);
    let P_a := if t₃ = 1 then T₀ else 0
    -- 2) `c₂ := t₂ - (Ψ P_a).1.1.2` matches bit 2 (`Q₂` has bit 2 = `1`, `Q₁, Q₃` have `0`);
    let c₂ := t₂ - (weakMordellWeilHom82 P_a).1.1.2
    let P_b := P_a + (if c₂ = 1 then lem82Q2 else 0)
    -- 3) `c₃ := t₄ - (Ψ P_b).2` matches bit 4 (`Q₃` has bit 4 = `1`, `(1, 0, 0)`);
    let c₃ := t₄ - (weakMordellWeilHom82 P_b).2
    let P_c := P_b + (if c₃ = 1 then lem82Q3 else 0)
    -- 4) `c₁ := t₁ - (Ψ P_c).1.1.1` matches bit 1 (`Q₁` has `(((1, 0), 0), 0)`)!
    let c₁ := t₁ - (weakMordellWeilHom82 P_c).1.1.1
    let P := P_c + (if c₁ = 1 then lem82Q1 else 0)
    refine ⟨P, ?_⟩
    have hb3_Pa : (weakMordellWeilHom82 P_a).1.2 = t₃ := by
      dsimp [P_a]
      rcases zmod2_eq_zero_or_one t₃ with rfl | rfl
      · simp
      · simp [hΨ_T0_fst]
    have hb3_Pb : (weakMordellWeilHom82 P_b).1.2 = t₃ := by
      dsimp [P_b]; rw [map_add]
      change (weakMordellWeilHom82 P_a).1.2 + (weakMordellWeilHom82 (if c₂ = 1 then lem82Q2 else 0)).1.2 = t₃
      rw [hb3_Pa]
      rcases zmod2_eq_zero_or_one c₂ with hc2 | hc2 <;> rw [hc2]
      · simp
      · simp [hΨ_Q2_fst]
    have hb2_Pb : (weakMordellWeilHom82 P_b).1.1.2 = t₂ := by
      dsimp [P_b]; rw [map_add]
      change (weakMordellWeilHom82 P_a).1.1.2 + (weakMordellWeilHom82 (if c₂ = 1 then lem82Q2 else 0)).1.1.2 = t₂
      rcases zmod2_eq_zero_or_one c₂ with hc2 | hc2
      · rw [hc2]; simp; exact (sub_eq_zero.mp hc2).symm
      · rw [hc2]; simp [hΨ_Q2_fst]; dsimp [c₂] at hc2
        calc (weakMordellWeilHom82 P_a).1.1.2 + 1
            = (weakMordellWeilHom82 P_a).1.1.2 + (t₂ - (weakMordellWeilHom82 P_a).1.1.2) := by rw [hc2]
          _ = t₂ := by ring
    have hb3_Pc : (weakMordellWeilHom82 P_c).1.2 = t₃ := by
      dsimp [P_c]; rw [map_add]
      change (weakMordellWeilHom82 P_b).1.2 + (weakMordellWeilHom82 (if c₃ = 1 then lem82Q3 else 0)).1.2 = t₃
      rw [hb3_Pb]
      rcases zmod2_eq_zero_or_one c₃ with hc3 | hc3 <;> rw [hc3] <;> simp [hΨ_Q3]
    have hb2_Pc : (weakMordellWeilHom82 P_c).1.1.2 = t₂ := by
      dsimp [P_c]; rw [map_add]
      change (weakMordellWeilHom82 P_b).1.1.2 + (weakMordellWeilHom82 (if c₃ = 1 then lem82Q3 else 0)).1.1.2 = t₂
      rw [hb2_Pb]
      rcases zmod2_eq_zero_or_one c₃ with hc3 | hc3 <;> rw [hc3] <;> simp [hΨ_Q3]
    have hb4_Pc : (weakMordellWeilHom82 P_c).2 = t₄ := by
      dsimp [P_c]; rw [map_add]
      change (weakMordellWeilHom82 P_b).2 + (weakMordellWeilHom82 (if c₃ = 1 then lem82Q3 else 0)).2 = t₄
      rcases zmod2_eq_zero_or_one c₃ with hc3 | hc3
      · rw [hc3]; simp; exact (sub_eq_zero.mp hc3).symm
      · rw [hc3]; simp [hΨ_Q3]; dsimp [c₃] at hc3
        calc (weakMordellWeilHom82 P_b).2 + 1
            = (weakMordellWeilHom82 P_b).2 + (t₄ - (weakMordellWeilHom82 P_b).2) := by rw [hc3]
          _ = t₄ := by ring
    dsimp [P]; rw [map_add]
    have hb1_P : (weakMordellWeilHom82 P_c + weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.1.1 = t₁ := by
      change (weakMordellWeilHom82 P_c).1.1.1 + (weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.1.1 = t₁
      rcases zmod2_eq_zero_or_one c₁ with hc1' | hc1'
      · rw [hc1']; simp; exact (sub_eq_zero.mp hc1').symm
      · rw [hc1']; simp [hΨ_Q1]; dsimp [c₁] at hc1'
        calc (weakMordellWeilHom82 P_c).1.1.1 + 1
            = (weakMordellWeilHom82 P_c).1.1.1 + (t₁ - (weakMordellWeilHom82 P_c).1.1.1) := by rw [hc1']
          _ = t₁ := by ring
    have hb2_P : (weakMordellWeilHom82 P_c + weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.1.2 = t₂ := by
      change (weakMordellWeilHom82 P_c).1.1.2 + (weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.1.2 = t₂
      rw [hb2_Pc]; rcases zmod2_eq_zero_or_one c₁ with hc1' | hc1' <;> rw [hc1'] <;> simp [hΨ_Q1]
    have hb3_P : (weakMordellWeilHom82 P_c + weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.2 = t₃ := by
      change (weakMordellWeilHom82 P_c).1.2 + (weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).1.2 = t₃
      rw [hb3_Pc]; rcases zmod2_eq_zero_or_one c₁ with hc1' | hc1' <;> rw [hc1'] <;> simp [hΨ_Q1]
    have hb4_P : (weakMordellWeilHom82 P_c + weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).2 = t₄ := by
      change (weakMordellWeilHom82 P_c).2 + (weakMordellWeilHom82 (if c₁ = 1 then lem82Q1 else 0)).2 = t₄
      rw [hb4_Pc]; rcases zmod2_eq_zero_or_one c₁ with hc1' | hc1' <;> rw [hc1'] <;> simp [hΨ_Q1]
    exact Prod.ext (Prod.ext (Prod.ext hb1_P hb2_P) hb3_P) hb4_P
  -- 3. Quotient isomorphism `(E₈₂(ℚ) ⧸ 2 E₈₂(ℚ)) ≃+ (ZMod 2)⁴`
  let Ψ_quot : ((lemniscaticTwistCurve (82 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup82) →+
      ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2 :=
    QuotientAddGroup.lift twoDoublesSubgroup82 weakMordellWeilHom82
      (fun P hP => (hker_eq P).mpr hP)
  have hΨ_bij : Function.Bijective Ψ_quot := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨Px, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨Py, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hsub : weakMordellWeilHom82 (Px - Py) = 0 := by
        change Ψ_quot (QuotientAddGroup.mk Px) = Ψ_quot (QuotientAddGroup.mk Py) at hxy
        dsimp [Ψ_quot] at hxy; rw [map_sub, hxy, sub_self]
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact (hker_eq (Px - Py)).mp hsub
    · intro t
      rcases hsurj t with ⟨P, rfl⟩
      exact ⟨QuotientAddGroup.mk P, rfl⟩
  let e_quot := AddEquiv.ofBijective Ψ_quot hΨ_bij
  -- 4. `LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3]` via mod-`2` descent on `Ψ₈₂` + torsion-free mod-`2`!
  -- Wait: use infinite `2`-descent on `(c₁, c₂, c₃) : ℤ × ℤ × ℤ`!
  -- If `c₁ • Q₁ + c₂ • Q₂ + c₃ • Q₃ = 0`, applying `Ψ₈₂` forces `c₁, c₂, c₃` all even (`2 ∣ c_i`),
  -- so `2 • (k₁ • Q₁ + k₂ • Q₂ + k₃ • Q₃) = 0`, so `k₁ • Q₁ + k₂ • Q₂ + k₃ • Q₃ ∈ E₈₂(ℚ)[2] = {0, T₀}`!
  -- Applying `(Ψ₈₂ ·).1.2` (`41`-bit!): `Q₁, Q₂, Q₃` all have `41`-bit `= 0`, whereas `T₀` has `41`-bit `= 1`,
  -- so `k₁ • Q₁ + k₂ • Q₂ + k₃ • Q₃` CANNOT equal `T₀`, hence equals `0`!!
  -- By strong induction on `|c₁| + |c₂| + |c₃|`, `c₁ = c₂ = c₃ = 0`!
  have hli : LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum3 : g 0 • lem82Q1 + g 1 • lem82Q2 + g 2 • lem82Q3 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hdesc : ∀ (N : ℕ) (a b c : ℤ),
        a.natAbs + b.natAbs + c.natAbs ≤ N →
        a • lem82Q1 + b • lem82Q2 + c • lem82Q3 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
          intro a b c hle h0
          by_cases hzero : a.natAbs + b.natAbs + c.natAbs = 0
          · have ha0 : a = 0 := Int.natAbs_eq_zero.mp (by omega)
            have hb0 : b = 0 := Int.natAbs_eq_zero.mp (by omega)
            have hc0 : c = 0 := Int.natAbs_eq_zero.mp (by omega)
            exact ⟨ha0, hb0, hc0⟩
          · -- Apply `weakMordellWeilHom82` to `a • Q₁ + b • Q₂ + c • Q₃ = 0`:
            have hmap0 := congr_arg weakMordellWeilHom82 h0
            rw [map_zero, map_add, map_add, map_zsmul, map_zsmul, map_zsmul] at hmap0
            -- Extract bit 2 (`(·).1.1.2`), bit 4 (`(·).2`), bit 1 (`(·).1.1.1`):
            have hb_mod2 : (b : ZMod 2) = 0 := by
              have h2 := congr_arg (fun v => v.1.1.2) hmap0
              change ((a • weakMordellWeilHom82 lem82Q1).1.1.2 +
                (b • weakMordellWeilHom82 lem82Q2).1.1.2) +
                (c • weakMordellWeilHom82 lem82Q3).1.1.2 = 0 at h2
              have hz2 : ∀ (n : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
                  (n • weakMordellWeilHom82 P).1.1.2 =
                    (n : ZMod 2) * (weakMordellWeilHom82 P).1.1.2 := fun n P => by
                change AddMonoidHom.snd (ZMod 2) (ZMod 2)
                  (AddMonoidHom.fst (ZMod 2 × ZMod 2) (ZMod 2)
                    (AddMonoidHom.fst _ (ZMod 2) (n • weakMordellWeilHom82 P))) = _
                rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul]
                rfl
              rw [hz2, hz2, hz2, hΨ_Q1, hΨ_Q2_fst, hΨ_Q3] at h2
              dsimp at h2; simpa using h2
            have hc_mod2 : (c : ZMod 2) = 0 := by
              have h4 := congr_arg Prod.snd hmap0
              have hz4 : ∀ (n : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
                  (n • weakMordellWeilHom82 P).2 =
                    (n : ZMod 2) * (weakMordellWeilHom82 P).2 := fun n P => by
                change AddMonoidHom.snd _ (ZMod 2) (n • weakMordellWeilHom82 P) = _
                rw [map_zsmul, zsmul_eq_mul]; rfl
              change ((a • weakMordellWeilHom82 lem82Q1).2 +
                (b • weakMordellWeilHom82 lem82Q2).2) +
                (c • weakMordellWeilHom82 lem82Q3).2 = 0 at h4
              rw [hz4, hz4, hz4, hΨ_Q1, hb_mod2, zero_mul, hΨ_Q3] at h4
              dsimp at h4; simpa using h4
            have ha_mod2 : (a : ZMod 2) = 0 := by
              have h1 := congr_arg (fun v => v.1.1.1) hmap0
              have hz1 : ∀ (n : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
                  (n • weakMordellWeilHom82 P).1.1.1 =
                    (n : ZMod 2) * (weakMordellWeilHom82 P).1.1.1 := fun n P => by
                change AddMonoidHom.fst (ZMod 2) (ZMod 2)
                  (AddMonoidHom.fst (ZMod 2 × ZMod 2) (ZMod 2)
                    (AddMonoidHom.fst _ (ZMod 2) (n • weakMordellWeilHom82 P))) = _
                rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
              change ((a • weakMordellWeilHom82 lem82Q1).1.1.1 +
                (b • weakMordellWeilHom82 lem82Q2).1.1.1) +
                (c • weakMordellWeilHom82 lem82Q3).1.1.1 = 0 at h1
              rw [hz1, hz1, hz1, hΨ_Q1, hb_mod2, hc_mod2, zero_mul] at h1
              dsimp at h1; simpa using h1
            rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha_mod2 with ⟨a', rfl⟩
            rcases (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb_mod2 with ⟨b', rfl⟩
            rcases (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc_mod2 with ⟨c', rfl⟩
            push_cast at hle hzero h0
            let S := a' • lem82Q1 + b' • lem82Q2 + c' • lem82Q3
            have h2S : (2 : ℕ) • S = 0 := by
              have h2_zsmul : ∀ (k : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
                  ((2 : ℤ) * k) • P = k • P + k • P := fun k P => by
                rw [mul_zsmul, two_zsmul]
              rw [h2_zsmul, h2_zsmul, h2_zsmul] at h0
              have h2S_eq : (2 : ℕ) • S =
                  (a' • lem82Q1 + a' • lem82Q1) + (b' • lem82Q2 + b' • lem82Q2) +
                    (c' • lem82Q3 + c' • lem82Q3) := by
                dsimp [S]; rw [two_nsmul]; abel
              rw [h2S_eq, h0]
            have hS_tors : S = 0 ∨ S = T₀ :=
              (lemniscaticTwist82_torsion_eq_twoTorsion S).mp ⟨2, by decide, h2S⟩
            have hS0 : S = 0 := by
              rcases hS_tors with hS0 | hST
              · exact hS0
              · exfalso
                have h41_S := congr_arg Prod.snd (congr_arg kummerAlpha82 hST)
                dsimp [S] at h41_S
                rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hT0] at h41_S
                have hz3 : ∀ (n : ℤ) (v : (ZMod 2 × ZMod 2) × ZMod 2),
                    (n • v).2 = (n : ZMod 2) * v.2 := fun n v => by
                  change AddMonoidHom.snd _ (ZMod 2) (n • v) = _
                  rw [map_zsmul, zsmul_eq_mul]; rfl
                change ((a' • kummerAlpha82 lem82Q1).2 + (b' • kummerAlpha82 lem82Q2).2) +
                  (c' • kummerAlpha82 lem82Q3).2 = 1 at h41_S
                rw [hz3, hz3, hz3, hQ1_α, hQ2_α, hQ3_α] at h41_S
                dsimp at h41_S; norm_num at h41_S
            have hlt : a'.natAbs + b'.natAbs + c'.natAbs < N := by
              have hnat2 : (2 : ℤ).natAbs = 2 := rfl
              simp only [Int.natAbs_mul, hnat2] at hle hzero
              omega
            rcases ih (a'.natAbs + b'.natAbs + c'.natAbs) hlt a' b' c' le_rfl hS0 with
              ⟨rfl, rfl, rfl⟩
            simp
    rcases hdesc ((g 0).natAbs + (g 1).natAbs + (g 2).natAbs) (g 0) (g 1) (g 2) le_rfl hsum3
      with ⟨h0, h1, h2⟩
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  -- 5. Exact rank `r = 3` in every isomorphism `(ZMod 2 × (Fin r → ℤ)) ≃+ E₈₂(ℚ)`!
  refine ⟨hker_eq, hsurj, ⟨e_quot⟩, hli, fun r ⟨e⟩ =>
    rank_eq_three_of_doubles_quot_equiv twoDoublesSubgroup82 (fun _ => Iff.rfl) e_quot r e⟩

/-!
## 4. Odd-Functional-Equation Automatic Parity Zeros (`Λ(1) = Λ''(1) = 0`) & Two-Curve `ℚ(√-3)` Seesaw Parallax on `E₈₂`
-/

/-- **Odd Functional Equation Automatic Parity Zeros & Rank-`3` Central Order Criterion**:
For any entire `Λ : ℂ → ℂ` (`Differentiable ℂ Λ`) satisfying `∀ s, Λ (2 - s) = -Λ s`:
1. **`Λ 1 = 0` and `iteratedDeriv 2 Λ 1 = 0`** hold automatically by odd reflection symmetry;
2. Exact vanishing order `3` at `s = 1` (`Λ 1 = 0 ∧ iteratedDeriv 1 Λ 1 = 0 ∧ iteratedDeriv 2 Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0`)
   holds **if and only if** `deriv Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0`. -/
theorem odd_functional_equation_forces_val_and_deriv2_zero_and_order_three
    {Λ : ℂ → ℂ} (hdiff : Differentiable ℂ Λ) (hfe : ∀ s : ℂ, Λ (2 - s) = -Λ s) :
    (Λ 1 = 0 ∧ iteratedDeriv 2 Λ 1 = 0) ∧
    ((Λ 1 = 0 ∧ iteratedDeriv 1 Λ 1 = 0 ∧ iteratedDeriv 2 Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0) ↔
      (deriv Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0)) := by
  have hL1 : Λ 1 = 0 := by
    have h := hfe 1
    norm_num at h
    linear_combination (1 / 2 : ℂ) * h
  have hdiff1 : Differentiable ℂ (deriv Λ) :=
    Complex.analyticOnNhd_univ_iff_differentiable.mp
      ((Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff).deriv)
  have hd1_fe : ∀ s : ℂ, deriv Λ (2 - s) = deriv Λ s := by
    intro s
    have hlhs : HasDerivAt (fun z : ℂ => Λ (2 - z)) (-deriv Λ (2 - s)) s := by
      have hsub : HasDerivAt (fun z : ℂ => (2 : ℂ) - z) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (2 : ℂ)
      simpa [mul_comm] using (hdiff.differentiableAt.hasDerivAt (x := 2 - s)).comp s hsub
    have hrhs : HasDerivAt (fun z : ℂ => -Λ z) (-deriv Λ s) s :=
      hdiff.differentiableAt.hasDerivAt.neg
    have heq_fn : (fun z : ℂ => Λ (2 - z)) = (fun z : ℂ => -Λ z) := funext hfe
    rw [heq_fn] at hlhs
    exact neg_inj.mp (hlhs.unique hrhs)
  have hd2_fe : ∀ s : ℂ, deriv (deriv Λ) (2 - s) = -deriv (deriv Λ) s := by
    intro s
    have hlhs : HasDerivAt (fun z : ℂ => deriv Λ (2 - z)) (-deriv (deriv Λ) (2 - s)) s := by
      have hsub : HasDerivAt (fun z : ℂ => (2 : ℂ) - z) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (2 : ℂ)
      simpa [mul_comm] using (hdiff1.differentiableAt.hasDerivAt (x := 2 - s)).comp s hsub
    have hrhs : HasDerivAt (deriv Λ) (deriv (deriv Λ) s) s :=
      hdiff1.differentiableAt.hasDerivAt
    have heq_fn : (fun z : ℂ => deriv Λ (2 - z)) = deriv Λ := funext hd1_fe
    rw [heq_fn] at hlhs
    have h := hlhs.unique hrhs
    linear_combination -h
  have hL2 : iteratedDeriv 2 Λ 1 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h := hd2_fe 1
    norm_num at h
    linear_combination (1 / 2 : ℂ) * h
  refine ⟨⟨hL1, hL2⟩, ?_⟩
  rw [iteratedDeriv_one]
  constructor
  · rintro ⟨_, h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨hL1, h1, hL2, h3⟩

/-- **Two-Curve `ℚ(√-3)` Seesaw Parallax on `E₈₂` (`N = 430336 = 2⁸ · 41²` → `E₇₃₈`) & Rank-`3`
Base-Change Taylor Isolation**:
1. Both bad primes `2` and `41` of `N(E₈₂) = 2^8 * 41^2 = 430336` are **inert** in the second
   unit-circle CM field `ℚ(√-3)` (`biquadChi3 2 = -1`, `biquadChi3 41 = -1`), and
   `biquadChi3 (-430336) * (-1) = 1` (flipping the root number from `W(E₈₂) = -1` to
   `W(E₈₂ ⊗ χ_{-3}) = +1`, corresponding to `E₇₃₈ : Y² = X³ - 738 X` with `738 = 3² · 82`);
2. Chowla–Selberg period scaling gives `lemniscaticTwistRealPeriod 738 = lemniscaticTwistRealPeriod 82 / √3`;
3. For any `ContDiffAt ℂ 3` functions `L₁, L₂` at `1` with `L₁ 1 = 0`, `iteratedDeriv 2 L₁ 1 = 0`,
   and `L₂ 1 ≠ 0`:
   - `deriv (fun s => L₁ s * L₂ s) 1 = 0 ↔ deriv L₁ 1 = 0`, and
   - `deriv L₁ 1 = 0 → iteratedDeriv 3 (fun s => L₁ s * L₂ s) 1 = iteratedDeriv 3 L₁ 1 * L₂ 1`. -/
theorem twoCurve_parallax_chi3_isolates_rankThree_E82 :
    (430336 = 2 ^ 8 * 41 ^ 2 ∧
      738 = 3 ^ 2 * 82 ∧
      biquadChi3 2 = -1 ∧
      biquadChi3 41 = -1 ∧
      biquadChi3 (-430336) * (-1) = 1) ∧
    lemniscaticTwistRealPeriod 738 = lemniscaticTwistRealPeriod 82 / Real.sqrt 3 ∧
    (∀ {L₁ L₂ : ℂ → ℂ},
      ContDiffAt ℂ (3 : ℕ∞) L₁ 1 → ContDiffAt ℂ (3 : ℕ∞) L₂ 1 →
      L₁ 1 = 0 → iteratedDeriv 2 L₁ 1 = 0 → L₂ 1 ≠ 0 →
        (deriv (fun s => L₁ s * L₂ s) 1 = 0 ↔ deriv L₁ 1 = 0) ∧
        (deriv L₁ 1 = 0 →
          iteratedDeriv 3 (fun s => L₁ s * L₂ s) 1 = iteratedDeriv 3 L₁ 1 * L₂ 1)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · unfold lemniscaticTwistRealPeriod
    have h738 : (738 : ℝ) ^ (-(1 / 4 : ℝ)) = (82 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt 3)⁻¹ := by
      rw [show (738 : ℝ) = (9 : ℝ) * 82 by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      have h9 : (9 : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt 3)⁻¹ := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
      rw [h9]; ring
    rw [h738]; ring
  · intro L₁ L₂ h1 h2 hL0 hL2 hT_ne
    have h1_c1 : ContDiffAt ℂ ((1 : ℕ) : ℕ∞) L₁ 1 := h1.of_le (by decide)
    have h2_c1 : ContDiffAt ℂ ((1 : ℕ) : ℕ∞) L₂ 1 := h2.of_le (by decide)
    have hiso1 := bsd_baseChange_iteratedDeriv_isolation (r := 1) (s₀ := (1 : ℂ)) h1_c1 h2_c1
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hL0)
    have hiff1 : deriv (fun s => L₁ s * L₂ s) 1 = 0 ↔ deriv L₁ 1 = 0 := by
      simpa [iteratedDeriv_one, eq_comm] using (hiso1.2 hT_ne).2.symm
    refine ⟨hiff1, fun hd1 => ?_⟩
    have hiso3 := bsd_baseChange_iteratedDeriv_isolation (r := 3) (s₀ := (1 : ℂ)) h1 h2
      (fun j hj => by
        have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjc with rfl | rfl | rfl
        · simpa using hL0
        · simpa [iteratedDeriv_one] using hd1
        · exact hL2)
    exact hiso3.1

end

end F1.ThetaLinkModel
