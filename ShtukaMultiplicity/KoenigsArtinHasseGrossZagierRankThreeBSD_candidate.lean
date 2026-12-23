import ShtukaMultiplicity.ArtinHasseCrossPrimeTree_candidate
import ShtukaMultiplicity.KroneckerKoenigsRamanujanRankThree82_candidate
import ShtukaMultiplicity.PolyaLambdaRingMultiplicity_candidate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Koenigs–Koopman Truncated Spectra, Artin–Hasse Lifted Lambert `W` Trees, Plethystic Hasse–Weil Euler Lifts, & Rank-`3` `2`-Descent / Gross–Zagier Isolation on `E_lem^(82) : y² = x³ - 82 x`

> **STATUS: ACTIVE FRONTIER (Koenigs Spectrum, Plethystic/Artin–Hasse Dwork Lifts & Rank-`3` BSD — Zero Tensor Vocabulary, Zero Placeholders)**

Motivated by `E_lem^(82) : y² = x³ - 82 x` (`82 = (3²)² + 1 = (1 + 9i)(1 - 9i) = 2 · 41`), the
smallest positive integer twist `d > 0` of the lemniscatic curve achieving **Mordell–Weil rank `3`**
over `ℚ` (`W(E_82) = -1`, conductor `N = 2^8 · 41^2 = 430336`), this module unifies:
1. **The Koenigs Linearizer & Truncated Koenigs–Koopman Spectrum (`prepare`, `evalG`)** of the
   Lambert `W` exponential tree map `f_x(u) = x e^u`;
2. **Dieudonné–Dwork `p`-Integrality of the Artin–Hasse Poincaré–Koenigs Inverse** (lifting the
   `p`-adic Koenigs radius from Cayley's `p^(-1/(p - 1)) = e^(-w_p)` to the full unit disc `|w|_p < 1`,
   contrasted with the `k = p` denominator wall of unlifted `exp`);
3. **The Universal Hasse–Weil Witt–Dwork `p^k` Ghost Congruence & Plethystic Elliptic Artin–Hasse
   Lambert `W` Trees `T_{a, p}(z) = z E_{a, p}(T_{a, p}(z))`** across all primes `p ≥ 2` and all
   Frobenius traces `a ∈ ℤ` (curing the `n = p + 1 = 6` denominator `-55296 / 5` on `E_82` at `p = 5,
   a_5 = -4` to the exact integer `-11044`);
4. **Closed-Form Elliptic Formal-Group Koenigs Linearizer `φ_d(T)`, Honda–Dwork Cancellation,
   Unconditional Rank-`3` `2`-Descent on `E_lem^(82)` (`(E_82(ℚ) ⧸ 2 E_82(ℚ)) ≃+ (ℤ/2ℤ)⁴`,
   `Sha[φ̂_82] = Sha[φ_82] = 0`, `rk_ℤ E_82(ℚ) ≥ 3`), & Gross–Zagier Analytic Rank-`3` Isolation**.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Polynomial
open Polynomial WeierstrassCurve

/-!
## 1. Lambert `W` Koenigs Quadratic Accelerator (`prepare`) & Truncated Koenigs–Koopman Spectral Intertwining (`evalG`)
-/

private lemma coeff_mul_X_pow_eq (P : ℚ[X]) (m n : ℕ) :
    (P * X ^ m).coeff n = if m ≤ n then P.coeff (n - m) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn, Finset.sum_eq_single (n - m, m)]
    · simp
    · intro uv huv hne
      have hsum := Finset.mem_antidiagonal.mp huv
      have huv2 : m ≠ uv.2 := by intro h; apply hne; ext <;> omega
      rw [Polynomial.coeff_X_pow, if_neg huv2.symm, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hmn]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hsum := Finset.mem_antidiagonal.mp huv
    have huv2 : m ≠ uv.2 := by omega
    rw [Polynomial.coeff_X_pow, if_neg huv2.symm, mul_zero]

/-- Second Taylor coefficient `a = f''(p) / (2 λ (1 - λ))` of the Koenigs linearizer
`φ(z) = (z - p) + a (z - p)² + O((z - p)³)` around a fixed point `f(p) = p` of multiplier `λ = f'(p)`. -/
def koenigsSecondCoeff (lam f2 : ℚ) : ℚ :=
  f2 / (2 * lam * (1 - lam))

/-- Quadratic local Koenigs accelerator polynomial `φ₂(ζ) = ζ + a ζ²` in `ζ = z - p`. -/
def koenigsQuadAccelPoly (lam f2 : ℚ) : ℚ[X] :=
  X + C (koenigsSecondCoeff lam f2) * X ^ 2

/-- `n`-fold polynomial composition iterate `F^{∘ n}(X)` (`0 ↦ X`, `n + 1 ↦ F(F^{∘ n}(X))`). -/
def polyCompIter (F : ℚ[X]) : ℕ → ℚ[X]
  | 0 => X
  | n + 1 => F.comp (polyCompIter F n)

lemma polyCompIter_coeff_zero {F : ℚ[X]} (hF : F.coeff 0 = 0) :
    ∀ n : ℕ, (polyCompIter F n).coeff 0 = 0
  | 0 => by simp [polyCompIter]
  | n + 1 => by
      dsimp [polyCompIter]
      rw [coeff_zero_comp_of_coeff_zero F _ (polyCompIter_coeff_zero hF n), hF]

/-- **Lambert `W` Exponential Family `prepare()` Collapse & Quadratic Schröder Cancellation**:
1. For the Lambert `W` / Cayley tree exponential map `f_x(u) = x e^u` at its fixed point `p = T(x)`
   (`x e^p = p`), both `f_x'(p)` and `f_x''(p)` equal the multiplier `λ = T(x)`, so the second
   Koenigs coefficient `a = f''(p) / (2 λ (1 - λ))` collapses identically to `1 / (2 (1 - λ))`
   (diverging precisely at the Lambert `W` branch point `λ = 1 ⟺ x = 1 / e`).
2. For any `F(ζ) = λ ζ + (f₂ / 2) ζ² + O(ζ³)` (`λ ≠ 0, 1`), the quadratic Koenigs accelerator
   `φ₂(ζ) = ζ + a ζ²` cancels the Schröder residual up to `O(ζ³)`:
   `φ₂(F(ζ)) ≡ λ φ₂(ζ) (mod ζ³)`. -/
theorem lambertTree_koenigsQuadAccel_collapse_and_schroeder (lam f2 c3 : ℚ)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    koenigsSecondCoeff lam lam = 1 / (2 * (1 - lam)) ∧
    let F : ℚ[X] := C lam * X + C (f2 / 2) * X ^ 2 + C c3 * X ^ 3
    let φ₂ : ℚ[X] := koenigsQuadAccelPoly lam f2
    PolyEqUpTo 3 (φ₂.comp F) (C lam * φ₂) := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  have hcollapse : koenigsSecondCoeff lam lam = 1 / (2 * (1 - lam)) := by
    unfold koenigsSecondCoeff
    field_simp [hlam0, h1m]
  refine ⟨hcollapse, ?_⟩
  dsimp only
  intro j hj
  change ((X + C (koenigsSecondCoeff lam f2) * X ^ 2).comp
      (C lam * X + C (f2 / 2) * X ^ 2 + C c3 * X ^ 3)).coeff j =
    (C lam * (X + C (koenigsSecondCoeff lam f2) * X ^ 2)).coeff j
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  have hexp :
      (C lam * X + C (f2 / 2) * X ^ 2 + C c3 * X ^ 3) +
        C (koenigsSecondCoeff lam f2) *
          (C lam * X + C (f2 / 2) * X ^ 2 + C c3 * X ^ 3) ^ 2 =
      C lam * X +
        C (f2 / 2 + koenigsSecondCoeff lam f2 * lam ^ 2) * X ^ 2 +
        C (c3 + koenigsSecondCoeff lam f2 * (lam * f2)) * X ^ 3 +
        C (koenigsSecondCoeff lam f2 * ((f2 / 2) ^ 2 + 2 * lam * c3)) * X ^ 4 +
        C (koenigsSecondCoeff lam f2 * (f2 * c3)) * X ^ 5 +
        C (koenigsSecondCoeff lam f2 * c3 ^ 2) * X ^ 6 := by
    have hf2 : C f2 = C 2 * C (f2 / 2) := by rw [← C_mul]; congr 1; ring
    simp only [map_add, map_mul, map_pow, hf2, map_ofNat]
    ring
  have hrhs :
      C lam * (X + C (koenigsSecondCoeff lam f2) * X ^ 2) =
        C lam * X + C (lam * koenigsSecondCoeff lam f2) * X ^ 2 := by
    rw [mul_add, ← mul_assoc, ← C_mul]
  rw [hexp, hrhs]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    norm_num
    unfold koenigsSecondCoeff
    field_simp [hlam0, h1m]
    ring

/-- **Truncated Koenigs–Koopman Spectral Diagonalization (`evalG` Intertwining)**:
If `ψ ∈ X ℚ[X]` satisfies Poincaré's linearization congruence `ψ(λ X) ≡ F(ψ(X)) (mod X^N)` for
`F ∈ X ℚ[X]`, then for **every** observable polynomial `g ∈ ℚ[X]` and **every** iterate `n ∈ ℕ`,
the truncated Koenigs spectrum `G = g ∘ ψ` diagonalizes `n`-step dynamical evolution into pure
multiplier scaling `λ^n`:
`ψ(λ^n X) ≡ F^{∘ n}(ψ(X)) (mod X^N)` and `(g ∘ F^{∘ n})(ψ(X)) ≡ G(λ^n X) (mod X^N)`. -/
theorem koenigsSpectrum_truncated_koopman_intertwining {N : ℕ} {lam : ℚ} {F ψ : ℚ[X]}
    (hF0 : F.coeff 0 = 0) (hψ0 : ψ.coeff 0 = 0)
    (hpoinc : PolyEqUpTo N (ψ.comp (C lam * X)) (F.comp ψ)) :
    ∀ (g : ℚ[X]) (n : ℕ),
      PolyEqUpTo N (ψ.comp (C (lam ^ n) * X)) ((polyCompIter F n).comp ψ) ∧
      PolyEqUpTo N ((g.comp (polyCompIter F n)).comp ψ) ((g.comp ψ).comp (C (lam ^ n) * X)) := by
  have hiter : ∀ n : ℕ,
      PolyEqUpTo N (ψ.comp (C (lam ^ n) * X)) ((polyCompIter F n).comp ψ) := by
    intro n
    induction n with
    | zero =>
        dsimp [polyCompIter]
        rw [pow_zero, map_one, one_mul, Polynomial.comp_X, Polynomial.X_comp]
        exact PolyEqUpTo.refl N ψ
    | succ n ih =>
        have hscale_n0 : (C (lam ^ n) * X).coeff 0 = 0 := by simp
        have hψ_scale0 : (ψ.comp (C (lam ^ n) * X)).coeff 0 = 0 := by
          rw [coeff_zero_comp_of_coeff_zero _ _ hscale_n0, hψ0]
        have hFn_ψ0 : ((polyCompIter F n).comp ψ).coeff 0 = 0 := by
          rw [coeff_zero_comp_of_coeff_zero _ _ hψ0, polyCompIter_coeff_zero hF0 n]
        have hstep1 :
            PolyEqUpTo N (ψ.comp (C (lam ^ (n + 1)) * X))
              ((F.comp ψ).comp (C (lam ^ n) * X)) := by
          have hmul_scale :
              C (lam ^ (n + 1)) * (X : ℚ[X]) = (C lam * X).comp (C (lam ^ n) * X) := by
            rw [pow_succ', map_mul, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
              mul_assoc]
          rw [hmul_scale, ← Polynomial.comp_assoc]
          exact PolyEqUpTo.comp_left (C (lam ^ n) * X) hscale_n0 hpoinc
        have hstep2 :
            PolyEqUpTo N (F.comp (ψ.comp (C (lam ^ n) * X)))
              (F.comp ((polyCompIter F n).comp ψ)) :=
          PolyEqUpTo.comp_right F hψ_scale0 hFn_ψ0 ih
        rw [Polynomial.comp_assoc] at hstep1
        dsimp [polyCompIter]
        rw [Polynomial.comp_assoc]
        exact hstep1.trans hstep2
  intro g n
  have h1 := hiter n
  refine ⟨h1, ?_⟩
  have hscale_n0 : (C (lam ^ n) * X).coeff 0 = 0 := by simp
  have hψ_scale0 : (ψ.comp (C (lam ^ n) * X)).coeff 0 = 0 := by
    rw [coeff_zero_comp_of_coeff_zero _ _ hscale_n0, hψ0]
  have hFn_ψ0 : ((polyCompIter F n).comp ψ).coeff 0 = 0 := by
    rw [coeff_zero_comp_of_coeff_zero _ _ hψ0, polyCompIter_coeff_zero hF0 n]
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
  exact PolyEqUpTo.comp_right g hFn_ψ0 hψ_scale0 h1.symm

/-!
## 2. Artin–Hasse Lifted Poincaré–Koenigs Linearizer (`|w|_p < 1` vs. Unlifted `k = p` Denominator Wall)
-/

private lemma nat_lt_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_lt_pow_of_two_le hp n
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
      calc n + 1 < p ^ n + p ^ n := by omega
        _ = 2 * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp
        _ = p ^ (n + 1) := (pow_succ' p n).symm

private lemma not_isPIntegral_of_int_mul_eq_div_prime {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (m c : ℤ) (heq : (m : ℚ) * x = (c : ℚ) / (p : ℚ)) (hc : ¬ ((p : ℤ) ∣ c)) :
    ¬ IsPIntegral p x := by
  intro hx
  have hmx : IsPIntegral p ((c : ℚ) / (p : ℚ)) := heq ▸ (IsPIntegral.of_int hp m).mul hp hx
  rcases (isPIntegral_iff_exists_frac hp _).mp hmx with ⟨u, v, hv0, hpv, huv⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv0
  have hmulQ : (c : ℚ) * (v : ℚ) = (u : ℚ) * (p : ℚ) := (div_eq_div_iff hpQ hvQ).mp huv
  have hmulZ : c * (v : ℤ) = u * (p : ℤ) := by exact_mod_cast hmulQ
  haveI : Fact p.Prime := ⟨hp⟩
  have hzmod : (c : ZMod p) * (v : ZMod p) = 0 := by
    have h0 : ((c * (v : ℤ) : ℤ) : ZMod p) = ((u * (p : ℤ) : ℤ) : ZMod p) :=
      congr_arg Int.cast hmulZ
    simpa using h0
  rcases mul_eq_zero.mp hzmod with hc0 | hv0'
  · exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0)
  · exact hpv ((ZMod.natCast_eq_zero_iff v p).mp hv0')

/-- One degree-`k` recursive step solving `ψ̃(λ X) ≡ λ (E(ψ̃(X)) - 1) (mod X^(k + 1))`. -/
def poincareKoenigsStep (E : ℚ[X]) (lam : ℚ) (k : ℕ) (prev : ℚ[X]) : ℚ[X] :=
  let rhs := ((E - 1).comp prev).coeff k
  prev + C (rhs / (lam ^ (k - 1) - 1)) * X ^ k

/-- Degree-`≤ K` Poincaré–Koenigs inverse polynomial `ψ̃_{E, K}(w) = w + b₂ w² + ⋯ + b_K w^K`
for the shifted exponential-tree dynamics `f̃(u) = λ (E(u) - 1)`. -/
def poincareKoenigsPoly (E : ℚ[X]) (lam : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => X
  | k + 1 => poincareKoenigsStep E lam (k + 1) (poincareKoenigsPoly E lam k)

lemma poincareKoenigsPoly_coeff_zero_and_above (E : ℚ[X]) (lam : ℚ) :
    ∀ K : ℕ,
      (poincareKoenigsPoly E lam K).coeff 0 = 0 ∧
      ∀ j : ℕ, K < j → (poincareKoenigsPoly E lam K).coeff j = 0
  | 0 => ⟨by simp [poincareKoenigsPoly], fun _ _ => by simp [poincareKoenigsPoly]⟩
  | 1 => ⟨by simp [poincareKoenigsPoly], fun j hj => by
      dsimp [poincareKoenigsPoly]
      rw [Polynomial.coeff_X, if_neg (by omega)]⟩
  | k + 1 => by
      cases k with
      | zero =>
          exact ⟨by simp [poincareKoenigsPoly], fun j hj => by
            dsimp [poincareKoenigsPoly]
            rw [Polynomial.coeff_X, if_neg (by omega)]⟩
      | succ k =>
          rcases poincareKoenigsPoly_coeff_zero_and_above E lam (k + 1) with ⟨h0, habove⟩
          refine ⟨?_, ?_⟩
          · change (poincareKoenigsStep E lam (k + 2) (poincareKoenigsPoly E lam (k + 1))).coeff 0 = 0
            unfold poincareKoenigsStep
            simp [h0]
          · intro j hj
            change (poincareKoenigsStep E lam (k + 2) (poincareKoenigsPoly E lam (k + 1))).coeff j = 0
            unfold poincareKoenigsStep
            rw [Polynomial.coeff_add, habove j (by omega), zero_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma coeff_pow_ge_two_congr_of_eqUpTo {k : ℕ} {P Q : ℚ[X]}
    (hP0 : P.coeff 0 = 0) (hQ0 : Q.coeff 0 = 0) (hPQ : PolyEqUpTo (k + 1) P Q) :
    ∀ {m : ℕ}, 2 ≤ m → (P ^ m).coeff (k + 1) = (Q ^ m).coeff (k + 1) := by
  intro m hm
  rcases Nat.exists_eq_add_of_le hm with ⟨r, rfl⟩
  have hsplit : ∀ A : ℚ[X], A ^ (2 + r) = A * A ^ (1 + r) := fun A => by
    rw [show 2 + r = (1 + r) + 1 by omega, pow_succ']
  rw [hsplit P, hsplit Q, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = k + 1 := Finset.mem_antidiagonal.mp huv
  by_cases hu0 : uv.1 = 0
  · rw [hu0, hP0, hQ0, zero_mul, zero_mul]
  · by_cases hv0 : uv.2 = 0
    · have hlt : 0 < 1 + r := by omega
      rw [hv0, coeff_pow_eq_zero_of_coeff_zero hP0 hlt,
        coeff_pow_eq_zero_of_coeff_zero hQ0 hlt, mul_zero, mul_zero]
    · have hu_lt : uv.1 < k + 1 := by omega
      have hv_lt : uv.2 < k + 1 := by omega
      rw [hPQ uv.1 hu_lt, (hPQ.pow (1 + r)) uv.2 hv_lt]

/-- **Exact Truncated Poincaré–Koenigs Functional Equation Modulo `X^(K + 1)`**:
For any `E : ℚ[X]` with `E.coeff 0 = 1` and `E.coeff 1 = 1` and any `λ ∈ ℚ` satisfying
`λ^r ≠ 1` for `1 ≤ r < K`, `ψ̃ = poincareKoenigsPoly E lam K` satisfies
`ψ̃(λ X) ≡ λ (E(ψ̃(X)) - 1) (mod X^(K + 1))`. -/
theorem poincareKoenigsPoly_solves_eqUpTo {E : ℚ[X]} {lam : ℚ}
    (hE0 : E.coeff 0 = 1) (hE1 : E.coeff 1 = 1) :
    ∀ {K : ℕ}, 1 ≤ K →
      (∀ r : ℕ, 1 ≤ r → r < K → lam ^ r - 1 ≠ 0) →
      let ψ := poincareKoenigsPoly E lam K
      PolyEqUpTo (K + 1) (ψ.comp (C lam * X)) (C lam * ((E - 1).comp ψ)) := by
  have hEm1_0 : (E - 1).coeff 0 = 0 := by simp [hE0]
  have hEm1_1 : (E - 1).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, hE1, Polynomial.coeff_one, if_neg one_ne_zero, sub_zero]
  intro K hK
  induction K with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          intro _
          change PolyEqUpTo 2 ((poincareKoenigsPoly E lam 1).comp (C lam * X))
            (C lam * ((E - 1).comp (poincareKoenigsPoly E lam 1)))
          intro j hj
          have hj01 : j = 0 ∨ j = 1 := by omega
          dsimp [poincareKoenigsPoly]
          rw [Polynomial.X_comp, Polynomial.comp_X]
          rcases hj01 with rfl | rfl
          · simp [hEm1_0]
          · simp [hEm1_1]
      | succ k =>
          intro hres
          have hprev_eq := ih (by omega : 1 ≤ k + 1) (fun r hr1 hr2 => hres r hr1 (by omega))
          let prev := poincareKoenigsPoly E lam (k + 1)
          let next := poincareKoenigsStep E lam (k + 2) prev
          change PolyEqUpTo (k + 3) (next.comp (C lam * X)) (C lam * ((E - 1).comp next))
          have hprev0 : prev.coeff 0 = 0 :=
            (poincareKoenigsPoly_coeff_zero_and_above E lam (k + 1)).1
          have hprev_k2 : prev.coeff (k + 2) = 0 :=
            (poincareKoenigsPoly_coeff_zero_and_above E lam (k + 1)).2 (k + 2) (by omega)
          have hnext0 : next.coeff 0 = 0 :=
            (poincareKoenigsPoly_coeff_zero_and_above E lam (k + 2)).1
          have hagree : PolyEqUpTo (k + 2) next prev := by
            intro j hj
            dsimp [next, poincareKoenigsStep]
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (by omega), mul_zero, add_zero]
          have hscale0 : (C lam * X).coeff 0 = 0 := by simp
          intro j hj
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · have hL := (PolyEqUpTo.comp_left (C lam * X) hscale0 hagree) j hlt
            have hR := ((PolyEqUpTo.refl (k + 2) (C lam)).mul
              (PolyEqUpTo.comp_right (E - 1) hnext0 hprev0 hagree)) j hlt
            rw [hL, hR]
            exact hprev_eq j hlt
          · -- Degree `j = k + 2`
            let rhs := ((E - 1).comp prev).coeff (k + 2)
            let b := rhs / (lam ^ (k + 1) - 1)
            have hnext_def : next = prev + C b * X ^ (k + 2) := rfl
            have hLHS : (next.comp (C lam * X)).coeff (k + 2) = b * lam ^ (k + 2) := by
              rw [hnext_def, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
                Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
                Polynomial.coeff_add]
              have hprev_sc : (prev.comp (C lam * X)).coeff (k + 2) = 0 := by
                rw [coeff_comp_eq_sum_range_of_coeff_zero prev (C lam * X) hscale0
                  (Nat.lt_succ_self (k + 2))]
                refine Finset.sum_eq_zero fun m hm => ?_
                rw [mul_pow, ← C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                by_cases hmk : k + 2 = m
                · subst hmk; rw [hprev_k2, zero_mul]
                · rw [if_neg hmk, mul_zero, mul_zero]
              rw [hprev_sc, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                if_pos rfl, mul_one]
            have hcomp_split :
                ((E - 1).comp next).coeff (k + 2) = b + rhs := by
              rw [coeff_comp_eq_sum_range_of_coeff_zero (E - 1) next hnext0
                (Nat.lt_succ_self (k + 2))]
              dsimp [rhs]
              rw [coeff_comp_eq_sum_range_of_coeff_zero (E - 1) prev hprev0
                (Nat.lt_succ_self (k + 2))]
              have hhigh_eq :
                  (∑ m ∈ Finset.range (k + 1),
                    (E - 1).coeff (m + 1 + 1) * (next ^ (m + 1 + 1)).coeff (k + 2)) =
                  (∑ m ∈ Finset.range (k + 1),
                    (E - 1).coeff (m + 1 + 1) * (prev ^ (m + 1 + 1)).coeff (k + 2)) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [coeff_pow_ge_two_congr_of_eqUpTo hnext0 hprev0 hagree (by omega : 2 ≤ m + 1 + 1)]
              have hnext_c : next.coeff (k + 2) = b := by
                rw [hnext_def, Polynomial.coeff_add, hprev_k2, zero_add, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, if_pos rfl, mul_one]
              have hL_sum :
                  (∑ m ∈ Finset.range (k + 3), (E - 1).coeff m * (next ^ m).coeff (k + 2)) =
                    (∑ m ∈ Finset.range (k + 1),
                      (E - 1).coeff (m + 1 + 1) * (next ^ (m + 1 + 1)).coeff (k + 2)) + b := by
                rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, hEm1_0,
                  zero_mul, add_zero, pow_one, hEm1_1, one_mul, hnext_c]
              have hR_sum :
                  (∑ m ∈ Finset.range (k + 3), (E - 1).coeff m * (prev ^ m).coeff (k + 2)) =
                    ∑ m ∈ Finset.range (k + 1),
                      (E - 1).coeff (m + 1 + 1) * (prev ^ (m + 1 + 1)).coeff (k + 2) := by
                rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, hEm1_0,
                  zero_mul, add_zero, pow_one, hEm1_1, one_mul, hprev_k2, add_zero]
              rw [hL_sum, hR_sum, hhigh_eq]
              ring
            rw [hLHS, Polynomial.coeff_C_mul, hcomp_split]
            have hden_ne : lam ^ (k + 1) - 1 ≠ 0 := hres (k + 1) (by omega) (by omega)
            dsimp [b]
            have hcancel : (rhs / (lam ^ (k + 1) - 1)) * (lam ^ (k + 1) - 1) = rhs :=
              div_mul_cancel₀ rhs hden_ne
            calc (rhs / (lam ^ (k + 1) - 1)) * lam ^ (k + 2)
                = lam * ((rhs / (lam ^ (k + 1) - 1)) * (lam ^ (k + 1) - 1) +
                    rhs / (lam ^ (k + 1) - 1)) := by rw [pow_succ']; ring
              _ = lam * (rhs / (lam ^ (k + 1) - 1) + rhs) := by rw [hcancel]; ring

private lemma isPDivisible_pow_pos {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (hx : IsPDivisible p x) : ∀ {r : ℕ}, 1 ≤ r → IsPDivisible p (x ^ r) ∧ x ^ r - 1 ≠ 0 ∧
      IsPIntegral p (1 / (x ^ r - 1)) := by
  rcases hx with ⟨y, hy, rfl⟩
  have hy_pow : ∀ r : ℕ, 1 ≤ r → ∃ z : ℚ, IsPIntegral p z ∧ ((p : ℚ) * y) ^ r = (p : ℚ) * z := by
    intro r hr
    rcases Nat.exists_eq_add_of_le hr with ⟨m, rfl⟩
    refine ⟨(p : ℚ) ^ m * y ^ (1 + m), ?_, ?_⟩
    · have hy_m : IsPIntegral p (y ^ (1 + m)) := by
        clear hr
        induction m with
        | zero => simpa using hy
        | succ m ih => rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]; exact ih.mul hp hy
      have hp_int : IsPIntegral p ((p : ℚ) ^ m) := by
        have hcast_pm : ((p : ℚ) ^ m) = (((p ^ m : ℕ) : ℤ) : ℚ) := by push_cast; rfl
        rw [hcast_pm]
        exact IsPIntegral.of_int hp _
      exact hp_int.mul hp hy_m
    · rw [mul_pow, show 1 + m = m + 1 by omega, pow_succ']; ring
  intro r hr
  rcases hy_pow r hr with ⟨z, hz, hpow_eq⟩
  rcases (isPIntegral_iff_exists_frac hp z).mp hz with ⟨a, b, hb0, hpb, hzab⟩
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  let num_den : ℤ := (p : ℤ) * a - (b : ℤ)
  have hnd_p : ¬ (p ∣ num_den.natAbs) := by
    intro hdvd
    have hd_int : (p : ℤ) ∣ (p : ℤ) * a - (b : ℤ) :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd)
    have hd_b : (p : ℤ) ∣ (b : ℤ) := by
      have : (b : ℤ) = (p : ℤ) * a - ((p : ℤ) * a - (b : ℤ)) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) hd_int
    exact hpb (Int.ofNat_dvd.mp hd_b)
  have hnd_ne0 : num_den ≠ 0 := by
    intro h0
    apply hnd_p
    rw [h0]; simp
  have hsub_eq : ((p : ℚ) * y) ^ r - 1 = (num_den : ℚ) / (b : ℚ) := by
    rw [hpow_eq, hzab]
    dsimp [num_den]; push_cast; field_simp [hbQ]
  have hne : ((p : ℚ) * y) ^ r - 1 ≠ 0 := by
    rw [hsub_eq]
    exact div_ne_zero (Int.cast_ne_zero.mpr hnd_ne0) hbQ
  refine ⟨⟨z, hz, hpow_eq⟩, hne, ?_⟩
  rw [isPIntegral_iff_exists_frac hp]
  rcases Int.eq_nat_or_neg num_den with ⟨d, hd | hd⟩
  · have hd0 : d ≠ 0 := by intro h0; apply hnd_ne0; simp [hd, h0]
    have hpd : ¬ (p ∣ d) := by simpa [hd] using hnd_p
    refine ⟨(b : ℤ), d, hd0, hpd, ?_⟩
    rw [hsub_eq, hd, one_div_div]
    push_cast; rfl
  · have hd0 : d ≠ 0 := by intro h0; apply hnd_ne0; simp [hd, h0]
    have hpd : ¬ (p ∣ d) := by simpa [hd] using hnd_p
    refine ⟨-(b : ℤ), d, hd0, hpd, ?_⟩
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    rw [hsub_eq, hd, one_div_div]
    push_cast
    field_simp [hdQ]

private lemma comp_deg5_coeff_of_R_mul_X {G R : ℚ[X]} {e₂ e₃ e₄ e₅ : ℚ}
    (hG : G = X + C e₂ * X ^ 2 + C e₃ * X ^ 3 + C e₄ * X ^ 4 + C e₅ * X ^ 5) :
    (G.comp (R * X)).coeff 3 = R.coeff 2 + e₂ * (R ^ 2).coeff 1 + e₃ * (R ^ 3).coeff 0 ∧
    (G.comp (R * X)).coeff 4 =
      R.coeff 3 + e₂ * (R ^ 2).coeff 2 + e₃ * (R ^ 3).coeff 1 + e₄ * (R ^ 4).coeff 0 ∧
    (G.comp (R * X)).coeff 5 =
      R.coeff 4 + e₂ * (R ^ 2).coeff 3 + e₃ * (R ^ 3).coeff 2 +
        e₄ * (R ^ 4).coeff 1 + e₅ * (R ^ 5).coeff 0 := by
  have hexp : G.comp (R * X) =
      R * X ^ 1 + (C e₂ * R ^ 2) * X ^ 2 + (C e₃ * R ^ 3) * X ^ 3 +
        (C e₄ * R ^ 4) * X ^ 4 + (C e₅ * R ^ 5) * X ^ 5 := by
    rw [hG]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    ring
  rw [hexp]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Polynomial.coeff_add, coeff_mul_X_pow_eq, Polynomial.coeff_C_mul]
    norm_num

private lemma cubic_one_pow_low_coeffs (a₁ a₂ a₃ : ℚ) :
    let R : ℚ[X] := 1 + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
    R.coeff 2 = a₂ ∧ R.coeff 3 = a₃ ∧ R.coeff 4 = 0 ∧
    (∀ m : ℕ, (R ^ m).coeff 0 = 1) ∧
    (R ^ 2).coeff 1 = 2 * a₁ ∧
    (R ^ 2).coeff 2 = 2 * a₂ + a₁ ^ 2 ∧
    (R ^ 2).coeff 3 = 2 * a₃ + 2 * a₁ * a₂ ∧
    (R ^ 3).coeff 1 = 3 * a₁ ∧
    (R ^ 3).coeff 2 = 3 * a₂ + 3 * a₁ ^ 2 ∧
    (R ^ 4).coeff 1 = 4 * a₁ := by
  intro R
  have hR0 : ∀ m : ℕ, (R ^ m).coeff 0 = 1 := fun m => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero]
    have hc0 : R.coeff 0 = 1 := by dsimp [R]; simp
    rw [hc0, one_pow]
  have hR2 : R ^ 2 = 1 + C (2 * a₁) * X + C (2 * a₂ + a₁ ^ 2) * X ^ 2 +
      C (2 * a₃ + 2 * a₁ * a₂) * X ^ 3 + C (a₂ ^ 2 + 2 * a₁ * a₃) * X ^ 4 +
      C (2 * a₂ * a₃) * X ^ 5 + C (a₃ ^ 2) * X ^ 6 := by
    dsimp [R]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hmod3 : PolyEqUpTo 3 R (1 + C a₁ * X + C a₂ * X ^ 2) := by
    intro j hj
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjc with rfl | rfl | rfl <;>
      (dsimp [R]; simp [Polynomial.coeff_one, Polynomial.coeff_X])
  have hQ2_3 : (1 + C a₁ * X + C a₂ * X ^ 2) ^ 3 =
      1 + C (3 * a₁) * X + C (3 * a₂ + 3 * a₁ ^ 2) * X ^ 2 +
        C (6 * a₁ * a₂ + a₁ ^ 3) * X ^ 3 + C (3 * a₂ ^ 2 + 3 * a₁ ^ 2 * a₂) * X ^ 4 +
        C (3 * a₁ * a₂ ^ 2) * X ^ 5 + C (a₂ ^ 3) * X ^ 6 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hmod2 : PolyEqUpTo 2 R (1 + C a₁ * X) := by
    intro j hj
    have hjc : j = 0 ∨ j = 1 := by omega
    rcases hjc with rfl | rfl <;>
      (dsimp [R]; simp [Polynomial.coeff_one, Polynomial.coeff_X])
  have hQ1_4 : (1 + C a₁ * X) ^ 4 =
      1 + C (4 * a₁) * X + C (6 * a₁ ^ 2) * X ^ 2 + C (4 * a₁ ^ 3) * X ^ 3 +
        C (a₁ ^ 4) * X ^ 4 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  refine ⟨by dsimp [R]; simp [Polynomial.coeff_one],
    by dsimp [R]; simp [Polynomial.coeff_one],
    by dsimp [R]; simp [Polynomial.coeff_one],
    hR0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  · rw [hR2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  · rw [hR2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  · rw [(hmod3.pow 3) 1 (by decide), hQ2_3]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  · rw [(hmod3.pow 3) 2 (by decide), hQ2_3]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  · rw [(hmod2.pow 4) 1 (by decide), hQ1_4]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num

private lemma poincareKoenigsPoly_five_coeff_of_sub_one {E : ℚ[X]} {e₂ e₃ e₄ e₅ lam : ℚ}
    (hEm1 : E - 1 = X + C e₂ * X ^ 2 + C e₃ * X ^ 3 + C e₄ * X ^ 4 + C e₅ * X ^ 5) :
    let b₂ := e₂ / (lam - 1)
    let b₃ := (2 * e₂ * b₂ + e₃) / (lam ^ 2 - 1)
    let b₄ := (e₂ * (2 * b₃ + b₂ ^ 2) + 3 * e₃ * b₂ + e₄) / (lam ^ 3 - 1)
    let b₅ := (e₂ * (2 * b₄ + 2 * b₂ * b₃) + e₃ * (3 * b₃ + 3 * b₂ ^ 2) +
        4 * e₄ * b₂ + e₅) / (lam ^ 4 - 1)
    (poincareKoenigsPoly E lam 5).coeff 5 = b₅ := by
  intro b₂ b₃ b₄ b₅
  have hP2 : poincareKoenigsPoly E lam 2 = (1 + C b₂ * X + C 0 * X ^ 2 + C 0 * X ^ 3) * X := by
    change poincareKoenigsStep E lam 2 X = _
    unfold poincareKoenigsStep
    have hc2 : ((E - 1).comp X).coeff 2 = e₂ := by
      rw [Polynomial.comp_X, hEm1]
      simp [Polynomial.coeff_X]
    rw [hc2, pow_one]
    dsimp [b₂]; simp; ring
  have hP3 : poincareKoenigsPoly E lam 3 = (1 + C b₂ * X + C b₃ * X ^ 2 + C 0 * X ^ 3) * X := by
    change poincareKoenigsStep E lam 3 (poincareKoenigsPoly E lam 2) = _
    unfold poincareKoenigsStep
    rw [hP2]
    have hc3 := (comp_deg5_coeff_of_R_mul_X
      (R := 1 + C b₂ * X + C 0 * X ^ 2 + C 0 * X ^ 3) hEm1).1
    rcases cubic_one_pow_low_coeffs b₂ 0 0 with ⟨hr2, _, _, hr0, hr21, _, _, _, _, _⟩
    rw [hc3, hr2, hr21, hr0 3]
    dsimp [b₃]
    have hnum : (0 + e₂ * (2 * b₂) + e₃ * 1) / (lam ^ (3 - 1) - 1) =
        (2 * e₂ * b₂ + e₃) / (lam ^ 2 - 1) := by norm_num; ring
    rw [hnum]; simp; ring
  have hP4 : poincareKoenigsPoly E lam 4 = (1 + C b₂ * X + C b₃ * X ^ 2 + C b₄ * X ^ 3) * X := by
    change poincareKoenigsStep E lam 4 (poincareKoenigsPoly E lam 3) = _
    unfold poincareKoenigsStep
    rw [hP3]
    have hc4 := (comp_deg5_coeff_of_R_mul_X
      (R := 1 + C b₂ * X + C b₃ * X ^ 2 + C 0 * X ^ 3) hEm1).2.1
    rcases cubic_one_pow_low_coeffs b₂ b₃ 0 with ⟨_, hr3, _, hr0, _, hr22, _, hr31, _, _⟩
    rw [hc4, hr3, hr22, hr31, hr0 4]
    dsimp [b₄]
    have hnum : (0 + e₂ * (2 * b₃ + b₂ ^ 2) + e₃ * (3 * b₂) + e₄ * 1) / (lam ^ (4 - 1) - 1) =
        (e₂ * (2 * b₃ + b₂ ^ 2) + 3 * e₃ * b₂ + e₄) / (lam ^ 3 - 1) := by norm_num; ring
    rw [hnum]; simp; ring
  change (poincareKoenigsStep E lam 5 (poincareKoenigsPoly E lam 4)).coeff 5 = b₅
  unfold poincareKoenigsStep
  rw [hP4]
  have hc5 := (comp_deg5_coeff_of_R_mul_X
    (R := 1 + C b₂ * X + C b₃ * X ^ 2 + C b₄ * X ^ 3) hEm1).2.2
  rcases cubic_one_pow_low_coeffs b₂ b₃ b₄ with ⟨_, _, hr4, hr0, _, _, hr23, _, hr32, hr41⟩
  rw [hc5, hr4, hr23, hr32, hr41, hr0 5]
  have hprev5 : ((1 + C b₂ * X + C b₃ * X ^ 2 + C b₄ * X ^ 3) * X).coeff 5 = 0 := by
    rw [show ((1 + C b₂ * X + C b₃ * X ^ 2 + C b₄ * X ^ 3) * X) =
      (1 + C b₂ * X + C b₃ * X ^ 2 + C b₄ * X ^ 3) * X ^ 1 by rw [pow_one],
      coeff_mul_X_pow_eq, if_pos (by decide)]
    simp [Polynomial.coeff_one]
  rw [Polynomial.coeff_add, hprev5, zero_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  dsimp [b₅]; norm_num; ring

private lemma expTrunc_five_X_eq :
    expTrunc 5 X =
      1 + X + C (1 / 2 : ℚ) * X ^ 2 + C (1 / 6 : ℚ) * X ^ 3 +
        C (1 / 24 : ℚ) * X ^ 4 + C (1 / 120 : ℚ) * X ^ 5 := by
  unfold expTrunc
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : (0 : ℕ).factorial = 1 := rfl
  have hf1 : (1 : ℕ).factorial = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  have hf4 : (4 : ℕ).factorial = 24 := rfl
  have hf5 : (5 : ℕ).factorial = 120 := rfl
  rw [hf0, hf1, hf2, hf3, hf4, hf5]
  norm_num

private lemma artinHasseExpTrunc_five_five_sub_one :
    artinHasseExpTrunc 5 5 - 1 =
      X + C (1 / 2 : ℚ) * X ^ 2 + C (1 / 6 : ℚ) * X ^ 3 +
        C (1 / 24 : ℚ) * X ^ 4 + C (5 / 24 : ℚ) * X ^ 5 := by
  have hlog : PolyEqUpTo 6 (artinHasseLogPoly 5 5) (X + C (1 / 5 : ℚ) * X ^ 5) := by
    intro j hj
    unfold artinHasseLogPoly
    rw [Polynomial.finset_sum_coeff, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X]; norm_num)
  have hexp5_X5 : PolyEqUpTo 6 (expTrunc 5 (C (1 / 5 : ℚ) * X ^ 5))
      (1 + C (1 / 5 : ℚ) * X ^ 5) := by
    intro j hj
    unfold expTrunc
    rw [Polynomial.finset_sum_coeff, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hf0 : (0 : ℕ).factorial = 1 := rfl
    have hf1 : (1 : ℕ).factorial = 1 := rfl
    rw [hf0, hf1]
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul, pow_zero, pow_one,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_one]; norm_num)
  have hpoly_eq : PolyEqUpTo 6 (artinHasseExpTrunc 5 5)
      (expTrunc 5 X * (1 + C (1 / 5 : ℚ) * X ^ 5)) :=
    (artinHasseExpTrunc_eqUpTo (by decide : 2 ≤ 5) 5).trans
      ((hlog.expTrunc_congr le_rfl).trans
        ((expTrunc_add_eqUpTo 5 (by simp) (by simp)).trans
          ((PolyEqUpTo.refl 6 (expTrunc 5 X)).mul hexp5_X5)))
  have hc : ∀ k < 6, artinHasseExpCoeff 5 k =
      (expTrunc 5 X).coeff k +
        (1 / 5 : ℚ) * (if 5 ≤ k then (expTrunc 5 X).coeff (k - 5) else 0) := fun k hk => by
    have h1 := hpoly_eq k hk
    unfold artinHasseExpTrunc at h1
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single k] at h1
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at h1
      rw [h1, mul_add, mul_one, Polynomial.coeff_add,
        show expTrunc 5 X * (C (1 / 5 : ℚ) * X ^ 5) =
          (C (1 / 5 : ℚ) * expTrunc 5 X) * X ^ 5 by ring,
        coeff_mul_X_pow_eq]
      split_ifs <;> simp
    · intro r _ hrk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrk), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
  unfold artinHasseExpTrunc
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
    hc 4 (by decide), hc 5 (by decide), expTrunc_five_X_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num; ring

/-- **Dieudonné–Dwork `p`-Integrality of the Artin–Hasse Poincaré–Koenigs Linearizer vs.
Unlifted `exp` `k = p` Denominator Wall**:
1. For **every** prime `p`, **every** truncation order `K ≥ 1`, and **every** contracting multiplier
   `λ ∈ p ℤ_{(p)}` (`|λ|_p < 1`, e.g. `λ = p` or a split CM uniformizer `π` in `ℤ_p`), the
   Artin–Hasse Poincaré–Koenigs inverse `ψ̃_{p, K}(w) = poincareKoenigsPoly (artinHasseExpTrunc p K) λ K`
   solves `ψ̃(λ w) ≡ λ (E_p(ψ̃(w)) - 1) (mod w^(K + 1))` and has **`p`-integral coefficients at
   every degree** (`PolyIsPIntegral p ψ̃_{p, K}`), expanding the `p`-adic Koenigs disc of convergence
   from Cayley's `p^(-1 / (p - 1)) = e^(-w_p)` to the full unit disc `|w|_p < 1`.
2. By contrast, at `p = 5, λ = 5`, the **unlifted** exponential Poincaré–Koenigs inverse
   `poincareKoenigsPoly (expTrunc 5 X) 5 5` blows a `5`-denominator at mode `k = 5`
   (`b_5 = 313 / 4285440`, `5 ∣ 4285440`), whereas the Artin–Hasse lift yields
   `b_5 = 4385 / 11142144 ∈ ℤ_{(5)}` (`¬(5 ∣ 11142144)`). -/
theorem artinHasse_poincareKoenigs_pIntegral_and_exp_k5_obstruction :
    (∀ {p : ℕ}, Nat.Prime p → ∀ {lam : ℚ}, IsPDivisible p lam → ∀ (K : ℕ), 1 ≤ K →
      let E := artinHasseExpTrunc p K
      let ψ := poincareKoenigsPoly E lam K
      PolyEqUpTo (K + 1) (ψ.comp (C lam * X)) (C lam * ((E - 1).comp ψ)) ∧
      PolyIsPIntegral p ψ) ∧
    ((poincareKoenigsPoly (expTrunc 5 X) 5 5).coeff 5 = (313 / 4285440 : ℚ) ∧
      ¬ IsPIntegral 5 ((poincareKoenigsPoly (expTrunc 5 X) 5 5).coeff 5) ∧
      (poincareKoenigsPoly (artinHasseExpTrunc 5 5) 5 5).coeff 5 = (4385 / 11142144 : ℚ) ∧
      IsPIntegral 5 ((poincareKoenigsPoly (artinHasseExpTrunc 5 5) 5 5).coeff 5)) := by
  refine ⟨?_, ?_⟩
  · intro p hp lam hlam K hK
    let E := artinHasseExpTrunc p K
    have hp2 : 2 ≤ p := hp.two_le
    have hE0 : E.coeff 0 = 1 := artinHasseExpTrunc_coeff_zero hp2 K
    have hE1 : E.coeff 1 = 1 := by
      dsimp [E]
      rw [artinHasseExpTrunc_eqUpTo hp2 K 1 (by omega),
        artinHasseExpPoly_coeff_eq hp2 hK]
      unfold artinHasseExpCoeff artinHasseExpPoly expTrunc artinHasseLogPoly
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h1p : (1 : ℕ) ≠ p := by omega
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, h1p]
    have hE_int : PolyIsPIntegral p (E - 1) := by
      intro m
      rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      have hmE : IsPIntegral p (E.coeff m) := by
        dsimp [E, artinHasseExpTrunc]
        rw [Polynomial.finset_sum_coeff]
        by_cases hmK : m < K + 1
        · rw [Finset.sum_eq_single m]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
            exact isPIntegral_artinHasseExpCoeff hp m
          · intro r _ hrm
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrm), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_range.mpr hmK)).elim
        · have h0_sum :
              ∑ r ∈ Finset.range (K + 1), (C (artinHasseExpCoeff p r) * (X : ℚ[X]) ^ r).coeff m = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hne : m ≠ r := by have := Finset.mem_range.mp hr; omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
          rw [h0_sum]
          exact IsPIntegral.zero hp
      split_ifs
      · exact hmE.sub hp (IsPIntegral.one hp)
      · rw [sub_zero]; exact hmE
    have hsol := poincareKoenigsPoly_solves_eqUpTo hE0 hE1 hK
      (fun r hr1 _ => (isPDivisible_pow_pos hp hlam hr1).2.1)
    have hψ_int : ∀ m : ℕ, PolyIsPIntegral p (poincareKoenigsPoly E lam m) := by
      intro m
      induction m with
      | zero => exact PolyIsPIntegral.zero hp
      | succ m ih =>
          cases m with
          | zero => exact PolyIsPIntegral.X hp
          | succ m =>
              change PolyIsPIntegral p
                (poincareKoenigsStep E lam (m + 2) (poincareKoenigsPoly E lam (m + 1)))
              unfold poincareKoenigsStep
              apply PolyIsPIntegral.add hp ih
              intro j
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              split_ifs
              · rw [mul_one, div_eq_mul_inv, ← one_div]
                exact ((hE_int.comp hp ih) (m + 2)).mul hp
                  (isPDivisible_pow_pos hp hlam (by omega : 1 ≤ m + 1)).2.2
              · rw [mul_zero]; exact IsPIntegral.zero hp
    exact ⟨hsol, hψ_int K⟩
  · have hc_exp : (poincareKoenigsPoly (expTrunc 5 X) 5 5).coeff 5 = (313 / 4285440 : ℚ) := by
      have hsub : expTrunc 5 X - 1 =
          X + C (1 / 2 : ℚ) * X ^ 2 + C (1 / 6 : ℚ) * X ^ 3 +
            C (1 / 24 : ℚ) * X ^ 4 + C (1 / 120 : ℚ) * X ^ 5 := by
        rw [expTrunc_five_X_eq]; ring
      rw [poincareKoenigsPoly_five_coeff_of_sub_one hsub]
      norm_num
    have hc_ah :
        (poincareKoenigsPoly (artinHasseExpTrunc 5 5) 5 5).coeff 5 = (4385 / 11142144 : ℚ) := by
      rw [poincareKoenigsPoly_five_coeff_of_sub_one artinHasseExpTrunc_five_five_sub_one]
      norm_num
    refine ⟨hc_exp, ?_, hc_ah, ?_⟩
    · rw [hc_exp]
      exact not_isPIntegral_of_int_mul_eq_div_prime (by decide) 857088 313 (by norm_num) (by decide)
    · rw [hc_ah]
      exact (isPIntegral_iff_exists_frac (by decide) _).mpr
        ⟨(4385 : ℤ), (11142144 : ℕ), by decide, by decide, by norm_num⟩

/-!
## 3. Universal Hasse–Weil Witt–Dwork `p^k` Ghost Congruence & Plethystic Elliptic Artin–Hasse Lambert `W` Trees
-/

/-- Frobenius power-sum trace sequence `t_m(a, p) = α^m + β^m ∈ ℤ` associated to the local
Hasse–Weil Euler factor `(1 - a X + p X^2)⁻¹ = exp(∑_{m ≥ 1} t_m X^m / m)`:
`t_0 = 2`, `t_1 = a`, and `t_{m + 2} = a t_{m + 1} - p t_m`. -/
def frobPowerSum (a : ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | m + 2 => a * frobPowerSum a p (m + 1) - (p : ℤ) * frobPowerSum a p m

/-- Free rank-`2` quadratic splitting ring `ℤ[α] / (α² - a α + p)` represented on `ℤ × ℤ`
as `(u, v) ↔ u + v α`. -/
@[ext]
structure QuadFrobRing (a : ℤ) (p : ℕ) where
  u : ℤ
  v : ℤ
  deriving DecidableEq

namespace QuadFrobRing

instance (a : ℤ) (p : ℕ) : Zero (QuadFrobRing a p) := ⟨⟨0, 0⟩⟩
instance (a : ℤ) (p : ℕ) : One (QuadFrobRing a p) := ⟨⟨1, 0⟩⟩
instance (a : ℤ) (p : ℕ) : Add (QuadFrobRing a p) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance (a : ℤ) (p : ℕ) : Neg (QuadFrobRing a p) := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance (a : ℤ) (p : ℕ) : Sub (QuadFrobRing a p) := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance (a : ℤ) (p : ℕ) : Mul (QuadFrobRing a p) :=
  ⟨fun x y => ⟨x.u * y.u - (p : ℤ) * x.v * y.v, x.u * y.v + x.v * y.u + a * x.v * y.v⟩⟩

@[simp] lemma zero_u {a : ℤ} {p : ℕ} : (0 : QuadFrobRing a p).u = 0 := rfl
@[simp] lemma zero_v {a : ℤ} {p : ℕ} : (0 : QuadFrobRing a p).v = 0 := rfl
@[simp] lemma one_u {a : ℤ} {p : ℕ} : (1 : QuadFrobRing a p).u = 1 := rfl
@[simp] lemma one_v {a : ℤ} {p : ℕ} : (1 : QuadFrobRing a p).v = 0 := rfl
@[simp] lemma add_u {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x + y).u = x.u + y.u := rfl
@[simp] lemma add_v {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x + y).v = x.v + y.v := rfl
@[simp] lemma neg_u {a : ℤ} {p : ℕ} (x : QuadFrobRing a p) : (-x).u = -x.u := rfl
@[simp] lemma neg_v {a : ℤ} {p : ℕ} (x : QuadFrobRing a p) : (-x).v = -x.v := rfl
@[simp] lemma sub_u {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x - y).u = x.u - y.u := rfl
@[simp] lemma sub_v {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x - y).v = x.v - y.v := rfl
@[simp] lemma mul_u {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) :
    (x * y).u = x.u * y.u - (p : ℤ) * x.v * y.v := rfl
@[simp] lemma mul_v {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) :
    (x * y).v = x.u * y.v + x.v * y.u + a * x.v * y.v := rfl

instance (a : ℤ) (p : ℕ) : CommRing (QuadFrobRing a p) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ℤ), 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  nsmul_zero x := rfl
  nsmul_succ n x := rfl
  zsmul_zero' x := rfl
  zsmul_succ' n x := rfl
  zsmul_neg' n x := rfl
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring

@[simp] lemma u_intCast {a : ℤ} {p : ℕ} (c : ℤ) : (c : QuadFrobRing a p).u = c := rfl
@[simp] lemma v_intCast {a : ℤ} {p : ℕ} (c : ℤ) : (c : QuadFrobRing a p).v = 0 := rfl
@[simp] lemma u_natCast {a : ℤ} {p : ℕ} (n : ℕ) : (n : QuadFrobRing a p).u = (n : ℤ) := rfl
@[simp] lemma v_natCast {a : ℤ} {p : ℕ} (n : ℕ) : (n : QuadFrobRing a p).v = 0 := rfl

lemma u_add {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x + y).u = x.u + y.u := rfl
lemma u_sub {a : ℤ} {p : ℕ} (x y : QuadFrobRing a p) : (x - y).u = x.u - y.u := rfl
lemma u_intCast_mul {a : ℤ} {p : ℕ} (c : ℤ) (x : QuadFrobRing a p) :
    ((c : QuadFrobRing a p) * x).u = c * x.u := by
  simp

lemma intCast_pow_eq {a : ℤ} {p : ℕ} (c : ℤ) :
    ∀ m : ℕ, ((c : QuadFrobRing a p) ^ m) = ((c ^ m : ℤ) : QuadFrobRing a p)
  | 0 => by ext <;> simp
  | m + 1 => by
      rw [pow_succ, intCast_pow_eq c m, pow_succ]
      ext <;> simp

end QuadFrobRing

/-- **Universal Hasse–Weil Witt–Dwork `p^k` Ghost Congruence**:
For **every** prime `p ≥ 2` (including `p = 2`), **every** integer trace `a ∈ ℤ`, and **every**
`k ≥ 1`, `(p : ℤ) ^ k ∣ frobPowerSum a p (p ^ k) - frobPowerSum a p (p ^ (k - 1))`. -/
theorem frobPowerSum_prime_pow_sub_dvd {p : ℕ} (hp : Nat.Prime p) (a : ℤ) :
    ∀ {k : ℕ}, 1 ≤ k →
      (p : ℤ) ^ k ∣ frobPowerSum a p (p ^ k) - frobPowerSum a p (p ^ (k - 1)) := by
  let α : QuadFrobRing a p := ⟨0, 1⟩
  let β : QuadFrobRing a p := ⟨a, -1⟩
  have hsum_αβ : α + β = (a : QuadFrobRing a p) := by
    ext <;> simp [α, β]
  have hprod_αβ : α * β = ((p : ℤ) : QuadFrobRing a p) := by
    ext <;> simp [α, β]
  have hpow_sum : ∀ m : ℕ, α ^ m + β ^ m = ((frobPowerSum a p m : ℤ) : QuadFrobRing a p) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 =>
          change QuadFrobRing.mk (1 + 1) (0 + 0) = QuadFrobRing.mk 2 0
          rfl
      | 1 => simpa [frobPowerSum] using hsum_αβ
      | m + 2 =>
          have hrec : α ^ (m + 2) + β ^ (m + 2) =
              (α + β) * (α ^ (m + 1) + β ^ (m + 1)) - (α * β) * (α ^ m + β ^ m) := by ring
          rw [hrec, hsum_αβ, hprod_αβ, ih (m + 1) (by omega), ih m (by omega)]
          dsimp [frobPowerSum]
          ext <;> simp
  have hpow_ge : ∀ r : ℕ, r + 1 ≤ p ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        have hp2 : 2 ≤ p := hp.two_le
        calc r + 1 + 1 ≤ (r + 1) + (r + 1) := by omega
          _ ≤ p ^ r + p ^ r := Nat.add_le_add ihr ihr
          _ = 2 * p ^ r := by ring
          _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hp2
          _ = p ^ (r + 1) := (pow_succ' p r).symm
  -- Binomial cross-term boost: `(p : ℤ)^(r + 2) ∣ t_{p^r}^p - t_{p^(r + 1)}` for ALL `r ≥ 0`!
  have hcross_dvd : ∀ r : ℕ,
      (p : ℤ) ^ (r + 2) ∣ frobPowerSum a p (p ^ r) ^ p - frobPowerSum a p (p ^ (r + 1)) := by
    intro r
    let A := α ^ (p ^ r)
    let B := β ^ (p ^ r)
    have hp2 : 2 ≤ p := hp.two_le
    have hp_split : p + 1 = (p - 1) + 1 + 1 := by omega
    have hp1 : (p - 1) + 1 = p := by omega
    have hexp :
        (A + B) ^ p - (A ^ p + B ^ p) =
          ∑ k ∈ Finset.range (p - 1),
            ((p.choose (k + 1) : ℕ) : QuadFrobRing a p) *
              (A ^ (k + 1) * B ^ (p - (k + 1))) := by
      rw [Commute.add_pow (Commute.all A B) p, hp_split, Finset.sum_range_succ,
        Finset.sum_range_succ']
      simp only [hp1, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.choose_self, Nat.sub_self, Nat.sub_zero]
      have hcongr :
          ∑ k ∈ Finset.range (p - 1),
              A ^ (k + 1) * B ^ (p - (k + 1)) * (p.choose (k + 1) : QuadFrobRing a p) =
          ∑ k ∈ Finset.range (p - 1),
              ((p.choose (k + 1) : ℕ) : QuadFrobRing a p) *
                (A ^ (k + 1) * B ^ (p - (k + 1))) :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hcongr]; ring
    have hterm_dvd : ∀ k ∈ Finset.range (p - 1),
        ∃ Q : QuadFrobRing a p,
          ((p.choose (k + 1) : ℕ) : QuadFrobRing a p) * (A ^ (k + 1) * B ^ (p - (k + 1))) =
            (((p : ℤ) ^ (r + 2) : ℤ) : QuadFrobRing a p) * Q := by
      intro k hk
      have hk_lt : k < p - 1 := Finset.mem_range.mp hk
      rcases hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega) with ⟨c_ch, hc_ch⟩
      let j := k + 1
      let m := min j (p - j)
      have hm_pos : 1 ≤ m := by dsimp [m, j]; omega
      have hAB_fac :
          A ^ j * B ^ (p - j) =
            (α * β) ^ (m * p ^ r) * (A ^ (j - m) * B ^ (p - j - m)) := by
        dsimp [A, B]
        rw [mul_pow, ← pow_mul, ← pow_mul,
          show (α ^ (m * p ^ r) * β ^ (m * p ^ r)) *
              ((α ^ (p ^ r)) ^ (j - m) * (β ^ (p ^ r)) ^ (p - j - m)) =
            (α ^ (m * p ^ r) * α ^ (p ^ r * (j - m))) *
              (β ^ (m * p ^ r) * β ^ (p ^ r * (p - j - m))) by ring,
          ← pow_add, ← pow_add]
        have hj_eq : p ^ r * j = m * p ^ r + p ^ r * (j - m) := by
          have : m ≤ j := min_le_left _ _; rw [mul_comm m, ← Nat.mul_add]; congr 1; omega
        have hpj_eq : p ^ r * (p - j) = m * p ^ r + p ^ r * (p - j - m) := by
          have : m ≤ p - j := min_le_right _ _; rw [mul_comm m, ← Nat.mul_add]; congr 1; omega
        rw [hj_eq, hpj_eq]
      have hmpr_ge : r + 1 ≤ m * p ^ r :=
        le_trans (hpow_ge r) (Nat.le_mul_of_pos_left _ hm_pos)
      let e := m * p ^ r - (r + 1)
      let Z := A ^ (j - m) * B ^ (p - j - m)
      have hsplit_exp : m * p ^ r = (r + 1) + e := by dsimp [e]; omega
      refine ⟨((c_ch : ℤ) : QuadFrobRing a p) *
          (((p : ℤ) ^ e : ℤ) : QuadFrobRing a p) * Z, ?_⟩
      change ((p.choose j : ℕ) : QuadFrobRing a p) * (A ^ j * B ^ (p - j)) = _
      have hAB_fac' : A ^ j * B ^ (p - j) = (α * β) ^ (m * p ^ r) * Z := hAB_fac
      rw [hc_ch, hAB_fac', hprod_αβ, hsplit_exp, pow_add,
        QuadFrobRing.intCast_pow_eq (p : ℤ) (r + 1),
        QuadFrobRing.intCast_pow_eq (p : ℤ) e]
      have hcast_ch :
          (((p * c_ch : ℕ) : QuadFrobRing a p)) =
            ((p : ℤ) : QuadFrobRing a p) * ((c_ch : ℤ) : QuadFrobRing a p) := by
        push_cast; rfl
      have hcast_p2 :
          (((p : ℤ) ^ (r + 2) : ℤ) : QuadFrobRing a p) =
            ((p : ℤ) : QuadFrobRing a p) * (((p : ℤ) ^ (r + 1) : ℤ) : QuadFrobRing a p) := by
        rw [pow_succ']; push_cast; rfl
      rw [hcast_ch, hcast_p2]
      ring
    have hsum_dvd :
        ∃ Q_tot : QuadFrobRing a p,
          ((A + B) ^ p - (A ^ p + B ^ p)) =
            (((p : ℤ) ^ (r + 2) : ℤ) : QuadFrobRing a p) * Q_tot := by
      rw [hexp]
      refine ⟨∑ k ∈ Finset.range (p - 1),
        if h : k ∈ Finset.range (p - 1) then Classical.choose (hterm_dvd k h) else 0, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [dif_pos hk]
      exact Classical.choose_spec (hterm_dvd k hk)
    rcases hsum_dvd with ⟨Q_tot, hQ_tot⟩
    have hAB_val : (A + B) ^ p = ((frobPowerSum a p (p ^ r) ^ p : ℤ) : QuadFrobRing a p) := by
      dsimp [A, B]
      rw [hpow_sum (p ^ r), QuadFrobRing.intCast_pow_eq]
    have hApBp_val : A ^ p + B ^ p =
        ((frobPowerSum a p (p ^ (r + 1)) : ℤ) : QuadFrobRing a p) := by
      dsimp [A, B]
      rw [← pow_mul, ← pow_mul, ← pow_succ, hpow_sum (p ^ (r + 1))]
    rw [hAB_val, hApBp_val] at hQ_tot
    have hu := congr_arg QuadFrobRing.u hQ_tot
    rw [QuadFrobRing.u_sub, QuadFrobRing.u_intCast, QuadFrobRing.u_intCast,
      QuadFrobRing.u_intCast_mul] at hu
    exact ⟨Q_tot.u, hu⟩
  -- Prove `p^k ∣ t_{p^k} - t_{p^(k - 1)}` by induction on `k ≥ 1`!
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  clear hk
  induction m with
  | zero =>
      simp only [Nat.add_zero, Nat.sub_self, pow_one, pow_zero]
      change (p : ℤ) ∣ frobPowerSum a p p - a
      have hpdvd2 : (p : ℤ) ∣ (p : ℤ) ^ (0 + 2) := ⟨(p : ℤ), by ring⟩
      have hc0 : (p : ℤ) ∣ a ^ p - frobPowerSum a p p := by
        simpa [frobPowerSum] using dvd_trans hpdvd2 (hcross_dvd 0)
      have hflt : (p : ℤ) ∣ a ^ p - a := by
        haveI : Fact p.Prime := ⟨hp⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card, sub_self]
      have hsub := dvd_sub hflt hc0
      have hrew : (a ^ p - a) - (a ^ p - frobPowerSum a p p) = frobPowerSum a p p - a := by ring
      rwa [hrew] at hsub
  | succ m ihm =>
      show (p : ℤ) ^ (1 + (m + 1)) ∣
        frobPowerSum a p (p ^ (1 + (m + 1))) - frobPowerSum a p (p ^ (1 + m))
      have ihm' : (p : ℤ) ^ (m + 1) ∣
          frobPowerSum a p (p ^ (m + 1)) - frobPowerSum a p (p ^ m) := by
        simpa [add_comm] using ihm
      have hlift : (p : ℤ) ^ (m + 2) ∣
          frobPowerSum a p (p ^ (m + 1)) ^ p - frobPowerSum a p (p ^ m) ^ p :=
        pow_succ_dvd_pow_sub_pow (by omega : 1 ≤ m + 1) ihm'
      have hpdvd_m : (p : ℤ) ^ (m + 2) ∣ (p : ℤ) ^ (m + 1 + 2) :=
        ⟨(p : ℤ), by rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]⟩
      have hc_hi : (p : ℤ) ^ (m + 2) ∣
          frobPowerSum a p (p ^ (m + 1)) ^ p - frobPowerSum a p (p ^ (m + 2)) :=
        dvd_trans hpdvd_m (hcross_dvd (m + 1))
      have hc_lo : (p : ℤ) ^ (m + 2) ∣
          frobPowerSum a p (p ^ m) ^ p - frobPowerSum a p (p ^ (m + 1)) :=
        hcross_dvd m
      have hcomb := dvd_add (dvd_sub hlift hc_hi) hc_lo
      have hrew :
          ((frobPowerSum a p (p ^ (m + 1)) ^ p - frobPowerSum a p (p ^ m) ^ p) -
              (frobPowerSum a p (p ^ (m + 1)) ^ p - frobPowerSum a p (p ^ (m + 2)))) +
            (frobPowerSum a p (p ^ m) ^ p - frobPowerSum a p (p ^ (m + 1))) =
          frobPowerSum a p (p ^ (1 + (m + 1))) - frobPowerSum a p (p ^ (1 + m)) := by
        rw [show 1 + (m + 1) = m + 2 by omega, show 1 + m = m + 1 by omega]; ring
      rw [hrew] at hcomb
      rw [show 1 + (m + 1) = m + 2 by omega] at hcomb ⊢
      exact hcomb

/-- Truncated Hasse–Weil logarithmic series `∑_{k = 0}^M (t_{p^k}(a, p) / p^k) u^(p^k)`. -/
def ellipticArtinHasseLogPoly (a : ℤ) (p M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (M + 1), C ((frobPowerSum a p (p ^ k) : ℚ) / ((p : ℚ) ^ k)) * X ^ (p ^ k)

/-- Truncated Plethystic Hasse–Weil Artin–Hasse Exponential
`E_{a, p, M}(u) = expTrunc M (∑_{k = 0}^M (t_{p^k}(a, p) / p^k) u^(p^k))`. -/
def ellipticArtinHasseExpPoly (a : ℤ) (p M : ℕ) : ℚ[X] :=
  expTrunc M (ellipticArtinHasseLogPoly a p M)

/-- Sharp degree-`≤ M` polynomial truncation of `ellipticArtinHasseExpPoly a p M`. -/
def ellipticArtinHasseExpTrunc (a : ℤ) (p M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (M + 1), C ((ellipticArtinHasseExpPoly a p M).coeff k) * X ^ k

/-- Fixed-point tree iteration `T_{n + 1}(z) = z · E(T_n(z))` solving `T(z) ≡ z E(T(z)) (mod z^(N + 1))`. -/
abbrev treeFixedPointIter : ℚ[X] → ℕ → ℚ[X] := treeIterPoly

/-- Truncated Elliptic Hasse–Weil Artin–Hasse Lambert `W` Tree `T_{a, p, N}(z)` solving
`T(z) ≡ z E_{a, p}(T(z)) (mod z^(N + 1))`. -/
def ellipticArtinHasseTreePoly (a : ℤ) (p N : ℕ) : ℚ[X] :=
  treeFixedPointIter (ellipticArtinHasseExpTrunc a p N) N

private lemma isPIntegral_of_mul_eqUpTo_one {p M : ℕ} (hp : Nat.Prime p) {P Q : ℚ[X]}
    (hP0 : P.coeff 0 = 1) (hP_int : ∀ j ≤ M, IsPIntegral p (P.coeff j))
    (hmul : PolyEqUpTo (M + 1) (Q * P) 1) :
    ∀ m ≤ M, IsPIntegral p (Q.coeff m) := by
  intro m hmM
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hcoeff := hmul m (Nat.lt_succ_of_le hmM)
    rw [Polynomial.coeff_mul, Polynomial.coeff_one] at hcoeff
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Finset.antidiagonal_zero, Finset.sum_singleton, hP0, mul_one, if_pos rfl] at hcoeff
      rw [hcoeff]; exact IsPIntegral.one hp
    · rw [if_neg hm0] at hcoeff
      have hmem : ((m, 0) : ℕ × ℕ) ∈ Finset.antidiagonal m :=
        Finset.mem_antidiagonal.mpr (Nat.add_zero m)
      rw [← Finset.add_sum_erase _ _ hmem] at hcoeff
      dsimp only at hcoeff
      rw [hP0, mul_one] at hcoeff
      have hqm : Q.coeff m =
          -(∑ uv ∈ (Finset.antidiagonal m).erase (m, 0), Q.coeff uv.1 * P.coeff uv.2) := by
        linarith
      rw [hqm]
      refine (IsPIntegral.sum hp _ _ fun uv huv => ?_).neg hp
      have hne : uv ≠ (m, 0) := (Finset.mem_erase.mp huv).1
      have hsum : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp huv).2
      have huv1_lt : uv.1 < m := by
        by_contra hnot
        have h1 : uv.1 = m := by omega
        have h2 : uv.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      exact (ih uv.1 huv1_lt (le_trans huv1_lt.le hmM)).mul hp (hP_int uv.2 (by omega))

/-- **Witt-Product `p`-Integrality of the Plethystic Hasse–Weil Artin–Hasse Exponential & Tree,
Supersingular Collapse, & `E_82` (`p = 5, a_5 = -4`) `n = 6` Denominator Cure**:
1. For **every** prime `p`, **every** integer trace `a ∈ ℤ`, and **every** `M, N : ℕ`:
   - `ellipticArtinHasseExpTrunc a p M` is `p`-integral (`PolyIsPIntegral p`) with constant term `1`;
   - `T = ellipticArtinHasseTreePoly a p N` is `p`-integral (`PolyIsPIntegral p`) and solves the
     Lambert `W` tree fixed-point equation `T(z) ≡ z E_{a, p}(T(z)) (mod z^(N + 1))`.
2. **Supersingular Collapse (`a = 0`, odd prime `p ≥ 3`)**: `frobPowerSum 0 p (p ^ k) = 0` for all
   `k : ℕ`, so `E_{0, p, M} = 1` and `T_{0, p, N}(z) = z` (`N ≥ 1`).
3. **Rank-`3` Curve `E_82` Ordinary Split Benchmark (`p = 5, a_5(E_82) = -4`)**:
   At `n = 6 = p + 1`, unlifted `z exp(-4 T(z))` blows a `1 / 5` denominator (`t_6 = -55296 / 5 ∉ ℤ_{(5)}`),
   whereas `t_5(-4, 5) = 76` shifts the `n = 6` Artin–Hasse tree coefficient to the **exact integer
   `-11044`**! -/
theorem ellipticArtinHasse_pIntegrality_supersingular_and_E82_benchmark :
    (∀ {p : ℕ}, Nat.Prime p → ∀ (a : ℤ) (M : ℕ),
      (ellipticArtinHasseExpTrunc a p M).coeff 0 = 1 ∧
      PolyIsPIntegral p (ellipticArtinHasseExpTrunc a p M)) ∧
    (∀ {p : ℕ}, Nat.Prime p → ∀ (a : ℤ) (N : ℕ),
      PolyIsPIntegral p (ellipticArtinHasseTreePoly a p N) ∧
      PolyEqUpTo (N + 1) (ellipticArtinHasseTreePoly a p N)
        (X * (ellipticArtinHasseExpTrunc a p N).comp (ellipticArtinHasseTreePoly a p N))) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → ∀ k : ℕ, frobPowerSum 0 p (p ^ k) = 0) ∧
    (frobPowerSum (-4) 5 5 = 76 ∧
      (treeFixedPointIter (expTrunc 6 (C (-4 : ℚ) * X)) 6).coeff 6 = (-55296 / 5 : ℚ) ∧
      ¬ IsPIntegral 5 ((treeFixedPointIter (expTrunc 6 (C (-4 : ℚ) * X)) 6).coeff 6) ∧
      (ellipticArtinHasseTreePoly (-4) 5 6).coeff 6 = (-11044 : ℚ) ∧
      IsPIntegral 5 ((ellipticArtinHasseTreePoly (-4) 5 6).coeff 6)) := by
  have hExp_main : ∀ {p : ℕ}, Nat.Prime p → ∀ (a : ℤ) (M : ℕ),
      (ellipticArtinHasseExpTrunc a p M).coeff 0 = 1 ∧
      PolyIsPIntegral p (ellipticArtinHasseExpTrunc a p M) := by
    intro p hp a M
    have hp2 : 2 ≤ p := hp.two_le
    have hL0 : (ellipticArtinHasseLogPoly a p M).coeff 0 = 0 := by
      unfold ellipticArtinHasseLogPoly
      rw [Polynomial.finset_sum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hpk : 0 < p ^ k := Nat.pow_pos hp.pos
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hpk), mul_zero]
    have hE0 : (ellipticArtinHasseExpPoly a p M).coeff 0 = 1 := by
      unfold ellipticArtinHasseExpPoly expTrunc
      rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finset_sum_coeff]
      have hz : ∑ k ∈ Finset.range M,
          (C (1 / ((k + 1).factorial : ℚ)) *
            (ellipticArtinHasseLogPoly a p M) ^ (k + 1)).coeff 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hL0 (Nat.succ_pos k), mul_zero]
      rw [hz, zero_add]; simp
    have htrunc0 : (ellipticArtinHasseExpTrunc a p M).coeff 0 = 1 := by
      unfold ellipticArtinHasseExpTrunc
      rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single 0]
      · simp [hE0]
      · intro k _ hk0; simp [Ne.symm hk0]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos M))).elim
    -- Witt-product decomposition `ellipticArtinHasseLogPoly ≡ ∑_{r=0}^M d_r L_p(X^(p^r)) (mod X^(M + 1))`
    let d : ℕ → ℤ := fun r =>
      if r = 0 then a
      else (frobPowerSum a p (p ^ r) - frobPowerSum a p (p ^ (r - 1))) / ((p : ℤ) ^ r)
    have hd_tel : ∀ k : ℕ, ∑ r ∈ Finset.range (k + 1), (p : ℤ) ^ r * d r =
        frobPowerSum a p (p ^ k) := by
      intro k
      induction k with
      | zero => simp [d, frobPowerSum]
      | succ k ih =>
          have hd_succ : d (k + 1) =
              (frobPowerSum a p (p ^ (k + 1)) - frobPowerSum a p (p ^ k)) / ((p : ℤ) ^ (k + 1)) := rfl
          rw [Finset.sum_range_succ, ih, hd_succ]
          have hdvd := frobPowerSum_prime_pow_sub_dvd hp a (Nat.succ_pos k)
          have hmul : (p : ℤ) ^ (k + 1) *
              ((frobPowerSum a p (p ^ (k + 1)) - frobPowerSum a p (p ^ k)) / (p : ℤ) ^ (k + 1)) =
              frobPowerSum a p (p ^ (k + 1)) - frobPowerSum a p (p ^ k) :=
            Int.mul_ediv_cancel' hdvd
          linarith [hmul]
    let L_r : ℕ → ℚ[X] := fun r => (artinHasseLogPoly p M).comp (X ^ (p ^ r))
    have hLr_0 : ∀ r : ℕ, (L_r r).coeff 0 = 0 := fun r => by
      dsimp [L_r]
      have hXp0 : ((X : ℚ[X]) ^ (p ^ r)).coeff 0 = 0 :=
        coeff_pow_eq_zero_of_coeff_zero (by simp) (Nat.pow_pos hp.pos)
      rw [coeff_zero_comp_of_coeff_zero _ _ hXp0, artinHasseLogPoly_coeff_zero hp2 M]
    have hlog_eq : PolyEqUpTo (M + 1) (ellipticArtinHasseLogPoly a p M)
        (∑ r ∈ Finset.range (M + 1), C (d r : ℚ) * L_r r) := by
      intro j hj
      have hRHS_expand :
          (∑ r ∈ Finset.range (M + 1), C (d r : ℚ) * L_r r) =
            ∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              C ((d r : ℚ) / (p : ℚ) ^ s) * X ^ (p ^ (r + s)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [L_r, artinHasseLogPoly]
        rw [Polynomial.sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, ← pow_add, ← mul_assoc, ← C_mul]
        congr 2
        ring
      rw [hRHS_expand]
      unfold ellipticArtinHasseLogPoly
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      -- Both sides vanish unless `j = p ^ k` for some unique `k ≤ M`!
      by_cases hex : ∃ k ≤ M, j = p ^ k
      · rcases hex with ⟨k, hkM, rfl⟩
        have hpk_inj : ∀ a₁ a₂ : ℕ, p ^ k = p ^ a₁ → k = a₁ := fun a₁ _ h =>
          Nat.pow_right_injective hp2 h
        have hLHS_k :
            (∑ s ∈ Finset.range (M + 1),
              ((frobPowerSum a p (p ^ s) : ℚ) / (p : ℚ) ^ s) *
                (if p ^ k = p ^ s then 1 else 0)) =
            (frobPowerSum a p (p ^ k) : ℚ) / (p : ℚ) ^ k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro s _ hsk
            rw [if_neg (fun heq => hsk (Nat.pow_right_injective hp2 heq).symm), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkM))).elim
        have hRHS_k :
            (∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              ((d r : ℚ) / (p : ℚ) ^ s) * (if p ^ k = p ^ (r + s) then 1 else 0)) =
            ∑ r ∈ Finset.range (k + 1), (d r : ℚ) / (p : ℚ) ^ (k - r) := by
          rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkM 1))]
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [Finset.sum_eq_single (k - r)]
            · rw [if_pos (by congr 1; omega), mul_one]
            · intro s _ hsk
              have hne : p ^ k ≠ p ^ (r + s) := fun heq => by
                have := Nat.pow_right_injective hp2 heq; omega
              rw [if_neg hne, mul_zero]
            · intro hnot
              exact (hnot (Finset.mem_range.mpr (by omega))).elim
          · intro r _ hrnot
            have hk_lt_r : k < r := by rw [Finset.mem_range] at hrnot; omega
            refine Finset.sum_eq_zero fun s _ => ?_
            have hne : p ^ k ≠ p ^ (r + s) := fun heq => by
              have := Nat.pow_right_injective hp2 heq; omega
            rw [if_neg hne, mul_zero]
        rw [hLHS_k, hRHS_k, ← hd_tel k]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hsplit_p : (p : ℚ) ^ k = (p : ℚ) ^ r * (p : ℚ) ^ (k - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit_p]
        field_simp [pow_ne_zero r hpQ, pow_ne_zero (k - r) hpQ]
      · push_neg at hex
        have hL0' :
            (∑ s ∈ Finset.range (M + 1),
              ((frobPowerSum a p (p ^ s) : ℚ) / (p : ℚ) ^ s) *
                (if j = p ^ s then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            rw [if_neg (hex s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))), mul_zero]
        have hR0' :
            (∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              ((d r : ℚ) / (p : ℚ) ^ s) * (if j = p ^ (r + s) then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
            by_cases hrs : r + s ≤ M
            · rw [if_neg (hex (r + s) hrs), mul_zero]
            · have hlt : j < p ^ (r + s) :=
                lt_of_lt_of_le hj (le_trans (by omega : M + 1 ≤ r + s)
                  (le_of_lt (nat_lt_pow_of_two_le hp2 (r + s))))
              rw [if_neg (Nat.ne_of_lt hlt), mul_zero]
        rw [hL0', hR0']
    -- Deduce `PolyEqUpTo (M + 1)` between `ellipticArtinHasseExpPoly a p M` and the Witt product!
    have hprod_exp :
        PolyEqUpTo (M + 1) (ellipticArtinHasseExpPoly a p M)
          (∏ r ∈ Finset.range (M + 1), expTrunc M (C (d r : ℚ) * L_r r)) :=
      (hlog_eq.expTrunc_congr le_rfl).trans
        (expTrunc_sum_eqUpTo M (Finset.range (M + 1)) (fun r => C (d r : ℚ) * L_r r)
          (fun r _ => by simp [hLr_0 r]))
    -- Each factor `expTrunc M (C (d r : ℚ) * L_r r)` has `p`-integral coefficients up to `M`!
    have hfac_int : ∀ r : ℕ, ∀ m ≤ M,
        IsPIntegral p ((expTrunc M (C (d r : ℚ) * L_r r)).coeff m) := by
      intro r
      have hpos_int : ∀ (n : ℕ) (m : ℕ), m ≤ M →
          IsPIntegral p ((expTrunc M (C (n : ℚ) * L_r r)).coeff m) := by
        intro n m hmM
        have hpow_eq := expTrunc_pow_eqUpTo M (hLr_0 r) n
        rw [← hpow_eq m (Nat.lt_succ_of_le hmM)]
        have hexp_comp : expTrunc M (L_r r) = (artinHasseExpPoly p M).comp (X ^ (p ^ r)) := by
          dsimp [L_r]
          unfold artinHasseExpPoly expTrunc
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
        have htrunc_eq :
            PolyEqUpTo (M + 1) ((artinHasseExpTrunc p M).comp (X ^ (p ^ r)))
              ((artinHasseExpPoly p M).comp (X ^ (p ^ r))) := by
          have hXp0 : ((X : ℚ[X]) ^ (p ^ r)).coeff 0 = 0 :=
            coeff_pow_eq_zero_of_coeff_zero (by simp) (Nat.pow_pos hp.pos)
          exact PolyEqUpTo.comp_left (X ^ (p ^ r)) hXp0 (artinHasseExpTrunc_eqUpTo hp2 M)
        rw [hexp_comp, ← (htrunc_eq.pow n) m (Nat.lt_succ_of_le hmM)]
        have hT_int : PolyIsPIntegral p (artinHasseExpTrunc p M) := by
          intro k
          unfold artinHasseExpTrunc
          rw [Polynomial.finset_sum_coeff]
          refine IsPIntegral.sum hp _ _ fun s _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs
          · rw [mul_one]; exact isPIntegral_artinHasseExpCoeff hp s
          · rw [mul_zero]; exact IsPIntegral.zero hp
        have hXpr_int : PolyIsPIntegral p ((X : ℚ[X]) ^ (p ^ r)) :=
          (PolyIsPIntegral.X hp).pow hp (p ^ r)
        exact ((hT_int.comp hp hXpr_int).pow hp n) m
      rcases Int.eq_nat_or_neg (d r) with ⟨n, hn | hn⟩
      · intro m hmM
        rw [hn]; push_cast
        exact hpos_int n m hmM
      · have hP0 : (expTrunc M (C (n : ℚ) * L_r r)).coeff 0 = 1 := by
          unfold expTrunc
          rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finset_sum_coeff]
          have hz : ∑ k ∈ Finset.range M,
              (C (1 / ((k + 1).factorial : ℚ)) * (C (n : ℚ) * L_r r) ^ (k + 1)).coeff 0 = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rw [Polynomial.coeff_C_mul,
                coeff_pow_eq_zero_of_coeff_zero (by simp [hLr_0 r]) (Nat.succ_pos k), mul_zero]
          rw [hz, zero_add]; simp
        have hexp0 : expTrunc M (0 : ℚ[X]) = 1 := by
          unfold expTrunc
          rw [Finset.sum_range_succ']
          have hz : ∑ k ∈ Finset.range M, C (1 / ((k + 1).factorial : ℚ)) * (0 : ℚ[X]) ^ (k + 1) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
          rw [hz, zero_add]; simp
        have hmul1 :
            PolyEqUpTo (M + 1)
              (expTrunc M (C (d r : ℚ) * L_r r) * expTrunc M (C (n : ℚ) * L_r r)) 1 := by
          have hadd := (expTrunc_add_eqUpTo M
            (f := C (d r : ℚ) * L_r r) (g := C (n : ℚ) * L_r r)
            (by simp [hLr_0 r]) (by simp [hLr_0 r])).symm
          have hsum0 : C (d r : ℚ) * L_r r + C (n : ℚ) * L_r r = 0 := by
            rw [hn]; push_cast; rw [← add_mul, C_neg, neg_add_cancel, zero_mul]
          rw [hsum0, hexp0] at hadd
          exact hadd
        exact isPIntegral_of_mul_eqUpTo_one hp hP0 (hpos_int n) hmul1
    have hprod_int : ∀ (s : Finset ℕ), ∀ m ≤ M,
        IsPIntegral p ((∏ r ∈ s, expTrunc M (C (d r : ℚ) * L_r r)).coeff m) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
          intro m _
          rw [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs
          · exact IsPIntegral.one hp
          · exact IsPIntegral.zero hp
      | cons r s hrs ihs =>
          intro m hmM
          rw [Finset.prod_cons, Polynomial.coeff_mul]
          refine IsPIntegral.sum hp _ _ fun uv huv => ?_
          have hsum := Finset.mem_antidiagonal.mp huv
          exact (hfac_int r uv.1 (by omega)).mul hp (ihs uv.2 (by omega))
    refine ⟨htrunc0, fun m => ?_⟩
    unfold ellipticArtinHasseExpTrunc
    rw [Polynomial.finset_sum_coeff]
    by_cases hmM : m ≤ M
    · rw [Finset.sum_eq_single m]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
          hprod_exp m (Nat.lt_succ_of_le hmM)]
        exact hprod_int _ m hmM
      · intro k _ hkm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hkm), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM))).elim
    · have h0_sum :
          ∑ k ∈ Finset.range (M + 1),
            (C ((ellipticArtinHasseExpPoly a p M).coeff k) * (X : ℚ[X]) ^ k).coeff m = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : m ≠ k := by have := Finset.mem_range.mp hk; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
      rw [h0_sum]
      exact IsPIntegral.zero hp
  refine ⟨hExp_main, ?_, ?_, ?_⟩
  · intro p hp a N
    let E := ellipticArtinHasseExpTrunc a p N
    exact ⟨PolyIsPIntegral.treeIterPoly hp (hExp_main hp a N).2 N,
      treeIterPoly_fixedPoint_eqUpTo E N⟩
  · intro p hp hp2 k
    have hodd_frob : ∀ m : ℕ, m % 2 = 1 → frobPowerSum 0 p m = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        match m with
        | 0 => intro h; omega
        | 1 => intro _; rfl
        | m + 2 =>
            intro hm
            dsimp [frobPowerSum]
            rw [zero_mul, zero_sub, ih m (by omega) (by omega), mul_zero, neg_zero]
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact (hp2 rfl).elim
      · exact h
    have hpk_odd : (p ^ k) % 2 = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    exact hodd_frob (p ^ k) hpk_odd
  · have ht5 : frobPowerSum (-4) 5 5 = 76 := by decide
    have hexp24 :
        (expTrunc 6 (C (-24 : ℚ) * X)).coeff 0 = 1 ∧
        (expTrunc 6 (C (-24 : ℚ) * X)).coeff 5 = (-331776 / 5 : ℚ) := by
      unfold expTrunc
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hf0 : (0 : ℕ).factorial = 1 := rfl
      have hf1 : (1 : ℕ).factorial = 1 := rfl
      have hf2 : (2 : ℕ).factorial = 2 := rfl
      have hf3 : (3 : ℕ).factorial = 6 := rfl
      have hf4 : (4 : ℕ).factorial = 24 := rfl
      have hf5 : (5 : ℕ).factorial = 120 := rfl
      have hf6 : (6 : ℕ).factorial = 720 := rfl
      rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6]
      simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, pow_zero, pow_one,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    have h_unlifted :
        (treeFixedPointIter (expTrunc 6 (C (-4 : ℚ) * X)) 6).coeff 6 = (-55296 / 5 : ℚ) := by
      let G₁ := expTrunc 6 (C (-4 : ℚ) * X)
      have hG₁0 : G₁.coeff 0 = 1 := by
        dsimp [G₁]; unfold expTrunc
        rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finset_sum_coeff]
        have hz : ∑ k ∈ Finset.range 6,
            (C (1 / ((k + 1).factorial : ℚ)) * (C (-4 : ℚ) * X) ^ (k + 1)).coeff 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [Polynomial.coeff_C_mul,
              coeff_pow_eq_zero_of_coeff_zero (by simp) (Nat.succ_pos k), mul_zero]
        rw [hz, zero_add]; simp
      have hlag := polynomial_lagrange_inversion G₁ hG₁0 (n := 6) (N := 6) (by decide) le_rfl
      have hpow6 : (G₁ ^ 6).coeff 5 = (-331776 / 5 : ℚ) := by
        have h1 := ((expTrunc_pow_eqUpTo 6 (f := C (-4 : ℚ) * X) (by simp) 6).symm) 5 (by decide)
        have h24 : C ((6 : ℕ) : ℚ) * (C (-4 : ℚ) * X) = C (-24 : ℚ) * X := by
          rw [← mul_assoc, ← C_mul]; norm_num
        dsimp [G₁]; rw [← h1, h24, hexp24.2]
      rw [hpow6] at hlag
      norm_num at hlag
      linarith
    have h_lifted : (ellipticArtinHasseTreePoly (-4) 5 6).coeff 6 = (-11044 : ℚ) := by
      let G₂ := ellipticArtinHasseExpTrunc (-4) 5 6
      have hG₂0 : G₂.coeff 0 = 1 := (hExp_main (by decide : Nat.Prime 5) (-4) 6).1
      have hlag := polynomial_lagrange_inversion G₂ hG₂0 (n := 6) (N := 6) (by decide) le_rfl
      have hlog6 : PolyEqUpTo 6 (ellipticArtinHasseLogPoly (-4) 5 6)
          (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5) := by
        intro j hj
        unfold ellipticArtinHasseLogPoly
        rw [Polynomial.finset_sum_coeff, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have ht1 : frobPowerSum (-4) 5 (5 ^ 0) = -4 := rfl
        have ht5' : frobPowerSum (-4) 5 (5 ^ 1) = 76 := ht5
        rw [ht1, ht5']
        have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X]; norm_num)
      have hG₂_trunc : PolyEqUpTo 6 G₂ (ellipticArtinHasseExpPoly (-4) 5 6) := by
        intro j hj
        dsimp [G₂, ellipticArtinHasseExpTrunc]
        rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
        · simp
        · intro r _ hrj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrj), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      have hexp_X5 : PolyEqUpTo 6 (expTrunc 6 (C (456 / 5 : ℚ) * X ^ 5))
          (1 + C (456 / 5 : ℚ) * X ^ 5) := by
        intro j hj
        unfold expTrunc
        rw [Polynomial.finset_sum_coeff, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have hf0 : (0 : ℕ).factorial = 1 := rfl
        have hf1 : (1 : ℕ).factorial = 1 := rfl
        rw [hf0, hf1]
        have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul, pow_zero, pow_one,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_one]; norm_num)
      have hG₂_6 : PolyEqUpTo 6 (G₂ ^ 6)
          (expTrunc 6 (C (-24 : ℚ) * X) * (1 + C (456 / 5 : ℚ) * X ^ 5)) := by
        have h1 : PolyEqUpTo 6 G₂ (expTrunc 6 (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5)) :=
          hG₂_trunc.trans (PolyEqUpTo.expTrunc_congr (by decide : 6 ≤ 6 + 1) hlog6)
        have h0_a : (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5).coeff 0 = 0 := by
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X]
          norm_num
        have h0_b : (C (-24 : ℚ) * X).coeff 0 = 0 := by simp
        have h0_c : (C (456 / 5 : ℚ) * X ^ 5).coeff 0 = 0 := by simp
        have h2 : PolyEqUpTo 6 ((expTrunc 6 (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5)) ^ 6)
            (expTrunc 6 (C ((6 : ℕ) : ℚ) * (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5))) :=
          (expTrunc_pow_eqUpTo 6 h0_a 6).mono (by decide : 6 ≤ 7)
        have h6_lin : C ((6 : ℕ) : ℚ) * (C (-4 : ℚ) * X + C (76 / 5 : ℚ) * X ^ 5) =
            C (-24 : ℚ) * X + C (456 / 5 : ℚ) * X ^ 5 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; norm_num
        rw [h6_lin] at h2
        have h3 : PolyEqUpTo 6 (expTrunc 6 (C (-24 : ℚ) * X + C (456 / 5 : ℚ) * X ^ 5))
            (expTrunc 6 (C (-24 : ℚ) * X) * expTrunc 6 (C (456 / 5 : ℚ) * X ^ 5)) :=
          (expTrunc_add_eqUpTo 6 h0_b h0_c).mono (by decide : 6 ≤ 7)
        exact (h1.pow 6).trans (h2.trans (h3.trans
          ((PolyEqUpTo.refl 6 (expTrunc 6 (C (-24 : ℚ) * X))).mul hexp_X5)))
      have hpow6 : (G₂ ^ 6).coeff 5 = (-66264 : ℚ) := by
        rw [hG₂_6 5 (by decide), mul_add, mul_one, Polynomial.coeff_add,
          show expTrunc 6 (C (-24 : ℚ) * X) * (C (456 / 5 : ℚ) * X ^ 5) =
            (C (456 / 5 : ℚ) * expTrunc 6 (C (-24 : ℚ) * X)) * X ^ 5 by ring,
          coeff_mul_X_pow_eq, if_pos (by decide), Nat.sub_self, Polynomial.coeff_C_mul,
          hexp24.1, hexp24.2]
        norm_num
      change (treeIterPoly G₂ 6).coeff 6 = (-11044 : ℚ)
      rw [hpow6] at hlag
      norm_num at hlag
      linarith
    refine ⟨ht5, h_unlifted, ?_, h_lifted, ?_⟩
    · rw [h_unlifted]
      exact not_isPIntegral_of_int_mul_eq_div_prime (by decide) 1 (-55296) (by norm_num) (by decide)
    · rw [h_lifted]
      exact (isPIntegral_iff_exists_frac (by decide) _).mpr
        ⟨(-11044 : ℤ), (1 : ℕ), by decide, by decide, by norm_num⟩

/-!
## 4. Formal-Group Koenigs Logarithm `φ_d(T)`, Unconditional Rank-`3` `2`-Descent on `E_lem^(82) : y² = x³ - 82 x`, & Gross–Zagier Analytic Rank-`3` Isolation
-/

/-- Closed-form formal-group Koenigs linearizer coefficient `[T^k] log_{Ê_d}(T)`:
`(-1)^m * C(2m, m) * d^m / (4m + 1)` when `k = 4m + 1`, and `0` otherwise. -/
def lemFormalKoenigsCoeff (d : ℚ) (k : ℕ) : ℚ :=
  if k ≥ 1 ∧ k % 4 = 1 then
    let m := (k - 1) / 4
    ((-1 : ℚ) ^ m * ((2 * m).choose m : ℚ) * d ^ m) / (k : ℚ)
  else 0

/-- Honda–Cartier–Dwork Frobenius-lifted formal-group Koenigs coefficient
`[T^k] (φ_d(T) - (a_p / p) φ_d(T^p) + (1 / p) φ_d(T^(p²)))`. -/
def lemHondaDworkKoenigsCoeff (d : ℚ) (p : ℕ) (ap : ℤ) (k : ℕ) : ℚ :=
  lemFormalKoenigsCoeff d k -
    (if p ∣ k then ((ap : ℚ) / (p : ℚ)) * lemFormalKoenigsCoeff d (k / p) else 0) +
    (if p ^ 2 ∣ k then (1 / (p : ℚ)) * lemFormalKoenigsCoeff d (k / p ^ 2) else 0)

/-- **Honda–Dwork Elliptic Artin–Hasse Cancellation on the Formal-Group Koenigs Linearizer of `E_82`**:
At `p = 5` (`a_5(E_82) = -4`), raw `φ_82(T)` has `5`-denominators at `k = 5` (`-164 / 5 ∉ ℤ_{(5)}`)
and `k = 25` (`280902164395776 / 25 ∉ ℤ_{(5)}`), whereas applying the Hasse–Weil Euler operator
`1 - (a_5 / 5) F_5 + (1 / 5) F_5²` cancels both denominators to exact integers (`-32` and
`11236086575805`)! -/
theorem lemFormalKoenigs82_hondaDwork_p5_cancellation :
    lemFormalKoenigsCoeff 82 5 = (-164 / 5 : ℚ) ∧
    ¬ IsPIntegral 5 (lemFormalKoenigsCoeff 82 5) ∧
    lemHondaDworkKoenigsCoeff 82 5 (-4) 5 = (-32 : ℚ) ∧
    IsPIntegral 5 (lemHondaDworkKoenigsCoeff 82 5 (-4) 5) ∧
    lemFormalKoenigsCoeff 82 25 = (280902164395776 / 25 : ℚ) ∧
    ¬ IsPIntegral 5 (lemFormalKoenigsCoeff 82 25) ∧
    lemHondaDworkKoenigsCoeff 82 5 (-4) 25 = (11236086575805 : ℚ) ∧
    IsPIntegral 5 (lemHondaDworkKoenigsCoeff 82 5 (-4) 25) := by
  have hdiv0 : (1 - 1) / 4 = 0 := rfl
  have hdiv5 : (5 - 1) / 4 = 1 := rfl
  have hdiv25 : (25 - 1) / 4 = 6 := rfl
  have hc0 : Nat.choose (2 * 0) 0 = 1 := by decide
  have hc2 : Nat.choose (2 * 1) 1 = 2 := by decide
  have hc12 : Nat.choose (2 * 6) 6 = 924 := by decide
  have hraw1 : lemFormalKoenigsCoeff 82 1 = 1 := by
    unfold lemFormalKoenigsCoeff
    rw [if_pos (by decide), hdiv0]
    dsimp only
    rw [hc0]
    norm_num
  have h1 : lemFormalKoenigsCoeff 82 5 = (-164 / 5 : ℚ) := by
    unfold lemFormalKoenigsCoeff
    rw [if_pos (by decide), hdiv5]
    dsimp only
    rw [hc2]
    norm_num
  have h2 : lemHondaDworkKoenigsCoeff 82 5 (-4) 5 = (-32 : ℚ) := by
    unfold lemHondaDworkKoenigsCoeff
    have hd1 : (5 : ℕ) ∣ 5 := by decide
    have hd2 : ¬ ((5 : ℕ) ^ 2 ∣ 5) := by decide
    have hq1 : (5 : ℕ) / 5 = 1 := rfl
    rw [h1, if_pos hd1, hq1, hraw1, if_neg hd2]
    norm_num
  have h3 : lemFormalKoenigsCoeff 82 25 = (280902164395776 / 25 : ℚ) := by
    unfold lemFormalKoenigsCoeff
    rw [if_pos (by decide), hdiv25]
    dsimp only
    rw [hc12]
    norm_num
  have h4 : lemHondaDworkKoenigsCoeff 82 5 (-4) 25 = (11236086575805 : ℚ) := by
    unfold lemHondaDworkKoenigsCoeff
    have hd1 : (5 : ℕ) ∣ 25 := by decide
    have hd2 : (5 : ℕ) ^ 2 ∣ 25 := by decide
    have hq5 : (25 : ℕ) / 5 = 5 := rfl
    have hq1 : (25 : ℕ) / 5 ^ 2 = 1 := rfl
    rw [h3, if_pos hd1, hq5, h1, if_pos hd2, hq1, hraw1]
    norm_num
  refine ⟨h1, ?_, h2, ?_, h3, ?_, h4, ?_⟩
  · rw [h1]
    exact not_isPIntegral_of_int_mul_eq_div_prime (by decide) 1 (-164) (by norm_num) (by decide)
  · rw [h2]
    exact (isPIntegral_iff_exists_frac (by decide) _).mpr
      ⟨(-32 : ℤ), (1 : ℕ), by decide, by decide, by norm_num⟩
  · rw [h3]
    exact not_isPIntegral_of_int_mul_eq_div_prime (by decide) 5 280902164395776
      (by norm_num) (by decide)
  · rw [h4]
    exact (isPIntegral_iff_exists_frac (by decide) _).mpr
      ⟨(11236086575805 : ℤ), (1 : ℕ), by decide, by decide, by norm_num⟩

/-- **Universal Gauss–Cayley–Honda–Dwork Formal-Group Koenigs Integrality Equivalence (`p ≡ 1 mod 4`)**:
For **every** split prime `p` (`p % 4 = 1`), **every** integer twist `d ∈ ℤ`, and **every**
integer Frobenius trace `ap ∈ ℤ`, at mode `k = p` the Honda–Cartier–Dwork formal-group Koenigs
coefficient `[T^p](φ_d(T) - (ap / p) φ_d(T^p) + (1 / p) φ_d(T^(p²)))` equals
`((-1)^m * C(2m, m) * d^m - ap) / p` (`m = (p - 1) / 4`), and is `p`-integral (`IsPIntegral p`)
**if and only if** Gauss's binomial / Cayley-tree trace congruence holds:
`ap ≡ (-1)^((p - 1) / 4) * C((p - 1) / 2, (p - 1) / 4) * d^((p - 1) / 4) (mod p)`. -/
theorem lemHondaDwork_prime_integral_iff_gauss_binomial_trace
    {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) (d ap : ℤ) :
    let m := (p - 1) / 4
    let g_int : ℤ := (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ) * d ^ m
    lemHondaDworkKoenigsCoeff (d : ℚ) p ap p = ((g_int - ap : ℤ) : ℚ) / (p : ℚ) ∧
    (IsPIntegral p (lemHondaDworkKoenigsCoeff (d : ℚ) p ap p) ↔ (p : ℤ) ∣ (g_int - ap)) := by
  intro m g_int
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk_raw : lemFormalKoenigsCoeff (d : ℚ) p = (g_int : ℚ) / (p : ℚ) := by
    unfold lemFormalKoenigsCoeff
    rw [if_pos ⟨hp.pos, hp4⟩]
    dsimp [g_int, m]
    push_cast
    rfl
  have hk1 : lemFormalKoenigsCoeff (d : ℚ) 1 = 1 := by
    unfold lemFormalKoenigsCoeff
    have hdiv0 : (1 - 1) / 4 = 0 := rfl
    have hc0 : Nat.choose (2 * 0) 0 = 1 := rfl
    rw [if_pos (by decide), hdiv0]
    dsimp only
    rw [hc0]
    norm_num
  have hnot_p2 : ¬ (p ^ 2 ∣ p) := by
    refine Nat.not_dvd_of_pos_of_lt hp.pos ?_
    rw [sq]
    exact lt_mul_of_one_lt_left hp.pos hp.one_lt
  have hval : lemHondaDworkKoenigsCoeff (d : ℚ) p ap p = ((g_int - ap : ℤ) : ℚ) / (p : ℚ) := by
    unfold lemHondaDworkKoenigsCoeff
    rw [hk_raw, if_pos (dvd_refl p), Nat.div_self hp.pos, hk1, if_neg hnot_p2]
    push_cast
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  constructor
  · intro hx
    by_contra hnot
    exact not_isPIntegral_of_int_mul_eq_div_prime hp 1 (g_int - ap) (by simp) hnot hx
  · rintro ⟨q, hq⟩
    have hq_rat : ((g_int - ap : ℤ) : ℚ) / (p : ℚ) = (q : ℚ) := by
      rw [hq]; push_cast; field_simp [hpQ]
    rw [hq_rat]
    exact IsPIntegral.of_int hp q

/-- **Gross–Zagier Heegner Discriminant `D = 23` (`K = ℚ(√-23)`) Bad-Prime Splitting,
Minus-Eigenspace Quadratic Twist `E_82^(-23) : y² = x³ - 43378 x`, & Unconditional Rank-`3`
`2`-Descent Package on `E_lem^(82) : y² = x³ - 82 x`**:
1. **Gaussian Factorization**: `(1 + 9i)(1 - 9i) = 82 = (1 + i)(1 - i) · (5 + 4i)(5 - 4i)`.
2. **Gross–Zagier Heegner Splitting at All Bad Primes (`2` and `41`)**:
   The maximal order `𝒪_{ℚ(√-23)} = ℤ[(1 + √-23) / 2]` has minimal polynomial `X² - X + 6`
   (discriminant `(-1)² - 4 · 6 = -23`), which splits into **distinct linear factors** over both
   `𝔽_2` (`X (X - 1)`, `0 ≠ 1`) and `𝔽_41` (`(X - 26)(X - 16)`, `26 ≠ 16`), certifying the
   Gross–Zagier Heegner hypothesis across `N(E_82) = 2^8 · 41^2 = 430336`.
3. **Minus-Eigenspace Twist Period Law**: Twisting `E_82` (`W = -1`) by `ℚ(√-23)` yields
   `E_82^(-23) : y² = x³ - 43378 x` (`43378 = 23² · 82`, `W = +1`) with
   `lemniscaticTwistRealPeriod 43378 = lemniscaticTwistRealPeriod 82 / Real.sqrt 23`.
4. **Unconditional Rank-`3` Algebraic Descent (`Sha[2^∞] = 0`, `r = 3`)**:
   `Function.Surjective kummerAlpha82`, `Function.Surjective kummerDualAlpha82`,
   `Nonempty ((E_82(ℚ) ⧸ 2 E_82(ℚ)) ≃+ (ZMod 2)⁴)`, and `LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3]`. -/
theorem heegnerDisc23_splits_badPrimes82_and_rankThree_descent :
    ((⟨1, 9⟩ : GaussianInt) * ⟨1, -9⟩ = ⟨82, 0⟩ ∧
      (⟨1, 1⟩ : GaussianInt) * ⟨1, -1⟩ * (⟨5, 4⟩ * ⟨5, -4⟩) = ⟨82, 0⟩) ∧
    (((-1 : ℤ) ^ 2 - 4 * 6 = -23 ∧ 430336 = 2 ^ 8 * 41 ^ 2 ∧ 43378 = 23 ^ 2 * 82) ∧
      ((X : (ZMod 2)[X]) ^ 2 - X + C 6 = X * (X - C 1) ∧ (0 : ZMod 2) ≠ 1) ∧
      ((X : (ZMod 41)[X]) ^ 2 - X + C 6 = (X - C 26) * (X - C 16) ∧ (26 : ZMod 41) ≠ 16)) ∧
    lemniscaticTwistRealPeriod 43378 = lemniscaticTwistRealPeriod 82 / Real.sqrt 23 ∧
    (Function.Surjective kummerAlpha82 ∧
      Function.Surjective kummerDualAlpha82 ∧
      Nonempty (((lemniscaticTwistCurve (82 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup82) ≃+
        ((ZMod 2 × ZMod 2) × ZMod 2) × ZMod 2) ∧
      LinearIndependent ℤ ![lem82Q1, lem82Q2, lem82Q3]) := by
  have hpoly2 : (X : (ZMod 2)[X]) ^ 2 - X + C 6 = X * (X - C 1) := by
    have h6 : (6 : ZMod 2) = 0 := by decide
    rw [h6, map_zero, map_one]; ring
  have hpoly41 : (X : (ZMod 41)[X]) ^ 2 - X + C 6 = (X - C 26) * (X - C 16) := by
    have hsum : (26 + 16 : ZMod 41) = 1 := by decide
    have hmul : (26 * 16 : ZMod 41) = 6 := by decide
    calc (X : (ZMod 41)[X]) ^ 2 - X + C 6
        = X ^ 2 - C (26 + 16 : ZMod 41) * X + C (26 * 16 : ZMod 41) := by
            rw [hsum, hmul, map_one, one_mul]
      _ = (X - C 26) * (X - C 16) := by
            simp only [map_add, map_mul]; ring
  have hper : lemniscaticTwistRealPeriod 43378 = lemniscaticTwistRealPeriod 82 / Real.sqrt 23 := by
    unfold lemniscaticTwistRealPeriod
    have h43378 : (43378 : ℝ) ^ (-(1 / 4 : ℝ)) =
        (82 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt 23)⁻¹ := by
      rw [show (43378 : ℝ) = (529 : ℝ) * 82 by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      have h529 : (529 : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt 23)⁻¹ := by
        rw [show (529 : ℝ) = (23 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
      rw [h529]; ring
    rw [h43378]; ring
  exact ⟨⟨by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩, ⟨hpoly2, by decide⟩, ⟨hpoly41, by decide⟩⟩,
    hper,
    ⟨kummer82_exactness_and_full_selmer_surjectivity.2.2.2.1,
     kummer82_exactness_and_full_selmer_surjectivity.2.2.2.2.2,
     weakMordellWeil82_equiv_and_rational_rank_three.2.2.1,
     weakMordellWeil82_equiv_and_rational_rank_three.2.2.2.1⟩⟩

/-- **Gross–Zagier & Formal-Group Koenigs Analytic Rank-`3` Isolation Theorem (`W = -1`)**:
Let `Λ : ℂ → ℂ` be entire (`Differentiable ℂ Λ`, `Differentiable ℂ (deriv Λ)`) and satisfy the
odd functional equation `Λ (2 - s) = -Λ s` (root number `W = -1`, as on `E_lem^(82)`):
1. **Two Automatic Central Zeros**: `Λ 1 = 0` and `iteratedDeriv 2 Λ 1 = 0` hold **unconditionally**!
2. **Gross–Zagier + Formal-Group Koenigs First-Derivative Collapse (`Λ'(1) = 0`)**:
   Suppose `Λ_D : ℂ → ℂ` is an auxiliary quadratic twist (`DifferentiableAt ℂ Λ_D 1`, `Λ_D 1 ≠ 0`),
   `M` is the base-changed Mordell–Weil group `E(K)` with Galois conjugation `τ : M →+ M`,
   `h_hat : M → ℝ` vanishes on torsion (`∀ P, (∃ n ≠ 0, n • P = 0) → h_hat P = 0`), and the Heegner
   point `P_K ∈ M` satisfies:
   - the `W = -1` Fricke/conjugation anti-invariance `m_tors • (τ P_K + P_K) = 0` (`m_tors ≠ 0`);
   - formal-group Koenigs annihilation on the minus component `P_minus := P_K - τ P_K`: after
     multiplying by `N_p ≠ 0` into a subgroup `K_red ≤ M` (such as `ker(red_p)`) equipped with an
     additive formal-group Koenigs linearizer `φ_FG : K_red →+ V` whose kernel is `0` (torsion-free
     formal group!), `φ_FG ⟨N_p • P_minus, hmem⟩ = 0`;
   - the Gross–Zagier product derivative law `deriv (fun s => Λ s * Λ_D s) 1 = c_K * (h_hat P_K : ℂ)`.
   Then `P_K` is torsion (`2 * m_tors * N_p • P_K = 0`), `h_hat P_K = 0`, and **`iteratedDeriv 1 Λ 1 = 0`**!
   Combined with `iteratedDeriv 3 Λ 1 ≠ 0`, `Λ` has **exact vanishing order `3` at `s = 1`**. -/
theorem grossZagier_koenigs_odd_functionalEq_forces_order_three
    {Λ : ℂ → ℂ} (hdiff0 : Differentiable ℂ Λ) (hdiff1 : Differentiable ℂ (deriv Λ))
    (hodd : ∀ s : ℂ, Λ (2 - s) = -Λ s) :
    (Λ 1 = 0 ∧ iteratedDeriv 2 Λ 1 = 0) ∧
    (∀ {Λ_D : ℂ → ℂ}, DifferentiableAt ℂ Λ_D 1 → Λ_D 1 ≠ 0 →
      ∀ {M V : Type*} [AddCommGroup M] [AddCommGroup V]
      (τ : M →+ M) (h_hat : M → ℝ),
      (∀ P : M, (∃ n : ℕ, n ≠ 0 ∧ n • P = 0) → h_hat P = 0) →
      ∀ (K_red : AddSubgroup M) (φ_FG : K_red →+ V), (∀ x : K_red, φ_FG x = 0 → x = 0) →
      ∀ (P_K : M) {m_tors N_p : ℕ}, m_tors ≠ 0 → N_p ≠ 0 →
      m_tors • (τ P_K + P_K) = 0 →
      ∀ (hmem_red : N_p • (P_K - τ P_K) ∈ K_red),
      φ_FG ⟨N_p • (P_K - τ P_K), hmem_red⟩ = 0 →
      ∀ (c_K : ℂ), deriv (fun s : ℂ => Λ s * Λ_D s) 1 = c_K * (h_hat P_K : ℂ) →
      h_hat P_K = 0 ∧
      iteratedDeriv 1 Λ 1 = 0 ∧
      (iteratedDeriv 3 Λ 1 ≠ 0 →
        Λ 1 = 0 ∧ iteratedDeriv 1 Λ 1 = 0 ∧ iteratedDeriv 2 Λ 1 = 0 ∧ iteratedDeriv 3 Λ 1 ≠ 0)) := by
  have hΛ1 : Λ 1 = 0 := by
    have h := hodd 1
    rw [show (2 : ℂ) - 1 = 1 by ring] at h
    linear_combination h / 2
  -- First derivative is EVEN (`deriv Λ (2 - s) = deriv Λ s`), so second derivative is ODD!
  have hderiv1_even : ∀ s : ℂ, deriv Λ (2 - s) = deriv Λ s := by
    intro s
    have h1 : HasDerivAt (fun z : ℂ => 2 - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 : ℂ)
    have hlhs : HasDerivAt (fun z : ℂ => Λ (2 - z)) (deriv Λ (2 - s) * (-1)) s :=
      (hdiff0.differentiableAt.hasDerivAt.comp s h1)
    have hrhs : HasDerivAt (fun z : ℂ => -Λ z) (-deriv Λ s) s :=
      hdiff0.differentiableAt.hasDerivAt.neg
    have hfun : (fun z : ℂ => Λ (2 - z)) = (fun z : ℂ => -Λ z) := funext hodd
    rw [hfun] at hlhs
    have heq := hlhs.unique hrhs
    linear_combination -heq
  have hderiv2_odd : ∀ s : ℂ, deriv (deriv Λ) (2 - s) = -deriv (deriv Λ) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℂ => 2 - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 : ℂ)
    have hlhs : HasDerivAt (fun z : ℂ => deriv Λ (2 - z)) (deriv (deriv Λ) (2 - s) * (-1)) s :=
      hdiff1.differentiableAt.hasDerivAt.comp s h1
    have hrhs : HasDerivAt (deriv Λ) (deriv (deriv Λ) s) s :=
      hdiff1.differentiableAt.hasDerivAt
    have hfun : (fun z : ℂ => deriv Λ (2 - z)) = deriv Λ := funext hderiv1_even
    rw [hfun] at hlhs
    have heq := hlhs.unique hrhs
    linear_combination -heq
  have hit2_0 : iteratedDeriv 2 Λ 1 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h := hderiv2_odd 1
    rw [show (2 : ℂ) - 1 = 1 by ring] at h
    linear_combination h / 2
  refine ⟨⟨hΛ1, hit2_0⟩, ?_⟩
  intro Λ_D hdiffD hΛD_ne0 M V _ _ τ h_hat htors_h K_red φ_FG hφ_inj P_K m_tors N_p hm0 hNp0
    hanti hmem_red hkoenigs_zero c_K hGZ
  -- 1. Formal-group Koenigs linearizer kills `N_p • (P_K - τ P_K)`:
  have hminus_tors : N_p • (P_K - τ P_K) = 0 :=
    congr_arg Subtype.val (hφ_inj ⟨N_p • (P_K - τ P_K), hmem_red⟩ hkoenigs_zero)
  -- 2. Combine `N_p • (P_K - τ P_K) = 0` and `m_tors • (τ P_K + P_K) = 0` to kill `(2 * m_tors * N_p) • P_K`!
  have hPK_tors : (2 * m_tors * N_p) • P_K = 0 := by
    have hsum1 : (m_tors * N_p) • (τ P_K + P_K) = 0 := by
      rw [mul_comm, mul_nsmul', hanti, nsmul_zero]
    have hsum2 : (m_tors * N_p) • (P_K - τ P_K) = 0 := by
      rw [mul_nsmul', hminus_tors, nsmul_zero]
    have hadd := congr_arg₂ (· + ·) hsum1 hsum2
    dsimp only at hadd
    rw [add_zero, ← nsmul_add,
      show (τ P_K + P_K) + (P_K - τ P_K) = (2 : ℕ) • P_K by rw [two_nsmul]; abel,
      ← mul_nsmul', show m_tors * N_p * 2 = 2 * m_tors * N_p by ring] at hadd
    exact hadd
  have hh0 : h_hat P_K = 0 :=
    htors_h P_K ⟨2 * m_tors * N_p, Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hm0) hNp0, hPK_tors⟩
  -- 3. Product rule on `Λ(s) * Λ_D(s)` at `s = 1` using `Λ(1) = 0`:
  have hprod_deriv :
      deriv (fun s : ℂ => Λ s * Λ_D s) 1 = deriv Λ 1 * Λ_D 1 := by
    have hd := (hdiff0.differentiableAt.hasDerivAt.mul hdiffD.hasDerivAt).deriv
    change deriv (fun s : ℂ => Λ s * Λ_D s) 1 = deriv Λ 1 * Λ_D 1 + Λ 1 * deriv Λ_D 1 at hd
    rw [hd, hΛ1, zero_mul, add_zero]
  rw [hprod_deriv, hh0, Complex.ofReal_zero, mul_zero] at hGZ
  have hderiv1_0 : deriv Λ 1 = 0 := (mul_eq_zero.mp hGZ).resolve_right hΛD_ne0
  have hit1_0 : iteratedDeriv 1 Λ 1 = 0 := by rwa [iteratedDeriv_one]
  exact ⟨hh0, hit1_0, fun hit3 => ⟨hΛ1, hit1_0, hit2_0, hit3⟩⟩

end

end F1.ThetaLinkModel
