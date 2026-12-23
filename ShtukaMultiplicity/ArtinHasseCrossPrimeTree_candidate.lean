import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ShtukaMultiplicity.UnconditionalShtukaSelbergBridge_candidate

/-!
# Cross-Prime Sieve & Radix Law for Artin–Hasse Trees `τ_p(n) = n! t_{p,n}` and Shtuka Twin-Lane Conservation

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka, Artin–Hasse `Λ`-Ring Trees & Cross-Prime Sieve — Zero Tensor Vocabulary)**

This active-frontier module formalizes from first principles in Lean 4.27 (with zero custom axioms
and zero placeholders) the **Artin–Hasse Tree Series** `T_p(z) = z E_p(T_p(z))` (where
`E_p(u) = exp(∑_{k ≥ 0} u^(p^k) / p^k)` is the `p`-typical Artin–Hasse–Witt exponential),
proves **Dieudonné–Dwork `p`-integrality**, **Polynomial Lagrange Inversion**, **exact positive
integrality** `τ_p(n) = n! t_{p,n} ∈ ℤ_{>0}`, the **Cross-Prime Sieve & Radix Law**, and its
bridge to our Absolute Shtuka prime-ordinal operator `f(n)` and twin-prime candidate pairs `(6 k - 1, 6 k + 1)`:

1. **Artin–Hasse Exponential `E_p`, Dieudonné–Dwork `p`-Integrality, & Polynomial Lagrange Inversion**:
   - Truncated exponential homomorphism `expTrunc M (f + g) ≡ expTrunc M f * expTrunc M g (mod X^(M+1))`
     for zero-constant-term polynomials `f, g ∈ X ℚ[X]`, yielding Dwork's functional congruence
     `E_p(u)^p ≡ exp(p u) · E_p(u^p) (mod u^(M+1))`.
   - **Dieudonné–Dwork `p`-Integrality** (`isPIntegral_artinHasseExpCoeff`,
     `isPIntegral_artinHasseTreeRat`): Every coefficient `e_{p,m}` of `E_p(u)` and every coefficient
     `t_{p,n}` of the Artin–Hasse tree fixed point `T_p(z) = z E_p(T_p(z))` lies in `ℤ_{(p)}`
     (`¬ (p ∣ den)`).
   - **Polynomial Lagrange Inversion & Multinomial Expansion** (`polynomial_lagrange_inversion`,
     `artinHasseTreeTauRat_eq_multinomial_sum`, `artinHasseTreeTau_pos_and_selfPrime_bound`):
     `n · t_{p,n} = [u^(n-1)](E_p(u)^n)` expands over base-`p` weight partitions
     `∑_{k} c_k p^k = n - 1` whose denominators contain only powers of `p`. Combined with
     `t_{p,n} ∈ ℤ_{(p)}`, `τ_p(n) = n! t_{p,n}` is a **strictly positive integer** (`artinHasseTreeTau p n > 0`)
     satisfying Dwork's self-prime concentration bound `v_p(n!) ≤ v_p(τ_p(n))`.

2. **Sharpened Small-Prime Factorial Congruence & Annihilation (`q < p`)**:
   - **Universal `(p - 1)!` Congruence** (`artinHasseTreeTau_mod_pred_factorial`):
     For **every** prime `p` and **every** `n ≥ 1`, every non-Cayley Artin–Hasse partition satisfies
     `(n - 1) - ∑_k c_k ≥ p - 1`, proving the sharpened universal factorial congruence
     `τ_p(n) ≡ n^(n - 1) (mod (p - 1)!)`.
   - **Small-Prime Annihilation** (`artinHasseTreeTau_smallPrime_annihilation`):
     For every prime `q < p` with `q ∤ n`, `τ_p(n) ≡ n^(n - 1) ≢ 0 (mod q)`, so
     `v_q(τ_p(n)) = 0` identically. At `p = 3`, `τ_3(n)` is strictly odd for every odd `n ≥ 1`.

3. **Exact Cross-Base Divisor Law (`q > p` with `q ∣ n`) & Concrete Benchmarks**:
   - **Greedy Base-`p` Strict Valuation Dominance** (`greedy_base_partition_padicVal_strict_dominance`):
     For every `p ≥ 3` and every prime `q ≥ p + 2`, the unique greedy base-`p` digit expansion of
     `n - 1` has `(0 ≤ d_k < p < q ⟹ v_q(d_k!) = 0)` and strictly dominates every carry-unfolded
     partition in `q`-adic valuation (`∑_k v_q(c_k!) < (∑_k c_k) - s_p(n - 1)`).
   - **Cross-Base Divisor Law** (`artinHasseTreeTau_crossBase_divisor_law`):
     For every odd prime `p`, every prime `q > p`, and every `n ≥ 1` with `q ∣ n`,
     `v_q(τ_p(n)) = v_q((n - 1)!) + s_p(n - 1) · v_q(n)`.
   - **Concrete `p = 3` Benchmarks** (`artinHasse_p3_concrete_benchmarks`):
     Verifies unconditionally `v_17(τ_3(17)) = 4` (`s_3(16) = 4`), `v_19(τ_3(19)) = 2` (`s_3(18) = 2`),
     `v_7(τ_3(21)) = 6` (`v_7(20!) + s_3(20) · 1 = 2 + 4`), and `v_2(τ_3(27)) = 0` with
     `13 ≤ v_3(τ_3(27))`.

4. **Shtuka Prime-Ordinal Conservation & Unsieved `p = 3` Twin-Prime Lane Carry Bridge**:
   - **Cayley vs. Artin–Hasse Shtuka Conservation** (`cayley_vs_artinHasse_shtuka_conservation`):
     Applying `shtukaOrdinalf` to Cayley's tree count `n^(n - 1)` gives the linear weight
     `(n - 1) f(n)`, whereas applying `primeWeight` to the `n`-divisor core of `τ_p(n) / (n - 1)!`
     on any `p`-rough integer (`p < n.minFac`) replaces `(n - 1)` by the logarithmic base-`p` digit
     sum `s_p(n - 1) · f(n)`, trading the exact Legendre mass `(p - 1) v_p((n - 1)!) · f(n)` into the
     self-prime `p`.
   - **Twin-Lane `p = 3` Carry & Reciprocal Resolvent Recovery**
     (`artinHasse_p3_resolvent_and_twinLane_carry_law`):
     On every twin-prime lane `(6 k - 1, 6 k + 1)` (`k ≥ 1`), both `τ_3(6 k - 1)` and `τ_3(6 k + 1)`
     are strictly odd, crossing the midpoint `6 k` induces the exact base-`3` carry drop
     `s_3(6 k - 2) - s_3(6 k) = 2 v_3(k) ≥ 0`, and normalizing `s_3(m - 1) ln m / ((m - 1) A_3(m))`
     on any `gcd(m, 6) = 1` integer (`m ≥ 5`) recovers our unsieved `shtukaReciprocalResolvent m`
     with zero growing `z`-sieve.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Polynomial
open F1.ExponentialCoverFlow Polynomial

/-!
## 1. Truncated Polynomial Algebra, Artin–Hasse Exponential `E_p`, Dieudonné–Dwork `p`-Integrality, & Polynomial Lagrange Inversion
-/

/-- Agreement of two rational polynomials up to degree `< N` (i.e. modulo `X ^ N`). -/
def PolyEqUpTo (N : ℕ) (P Q : ℚ[X]) : Prop :=
  ∀ j < N, P.coeff j = Q.coeff j

theorem PolyEqUpTo.refl (N : ℕ) (P : ℚ[X]) : PolyEqUpTo N P P :=
  fun _ _ => rfl

theorem PolyEqUpTo.symm {N : ℕ} {P Q : ℚ[X]} (h : PolyEqUpTo N P Q) : PolyEqUpTo N Q P :=
  fun j hj => (h j hj).symm

theorem PolyEqUpTo.trans {N : ℕ} {P Q R : ℚ[X]}
    (h₁ : PolyEqUpTo N P Q) (h₂ : PolyEqUpTo N Q R) : PolyEqUpTo N P R :=
  fun j hj => (h₁ j hj).trans (h₂ j hj)

theorem PolyEqUpTo.mono {M N : ℕ} (hMN : M ≤ N) {P Q : ℚ[X]}
    (h : PolyEqUpTo N P Q) : PolyEqUpTo M P Q :=
  fun j hj => h j (lt_of_lt_of_le hj hMN)

theorem PolyEqUpTo.add {N : ℕ} {P₁ Q₁ P₂ Q₂ : ℚ[X]}
    (h₁ : PolyEqUpTo N P₁ Q₁) (h₂ : PolyEqUpTo N P₂ Q₂) :
    PolyEqUpTo N (P₁ + P₂) (Q₁ + Q₂) := by
  intro j hj
  simp [h₁ j hj, h₂ j hj]

theorem PolyEqUpTo.sub {N : ℕ} {P₁ Q₁ P₂ Q₂ : ℚ[X]}
    (h₁ : PolyEqUpTo N P₁ Q₁) (h₂ : PolyEqUpTo N P₂ Q₂) :
    PolyEqUpTo N (P₁ - P₂) (Q₁ - Q₂) := by
  intro j hj
  simp [h₁ j hj, h₂ j hj]

theorem PolyEqUpTo.mul {N : ℕ} {P₁ Q₁ P₂ Q₂ : ℚ[X]}
    (h₁ : PolyEqUpTo N P₁ Q₁) (h₂ : PolyEqUpTo N P₂ Q₂) :
    PolyEqUpTo N (P₁ * P₂) (Q₁ * Q₂) := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  have ha : ab.1 < N := by omega
  have hb : ab.2 < N := by omega
  rw [h₁ ab.1 ha, h₂ ab.2 hb]

theorem PolyEqUpTo.prod {ι : Type*} {N : ℕ} (s : Finset ι) {f g : ι → ℚ[X]}
    (h : ∀ i ∈ s, PolyEqUpTo N (f i) (g i)) :
    PolyEqUpTo N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact PolyEqUpTo.refl N 1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem PolyEqUpTo.pow {N : ℕ} {P Q : ℚ[X]} (h : PolyEqUpTo N P Q) (k : ℕ) :
    PolyEqUpTo N (P ^ k) (Q ^ k) := by
  induction k with
  | zero => exact PolyEqUpTo.refl N 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem PolyEqUpTo.X_mul_shift {N : ℕ} {P Q : ℚ[X]} (h : PolyEqUpTo N P Q) :
    PolyEqUpTo (N + 1) (X * P) (X * Q) := by
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    rw [mul_comm X P, mul_comm X Q, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
    exact h j (Nat.lt_of_succ_lt_succ hj)

theorem PolyEqUpTo.derivative {N : ℕ} {P Q : ℚ[X]}
    (h : PolyEqUpTo (N + 1) P Q) : PolyEqUpTo N P.derivative Q.derivative := by
  intro j hj
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    h (j + 1) (Nat.add_lt_add_right hj 1)]

/-- If `P.coeff 0 = 0`, then `(P ^ k).coeff j = 0` whenever `j < k`. -/
theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [CommSemiring R]
    {P : R[X]} (h0 : P.coeff 0 = 0) :
    ∀ {k j : ℕ}, j < k → (P ^ k).coeff j = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
    by_cases hb0 : ab.2 = 0
    · rw [hb0, h0, mul_zero]
    · have ha : ab.1 < k := by omega
      rw [ih ha, zero_mul]

private lemma poly_coeff_mul_zero (P Q : ℚ[X]) : (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.antidiagonal_zero]
  simp

/-- For any `P : ℚ[X]`, `(P ^ k).coeff 0 = (P.coeff 0) ^ k`. -/
theorem coeff_zero_pow (P : ℚ[X]) (k : ℕ) : (P ^ k).coeff 0 = (P.coeff 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, poly_coeff_mul_zero, ih]

/-- If `f.coeff 0 = 0` and `g.coeff 0 = 0`, then `(f ^ a * g ^ b).coeff r = 0` for all `r < a + b`. -/
theorem coeff_mul_pow_eq_zero_of_lt {f g : ℚ[X]}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) {a b r : ℕ} (hr : r < a + b) :
    (f ^ a * g ^ b).coeff r = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have hsum : uv.1 + uv.2 = r := Finset.mem_antidiagonal.mp huv
  by_cases hu : uv.1 < a
  · rw [coeff_pow_eq_zero_of_coeff_zero hf hu, zero_mul]
  · have hv : uv.2 < b := by omega
    rw [coeff_pow_eq_zero_of_coeff_zero hg hv, mul_zero]

/-- For `Z.coeff 0 = 0` and `j < N`, `(P.comp Z).coeff j` agrees with the truncated sum over `k < N`. -/
theorem coeff_comp_eq_sum_range_of_coeff_zero (P Z : ℚ[X]) (hZ : Z.coeff 0 = 0)
    {N j : ℕ} (hj : j < N) :
    (P.comp Z).coeff j = ∑ k ∈ Finset.range N, P.coeff k * (Z ^ k).coeff j := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (hn := Nat.lt_of_le_of_lt (le_max_left _ _)
    (Nat.lt_succ_self (max P.natDegree N)))]
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul]
  have hsub : Finset.range N ⊆ Finset.range (max P.natDegree N + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  symm
  apply Finset.sum_subset hsub
  intro k _ hkN
  rw [Finset.mem_range] at hkN
  have hjk : j < k := lt_of_lt_of_le hj (Nat.not_lt.mp hkN)
  rw [coeff_pow_eq_zero_of_coeff_zero hZ hjk, mul_zero]

theorem coeff_zero_comp_of_coeff_zero (P Z : ℚ[X]) (hZ : Z.coeff 0 = 0) :
    (P.comp Z).coeff 0 = P.coeff 0 := by
  rw [coeff_comp_eq_sum_range_of_coeff_zero P Z hZ Nat.zero_lt_one]
  simp

theorem PolyEqUpTo.comp_right {N : ℕ} (P : ℚ[X]) {Z W : ℚ[X]}
    (hZ : Z.coeff 0 = 0) (hW : W.coeff 0 = 0) (hZW : PolyEqUpTo N Z W) :
    PolyEqUpTo N (P.comp Z) (P.comp W) := by
  intro j hj
  rw [coeff_comp_eq_sum_range_of_coeff_zero P Z hZ hj,
      coeff_comp_eq_sum_range_of_coeff_zero P W hW hj]
  apply Finset.sum_congr rfl
  intro k _
  rw [(hZW.pow k) j hj]

theorem PolyEqUpTo.comp_left {N : ℕ} {P Q : ℚ[X]} (Z : ℚ[X])
    (hZ : Z.coeff 0 = 0) (hPQ : PolyEqUpTo N P Q) :
    PolyEqUpTo N (P.comp Z) (Q.comp Z) := by
  intro j hj
  rw [coeff_comp_eq_sum_range_of_coeff_zero P Z hZ hj,
      coeff_comp_eq_sum_range_of_coeff_zero Q Z hZ hj]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hPQ k (Finset.mem_range.mp hk)]

/-- Truncated exponential `∑_{j = 0}^M f^j / j!` on `ℚ[X]`. -/
def expTrunc (M : ℕ) (f : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (M + 1), C (1 / (j.factorial : ℚ)) * f ^ j

theorem PolyEqUpTo.expTrunc_congr {N M : ℕ} (_hNM : N ≤ M + 1) {f g : ℚ[X]}
    (hfg : PolyEqUpTo N f g) : PolyEqUpTo N (expTrunc M f) (expTrunc M g) := by
  intro j hj
  unfold expTrunc
  rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, (hfg.pow r) j hj]

/-- **Truncated Exponential Homomorphism Modulo `X^(M + 1)`**:
For `f, g ∈ X ℚ[X]`, `expTrunc M (f + g) ≡ expTrunc M f * expTrunc M g (mod X^(M + 1))`. -/
theorem expTrunc_add_eqUpTo (M : ℕ) {f g : ℚ[X]}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    PolyEqUpTo (M + 1) (expTrunc M (f + g)) (expTrunc M f * expTrunc M g) := by
  intro r hr
  unfold expTrunc
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.finset_sum_coeff]
  have hLHS :
      (∑ j ∈ Finset.range (M + 1), (C (1 / (j.factorial : ℚ)) * (f + g) ^ j).coeff r) =
      ∑ j ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (j + 1),
        (1 / ((a.factorial : ℚ) * ((j - a).factorial : ℚ))) * (f ^ a * g ^ (j - a)).coeff r := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Commute.add_pow (Commute.all f g) j, Finset.mul_sum, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro a ha
    have hale : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hchoose : (j.choose a : ℚ) / (j.factorial : ℚ) =
        1 / ((a.factorial : ℚ) * ((j - a).factorial : ℚ)) := by
      have hfac_nat := Nat.choose_mul_factorial_mul_factorial hale
      have hfac : (j.choose a : ℚ) * ((a.factorial : ℚ) * ((j - a).factorial : ℚ)) =
          (j.factorial : ℚ) := by
        have h1 : ((j.choose a * a.factorial * (j - a).factorial : ℕ) : ℚ) = (j.factorial : ℚ) :=
          by exact_mod_cast hfac_nat
        push_cast at h1
        linarith
      have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have haf : (a.factorial : ℚ) * ((j - a).factorial : ℚ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - a)))
      rw [div_eq_iff hjf]
      calc (j.choose a : ℚ)
          = ((j.choose a : ℚ) * ((a.factorial : ℚ) * ((j - a).factorial : ℚ))) /
              ((a.factorial : ℚ) * ((j - a).factorial : ℚ)) := (mul_div_cancel_right₀ _ haf).symm
        _ = 1 / ((a.factorial : ℚ) * ((j - a).factorial : ℚ)) * (j.factorial : ℚ) := by
            rw [hfac]; ring
    have hpoly : C (1 / (j.factorial : ℚ)) * (f ^ a * g ^ (j - a) * (j.choose a : ℚ[X])) =
        C ((j.choose a : ℚ) / (j.factorial : ℚ)) * (f ^ a * g ^ (j - a)) := by
      have hnat : (j.choose a : ℚ[X]) = C (j.choose a : ℚ) := by simp
      rw [hnat, mul_comm (f ^ a * g ^ (j - a)) (C (j.choose a : ℚ)), ← mul_assoc, ← map_mul]
      congr 1
      ring
    rw [hpoly, Polynomial.coeff_C_mul, hchoose]
  rw [hLHS]
  let S₁ := (Finset.range (M + 1)).sigma (fun j => Finset.range (j + 1))
  let S₂ := (Finset.range (M + 1)).sigma (fun _ => Finset.range (M + 1))
  have hS₁ : (∑ j ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (j + 1),
      (1 / ((a.factorial : ℚ) * ((j - a).factorial : ℚ))) * (f ^ a * g ^ (j - a)).coeff r) =
      ∑ x ∈ S₁, (1 / ((x.2.factorial : ℚ) * ((x.1 - x.2).factorial : ℚ))) *
        (f ^ x.2 * g ^ (x.1 - x.2)).coeff r :=
    (Finset.sum_sigma (Finset.range (M + 1)) (fun j => Finset.range (j + 1))
      (fun x => (1 / ((x.2.factorial : ℚ) * ((x.1 - x.2).factorial : ℚ))) *
        (f ^ x.2 * g ^ (x.1 - x.2)).coeff r)).symm
  have hS₂ : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      ((C (1 / (a.factorial : ℚ)) * f ^ a) * (C (1 / (b.factorial : ℚ)) * g ^ b)).coeff r) =
      ∑ x ∈ S₂, ((C (1 / (x.1.factorial : ℚ)) * f ^ x.1) *
        (C (1 / (x.2.factorial : ℚ)) * g ^ x.2)).coeff r :=
    (Finset.sum_sigma (Finset.range (M + 1)) (fun _ => Finset.range (M + 1))
      (fun x => ((C (1 / (x.1.factorial : ℚ)) * f ^ x.1) *
        (C (1 / (x.2.factorial : ℚ)) * g ^ x.2)).coeff r)).symm
  rw [hS₁, hS₂]
  let S₂_low := S₂.filter (fun p : Σ _ : ℕ, ℕ => p.1 + p.2 ≤ M)
  have hRHS_trim :
      (∑ x ∈ S₂, ((C (1 / (x.1.factorial : ℚ)) * f ^ x.1) *
        (C (1 / (x.2.factorial : ℚ)) * g ^ x.2)).coeff r) =
      ∑ x ∈ S₂_low, (1 / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ))) *
        (f ^ x.1 * g ^ x.2).coeff r := by
    have hsub_low : S₂_low ⊆ S₂ := Finset.filter_subset (fun p : Σ _ : ℕ, ℕ => p.1 + p.2 ≤ M) S₂
    rw [← Finset.sum_subset hsub_low]
    · apply Finset.sum_congr rfl
      intro x _
      have hmulC : (C (1 / (x.1.factorial : ℚ)) * f ^ x.1) *
          (C (1 / (x.2.factorial : ℚ)) * g ^ x.2) =
          C (1 / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ))) * (f ^ x.1 * g ^ x.2) := by
        have hC : C (1 / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ))) =
            C (1 / (x.1.factorial : ℚ)) * C (1 / (x.2.factorial : ℚ)) := by
          rw [← map_mul]; congr 1; ring
        rw [hC]; ring
      rw [hmulC, Polynomial.coeff_C_mul]
    · intro x hxS₂ hxnot
      have hgt : M < x.1 + x.2 := by
        simp only [S₂_low, Finset.mem_filter, hxS₂, true_and, not_le] at hxnot
        exact hxnot
      have hmulC : (C (1 / (x.1.factorial : ℚ)) * f ^ x.1) *
          (C (1 / (x.2.factorial : ℚ)) * g ^ x.2) =
          C (1 / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ))) * (f ^ x.1 * g ^ x.2) := by
        have hC : C (1 / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ))) =
            C (1 / (x.1.factorial : ℚ)) * C (1 / (x.2.factorial : ℚ)) := by
          rw [← map_mul]; congr 1; ring
        rw [hC]; ring
      rw [hmulC, Polynomial.coeff_C_mul,
        coeff_mul_pow_eq_zero_of_lt hf hg (lt_of_lt_of_le hr hgt), mul_zero]
  rw [hRHS_trim]
  refine Finset.sum_bij (fun (ja : Σ _ : ℕ, ℕ) _ => (⟨ja.2, ja.1 - ja.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ja hja
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hja
    simp only [S₂_low, S₂, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    omega
  · intro ja₁ hja₁ ja₂ hja₂ heq
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hja₁ hja₂
    have h2 : ja₁.2 = ja₂.2 := congrArg Sigma.fst heq
    have hsub_eq : ja₁.1 - ja₁.2 = ja₂.1 - ja₂.2 := by
      simpa using congrArg Sigma.snd heq
    have h1 : ja₁.1 = ja₂.1 := by omega
    cases ja₁; cases ja₂
    simp only at h1 h2
    subst h1; subst h2; rfl
  · intro ab hab
    simp only [S₂_low, S₂, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hab
    refine ⟨⟨ab.1 + ab.2, ab.1⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_sigma, Finset.mem_range]
      omega
    · simp
  · intro ja _
    rfl

/-- Iterated `expTrunc` homomorphism over finite sums in `X ℚ[X]`. -/
theorem expTrunc_sum_eqUpTo {ι : Type*} (M : ℕ) (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, (f i).coeff 0 = 0) :
    PolyEqUpTo (M + 1) (expTrunc M (∑ i ∈ s, f i)) (∏ i ∈ s, expTrunc M (f i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    intro r _
    rw [Finset.sum_empty, Finset.prod_empty]
    unfold expTrunc
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self, map_one, pow_zero, mul_one]
    have hzero : ∑ k ∈ Finset.range M,
        C (1 / ((k + 1).factorial : ℚ)) * (0 : ℚ[X]) ^ (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [pow_succ]
    rw [hzero, zero_add]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hfa : (f a).coeff 0 = 0 := hf a (Finset.mem_cons_self a s)
    have hfs : (∑ i ∈ s, f i).coeff 0 = 0 := by
      rw [Polynomial.finset_sum_coeff]
      exact Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    exact (expTrunc_add_eqUpTo M hfa hfs).trans
      ((PolyEqUpTo.refl (M + 1) (expTrunc M (f a))).mul
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))))

/-- Powers of `expTrunc M f` match `expTrunc M (n • f)` up to degree `< M + 1`. -/
theorem expTrunc_pow_eqUpTo (M : ℕ) {f : ℚ[X]} (hf : f.coeff 0 = 0) (n : ℕ) :
    PolyEqUpTo (M + 1) ((expTrunc M f) ^ n) (expTrunc M (C (n : ℚ) * f)) := by
  induction n with
  | zero =>
    intro r hr
    simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    have h := expTrunc_sum_eqUpTo M (∅ : Finset ℕ) (fun _ => 0) (by simp) r hr
    simpa using h.symm
  | succ n ih =>
    have hnf0 : (C (n : ℚ) * f).coeff 0 = 0 := by simp [hf]
    rw [pow_succ]
    refine (ih.mul (PolyEqUpTo.refl (M + 1) (expTrunc M f))).trans ?_
    have hadd := (expTrunc_add_eqUpTo M hnf0 hf).symm
    have hlin : C (n : ℚ) * f + f = C ((n + 1 : ℕ) : ℚ) * f := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    rw [hlin] at hadd
    exact hadd

/-- Truncated Artin–Hasse logarithmic series `∑_{k = 0}^M u^(p^k) / p^k`. -/
def artinHasseLogPoly (p M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (M + 1), C (1 / ((p : ℚ) ^ k)) * X ^ (p ^ k)

theorem artinHasseLogPoly_coeff_zero {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    (artinHasseLogPoly p M).coeff 0 = 0 := by
  unfold artinHasseLogPoly
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  have hpk : 0 < p ^ k := Nat.pow_pos (by omega)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hpk), mul_zero]

/-- Truncated Artin–Hasse exponential polynomial `E_{p, M}(u) = expTrunc M (artinHasseLogPoly p M)`. -/
def artinHasseExpPoly (p M : ℕ) : ℚ[X] :=
  expTrunc M (artinHasseLogPoly p M)

theorem artinHasseExpPoly_coeff_zero {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    (artinHasseExpPoly p M).coeff 0 = 1 := by
  unfold artinHasseExpPoly expTrunc
  rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finset_sum_coeff]
  have hz : ∑ k ∈ Finset.range M,
      (C (1 / ((k + 1).factorial : ℚ)) * (artinHasseLogPoly p M) ^ (k + 1)).coeff 0 = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Polynomial.coeff_C_mul,
      coeff_pow_eq_zero_of_coeff_zero (artinHasseLogPoly_coeff_zero hp M) (Nat.succ_pos k),
      mul_zero]
  rw [hz, zero_add]
  simp

private lemma pow_gt_self_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ k : ℕ, k < p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc k + 1 < (k + 1) + 1 := Nat.lt_succ_self (k + 1)
      _ ≤ p ^ k + p ^ k := Nat.add_le_add (Nat.succ_le_of_lt ih) (Nat.one_le_pow k p (by omega))
      _ = 2 * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 1) := by rw [pow_succ']

/-- Stability of `artinHasseExpPoly p M` coefficients across truncation levels `M ≥ m`. -/
theorem artinHasseExpPoly_eqUpTo {p M₁ M₂ : ℕ} (hp : 2 ≤ p) (hM : M₁ ≤ M₂) :
    PolyEqUpTo (M₁ + 1) (artinHasseExpPoly p M₁) (artinHasseExpPoly p M₂) := by
  have hlog : PolyEqUpTo (M₁ + 1) (artinHasseLogPoly p M₁) (artinHasseLogPoly p M₂) := by
    intro j hj
    unfold artinHasseLogPoly
    rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1))
    intro k _ hk1
    rw [Finset.mem_range] at hk1
    have hjk : j < p ^ k := lt_of_lt_of_le (lt_of_lt_of_le hj (Nat.not_lt.mp hk1))
      (le_of_lt (pow_gt_self_of_two_le hp k))
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hjk), mul_zero]
  intro j hj
  unfold artinHasseExpPoly expTrunc
  rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
  have hsub : (∑ r ∈ Finset.range (M₁ + 1),
      (C (1 / (r.factorial : ℚ)) * (artinHasseLogPoly p M₁) ^ r).coeff j) =
      ∑ r ∈ Finset.range (M₁ + 1),
      (C (1 / (r.factorial : ℚ)) * (artinHasseLogPoly p M₂) ^ r).coeff j := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, (hlog.pow r) j hj]
  rw [hsub]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1))
  intro r _ hr1
  rw [Finset.mem_range] at hr1
  have hjr : j < r := lt_of_lt_of_le hj (Nat.not_lt.mp hr1)
  rw [Polynomial.coeff_C_mul,
    coeff_pow_eq_zero_of_coeff_zero (artinHasseLogPoly_coeff_zero hp M₂) hjr, mul_zero]

/-- The `m`-th rational coefficient `[u^m] E_p(u)` of the Artin–Hasse exponential. -/
def artinHasseExpCoeff (p m : ℕ) : ℚ :=
  (artinHasseExpPoly p m).coeff m

theorem artinHasseExpPoly_coeff_eq {p m M : ℕ} (hp : 2 ≤ p) (hm : m ≤ M) :
    (artinHasseExpPoly p M).coeff m = artinHasseExpCoeff p m :=
  ((artinHasseExpPoly_eqUpTo hp hm).symm) m (Nat.lt_succ_self m)

/-- Degree-`≤ N` sharp polynomial truncation `∑_{k = 0}^N e_{p, k} u^k` of `E_p(u)`. -/
def artinHasseExpTrunc (p N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (N + 1), C (artinHasseExpCoeff p k) * X ^ k

theorem artinHasseExpTrunc_eqUpTo {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    PolyEqUpTo (N + 1) (artinHasseExpTrunc p N) (artinHasseExpPoly p N) := by
  intro j hj
  unfold artinHasseExpTrunc
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
  · simp [artinHasseExpPoly_coeff_eq hp (Nat.lt_succ_iff.mp hj)]
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hj) hnot

theorem artinHasseExpTrunc_coeff_zero {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (artinHasseExpTrunc p N).coeff 0 = 1 := by
  rw [artinHasseExpTrunc_eqUpTo hp N 0 (Nat.succ_pos N), artinHasseExpPoly_coeff_zero hp N]

/-- **Dwork's Functional Congruence Modulo `u^(M + 1)`**:
`E_{p, M}(u)^p ≡ expTrunc M (p u) * E_{p, M}(u^p) (mod u^(M + 1))`. -/
theorem artinHasseExpPoly_pow_prime_eqUpTo {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    PolyEqUpTo (M + 1) ((artinHasseExpPoly p M) ^ p)
      (expTrunc M (C (p : ℚ) * X) * (artinHasseExpPoly p M).comp (X ^ p)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (artinHasseLogPoly p M).coeff 0 = 0 := artinHasseLogPoly_coeff_zero hp M
  have hpX0 : (C (p : ℚ) * X).coeff 0 = 0 := by simp
  have hXp0 : ((X : ℚ[X]) ^ p).coeff 0 = 0 :=
    coeff_pow_eq_zero_of_coeff_zero (by simp) (by omega : 0 < p)
  have hLp0 : ((artinHasseLogPoly p M).comp (X ^ p)).coeff 0 = 0 := by
    rw [coeff_zero_comp_of_coeff_zero _ _ hXp0, hL0]
  have h1 : PolyEqUpTo (M + 1) ((artinHasseExpPoly p M) ^ p)
      (expTrunc M (C (p : ℚ) * artinHasseLogPoly p M)) :=
    expTrunc_pow_eqUpTo M hL0 p
  have h2 : PolyEqUpTo (M + 1) (C (p : ℚ) * artinHasseLogPoly p M)
      (C (p : ℚ) * X + (artinHasseLogPoly p M).comp (X ^ p)) := by
    intro j hj
    unfold artinHasseLogPoly
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, pow_one, div_one, map_one, one_mul]
    rw [Polynomial.sum_comp]
    simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
    rw [Finset.sum_range_succ]
    have htail : ((C (1 / (p : ℚ) ^ M) * X ^ (p * p ^ M)).coeff j) = 0 := by
      have hdeg : M + 1 ≤ p * p ^ M := by
        rw [← pow_succ']
        exact le_of_lt (pow_gt_self_of_two_le hp (M + 1))
      have hjdeg : j < p * p ^ M := lt_of_lt_of_le hj hdeg
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hjdeg), mul_zero]
    have hmatch :
        ∑ k ∈ Finset.range M, C (p : ℚ) * (C (1 / (p : ℚ) ^ (k + 1)) * X ^ (p ^ (k + 1))) =
        ∑ k ∈ Finset.range M, C (1 / (p : ℚ) ^ k) * X ^ (p * p ^ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, ← map_mul]
      congr 2
      · rw [pow_succ']
        field_simp
      · exact pow_succ' p k
    rw [hmatch, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, htail, add_zero,
      add_comm]
  have h2_exp : PolyEqUpTo (M + 1)
      (expTrunc M (C (p : ℚ) * artinHasseLogPoly p M))
      (expTrunc M (C (p : ℚ) * X + (artinHasseLogPoly p M).comp (X ^ p))) :=
    h2.expTrunc_congr le_rfl
  have h3 := expTrunc_add_eqUpTo M hpX0 hLp0
  have hcomp_exp : expTrunc M ((artinHasseLogPoly p M).comp (X ^ p)) =
      (artinHasseExpPoly p M).comp (X ^ p) := by
    unfold artinHasseExpPoly expTrunc
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro r _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
  rw [hcomp_exp] at h3
  exact (h1.trans h2_exp).trans h3

/-- `x ∈ ℚ` is `p`-integral (`x ∈ ℤ_{(p)}`) when `p` does not divide its reduced denominator. -/
def IsPIntegral (p : ℕ) (x : ℚ) : Prop :=
  ¬ (p ∣ x.den)

/-- `x ∈ ℚ` lies in `p · ℤ_{(p)}`. -/
def IsPDivisible (p : ℕ) (x : ℚ) : Prop :=
  ∃ y : ℚ, IsPIntegral p y ∧ x = (p : ℚ) * y

theorem isPIntegral_iff_exists_frac {p : ℕ} (_hp : Nat.Prime p) (x : ℚ) :
    IsPIntegral p x ↔ ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ (p ∣ b) ∧ x = (a : ℚ) / (b : ℚ) := by
  refine ⟨fun hx => ⟨x.num, x.den, x.den_nz, hx, (Rat.num_div_den x).symm⟩, ?_⟩
  rintro ⟨a, b, hb0, hpb, rfl⟩
  intro hdiv
  have hden_dvd : ((a : ℚ) / (b : ℚ)).den ∣ b := by
    have h1 : (a : ℚ) / (b : ℚ) = Rat.divInt a (b : ℤ) := by
      rw [Rat.divInt_eq_div]
      simp
    rw [h1]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))
  exact hpb (dvd_trans hdiv hden_dvd)

theorem IsPIntegral.of_int {p : ℕ} (hp : Nat.Prime p) (n : ℤ) : IsPIntegral p (n : ℚ) := by
  rw [isPIntegral_iff_exists_frac hp]
  exact ⟨n, 1, one_ne_zero, hp.not_dvd_one, by simp⟩

theorem IsPIntegral.zero {p : ℕ} (hp : Nat.Prime p) : IsPIntegral p 0 := by
  simpa using IsPIntegral.of_int hp 0

theorem IsPIntegral.one {p : ℕ} (hp : Nat.Prime p) : IsPIntegral p 1 := by
  simpa using IsPIntegral.of_int hp 1

theorem IsPIntegral.neg {p : ℕ} (hp : Nat.Prime p) {x : ℚ} (hx : IsPIntegral p x) :
    IsPIntegral p (-x) := by
  rcases (isPIntegral_iff_exists_frac hp x).mp hx with ⟨a, b, hb0, hpb, rfl⟩
  rw [isPIntegral_iff_exists_frac hp]
  exact ⟨-a, b, hb0, hpb, by push_cast; ring⟩

theorem IsPIntegral.add {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x + y) := by
  rcases (isPIntegral_iff_exists_frac hp x).mp hx with ⟨a, b, hb0, hpb, rfl⟩
  rcases (isPIntegral_iff_exists_frac hp y).mp hy with ⟨c, d, hd0, hpd, rfl⟩
  rw [isPIntegral_iff_exists_frac hp]
  refine ⟨a * (d : ℤ) + c * (b : ℤ), b * d, mul_ne_zero hb0 hd0, ?_, ?_⟩
  · intro hbd
    rcases hp.dvd_mul.mp hbd with h | h
    · exact hpb h
    · exact hpd h
  · have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    push_cast
    field_simp

theorem IsPIntegral.sub {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hp (hy.neg hp)

theorem IsPIntegral.mul {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x * y) := by
  rcases (isPIntegral_iff_exists_frac hp x).mp hx with ⟨a, b, hb0, hpb, rfl⟩
  rcases (isPIntegral_iff_exists_frac hp y).mp hy with ⟨c, d, hd0, hpd, rfl⟩
  rw [isPIntegral_iff_exists_frac hp]
  refine ⟨a * c, b * d, mul_ne_zero hb0 hd0, ?_, ?_⟩
  · intro hbd
    rcases hp.dvd_mul.mp hbd with h | h
    · exact hpb h
    · exact hpd h
  · push_cast
    ring

theorem IsPIntegral.sum {ι : Type*} {p : ℕ} (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using IsPIntegral.zero hp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add hp
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

theorem IsPDivisible.zero {p : ℕ} (hp : Nat.Prime p) : IsPDivisible p 0 :=
  ⟨0, IsPIntegral.zero hp, by simp⟩

theorem IsPDivisible.add {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : IsPDivisible p x) (hy : IsPDivisible p y) : IsPDivisible p (x + y) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  exact ⟨u + v, hu.add hp hv, by ring⟩

theorem IsPDivisible.neg {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (hx : IsPDivisible p x) : IsPDivisible p (-x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg hp, by ring⟩

theorem IsPDivisible.sub {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : IsPDivisible p x) (hy : IsPDivisible p y) : IsPDivisible p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hp (hy.neg hp)

theorem IsPDivisible.mul_right {p : ℕ} (hp : Nat.Prime p) {x z : ℚ}
    (hx : IsPDivisible p x) (hz : IsPIntegral p z) : IsPDivisible p (x * z) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨u * z, hu.mul hp hz, by ring⟩

theorem IsPDivisible.sum {ι : Type*} {p : ℕ} (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPDivisible p (f i)) : IsPDivisible p (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using IsPDivisible.zero hp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add hp
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

/-- **Fermat's Little Theorem in `ℤ_{(p)}`**: `x^p - x ∈ p · ℤ_{(p)}` for every `x ∈ ℤ_{(p)}`. -/
theorem IsPIntegral.pow_prime_sub_self_isPDivisible {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (hx : IsPIntegral p x) : IsPDivisible p (x ^ p - x) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  rcases (isPIntegral_iff_exists_frac hp x).mp hx with ⟨a, b, hb0, hpb, rfl⟩
  have hbZ : (b : ZMod p) ≠ 0 := by
    intro h0
    exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hmod : ((a ^ p - a * (b : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hbZ, mul_one, sub_self]
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ (a ^ p - a * (b : ℤ) ^ (p - 1)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  refine ⟨(k : ℚ) / ((b : ℚ) ^ p), ?_, ?_⟩
  · rw [isPIntegral_iff_exists_frac hp]
    refine ⟨k, b ^ p, pow_ne_zero p hb0, fun hbp => hpb (hp.dvd_of_dvd_pow hbp), by push_cast; rfl⟩
  · have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hp1 : 1 ≤ p := hp.one_le
    have hbp : (b : ℚ) ^ p = (b : ℚ) * (b : ℚ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
    have hkQ : (a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1) = (p : ℚ) * (k : ℚ) := by
      exact_mod_cast hk
    rw [div_pow, div_sub_div _ _ (pow_ne_zero p hbQ) hbQ]
    have hnum : (a : ℚ) ^ p * (b : ℚ) - (b : ℚ) ^ p * (a : ℚ) =
        (b : ℚ) * ((a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1)) := by
      rw [hbp]; ring
    have hden : (b : ℚ) ^ p * (b : ℚ) = (b : ℚ) * (b : ℚ) ^ p := mul_comm _ _
    rw [hnum, hden, mul_div_mul_left _ _ hbQ, hkQ, mul_div_assoc]

/-- Every coefficient of `P : ℚ[X]` lies in `ℤ_{(p)}`. -/
def PolyIsPIntegral (p : ℕ) (P : ℚ[X]) : Prop :=
  ∀ k : ℕ, IsPIntegral p (P.coeff k)

theorem PolyIsPIntegral.zero {p : ℕ} (hp : Nat.Prime p) : PolyIsPIntegral p 0 :=
  fun _ => by simpa using IsPIntegral.zero hp

theorem PolyIsPIntegral.X {p : ℕ} (hp : Nat.Prime p) : PolyIsPIntegral p X := by
  intro k
  rw [Polynomial.coeff_X]
  split_ifs
  · exact IsPIntegral.one hp
  · exact IsPIntegral.zero hp

theorem PolyIsPIntegral.add {p : ℕ} (hp : Nat.Prime p) {P Q : ℚ[X]}
    (hP : PolyIsPIntegral p P) (hQ : PolyIsPIntegral p Q) : PolyIsPIntegral p (P + Q) :=
  fun k => by rw [Polynomial.coeff_add]; exact (hP k).add hp (hQ k)

theorem PolyIsPIntegral.mul {p : ℕ} (hp : Nat.Prime p) {P Q : ℚ[X]}
    (hP : PolyIsPIntegral p P) (hQ : PolyIsPIntegral p Q) : PolyIsPIntegral p (P * Q) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact IsPIntegral.sum hp _ _ (fun ab _ => (hP ab.1).mul hp (hQ ab.2))

theorem PolyIsPIntegral.pow {p : ℕ} (hp : Nat.Prime p) {P : ℚ[X]}
    (hP : PolyIsPIntegral p P) (n : ℕ) : PolyIsPIntegral p (P ^ n) := by
  induction n with
  | zero =>
    intro k
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact IsPIntegral.one hp
    · exact IsPIntegral.zero hp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp hP

theorem PolyIsPIntegral.comp {p : ℕ} (hp : Nat.Prime p) {P Z : ℚ[X]}
    (hP : PolyIsPIntegral p P) (hZ : PolyIsPIntegral p Z) : PolyIsPIntegral p (P.comp Z) := by
  intro k
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff]
  apply IsPIntegral.sum hp
  intro j _
  rw [Polynomial.coeff_C_mul]
  exact (hP j).mul hp ((hZ.pow hp j) k)

/-- Freshman's Dream in `ℤ_{(p)}[X]`: `(P + Q)^p - (P^p + Q^p)` has all coefficients in `p ℤ_{(p)}`. -/
theorem PolyIsPIntegral.add_pow_prime_sub_isPDivisible {p : ℕ} (hp : Nat.Prime p)
    {P Q : ℚ[X]} (hP : PolyIsPIntegral p P) (hQ : PolyIsPIntegral p Q) (m : ℕ) :
    IsPDivisible p (((P + Q) ^ p - (P ^ p + Q ^ p)).coeff m) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_eq : p + 1 = (p - 1) + 1 + 1 := by omega
  have hp1 : (p - 1) + 1 = p := by omega
  rw [Commute.add_pow (Commute.all P Q) p, hp_eq, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [hp1, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_self, Nat.sub_self, Nat.sub_zero]
  have hcancel :
      (∑ k ∈ Finset.range (p - 1),
        P ^ (k + 1) * Q ^ (p - (k + 1)) * (p.choose (k + 1) : ℚ[X]) + Q ^ p + P ^ p) -
        (P ^ p + Q ^ p) =
      ∑ k ∈ Finset.range (p - 1),
        C (p.choose (k + 1) : ℚ) * (P ^ (k + 1) * Q ^ (p - (k + 1))) := by
    have hcongr : ∑ k ∈ Finset.range (p - 1),
        P ^ (k + 1) * Q ^ (p - (k + 1)) * (p.choose (k + 1) : ℚ[X]) =
        ∑ k ∈ Finset.range (p - 1),
        C (p.choose (k + 1) : ℚ) * (P ^ (k + 1) * Q ^ (p - (k + 1))) := by
      apply Finset.sum_congr rfl
      intro k _
      have hc : (p.choose (k + 1) : ℚ[X]) = C (p.choose (k + 1) : ℚ) := by simp
      rw [hc, mul_comm]
    rw [hcongr]
    ring
  rw [hcancel, Polynomial.finset_sum_coeff]
  apply IsPDivisible.sum hp
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_C_mul]
  have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hprod : IsPIntegral p ((P ^ (k + 1) * Q ^ (p - (k + 1))).coeff m) :=
    ((hP.pow hp (k + 1)).mul hp (hQ.pow hp (p - (k + 1)))) m
  refine ⟨(c : ℚ) * (P ^ (k + 1) * Q ^ (p - (k + 1))).coeff m,
    (IsPIntegral.of_int hp c).mul hp hprod, ?_⟩
  rw [hc]
  push_cast
  ring

/-- Iterated Freshman's Dream over a finite sum in `ℤ_{(p)}[X]`. -/
theorem sum_pow_prime_sub_isPDivisible {ι : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (F : ι → ℚ[X]) (hF : ∀ i ∈ s, PolyIsPIntegral p (F i)) (m : ℕ) :
    IsPDivisible p (((∑ i ∈ s, F i) ^ p - ∑ i ∈ s, (F i) ^ p).coeff m) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.ne_zero, sub_self, Polynomial.coeff_zero]
    exact IsPDivisible.zero hp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hFa : PolyIsPIntegral p (F a) := hF a (Finset.mem_cons_self a s)
    have hFs : PolyIsPIntegral p (∑ i ∈ s, F i) := by
      intro k
      rw [Polynomial.finset_sum_coeff]
      exact IsPIntegral.sum hp s _ (fun i hi => hF i (Finset.mem_cons_of_mem hi) k)
    have hstep1 := PolyIsPIntegral.add_pow_prime_sub_isPDivisible hp hFa hFs m
    have hstep2 := ih (fun i hi => hF i (Finset.mem_cons_of_mem hi))
    have hsplit :
        (((F a + ∑ i ∈ s, F i) ^ p - ((F a) ^ p + ∑ i ∈ s, (F i) ^ p)).coeff m) =
        (((F a + ∑ i ∈ s, F i) ^ p - ((F a) ^ p + (∑ i ∈ s, F i) ^ p)).coeff m) +
        ((((∑ i ∈ s, F i) ^ p - ∑ i ∈ s, (F i) ^ p)).coeff m) := by
      rw [← Polynomial.coeff_add]
      congr 1
      ring
    rw [hsplit]
    exact hstep1.add hp hstep2

/-- For every `j ≥ 1`, `p^j / j! ∈ p · ℤ_{(p)}` because `v_p(j!) < j` by Legendre's formula. -/
theorem pow_div_factorial_isPDivisible {p j : ℕ} (hp : Nat.Prime p) (hj : 1 ≤ j) :
    IsPDivisible p (((p : ℚ) ^ j) / (j.factorial : ℚ)) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hdig_pos : 0 < (p.digits j).sum := by
    have hne : p.digits j ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_pos : 0 < (p.digits j).getLast hne :=
      Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (by omega))
    exact lt_of_lt_of_le hlast_pos (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.getLast_mem hne))
  have hleg := sub_one_mul_padicValNat_factorial (p := p) j
  have hvp_lt : padicValNat p j.factorial < j := by
    have hp1 : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.one_lt
    have h1 : padicValNat p j.factorial ≤ (p - 1) * padicValNat p j.factorial :=
      Nat.le_mul_of_pos_left _ hp1
    omega
  set v := padicValNat p j.factorial
  obtain ⟨u, hu_eq⟩ : p ^ v ∣ j.factorial := pow_padicValNat_dvd
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu_eq
    exact Nat.factorial_ne_zero j hu_eq
  have hpu : ¬ (p ∣ u) := by
    intro hdiv
    obtain ⟨w, rfl⟩ := hdiv
    have hdvd_succ : p ^ (v + 1) ∣ j.factorial := ⟨w, by rw [hu_eq, pow_succ]; ring⟩
    have hle : v + 1 ≤ padicValNat p j.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp hdvd_succ
    omega
  refine ⟨((p ^ (j - v - 1) : ℕ) : ℚ) / (u : ℚ), ?_, ?_⟩
  · rw [isPIntegral_iff_exists_frac hp]
    exact ⟨(p ^ (j - v - 1) : ℕ), u, hu0, hpu, by simp⟩
  · have hpow_split : p ^ j = p ^ v * (p * p ^ (j - v - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hpowQ : ((p : ℚ) ^ j) = ((p : ℚ) ^ v) * ((p : ℚ) * (p : ℚ) ^ (j - v - 1)) := by
      exact_mod_cast hpow_split
    have huQ : (j.factorial : ℚ) = ((p : ℚ) ^ v) * (u : ℚ) := by exact_mod_cast hu_eq
    have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [hpowQ, huQ, mul_div_mul_left _ _ hpv0]
    push_cast
    ring

private lemma coeff_comp_X_pow (P : ℚ[X]) {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    (P.comp (X ^ p)).coeff r = if p ∣ r then P.coeff (r / p) else 0 := by
  have hXp0 : ((X : ℚ[X]) ^ p).coeff 0 = 0 :=
    coeff_pow_eq_zero_of_coeff_zero (by simp) (by omega : 0 < p)
  rw [coeff_comp_eq_sum_range_of_coeff_zero P (X ^ p) hXp0 (Nat.lt_succ_self r)]
  simp_rw [← pow_mul, Polynomial.coeff_X_pow]
  by_cases hd : p ∣ r
  · rw [if_pos hd]
    have hdiv_le : r / p < r + 1 := Nat.lt_succ_of_le (Nat.div_le_self r p)
    rw [Finset.sum_eq_single (r / p)]
    · rw [if_pos (Nat.mul_div_cancel' hd).symm, mul_one]
    · intro k _ hkr
      have hne : r ≠ p * k := by
        intro heq
        apply hkr
        rw [heq, Nat.mul_div_right k (by omega)]
      rw [if_neg hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hdiv_le) hnot
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro k _
    have hne : r ≠ p * k := fun heq => hd ⟨k, heq⟩
    rw [if_neg hne, mul_zero]

/-- **Dieudonné–Dwork `p`-Integrality of the Artin–Hasse Exponential**:
For every prime `p` and every `m : ℕ`, `[u^m] E_p(u) ∈ ℤ_{(p)}`. -/
theorem isPIntegral_artinHasseExpCoeff {p : ℕ} (hp : Nat.Prime p) :
    ∀ m : ℕ, IsPIntegral p (artinHasseExpCoeff p m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · unfold artinHasseExpCoeff
      rw [artinHasseExpPoly_coeff_zero hp.two_le 0]
      exact IsPIntegral.one hp
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hp2 : 2 ≤ p := hp.two_le
      let E := artinHasseExpPoly p m
      have hE_coeff : ∀ r ≤ m, E.coeff r = artinHasseExpCoeff p r :=
        fun r hr => artinHasseExpPoly_coeff_eq hp2 hr
      have hE0 : E.coeff 0 = 1 := artinHasseExpPoly_coeff_zero hp2 m
      let A : ℚ[X] := ∑ r ∈ Finset.range m, C (E.coeff r) * X ^ r
      let B : ℚ[X] := C (E.coeff m) * X ^ m
      have hA0 : A.coeff 0 = 1 := by
        simp only [A, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 0]
        · simp [hE0]
        · intro r _ hr0; simp [Ne.symm hr0]
        · intro h0; exact absurd (Finset.mem_range.mpr hm_pos) h0
      have hA_int : ∀ r ∈ Finset.range m, PolyIsPIntegral p (C (E.coeff r) * X ^ r) := by
        intro r hr k
        rw [Finset.mem_range] at hr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs
        · rw [mul_one, hE_coeff r (le_of_lt hr)]
          exact ih r hr
        · rw [mul_zero]
          exact IsPIntegral.zero hp
      have hEA : PolyEqUpTo (m + 1) E (B + A) := by
        intro j hj
        simp only [A, B, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjm
        · rw [if_pos rfl, mul_one]
          have hz : ∑ r ∈ Finset.range j, E.coeff r * (if j = r then (1 : ℚ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro r hr
            rw [if_neg (Nat.ne_of_gt (Finset.mem_range.mp hr)), mul_zero]
          rw [hz, add_zero]
        · rw [if_neg (Nat.ne_of_lt hjm), mul_zero, zero_add, Finset.sum_eq_single j]
          · simp
          · intro r _ hrj; simp [Ne.symm hrj]
          · intro hj_not; exact absurd (Finset.mem_range.mpr hjm) hj_not
      have hLHS_eq : (E ^ p).coeff m = (A ^ p).coeff m + (p : ℚ) * E.coeff m := by
        rw [(hEA.pow p) m (Nat.lt_succ_self m)]
        have hp_split : p + 1 = (p - 1) + 1 + 1 := by omega
        rw [Commute.add_pow (Commute.all B A) p, hp_split,
          Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [zero_add, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_one, Nat.choose_one_right, Nat.sub_zero]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finset_sum_coeff]
        have hhigh : ∑ k ∈ Finset.range (p - 1),
            (B ^ (k + 1 + 1) * A ^ (p - (k + 1 + 1)) *
              (p.choose (k + 1 + 1) : ℚ[X])).coeff m = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hBk : B ^ (k + 2) = C ((E.coeff m) ^ (k + 2)) * X ^ (m * (k + 2)) := by
            simp only [B, mul_pow, ← C_pow, ← pow_mul]
          have hdeg : m < m * (k + 2) := by
            calc m = m * 1 := (mul_one m).symm
              _ < m * (k + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
          have hform : B ^ (k + 1 + 1) * A ^ (p - (k + 1 + 1)) *
              (p.choose (k + 1 + 1) : ℚ[X]) =
              X ^ (m * (k + 2)) * (C ((E.coeff m) ^ (k + 2)) * A ^ (p - (k + 2)) *
                (p.choose (k + 2) : ℚ[X])) := by
            change B ^ (k + 2) * A ^ (p - (k + 2)) * (p.choose (k + 2) : ℚ[X]) = _
            rw [hBk]
            ring
          rw [hform, Polynomial.coeff_X_pow_mul']
          exact if_neg (not_le_of_gt hdeg)
        rw [hhigh, zero_add]
        have hk1 : (B * A ^ (p - 1) * (p : ℚ[X])).coeff m = (p : ℚ) * E.coeff m := by
          have hcast : (p : ℚ[X]) = C (p : ℚ) := by simp
          have hform : B * A ^ (p - 1) * C (p : ℚ) =
              X ^ m * (C ((p : ℚ) * E.coeff m) * A ^ (p - 1)) := by
            simp only [B, map_mul]
            ring
          rw [hcast, hform, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            Polynomial.coeff_C_mul, coeff_zero_pow A (p - 1), hA0, one_pow, mul_one]
        rw [hk1, add_comm]
      let F_frob : ℚ[X] := ∑ r ∈ Finset.range m, (C (E.coeff r) * X ^ r) ^ p
      have hAp_frob : IsPDivisible p ((A ^ p).coeff m - F_frob.coeff m) := by
        rw [← Polynomial.coeff_sub]
        exact sum_pow_prime_sub_isPDivisible hp (Finset.range m) _ hA_int m
      have hFfrob_coeff : F_frob.coeff m = if p ∣ m then (E.coeff (m / p)) ^ p else 0 := by
        simp only [F_frob, mul_pow, ← C_pow, ← pow_mul, Polynomial.finset_sum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hd : p ∣ m
        · rw [if_pos hd]
          have hdiv_lt : m / p < m := Nat.div_lt_self hm_pos hp.one_lt
          rw [Finset.sum_eq_single (m / p)]
          · rw [if_pos (by rw [mul_comm, Nat.mul_div_cancel' hd]), mul_one]
          · intro r _ hrm
            have hne : m ≠ r * p := by
              intro heq
              apply hrm
              rw [heq, Nat.mul_div_left r hp.pos]
            rw [if_neg hne, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
        · rw [if_neg hd]
          apply Finset.sum_eq_zero
          intro r _
          have hne : m ≠ r * p := fun heq => hd ⟨r, by rw [heq, mul_comm]⟩
          rw [if_neg hne, mul_zero]
      have hDwork_eq : (E ^ p).coeff m =
          (expTrunc m (C (p : ℚ) * X) * E.comp (X ^ p)).coeff m :=
        artinHasseExpPoly_pow_prime_eqUpTo hp2 m m (Nat.lt_succ_self m)
      have hEcomp_int : ∀ r ≤ m, IsPIntegral p ((E.comp (X ^ p)).coeff r) := by
        intro r hr
        rw [coeff_comp_X_pow E hp2 r]
        split_ifs with hd
        · have hdiv_lt : r / p < m :=
            lt_of_le_of_lt (Nat.div_le_div_right hr) (Nat.div_lt_self hm_pos hp.one_lt)
          rw [hE_coeff (r / p) (le_of_lt hdiv_lt)]
          exact ih (r / p) hdiv_lt
        · exact IsPIntegral.zero hp
      have hRHS_diff : IsPDivisible p
          ((expTrunc m (C (p : ℚ) * X) * E.comp (X ^ p)).coeff m -
            (if p ∣ m then E.coeff (m / p) else 0)) := by
        unfold expTrunc
        rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
        simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
          div_self, map_one, pow_zero, mul_one, one_mul, Polynomial.coeff_add]
        rw [coeff_comp_X_pow E hp2 m]
        have hsub_cancel :
            (∑ j ∈ Finset.range m,
              C (1 / ((j + 1).factorial : ℚ)) * (C (p : ℚ) * X) ^ (j + 1) *
                E.comp (X ^ p)).coeff m +
              (if p ∣ m then E.coeff (m / p) else 0) -
              (if p ∣ m then E.coeff (m / p) else 0) =
            (∑ j ∈ Finset.range m,
              C (((p : ℚ) ^ (j + 1)) / ((j + 1).factorial : ℚ)) *
                (X ^ (j + 1) * E.comp (X ^ p))).coeff m := by
          rw [add_sub_cancel_right]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, mul_assoc]
          congr 2
          ring
        rw [hsub_cancel, Polynomial.finset_sum_coeff]
        apply IsPDivisible.sum hp
        intro j _
        rw [Polynomial.coeff_C_mul]
        refine (pow_div_factorial_isPDivisible hp (Nat.succ_pos j)).mul_right hp ?_
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · exact hEcomp_int (m - (j + 1)) (Nat.sub_le m (j + 1))
        · exact IsPIntegral.zero hp
      have hFermat_diff : IsPDivisible p
          ((if p ∣ m then E.coeff (m / p) else 0) -
            (if p ∣ m then (E.coeff (m / p)) ^ p else 0)) := by
        by_cases hd : p ∣ m
        · rw [if_pos hd, if_pos hd]
          have hdiv_lt : m / p < m := Nat.div_lt_self hm_pos hp.one_lt
          have hi_int : IsPIntegral p (E.coeff (m / p)) := by
            rw [hE_coeff (m / p) (le_of_lt hdiv_lt)]
            exact ih (m / p) hdiv_lt
          have hneg := (hi_int.pow_prime_sub_self_isPDivisible hp).neg hp
          have hneg_eq : -((E.coeff (m / p)) ^ p - E.coeff (m / p)) =
              E.coeff (m / p) - (E.coeff (m / p)) ^ p := by ring
          rwa [hneg_eq] at hneg
        · rw [if_neg hd, if_neg hd, sub_self]
          exact IsPDivisible.zero hp
      have hpEm_div : IsPDivisible p ((p : ℚ) * E.coeff m) := by
        have hsum_div := (hRHS_diff.add hp hFermat_diff).sub hp hAp_frob
        have hlin :
            ((expTrunc m (C (p : ℚ) * X) * E.comp (X ^ p)).coeff m -
              (if p ∣ m then E.coeff (m / p) else 0)) +
              ((if p ∣ m then E.coeff (m / p) else 0) -
                (if p ∣ m then (E.coeff (m / p)) ^ p else 0)) -
              ((A ^ p).coeff m - F_frob.coeff m) =
            (p : ℚ) * E.coeff m := by
          rw [← hDwork_eq, hLHS_eq, hFfrob_coeff]
          ring
        rwa [hlin] at hsum_div
      rcases hpEm_div with ⟨y, hy_int, hy_eq⟩
      have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hEy : E.coeff m = y := mul_left_cancel₀ hpQ0 hy_eq
      rw [← hE_coeff m le_rfl, hEy]
      exact hy_int

theorem polyIsPIntegral_artinHasseExpTrunc {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    PolyIsPIntegral p (artinHasseExpTrunc p N) := by
  intro k
  unfold artinHasseExpTrunc
  rw [Polynomial.finset_sum_coeff]
  apply IsPIntegral.sum hp
  intro r _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · rw [mul_one]
    exact isPIntegral_artinHasseExpCoeff hp r
  · rw [mul_zero]
    exact IsPIntegral.zero hp

/-- Fixed-point tree iteration `T_0 = 0`, `T_{k + 1}(z) = z · G(T_k(z))`. -/
def treeIterPoly (G : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 0
  | k + 1 => X * G.comp (treeIterPoly G k)

theorem treeIterPoly_coeff_zero (G : ℚ[X]) : ∀ k : ℕ, (treeIterPoly G k).coeff 0 = 0
  | 0 => by simp [treeIterPoly]
  | k + 1 => by simp [treeIterPoly]

theorem treeIterPoly_step_eqUpTo (G : ℚ[X]) :
    ∀ k : ℕ, PolyEqUpTo (k + 1) (treeIterPoly G (k + 1)) (treeIterPoly G k)
  | 0 => by
    intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp [treeIterPoly]
  | k + 1 => by
    have ih := treeIterPoly_step_eqUpTo G k
    simp only [treeIterPoly]
    exact (PolyEqUpTo.comp_right G (treeIterPoly_coeff_zero G (k + 1))
      (treeIterPoly_coeff_zero G k) ih).X_mul_shift

theorem treeIterPoly_eqUpTo_of_le (G : ℚ[X]) :
    ∀ {k M : ℕ}, k ≤ M → PolyEqUpTo (k + 1) (treeIterPoly G M) (treeIterPoly G k) := by
  intro k M hkM
  induction M with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkM
    subst hk0
    exact PolyEqUpTo.refl 1 _
  | succ M ih =>
    rcases Nat.of_le_succ hkM with hle | rfl
    · exact ((treeIterPoly_step_eqUpTo G M).mono (Nat.add_le_add_right hle 1)).trans (ih hle)
    · exact PolyEqUpTo.refl (M + 2) _

theorem treeIterPoly_fixedPoint_eqUpTo (G : ℚ[X]) (M : ℕ) :
    PolyEqUpTo (M + 1) (treeIterPoly G M) (X * G.comp (treeIterPoly G M)) :=
  (treeIterPoly_step_eqUpTo G M).symm

theorem PolyIsPIntegral.treeIterPoly {p : ℕ} (hp : Nat.Prime p) {G : ℚ[X]}
    (hG : PolyIsPIntegral p G) : ∀ k : ℕ, PolyIsPIntegral p (treeIterPoly G k)
  | 0 => PolyIsPIntegral.zero hp
  | k + 1 => (PolyIsPIntegral.X hp).mul hp (hG.comp hp (PolyIsPIntegral.treeIterPoly hp hG k))

private lemma one_sub_mul_geom_sum (H : ℚ[X]) :
    ∀ M : ℕ, (1 - H) * (∑ j ∈ Finset.range M, H ^ j) = 1 - H ^ M
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum H M]
    ring

/-- **Polynomial Lagrange Inversion Theorem**:
For any `G : ℚ[X]` with `G(0) = 1` and every `1 ≤ n ≤ N`, the tree fixed-point polynomial
`T = treeIterPoly G N` (`T(z) ≡ z G(T(z)) (mod z^(N + 1))`) satisfies
`n · [z^n] T = [u^(n - 1)] (G(u)^n)`. -/
theorem polynomial_lagrange_inversion (G : ℚ[X]) (hG0 : G.coeff 0 = 1)
    {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (n : ℚ) * (treeIterPoly G N).coeff n = (G ^ n).coeff (n - 1) := by
  let M : ℕ := N + 2
  let T : ℚ[X] := treeIterPoly G M
  have hT_match : T.coeff n = (treeIterPoly G N).coeff n :=
    treeIterPoly_eqUpTo_of_le G (by omega : N ≤ M) n (Nat.lt_succ_of_le hnN)
  rw [← hT_match]
  have hT0 : T.coeff 0 = 0 := treeIterPoly_coeff_zero G M
  have hT_fp : PolyEqUpTo (M + 1) T (X * G.comp T) := treeIterPoly_fixedPoint_eqUpTo G M
  let H : ℚ[X] := 1 - G
  have hH0 : H.coeff 0 = 0 := by simp [H, hG0]
  let Q : ℚ[X] := ∑ j ∈ Finset.range M, H ^ j
  have hQ0 : Q.coeff 0 = 1 := by
    simp only [Q, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      exact coeff_pow_eq_zero_of_coeff_zero hH0 (Nat.pos_of_ne_zero hj0)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : 0 < M)) hnot
  have hGQ_eq : G * Q = 1 - H ^ M := by
    have h1H : 1 - H = G := by simp [H]
    rw [← h1H]
    exact one_sub_mul_geom_sum H M
  have hGQ : PolyEqUpTo M (G * Q) 1 := by
    intro j hj
    rw [hGQ_eq, Polynomial.coeff_sub, coeff_pow_eq_zero_of_coeff_zero hH0 hj, sub_zero]
  let Z : ℚ[X] := X * Q
  have hZ0 : Z.coeff 0 = 0 := by simp [Z]
  have hZ_der0 : Z.derivative.coeff 0 = 1 := by
    rw [Polynomial.coeff_derivative, zero_add]
    simp only [Z, mul_comm X Q, Polynomial.coeff_mul_X, hQ0, Nat.cast_zero, zero_add, mul_one]
  have hZG : PolyEqUpTo (M + 1) (Z * G) X := by
    have hmul : Z * G = X * (G * Q) := by simp only [Z]; ring
    rw [hmul]
    simpa using hGQ.X_mul_shift
  let W : ℚ[X] := T.comp Z
  have hW0 : W.coeff 0 = 0 := by rw [coeff_zero_comp_of_coeff_zero T Z hZ0, hT0]
  have hW_fp : PolyEqUpTo (M + 1) W (X * (Q * G.comp W)) := by
    have hcomp := PolyEqUpTo.comp_left (N := M + 1) Z hZ0 hT_fp
    have hrhs : (X * G.comp T).comp Z = X * (Q * G.comp W) := by
      rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc]
      simp only [Z, W]
      ring
    rwa [hrhs] at hcomp
  have hWX : ∀ r ≤ M + 1, PolyEqUpTo r W X := by
    intro r
    induction r with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ r ih =>
      intro hrM
      have hr : r ≤ M := Nat.le_of_succ_le_succ hrM
      have hGW : PolyEqUpTo r (G.comp W) G := by
        simpa [Polynomial.comp_X] using
          PolyEqUpTo.comp_right G hW0 (by simp) (ih (Nat.le_of_succ_le hrM))
      have hQGW : PolyEqUpTo r (Q * G.comp W) 1 := by
        refine ((PolyEqUpTo.refl r Q).mul hGW).trans ?_
        have hcomm : Q * G = G * Q := mul_comm Q G
        rw [hcomm]
        exact hGQ.mono hr
      have hshift : PolyEqUpTo (r + 1) (X * (Q * G.comp W)) X := by
        simpa using hQGW.X_mul_shift
      exact (hW_fp.mono hrM).trans hshift
  have hW_der : PolyEqUpTo M ((T.derivative.comp Z) * Z.derivative) 1 := by
    have hd := (hWX (M + 1) le_rfl).derivative
    simpa [W, Polynomial.derivative_comp, Polynomial.derivative_X, mul_comm] using hd
  have hGn_eq : (G ^ n * ((T.derivative.comp Z) * Z.derivative)).coeff (n - 1) =
      (G ^ n).coeff (n - 1) := by
    have hmul := ((PolyEqUpTo.refl M (G ^ n)).mul hW_der) (n - 1) (by omega : n - 1 < M)
    simpa using hmul
  have hTder_trunc : PolyEqUpTo M (T.derivative.comp Z)
      (∑ r ∈ Finset.range M, C (((r + 1 : ℕ) : ℚ) * T.coeff (r + 1)) * Z ^ r) := by
    intro j hj
    rw [coeff_comp_eq_sum_range_of_coeff_zero T.derivative Z hZ0 hj, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro r _
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    push_cast
    ring
  have hLHS_sum :
      (G ^ n * ((T.derivative.comp Z) * Z.derivative)).coeff (n - 1) =
      ∑ r ∈ Finset.range M,
        (((r + 1 : ℕ) : ℚ) * T.coeff (r + 1)) * (G ^ n * Z ^ r * Z.derivative).coeff (n - 1) := by
    have h1 := ((PolyEqUpTo.refl M (G ^ n)).mul
      (hTder_trunc.mul (PolyEqUpTo.refl M Z.derivative))) (n - 1) (by omega : n - 1 < M)
    rw [h1, Finset.sum_mul, Finset.mul_sum, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro r _
    have halg : G ^ n * (C (((r + 1 : ℕ) : ℚ) * T.coeff (r + 1)) * Z ^ r * Z.derivative) =
        C (((r + 1 : ℕ) : ℚ) * T.coeff (r + 1)) * (G ^ n * Z ^ r * Z.derivative) := by ring
    rw [halg, Polynomial.coeff_C_mul]
  have hZG_der : PolyEqUpTo M (Z.derivative * G + Z * G.derivative) 1 := by
    have hd := hZG.derivative
    simpa [Polynomial.derivative_mul, Polynomial.derivative_X] using hd
  rw [← hGn_eq, hLHS_sum]
  rw [Finset.sum_eq_single (n - 1)]
  · have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    rw [hn_sub]
    have hterm : G ^ n * Z ^ (n - 1) * Z.derivative =
        X ^ (n - 1) * ((G * Q) ^ (n - 1) * G * Z.derivative) := by
      have hGn : G ^ n = G ^ (n - 1) * G := by
        conv_lhs => rw [← hn_sub, pow_succ]
      simp only [Z, hGn, mul_pow]
      ring
    rw [hterm, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      poly_coeff_mul_zero, poly_coeff_mul_zero,
      coeff_zero_pow (G * Q) (n - 1), hGQ 0 (by omega), Polynomial.coeff_one_zero, one_pow,
      hG0, hZ_der0, mul_one, mul_one, mul_one]
  · intro r hrM hr_ne
    rw [Finset.mem_range] at hrM
    rcases lt_trichotomy r (n - 1) with hr_lt | hr_eq | hr_gt
    · set m : ℕ := (n - 1) - r
      have hm_pos : 1 ≤ m := by omega
      have hmr : m + r = n - 1 := by omega
      have hnm : n = r + (m + 1) := by omega
      have hmM : m < M := by omega
      have hterm : G ^ n * Z ^ r * Z.derivative =
          X ^ r * ((G * Q) ^ r * (G ^ (m + 1) * Z.derivative)) := by
        rw [hnm, pow_add]
        simp only [Z, mul_pow]
        ring
      have hred1 : (G ^ n * Z ^ r * Z.derivative).coeff (n - 1) =
          (G ^ (m + 1) * Z.derivative).coeff m := by
        rw [hterm, ← hmr, Polynomial.coeff_X_pow_mul]
        have h2 := ((hGQ.pow r).mul (PolyEqUpTo.refl M (G ^ (m + 1) * Z.derivative))) m hmM
        simpa using h2
      have hred2 : PolyEqUpTo M (G ^ (m + 1) * Z.derivative)
          (G ^ m - X * (G ^ (m - 1) * G.derivative)) := by
        have hmul := (PolyEqUpTo.refl M (G ^ m)).mul hZG_der
        have hZG_m : PolyEqUpTo M ((Z * G) * (G ^ (m - 1) * G.derivative))
            (X * (G ^ (m - 1) * G.derivative)) :=
          (hZG.mono (Nat.le_succ M)).mul (PolyEqUpTo.refl M _)
        intro j hj
        have hj1 := hmul j hj
        have hj2 := hZG_m j hj
        have halg1 : G ^ m * (Z.derivative * G + Z * G.derivative) =
            G ^ (m + 1) * Z.derivative + (Z * G) * (G ^ (m - 1) * G.derivative) := by
          have hGm : G ^ m * G = G ^ (m + 1) := (pow_succ G m).symm
          have hGm2 : G ^ m = G * G ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
          calc G ^ m * (Z.derivative * G + Z * G.derivative)
              = (G ^ m * G) * Z.derivative + Z * G ^ m * G.derivative := by ring
            _ = G ^ (m + 1) * Z.derivative + Z * (G * G ^ (m - 1)) * G.derivative := by
                rw [hGm]; conv_lhs => rhs; rw [hGm2]
            _ = G ^ (m + 1) * Z.derivative + (Z * G) * (G ^ (m - 1) * G.derivative) := by ring
        rw [halg1, mul_one, Polynomial.coeff_add] at hj1
        rw [Polynomial.coeff_sub]
        linarith
      have hGm_der : (G ^ m).derivative = C (m : ℚ) * (G ^ (m - 1) * G.derivative) := by
        rw [Polynomial.derivative_pow, mul_assoc]
      have hvanish : (G ^ (m + 1) * Z.derivative).coeff m = 0 := by
        rw [hred2 m hmM, Polynomial.coeff_sub]
        have hmQ0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hinv : G ^ (m - 1) * G.derivative = C (1 / (m : ℚ)) * (G ^ m).derivative := by
          rw [hGm_der, ← mul_assoc, ← map_mul, one_div_mul_cancel hmQ0, map_one, one_mul]
        rw [hinv]
        have hcomm : X * (C (1 / (m : ℚ)) * (G ^ m).derivative) =
            C (1 / (m : ℚ)) * ((G ^ m).derivative * X) := by ring
        have hm_split : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        rw [hcomm, Polynomial.coeff_C_mul]
        conv_lhs => rhs; rhs; rw [hm_split]
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative, ← hm_split]
        field_simp
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      rw [hred1, hvanish, mul_zero]
    · exact absurd hr_eq hr_ne
    · have hterm : G ^ n * Z ^ r * Z.derivative =
          X ^ r * (G ^ n * Q ^ r * Z.derivative) := by
        simp only [Z, mul_pow]
        ring
      rw [hterm, Polynomial.coeff_X_pow_mul', if_neg (not_le_of_gt hr_gt), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega : n - 1 < M)) hnot

/-- The `n`-th rational Artin–Hasse tree coefficient `t_{p, n} = [z^n] T_p(z)` from the
fixed-point equation `T_p(z) = z · E_p(T_p(z))`. -/
def artinHasseTreeRat (p n : ℕ) : ℚ :=
  if n = 0 then 0 else (treeIterPoly (artinHasseExpTrunc p n) n).coeff n

/-- Scaled Artin–Hasse tree count `τ_p(n) = n! · t_{p, n}` over `ℚ`. -/
def artinHasseTreeTauRat (p n : ℕ) : ℚ :=
  (n.factorial : ℚ) * artinHasseTreeRat p n

/-- **Dieudonné–Dwork `p`-Integrality of the Artin–Hasse Tree Series**:
For every prime `p` and every `n : ℕ`, `t_{p, n} ∈ ℤ_{(p)}`. -/
theorem isPIntegral_artinHasseTreeRat {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    IsPIntegral p (artinHasseTreeRat p n) := by
  unfold artinHasseTreeRat
  split_ifs
  · exact IsPIntegral.zero hp
  · exact (PolyIsPIntegral.treeIterPoly hp (polyIsPIntegral_artinHasseExpTrunc hp n) n) n

/-- Lagrange-inversion identity `τ_p(n) = (n - 1)! · [u^(n - 1)] (E_p(u)^n)`. -/
theorem artinHasseTreeTauRat_eq_lagrange {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    artinHasseTreeTauRat p n =
      ((n - 1).factorial : ℚ) * ((artinHasseExpPoly p n) ^ n).coeff (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  unfold artinHasseTreeTauRat artinHasseTreeRat
  rw [if_neg hn0]
  have hfac : (n.factorial : ℚ) = ((n - 1).factorial : ℚ) * (n : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hfac, mul_assoc,
    polynomial_lagrange_inversion (artinHasseExpTrunc p n) (artinHasseExpTrunc_coeff_zero hp n)
      hn le_rfl]
  rw [((artinHasseExpTrunc_eqUpTo hp n).pow n) (n - 1) (by omega)]

/-- Finite set of base-`p` weight partitions `c : Fin n → ℕ` satisfying
`∑_{k = 0}^{n - 1} c_k p^k = n - 1` (with `c_k < n`). -/
def artinHassePartitions (p n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range n)).filter
    (fun c => (∑ k : Fin n, c k * p ^ (k : ℕ)) = n - 1)

private lemma prod_C_mul_X_pow {ι : Type*} (s : Finset ι) (a : ι → ℚ) (e : ι → ℕ) :
    (∏ i ∈ s, (C (a i) * X ^ (e i))) = C (∏ i ∈ s, a i) * X ^ (∑ i ∈ s, e i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ih, map_mul, pow_add]
    ring

private lemma prod_factorial_dvd_factorial_sum {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    (∏ i ∈ s, (c i).factorial) ∣ (∑ i ∈ s, c i).factorial := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    obtain ⟨m, hm⟩ := ih
    have hchoose := Nat.choose_mul_factorial_mul_factorial
      (Nat.le_add_right (c x) (∑ i ∈ s, c i))
    rw [Nat.add_sub_cancel_left] at hchoose
    refine ⟨m * (c x + ∑ i ∈ s, c i).choose (c x), ?_⟩
    rw [← hchoose, hm]
    ring

/-- Multinomial factorial divisibility for any partition `c ∈ artinHassePartitions p n`:
`(∏_k (c_k)!) * ((n - 1) - ∑_k c_k)! ∣ (n - 1)!`. -/
theorem artinHassePartition_factorial_dvd {p n : ℕ} (hp : 2 ≤ p) {c : Fin n → ℕ}
    (hc : c ∈ artinHassePartitions p n) :
    (∑ k : Fin n, c k) ≤ n - 1 ∧
      ((∏ k : Fin n, (c k).factorial) * ((n - 1) - ∑ k : Fin n, c k).factorial) ∣
        (n - 1).factorial := by
  have hsum_eq : (∑ k : Fin n, c k * p ^ (k : ℕ)) = n - 1 := (Finset.mem_filter.mp hc).2
  have hle : (∑ k : Fin n, c k) ≤ n - 1 := by
    rw [← hsum_eq]
    apply Finset.sum_le_sum
    intro k _
    exact Nat.le_mul_of_pos_right (c k) (Nat.pow_pos (by omega))
  obtain ⟨m, hm⟩ := prod_factorial_dvd_factorial_sum Finset.univ c
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  refine ⟨hle, ⟨m * (n - 1).choose (∑ k : Fin n, c k), ?_⟩⟩
  rw [← hchoose, hm]
  ring

private lemma prod_pow_eq_pow_sum_rat {ι : Type*} (s : Finset ι) (a : ℚ) (e : ι → ℕ) :
    (∏ i ∈ s, a ^ (e i)) = a ^ (∑ i ∈ s, e i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add, ih]

/-- **Exact Multinomial Lagrange Expansion of `τ_p(n)`**:
For `p ≥ 2` and `n ≥ 1`,
`τ_p(n) = ∑_{∑ c_k p^k = n - 1} (((n - 1)! / ∏_k c_k!) · n^(∑_k c_k)) / p^(∑_k k c_k)`. -/
theorem artinHasseTreeTauRat_eq_multinomial_sum {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    artinHasseTreeTauRat p n =
      ∑ c ∈ artinHassePartitions p n,
        ((((((n - 1).factorial / ∏ k : Fin n, (c k).factorial : ℕ) : ℚ)) *
          (n : ℚ) ^ (∑ k : Fin n, c k)) /
          ((p : ℚ) ^ (∑ k : Fin n, (k : ℕ) * c k))) := by
  rw [artinHasseTreeTauRat_eq_lagrange hp hn]
  have hL0 : (artinHasseLogPoly p n).coeff 0 = 0 := artinHasseLogPoly_coeff_zero hp n
  have hpow : ((artinHasseExpPoly p n) ^ n).coeff (n - 1) =
      (expTrunc n (C (n : ℚ) * artinHasseLogPoly p n)).coeff (n - 1) :=
    expTrunc_pow_eqUpTo n hL0 n (n - 1) (by omega)
  rw [hpow]
  let f : Fin n → ℚ[X] := fun k => C ((n : ℚ) / (p : ℚ) ^ (k : ℕ)) * X ^ (p ^ (k : ℕ))
  have hf0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), (f k).coeff 0 = 0 := by
    intro k _
    have hpk : 0 < p ^ (k : ℕ) := Nat.pow_pos (by omega)
    dsimp only [f]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hpk), mul_zero]
  have hlog_trunc : PolyEqUpTo n (C (n : ℚ) * artinHasseLogPoly p n) (∑ k : Fin n, f k) := by
    intro j hj
    unfold artinHasseLogPoly
    rw [Finset.mul_sum, Finset.sum_range_succ, Polynomial.coeff_add]
    have htail : (C (n : ℚ) * (C (1 / (p : ℚ) ^ n) * X ^ (p ^ n))).coeff j = 0 := by
      have hjn : j < p ^ n := lt_of_lt_of_le hj (le_of_lt (pow_gt_self_of_two_le hp n))
      rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (Nat.ne_of_lt hjn), mul_zero]
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, ← mul_assoc, ← map_mul, div_eq_mul_inv, one_mul]
  have hexp_prod : PolyEqUpTo n (expTrunc n (C (n : ℚ) * artinHasseLogPoly p n))
      (∏ k : Fin n, expTrunc n (f k)) :=
    (hlog_trunc.expTrunc_congr (Nat.le_succ n)).trans
      ((expTrunc_sum_eqUpTo n Finset.univ f hf0).mono (Nat.le_succ n))
  let g : Fin n → ℚ[X] := fun k =>
    ∑ c ∈ Finset.range n,
      C ((((n : ℚ) / (p : ℚ) ^ (k : ℕ)) ^ c) / (c.factorial : ℚ)) * X ^ (c * p ^ (k : ℕ))
  have hfg : ∀ k ∈ (Finset.univ : Finset (Fin n)), PolyEqUpTo n (expTrunc n (f k)) (g k) := by
    intro k _ j hj
    unfold expTrunc
    rw [Finset.sum_range_succ, Polynomial.coeff_add]
    have hfk_pow : ∀ c : ℕ, C (1 / (c.factorial : ℚ)) * (f k) ^ c =
        C ((((n : ℚ) / (p : ℚ) ^ (k : ℕ)) ^ c) / (c.factorial : ℚ)) *
          X ^ (c * p ^ (k : ℕ)) := by
      intro c
      simp only [f, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← map_mul]
      congr 2
      · ring
      · rw [mul_comm]
    simp_rw [hfk_pow]
    have htail :
        (C ((((n : ℚ) / (p : ℚ) ^ (k : ℕ)) ^ n) / (n.factorial : ℚ)) *
          X ^ (n * p ^ (k : ℕ))).coeff j = 0 := by
      have hdeg : n ≤ n * p ^ (k : ℕ) := Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))
      have hjdeg : j < n * p ^ (k : ℕ) := lt_of_lt_of_le hj hdeg
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hjdeg), mul_zero]
    rw [htail, add_zero]
  have hprod_g := (hexp_prod.trans (PolyEqUpTo.prod Finset.univ hfg)) (n - 1) (by omega)
  rw [hprod_g]
  simp only [g]
  rw [Finset.prod_univ_sum, Polynomial.finset_sum_coeff, Finset.mul_sum]
  simp_rw [prod_C_mul_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hfilter_rw :
      (∑ c ∈ Fintype.piFinset (fun _ : Fin n => Finset.range n),
        ((n - 1).factorial : ℚ) *
          ((∏ i : Fin n, (((n : ℚ) / (p : ℚ) ^ (i : ℕ)) ^ (c i)) / ((c i).factorial : ℚ)) *
            if n - 1 = ∑ i : Fin n, c i * p ^ (i : ℕ) then 1 else 0)) =
      ∑ c ∈ artinHassePartitions p n,
        ((n - 1).factorial : ℚ) *
          (∏ i : Fin n, (((n : ℚ) / (p : ℚ) ^ (i : ℕ)) ^ (c i)) / ((c i).factorial : ℚ)) := by
    unfold artinHassePartitions
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases heq : (∑ i : Fin n, c i * p ^ (i : ℕ)) = n - 1
    · rw [if_pos heq, if_pos heq.symm, mul_one]
    · have hne : ¬ (n - 1 = ∑ i : Fin n, c i * p ^ (i : ℕ)) := fun h => heq h.symm
      rw [if_neg heq, if_neg hne, mul_zero, mul_zero]
  rw [hfilter_rw]
  apply Finset.sum_congr rfl
  intro c hc
  have hdvd : (∏ k : Fin n, (c k).factorial) ∣ (n - 1).factorial :=
    dvd_trans ⟨_, rfl⟩ (artinHassePartition_factorial_dvd hp hc).2
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpf0 : ((∏ k : Fin n, (c k).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun k _ => Nat.factorial_ne_zero (c k)))
  have hdiv_cast : (((n - 1).factorial / ∏ k : Fin n, (c k).factorial : ℕ) : ℚ) =
      ((n - 1).factorial : ℚ) / ((∏ k : Fin n, (c k).factorial : ℕ) : ℚ) :=
    Nat.cast_div hdvd hpf0
  have hprod_rat :
      (∏ i : Fin n, (((n : ℚ) / (p : ℚ) ^ (i : ℕ)) ^ (c i)) / ((c i).factorial : ℚ)) =
      ((n : ℚ) ^ (∑ i : Fin n, c i)) /
        (((p : ℚ) ^ (∑ i : Fin n, (i : ℕ) * c i)) *
          ((∏ i : Fin n, (c i).factorial : ℕ) : ℚ)) := by
    simp_rw [div_pow, div_div, ← pow_mul]
    rw [Finset.prod_div_distrib, prod_pow_eq_pow_sum_rat, Finset.prod_mul_distrib,
        prod_pow_eq_pow_sum_rat]
    push_cast
    rfl
  rw [hprod_rat, hdiv_cast]
  field_simp

/-- The Cayley single-slot partition `c_0 = n - 1`, `c_k = 0` (`k ≥ 1`). -/
def cayleyBasePartition (n : ℕ) : Fin n → ℕ :=
  fun k => if (k : ℕ) = 0 then n - 1 else 0

theorem cayleyBasePartition_mem {p n : ℕ} (hn : 1 ≤ n) :
    cayleyBasePartition n ∈ artinHassePartitions p n := by
  have hn0 : 0 < n := hn
  rw [artinHassePartitions, Finset.mem_filter]
  refine ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro k
    rw [Finset.mem_range]
    unfold cayleyBasePartition
    split_ifs <;> omega
  · rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp [cayleyBasePartition]
    · intro k _ hk0
      have hne : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
      simp [cayleyBasePartition, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-- Scaled Artin–Hasse tree count `τ_p(n) = n! · t_{p, n}` as a natural number. -/
def artinHasseTreeTau (p n : ℕ) : ℕ :=
  (artinHasseTreeTauRat p n).num.toNat

/-- **Exact Positive Integrality & Self-Prime Dwork Valuation Bound for `τ_p(n)`**:
For every prime `p` and every `n ≥ 1`:
1. `artinHasseTreeTauRat p n` is a strictly positive integer (`0 < artinHasseTreeTau p n` and
   `(artinHasseTreeTau p n : ℚ) = artinHasseTreeTauRat p n`);
2. `v_p(n!) ≤ v_p(τ_p(n))` (Dwork self-prime concentration). -/
theorem artinHasseTreeTau_pos_and_selfPrime_bound {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    0 < artinHasseTreeTau p n ∧
      (artinHasseTreeTau p n : ℚ) = artinHasseTreeTauRat p n ∧
      padicValNat p n.factorial ≤ padicValNat p (artinHasseTreeTau p n) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  -- 1. No p in denominator of artinHasseTreeTauRat p n
  have htau_pint : IsPIntegral p (artinHasseTreeTauRat p n) :=
    (IsPIntegral.of_int hp (n.factorial : ℤ)).mul hp (isPIntegral_artinHasseTreeRat hp n)
  -- 2. Clearing p^M gives a natural number, so denominator divides p^M
  let M : ℕ := n * n * n
  have hexp_le : ∀ c ∈ artinHassePartitions p n, (∑ k : Fin n, (k : ℕ) * c k) ≤ M := by
    intro c hc
    have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
    calc ∑ k : Fin n, (k : ℕ) * c k
        ≤ ∑ _k : Fin n, n * n := by
          apply Finset.sum_le_sum
          intro k _
          have hck : c k < n := Finset.mem_range.mp (hmem k)
          exact Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt hck)
      _ = n * (n * n) := by simp
      _ = M := by ring
  let termNat : (Fin n → ℕ) → ℕ := fun c =>
    ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) *
      (n ^ (∑ k : Fin n, c k)) * (p ^ (M - ∑ k : Fin n, (k : ℕ) * c k))
  have hclear : ((p ^ M : ℕ) : ℚ) * artinHasseTreeTauRat p n =
      ((∑ c ∈ artinHassePartitions p n, termNat c : ℕ) : ℚ) := by
    rw [artinHasseTreeTauRat_eq_multinomial_sum hp.two_le hn, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro c hc
    have hle := hexp_le c hc
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow_split : (p : ℚ) ^ M =
        (p : ℚ) ^ (M - ∑ k : Fin n, (k : ℕ) * c k) *
          (p : ℚ) ^ (∑ k : Fin n, (k : ℕ) * c k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [termNat]
    push_cast
    rw [hpow_split]
    field_simp
  have hden_one : (artinHasseTreeTauRat p n).den = 1 := by
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hden_dvd_pM : (artinHasseTreeTauRat p n).den ∣ p ^ M := by
      let S_nat := ∑ c ∈ artinHassePartitions p n, termNat c
      have hrat : artinHasseTreeTauRat p n = (S_nat : ℚ) / ((p ^ M : ℕ) : ℚ) := by
        have hpM0 : ((p ^ M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero M hp.ne_zero)
        rw [eq_div_iff hpM0, mul_comm]
        exact hclear
      have hdivInt : (S_nat : ℚ) / ((p ^ M : ℕ) : ℚ) = Rat.divInt (S_nat : ℤ) ((p ^ M : ℕ) : ℤ) := by
        rw [Rat.divInt_eq_div]
        simp
      rw [hrat, hdivInt]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd (S_nat : ℤ) ((p ^ M : ℕ) : ℤ))
    have hqp : q = p := (hp.dvd_iff_eq hq_prime.ne_one).mp
      (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hden_dvd_pM)) |>.symm
    subst hqp
    exact htau_pint hq_dvd
  -- 3. Strict positivity via Cayley partition term
  have htau_pos : 0 < artinHasseTreeTauRat p n := by
    rw [artinHasseTreeTauRat_eq_multinomial_sum hp.two_le hn]
    have hcay := cayleyBasePartition_mem (p := p) hn
    have hterm_pos : ∀ c ∈ artinHassePartitions p n,
        0 < (((((n - 1).factorial / ∏ k : Fin n, (c k).factorial : ℕ) : ℚ)) *
          (n : ℚ) ^ (∑ k : Fin n, c k)) /
          ((p : ℚ) ^ (∑ k : Fin n, (k : ℕ) * c k)) := by
      intro c hc
      have hdvd : (∏ k : Fin n, (c k).factorial) ∣ (n - 1).factorial :=
        dvd_trans ⟨_, rfl⟩ (artinHassePartition_factorial_dvd hp.two_le hc).2
      have hq_pos : 0 < (n - 1).factorial / ∏ k : Fin n, (c k).factorial :=
        Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
          (Finset.prod_pos (fun k _ => Nat.factorial_pos _))
      have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
      have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
      positivity
    exact Finset.sum_pos (fun c hc => hterm_pos c hc) ⟨cayleyBasePartition n, hcay⟩
  have hnum_pos : 0 < (artinHasseTreeTauRat p n).num := Rat.num_pos.mpr htau_pos
  have hcast : (artinHasseTreeTau p n : ℚ) = artinHasseTreeTauRat p n := by
    unfold artinHasseTreeTau
    conv_rhs => rw [← Rat.num_div_den (artinHasseTreeTauRat p n), hden_one]
    simp only [Nat.cast_one, div_one]
    have htoNat : ((artinHasseTreeTauRat p n).num.toNat : ℤ) = (artinHasseTreeTauRat p n).num :=
      Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast htoNat
  have hnat_pos : 0 < artinHasseTreeTau p n := by
    by_contra hle0
    have hz : artinHasseTreeTau p n = 0 := Nat.eq_zero_of_not_pos hle0
    rw [hz, Nat.cast_zero] at hcast
    linarith
  -- 4. Self-prime valuation bound v_p(n!) ≤ v_p(τ_p(n))
  have hvp : padicValNat p n.factorial ≤ padicValNat p (artinHasseTreeTau p n) := by
    rcases (isPIntegral_iff_exists_frac hp (artinHasseTreeRat p n)).mp
      (isPIntegral_artinHasseTreeRat hp n) with ⟨a, b, hb0, hpb, hab⟩
    have htau_eq : (artinHasseTreeTau p n : ℚ) * (b : ℚ) = (n.factorial : ℚ) * (a : ℚ) := by
      rw [hcast]
      unfold artinHasseTreeTauRat
      rw [hab]
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      field_simp
    have ha_nonneg : 0 ≤ a := by
      have hlhs_pos : (0 : ℚ) < (artinHasseTreeTau p n : ℚ) * (b : ℚ) :=
        mul_pos (Nat.cast_pos.mpr hnat_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0))
      rw [htau_eq] at hlhs_pos
      have hnfac_pos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have haQ : (0 : ℚ) < (a : ℚ) := (mul_pos_iff_of_pos_left hnfac_pos).mp hlhs_pos
      exact le_of_lt (Int.cast_pos.mp haQ)
    have hnat_eq : artinHasseTreeTau p n * b = n.factorial * a.toNat := by
      have hZ : (artinHasseTreeTau p n : ℤ) * (b : ℤ) = (n.factorial : ℤ) * a := by
        exact_mod_cast htau_eq
      have ha_toNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
      rw [← ha_toNat] at hZ
      exact_mod_cast hZ
    have ha_ne0 : a.toNat ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hnat_eq
      exact mul_ne_zero (Nat.ne_of_gt hnat_pos) hb0 hnat_eq
    have hvp_b : padicValNat p b = 0 := padicValNat.eq_zero_of_not_dvd hpb
    have hv_eq := congrArg (padicValNat p) hnat_eq
    rw [padicValNat.mul (Nat.ne_of_gt hnat_pos) hb0,
        padicValNat.mul (Nat.factorial_ne_zero n) ha_ne0, hvp_b, add_zero] at hv_eq
    omega
  exact ⟨hnat_pos, hcast, hvp⟩

/-!
## 2. Sharpened Small-Prime Factorial Congruence `τ_p(n) ≡ n^(n - 1) (mod (p - 1)!)` & Annihilation (`q < p`)
-/

/-- **Sharpened Universal Small-Prime Factorial Congruence**:
For **every** prime `p` and **every** `n ≥ 1`,
`τ_p(n) ≡ n^(n - 1) (mod (p - 1)!)`. -/
theorem artinHasseTreeTau_mod_pred_factorial {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    ((p - 1).factorial : ℤ) ∣ ((artinHasseTreeTau p n : ℤ) - (n : ℤ) ^ (n - 1)) ∧
      artinHasseTreeTau p n ≡ n ^ (n - 1) [MOD (p - 1).factorial] := by
  rcases artinHasseTreeTau_pos_and_selfPrime_bound hp hn with ⟨_, hcast, _⟩
  let M : ℕ := n * n * n
  have hexp_le : ∀ c ∈ artinHassePartitions p n, (∑ k : Fin n, (k : ℕ) * c k) ≤ M := by
    intro c hc
    have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
    calc ∑ k : Fin n, (k : ℕ) * c k
        ≤ ∑ _k : Fin n, n * n := Finset.sum_le_sum (fun k _ =>
          Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt (Finset.mem_range.mp (hmem k))))
      _ = M := by simp [M]; ring
  let termNat : (Fin n → ℕ) → ℕ := fun c =>
    ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) *
      (n ^ (∑ k : Fin n, c k)) * (p ^ (M - ∑ k : Fin n, (k : ℕ) * c k))
  have hclear_Q : ((p ^ M : ℕ) : ℚ) * (artinHasseTreeTau p n : ℚ) =
      ((∑ c ∈ artinHassePartitions p n, termNat c : ℕ) : ℚ) := by
    rw [hcast, artinHasseTreeTauRat_eq_multinomial_sum hp.two_le hn, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro c hc
    have hle := hexp_le c hc
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow_split : (p : ℚ) ^ M =
        (p : ℚ) ^ (M - ∑ k : Fin n, (k : ℕ) * c k) *
          (p : ℚ) ^ (∑ k : Fin n, (k : ℕ) * c k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [termNat]
    push_cast
    rw [hpow_split]
    field_simp
  have hclear_N : p ^ M * artinHasseTreeTau p n =
      ∑ c ∈ artinHassePartitions p n, termNat c := by
    exact_mod_cast hclear_Q
  -- Split off the Cayley partition c_0 = n - 1, c_k = 0 (k ≥ 1)
  have hcay_mem : cayleyBasePartition n ∈ artinHassePartitions p n := cayleyBasePartition_mem hn
  have hcay_val : termNat (cayleyBasePartition n) = p ^ M * n ^ (n - 1) := by
    have hn0 : 0 < n := hn
    have hsum_c : (∑ k : Fin n, cayleyBasePartition n k) = n - 1 := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp [cayleyBasePartition]
      · intro k _ hk0
        have hne : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [cayleyBasePartition, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum_kc : (∑ k : Fin n, (k : ℕ) * cayleyBasePartition n k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0]
      · simp [cayleyBasePartition, hk0]
    have hprod_fac : (∏ k : Fin n, (cayleyBasePartition n k).factorial) = (n - 1).factorial := by
      rw [Finset.prod_eq_single ⟨0, hn0⟩]
      · simp [cayleyBasePartition]
      · intro k _ hk0
        have hne : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [cayleyBasePartition, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp only [termNat, hprod_fac, hsum_c, hsum_kc, Nat.sub_zero,
      Nat.div_self (Nat.factorial_pos _), one_mul]
    ring
  -- Every non-Cayley partition is divisible by (p - 1)!
  have hoff_dvd : ∀ c ∈ (artinHassePartitions p n).erase (cayleyBasePartition n),
      (p - 1).factorial ∣ termNat c := by
    intro c hc_er
    rcases Finset.mem_erase.mp hc_er with ⟨hc_ne, hc⟩
    have hsum_eq : (∑ k : Fin n, c k * p ^ (k : ℕ)) = n - 1 := (Finset.mem_filter.mp hc).2
    have hexists_pos : ∃ k : Fin n, 1 ≤ (k : ℕ) ∧ 1 ≤ c k := by
      by_contra hall
      push_neg at hall
      apply hc_ne
      funext k
      by_cases hk0 : (k : ℕ) = 0
      · have h0 : k = ⟨0, hn⟩ := Fin.ext hk0
        subst h0
        have hrest : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
            c j * p ^ (j : ℕ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj_ne : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hcj0 : c j = 0 := Nat.lt_one_iff.mp (hall j (Nat.pos_of_ne_zero hj_ne))
          simp [hcj0]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun j : Fin n => c j * p ^ (j : ℕ)) (Finset.mem_univ ⟨0, hn⟩)
        rw [hrest, add_zero] at hsplit
        simp only [pow_zero, mul_one] at hsplit
        rw [hsplit, hsum_eq]
        simp [cayleyBasePartition]
      · have hcj0 : c k = 0 := Nat.lt_one_iff.mp (hall k (Nat.pos_of_ne_zero hk0))
        simp [cayleyBasePartition, hk0, hcj0]
    obtain ⟨k₀, hk₀_pos, hck₀_pos⟩ := hexists_pos
    have hr_ge : p - 1 ≤ (n - 1) - ∑ k : Fin n, c k := by
      have hdiff : (n - 1) - ∑ k : Fin n, c k =
          ∑ k : Fin n, c k * (p ^ (k : ℕ) - 1) := by
        have hle_each : ∀ k : Fin n, c k ≤ c k * p ^ (k : ℕ) :=
          fun k => Nat.le_mul_of_pos_right (c k) (Nat.pow_pos hp.pos)
        rw [← hsum_eq, ← Finset.sum_tsub_distrib _ (fun k _ => hle_each k)]
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hdiff]
      have hsingle : c k₀ * (p ^ (k₀ : ℕ) - 1) ≤ ∑ k : Fin n, c k * (p ^ (k : ℕ) - 1) :=
        Finset.single_le_sum (f := fun k : Fin n => c k * (p ^ (k : ℕ) - 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
      have hpk₀ : p ≤ p ^ (k₀ : ℕ) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k₀ : ℕ) := Nat.pow_le_pow_right hp.pos hk₀_pos
      calc p - 1 = 1 * (p - 1) := (one_mul _).symm
        _ ≤ c k₀ * (p ^ (k₀ : ℕ) - 1) := Nat.mul_le_mul hck₀_pos (Nat.sub_le_sub_right hpk₀ 1)
        _ ≤ ∑ k : Fin n, c k * (p ^ (k : ℕ) - 1) := hsingle
    have hfac_dvd_r : (p - 1).factorial ∣ ((n - 1) - ∑ k : Fin n, c k).factorial :=
      Nat.factorial_dvd_factorial hr_ge
    obtain ⟨_, hmult_dvd⟩ := artinHassePartition_factorial_dvd hp.two_le hc
    obtain ⟨w, hw⟩ := hmult_dvd
    have hr_dvd_quot : ((n - 1) - ∑ k : Fin n, c k).factorial ∣
        ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) := by
      refine ⟨w, ?_⟩
      have hpos_prod : 0 < ∏ k : Fin n, (c k).factorial :=
        Finset.prod_pos (fun k _ => Nat.factorial_pos _)
      have hmul_eq : (n - 1).factorial =
          (∏ k : Fin n, (c k).factorial) *
            (((n - 1) - ∑ k : Fin n, c k).factorial * w) := by
        rw [hw]; ring
      rw [hmul_eq, Nat.mul_div_right _ hpos_prod]
    exact dvd_trans hfac_dvd_r (dvd_trans hr_dvd_quot
      ⟨(n ^ (∑ k : Fin n, c k)) * (p ^ (M - ∑ k : Fin n, (k : ℕ) * c k)), by
        simp only [termNat]; ring⟩)
  have hsum_split := (Finset.add_sum_erase (artinHassePartitions p n) termNat hcay_mem).symm
  rw [hsum_split, hcay_val] at hclear_N
  let S_off : ℕ := ∑ c ∈ (artinHassePartitions p n).erase (cayleyBasePartition n), termNat c
  have hS_dvd : (p - 1).factorial ∣ S_off :=
    Finset.dvd_sum (fun c hc => hoff_dvd c hc)
  have hge_cay : n ^ (n - 1) ≤ artinHasseTreeTau p n := by
    have hpM_pos : 0 < p ^ M := Nat.pow_pos hp.pos
    have hle_mul : p ^ M * n ^ (n - 1) ≤ p ^ M * artinHasseTreeTau p n := by
      rw [hclear_N]
      exact Nat.le_add_right _ _
    exact Nat.le_of_mul_le_mul_left hle_mul hpM_pos
  have hN_sub : p ^ M * (artinHasseTreeTau p n - n ^ (n - 1)) = S_off := by
    rw [Nat.mul_sub_left_distrib, hclear_N, Nat.add_sub_cancel_left]
  -- Coprimality of (p - 1)! and p^M in ℕ
  have hcop : Nat.Coprime (p - 1).factorial (p ^ M) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    have := hp.two_le
    omega
  have hdvd_nat : (p - 1).factorial ∣ (artinHasseTreeTau p n - n ^ (n - 1)) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [hN_sub]
    exact hS_dvd
  have hdvd_diff : ((p - 1).factorial : ℤ) ∣
      ((artinHasseTreeTau p n : ℤ) - (n : ℤ) ^ (n - 1)) := by
    obtain ⟨k, hk⟩ := hdvd_nat
    refine ⟨(k : ℤ), ?_⟩
    have hZ : ((artinHasseTreeTau p n - n ^ (n - 1) : ℕ) : ℤ) =
        (((p - 1).factorial * k : ℕ) : ℤ) := by exact_mod_cast hk
    rw [Nat.cast_sub hge_cay] at hZ
    push_cast at hZ ⊢
    exact hZ
  refine ⟨hdvd_diff, ?_⟩
  rw [Nat.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hdvd_diff
  exact ⟨-k, by push_cast; linarith⟩

/-- **Small-Prime Annihilation Law (`q < p`, `q ∤ n`)**:
For every prime `p`, every prime `q < p`, and every `n ≥ 1` with `¬ (q ∣ n)`:
1. `τ_p(n) ≡ n^(n - 1) [MOD q]` and `¬ (q ∣ τ_p(n))`;
2. `v_q(τ_p(n)) = 0`;
3. At `p = 3`, `τ_3(n)` is strictly odd (`Odd (τ_3(n))` and `v_2(τ_3(n)) = 0`) for every odd `n ≥ 1`. -/
theorem artinHasseTreeTau_smallPrime_annihilation :
    (∀ {p q n : ℕ}, Nat.Prime p → Nat.Prime q → q < p → 1 ≤ n → ¬ (q ∣ n) →
      artinHasseTreeTau p n ≡ n ^ (n - 1) [MOD q] ∧
      ¬ (q ∣ artinHasseTreeTau p n) ∧
      padicValNat q (artinHasseTreeTau p n) = 0) ∧
    (∀ {n : ℕ}, 1 ≤ n → Odd n →
      Odd (artinHasseTreeTau 3 n) ∧ padicValNat 2 (artinHasseTreeTau 3 n) = 0) := by
  have hmain : ∀ {p q n : ℕ}, Nat.Prime p → Nat.Prime q → q < p → 1 ≤ n → ¬ (q ∣ n) →
      artinHasseTreeTau p n ≡ n ^ (n - 1) [MOD q] ∧
      ¬ (q ∣ artinHasseTreeTau p n) ∧
      padicValNat q (artinHasseTreeTau p n) = 0 := by
    intro p q n hp hq hqp hn hqn
    have hq_dvd_fac : q ∣ (p - 1).factorial :=
      Nat.dvd_factorial hq.pos (Nat.le_sub_one_of_lt hqp)
    have hmod_fac := (artinHasseTreeTau_mod_pred_factorial hp hn).2
    have hmod_q : artinHasseTreeTau p n ≡ n ^ (n - 1) [MOD q] :=
      Nat.ModEq.of_dvd hq_dvd_fac hmod_fac
    have hnot_dvd : ¬ (q ∣ artinHasseTreeTau p n) := by
      intro hdiv
      have h0 : artinHasseTreeTau p n % q = 0 := Nat.mod_eq_zero_of_dvd hdiv
      have hpow_div : q ∣ n ^ (n - 1) := by
        rw [Nat.dvd_iff_mod_eq_zero, ← hmod_q]
        exact h0
      exact hqn (hq.dvd_of_dvd_pow hpow_div)
    exact ⟨hmod_q, hnot_dvd, padicValNat.eq_zero_of_not_dvd hnot_dvd⟩
  refine ⟨hmain, ?_⟩
  intro n hn hodd
  have hp3 : Nat.Prime 3 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have h2not : ¬ (2 ∣ n) := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rcases hmain hp3 hq2 (by decide) hn h2not with ⟨_, hnot2, hvp2⟩
  refine ⟨?_, hvp2⟩
  rw [Nat.odd_iff]
  have hmod2 : artinHasseTreeTau 3 n % 2 ≠ 0 := fun h0 => hnot2 (Nat.dvd_of_mod_eq_zero h0)
  omega

/-!
## 3. Exact Cross-Base Divisor Law (`q > p` with `q ∣ n`) & Concrete `p = 3` Benchmarks
-/

/-- Sum of base-`p` digits `s_p(m) = (p.digits m).sum`. -/
def digitSumBase (p m : ℕ) : ℕ :=
  (p.digits m).sum

private lemma digitSumBase_rec {p m : ℕ} (hp : 2 ≤ p) :
    digitSumBase p m = m % p + if m / p = 0 then 0 else digitSumBase p (m / p) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [digitSumBase]
  · unfold digitSumBase
    rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hm0), List.sum_cons]
    split_ifs with hdiv0
    · simp [hdiv0]
    · rfl

private lemma digitSumBase_zero (p : ℕ) : digitSumBase p 0 = 0 := by
  simp [digitSumBase]

private lemma digitSumBase_step_eq {p m : ℕ} (hp : 2 ≤ p) :
    digitSumBase p m = m % p + digitSumBase p (m / p) := by
  rw [digitSumBase_rec hp]
  split_ifs with h0
  · simp [h0, digitSumBase_zero]
  · rfl

private lemma digitSumBase_of_div_add_mod {p q r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    digitSumBase p (r + p * q) = r + digitSumBase p q := by
  rw [digitSumBase_step_eq hp]
  have hmod : (r + p * q) % p = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hdiv : (r + p * q) / p = q := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hr), zero_add]
  rw [hmod, hdiv]

private lemma digitSumBase_succ_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ m : ℕ, digitSumBase p (m + 1) ≤ digitSumBase p m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdecomp : m = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
    have hrem_lt : m % p < p := Nat.mod_lt m (by omega)
    have hstep_m : digitSumBase p m = m % p + digitSumBase p (m / p) :=
      digitSumBase_step_eq hp
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hrem_lt) with hlt | heq
    · have h1 : m + 1 = (m % p + 1) + p * (m / p) := by omega
      have h2 := digitSumBase_of_div_add_mod (q := m / p) hp hlt
      rw [← h1] at h2
      omega
    · have heq' : m % p + 1 = p := heq
      have h1 : m + 1 = 0 + p * (m / p + 1) := by
        calc m + 1 = (m % p + 1) + p * (m / p) := by omega
          _ = p + p * (m / p) := by rw [heq']
          _ = 0 + p * (m / p + 1) := by ring
      have hdiv_lt : m / p < m := by
        have hm_pos : 0 < m := by omega
        exact Nat.div_lt_self hm_pos (by omega)
      have h2 := digitSumBase_of_div_add_mod (q := m / p + 1) hp (by omega : 0 < p)
      rw [← h1] at h2
      have hih := ih (m / p) hdiv_lt
      omega

private lemma digitSumBase_add_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∀ a : ℕ, digitSumBase p (m + a) ≤ digitSumBase p m + a
  | 0 => by simp
  | a + 1 => by
    calc digitSumBase p (m + (a + 1))
        = digitSumBase p ((m + a) + 1) := by rw [← add_assoc]
      _ ≤ digitSumBase p (m + a) + 1 := digitSumBase_succ_le hp (m + a)
      _ ≤ (digitSumBase p m + a) + 1 := Nat.add_le_add_right (digitSumBase_add_le hp m a) 1
      _ = digitSumBase p m + (a + 1) := by ring

private lemma digitSumBase_le_self {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    digitSumBase p m ≤ m := by
  have h := digitSumBase_add_le hp 0 m
  simpa [digitSumBase_zero] using h

/-- **Greedy Base-`p` Strict Valuation Dominance**:
For every base `p ≥ 3`, every prime `q ≥ p + 2`, every `K : ℕ`, and every tuple
`c : Fin K → ℕ` with `m = ∑_{k} c_k p^k`:
1. `s_p(m) ≤ ∑_k c_k` and `∑_k v_q(c_k!) ≤ (∑_k c_k) - s_p(m)`;
2. If `∀ k, c_k < p`, then `∑_k c_k = s_p(m)` and `∀ k, v_q(c_k!) = 0`;
3. If `∃ k, p ≤ c_k`, then strictly `∑_k v_q(c_k!) < (∑_k c_k) - s_p(m)`. -/
theorem greedy_base_partition_padicVal_strict_dominance {p q : ℕ}
    (hp : 3 ≤ p) (hq : Nat.Prime q) (hqp : p + 2 ≤ q) :
    ∀ (K : ℕ) (c : Fin K → ℕ),
      digitSumBase p (∑ k : Fin K, c k * p ^ (k : ℕ)) ≤ (∑ k : Fin K, c k) ∧
      (∑ k : Fin K, padicValNat q (c k).factorial) ≤
        (∑ k : Fin K, c k) - digitSumBase p (∑ k : Fin K, c k * p ^ (k : ℕ)) ∧
      ((∀ k : Fin K, c k < p) →
        (∑ k : Fin K, c k) = digitSumBase p (∑ k : Fin K, c k * p ^ (k : ℕ)) ∧
        ∀ k : Fin K, padicValNat q (c k).factorial = 0) ∧
      ((∃ k : Fin K, p ≤ c k) →
        (∑ k : Fin K, padicValNat q (c k).factorial) <
          (∑ k : Fin K, c k) - digitSumBase p (∑ k : Fin K, c k * p ^ (k : ℕ))) := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hp2 : 2 ≤ p := by omega
  -- Slot-0 strict bound: for N ≥ p, v_q(N!) < (N / p) * (p - 1)
  have hslot_bound : ∀ N : ℕ,
      padicValNat q N.factorial ≤ (N / p) * (p - 1) ∧
      (p ≤ N → padicValNat q N.factorial < (N / p) * (p - 1)) := by
    intro N
    by_cases hNp : N < p
    · have hNq : N < q := by omega
      have hv0 : padicValNat q N.factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        rw [hq.dvd_factorial]
        omega
      have hdiv0 : N / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hNp)
      rw [hv0, hdiv0, zero_mul]
      exact ⟨le_rfl, fun hge => absurd hge (not_le_of_gt hNp)⟩
    · have hge_p : p ≤ N := Nat.not_lt.mp hNp
      set a := N / p
      set r := N % p
      have ha_pos : 1 ≤ a := Nat.div_pos hge_p (by omega)
      have hr_lt : r < p := Nat.mod_lt N (by omega)
      have hN_eq : N = a * p + r := by
        dsimp only [a, r]
        rw [mul_comm, Nat.div_add_mod]
      have hdig_pos : 0 < (q.digits N).sum := by
        have hne : q.digits N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
        have hlast_pos : 0 < (q.digits N).getLast hne :=
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero q (by omega))
        exact lt_of_lt_of_le hlast_pos (List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.getLast_mem hne))
      have hleg := sub_one_mul_padicValNat_factorial (p := q) N
      have h1 : (p + 1) * padicValNat q N.factorial ≤ (q - 1) * padicValNat q N.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (q - 1) * padicValNat q N.factorial ≤ a * p + p - 2 := by omega
      have h3 : a * p + p - 2 < (p + 1) * (a * (p - 1)) := by
        set d : ℕ := p - 3
        set b : ℕ := a - 1
        have hpd : p = d + 3 := by omega
        have hab : a = b + 1 := by omega
        have hp1_d : p - 1 = d + 2 := by omega
        have hident : (d + 4) * ((b + 1) * (d + 2)) =
            ((b + 1) * (d + 3) + (d + 1)) +
              (d * d * b + d * d + 5 * d * b + 4 * d + 5 * b + 4) := by ring
        rw [hp1_d, hpd, hab, hident]
        omega
      have hmul_lt : (p + 1) * padicValNat q N.factorial < (p + 1) * (a * (p - 1)) :=
        lt_of_le_of_lt (le_trans h1 h2) h3
      have hlt : padicValNat q N.factorial < a * (p - 1) :=
        (Nat.mul_lt_mul_left (by omega : 0 < p + 1)).mp hmul_lt
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
  intro K
  induction K with
  | zero =>
    intro c
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [digitSumBase_zero]
    · simp [digitSumBase_zero]
    · intro _
      exact ⟨by simp [digitSumBase_zero], fun k => Fin.elim0 k⟩
    · rintro ⟨k, _⟩
      exact Fin.elim0 k
  | succ K ih =>
    intro c
    let c' : Fin K → ℕ := fun j => c j.succ
    rcases ih c' with ⟨hdig_le', hv_le', hall_eq', hex_lt'⟩
    set m' : ℕ := ∑ j : Fin K, c' j * p ^ (j : ℕ)
    set c₀ : ℕ := c 0
    set a : ℕ := c₀ / p
    set r₀ : ℕ := c₀ % p
    have hr₀_lt : r₀ < p := Nat.mod_lt c₀ (by omega)
    have hc₀_eq : c₀ = r₀ + p * a := (Nat.mod_add_div c₀ p).symm
    have hm_split : (∑ k : Fin (K + 1), c k * p ^ (k : ℕ)) = r₀ + p * (a + m') := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      have hpull : (∑ j : Fin K, c' j * (p * p ^ (j : ℕ))) = p * m' := by
        simp only [m', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      change c₀ + (∑ j : Fin K, c' j * (p * p ^ (j : ℕ))) = r₀ + p * (a + m')
      rw [hpull, hc₀_eq]
      ring
    have hsum_c_split : (∑ k : Fin (K + 1), c k) = c₀ + ∑ j : Fin K, c' j :=
      Fin.sum_univ_succ c
    have hsum_v_split :
        (∑ k : Fin (K + 1), padicValNat q (c k).factorial) =
          padicValNat q c₀.factorial + ∑ j : Fin K, padicValNat q (c' j).factorial :=
      Fin.sum_univ_succ (fun k => padicValNat q (c k).factorial)
    have hdig_m : digitSumBase p (r₀ + p * (a + m')) = r₀ + digitSumBase p (m' + a) := by
      rw [add_comm a m']
      exact digitSumBase_of_div_add_mod hp2 hr₀_lt
    have hdig_sub : digitSumBase p (m' + a) ≤ digitSumBase p m' + a :=
      digitSumBase_add_le hp2 m' a
    have h1 : digitSumBase p (∑ k : Fin (K + 1), c k * p ^ (k : ℕ)) ≤ ∑ k : Fin (K + 1), c k := by
      rw [hm_split, hdig_m, hsum_c_split, hc₀_eq]
      have ha_le : a ≤ p * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    have hdiff_ge :
        a * (p - 1) + ((∑ j : Fin K, c' j) - digitSumBase p m') ≤
          (∑ k : Fin (K + 1), c k) - digitSumBase p (∑ k : Fin (K + 1), c k * p ^ (k : ℕ)) := by
      rw [hm_split, hdig_m, hsum_c_split, hc₀_eq]
      have hap : a * (p - 1) + a = p * a := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right a (by omega : 0 < p)), mul_comm]
      omega
    have hv0_le : padicValNat q c₀.factorial ≤ a * (p - 1) := (hslot_bound c₀).1
    have h2 :
        (∑ k : Fin (K + 1), padicValNat q (c k).factorial) ≤
          (∑ k : Fin (K + 1), c k) - digitSumBase p (∑ k : Fin (K + 1), c k * p ^ (k : ℕ)) := by
      rw [hsum_v_split]
      exact le_trans (Nat.add_le_add hv0_le hv_le') hdiff_ge
    refine ⟨h1, h2, ?_, ?_⟩
    · intro hall
      have hc₀_lt : c₀ < p := hall 0
      have ha0 : a = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hc₀_lt)
      have hr₀_eq : r₀ = c₀ := Nat.mod_eq_of_lt hc₀_lt
      rcases hall_eq' (fun j => hall j.succ) with ⟨hsum_eq', hv0'⟩
      refine ⟨?_, ?_⟩
      · rw [hm_split, hdig_m, ha0, add_zero, hr₀_eq, hsum_c_split, hsum_eq']
      · intro k
        refine Fin.cases ?_ ?_ k
        · have hc₀_q : c₀ < q := by omega
          apply padicValNat.eq_zero_of_not_dvd
          rw [hq.dvd_factorial]
          omega
        · intro j
          exact hv0' j
    · rintro ⟨k₀, hk₀⟩
      rw [hsum_v_split]
      by_cases hc₀_ge : p ≤ c₀
      · have hv0_lt : padicValNat q c₀.factorial < a * (p - 1) := (hslot_bound c₀).2 hc₀_ge
        exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hv0_lt hv_le') hdiff_ge
      · have hk₀_ne0 : k₀ ≠ 0 := by
          intro h0
          subst h0
          exact hc₀_ge hk₀
        obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hk₀_ne0
        have hv'_lt := hex_lt' ⟨j₀, hk₀⟩
        exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hv0_le hv'_lt) hdiff_ge

/-- The canonical greedy base-`p` digit tuple `d_k = ((n - 1) / p^k) % p` (`k ∈ Fin n`). -/
def greedyBasePartition (p n : ℕ) : Fin n → ℕ :=
  fun k => ((n - 1) / p ^ (k : ℕ)) % p

private lemma sum_base_digits_eq_mod_pow {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∀ K : ℕ, (∑ k ∈ Finset.range K, ((m / p ^ k) % p) * p ^ k) = m % (p ^ K)
  | 0 => by simp [Nat.mod_one]
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_base_digits_eq_mod_pow hp m K]
    set qK := m / p ^ K
    set rK := m % p ^ K
    have hm_eq : m = p ^ K * qK + rK := (Nat.div_add_mod m (p ^ K)).symm
    have hq_eq : qK = p * (qK / p) + qK % p := (Nat.div_add_mod qK p).symm
    have hrK_lt : rK < p ^ K := Nat.mod_lt m (Nat.pow_pos (by omega))
    have hqm_lt : qK % p < p := Nat.mod_lt qK (by omega)
    have htot_lt : rK + (qK % p) * p ^ K < p ^ (K + 1) := by
      have h1 : qK % p + 1 ≤ p := Nat.succ_le_of_lt hqm_lt
      calc rK + (qK % p) * p ^ K
          < p ^ K + (qK % p) * p ^ K := Nat.add_lt_add_right hrK_lt _
        _ = (qK % p + 1) * p ^ K := by ring
        _ ≤ p * p ^ K := Nat.mul_le_mul_right _ h1
        _ = p ^ (K + 1) := by rw [pow_succ']
    have hm_decomp : m = (rK + (qK % p) * p ^ K) + p ^ (K + 1) * (qK / p) := by
      calc m = p ^ K * (p * (qK / p) + qK % p) + rK := by rw [hm_eq, ← hq_eq]
        _ = (rK + (qK % p) * p ^ K) + (p * p ^ K) * (qK / p) := by ring
        _ = (rK + (qK % p) * p ^ K) + p ^ (K + 1) * (qK / p) := by rw [pow_succ']
    conv_rhs => rw [hm_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htot_lt]

theorem greedyBasePartition_mem_and_unique {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    greedyBasePartition p n ∈ artinHassePartitions p n ∧
      (∀ k : Fin n, greedyBasePartition p n k < p) ∧
      (∀ c ∈ artinHassePartitions p n, (∀ k : Fin n, c k < p) → c = greedyBasePartition p n) := by
  have hm_lt_pn : n - 1 < p ^ n :=
    lt_of_lt_of_le (by omega : n - 1 < n) (le_of_lt (pow_gt_self_of_two_le hp n))
  have hmem : greedyBasePartition p n ∈ artinHassePartitions p n := by
    rw [artinHassePartitions, Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro k
      rw [Finset.mem_range]
      unfold greedyBasePartition
      calc (((n - 1) / p ^ (k : ℕ)) % p)
          ≤ (n - 1) / p ^ (k : ℕ) := Nat.mod_le _ _
        _ ≤ n - 1 := Nat.div_le_self _ _
        _ < n := by omega
    · unfold greedyBasePartition
      rw [Fin.sum_univ_eq_sum_range (fun k => (((n - 1) / p ^ k) % p) * p ^ k) n,
          sum_base_digits_eq_mod_pow hp (n - 1) n, Nat.mod_eq_of_lt hm_lt_pn]
  have hlt_p : ∀ k : Fin n, greedyBasePartition p n k < p :=
    fun _ => Nat.mod_lt _ (by omega)
  -- Base-p uniqueness: ∑_{k < K} c_k p^k = ∑_{k < K} d_k p^k with c_k, d_k < p forces c = d
  have huniq_list : ∀ (K : ℕ) (a b : Fin K → ℕ),
      (∀ k : Fin K, a k < p) → (∀ k : Fin K, b k < p) →
      (∑ k : Fin K, a k * p ^ (k : ℕ)) = (∑ k : Fin K, b k * p ^ (k : ℕ)) → a = b := by
    intro K
    induction K with
    | zero =>
      intro a b _ _ _
      funext k
      exact Fin.elim0 k
    | succ K ih =>
      intro a b ha hb hsum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
      let a' : Fin K → ℕ := fun j => a j.succ
      let b' : Fin K → ℕ := fun j => b j.succ
      have ha_pull : (∑ j : Fin K, a j.succ * (p * p ^ (j : ℕ))) =
          p * (∑ j : Fin K, a' j * p ^ (j : ℕ)) := by
        simp only [a', Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hb_pull : (∑ j : Fin K, b j.succ * (p * p ^ (j : ℕ))) =
          p * (∑ j : Fin K, b' j * p ^ (j : ℕ)) := by
        simp only [b', Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [ha_pull, hb_pull] at hsum
      have h0_eq : a 0 = b 0 := by
        have hmod := congrArg (· % p) hsum
        dsimp only at hmod
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
        exact hmod
      have hrest_eq : (∑ j : Fin K, a' j * p ^ (j : ℕ)) =
          (∑ j : Fin K, b' j * p ^ (j : ℕ)) := by
        have hmul_eq : p * (∑ j : Fin K, a' j * p ^ (j : ℕ)) =
            p * (∑ j : Fin K, b' j * p ^ (j : ℕ)) := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul_eq
      have hab' : a' = b' := ih a' b' (fun j => ha j.succ) (fun j => hb j.succ) hrest_eq
      funext k
      refine Fin.cases h0_eq (fun j => congrFun hab' j) k
  refine ⟨hmem, hlt_p, ?_⟩
  intro c hc hcp
  have hsum_c : (∑ k : Fin n, c k * p ^ (k : ℕ)) = n - 1 := (Finset.mem_filter.mp hc).2
  have hsum_g : (∑ k : Fin n, greedyBasePartition p n k * p ^ (k : ℕ)) = n - 1 :=
    (Finset.mem_filter.mp hmem).2
  exact huniq_list n c (greedyBasePartition p n) hcp hlt_p (hsum_c.trans hsum_g.symm)

/-- Ultrametric `q`-adic valuation of a finite sum in `ℕ` with a unique strict valuation minimum. -/
private lemma padicValNat_sum_eq_of_unique_min {ι : Type*} [DecidableEq ι] {q : ℕ}
    (hq : Nat.Prime q) {S : Finset ι} {d : ι} (hd : d ∈ S) (T : ι → ℕ)
    (hTd : T d ≠ 0) (hmin : ∀ c ∈ S, c ≠ d → padicValNat q (T d) < padicValNat q (T c)) :
    padicValNat q (∑ c ∈ S, T c) = padicValNat q (T d) := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  set v := padicValNat q (T d)
  have hsum_pos : 0 < ∑ c ∈ S, T c :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hTd)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd)
  have hsum_ne0 : (∑ c ∈ S, T c) ≠ 0 := Nat.ne_of_gt hsum_pos
  have hsplit := (Finset.add_sum_erase S T hd).symm
  have hd_dvd : q ^ v ∣ T d := pow_padicValNat_dvd
  have hd_not_succ : ¬ (q ^ (v + 1) ∣ T d) := by
    intro hdiv
    have hle : v + 1 ≤ padicValNat q (T d) := (padicValNat_dvd_iff_le hTd).mp hdiv
    omega
  have herase_dvd_succ : q ^ (v + 1) ∣ ∑ c ∈ S.erase d, T c := by
    apply Finset.dvd_sum
    intro c hc
    rcases Finset.mem_erase.mp hc with ⟨hc_ne, hcS⟩
    by_cases hTc0 : T c = 0
    · simp [hTc0]
    · have hv_lt : v + 1 ≤ padicValNat q (T c) := hmin c hcS hc_ne
      exact (padicValNat_dvd_iff_le hTc0).mpr hv_lt
  have herase_dvd : q ^ v ∣ ∑ c ∈ S.erase d, T c :=
    dvd_trans ⟨q, by rw [pow_succ]⟩ herase_dvd_succ
  have htot_dvd : q ^ v ∣ ∑ c ∈ S, T c := by
    rw [hsplit]
    exact Nat.dvd_add hd_dvd herase_dvd
  have htot_not_succ : ¬ (q ^ (v + 1) ∣ ∑ c ∈ S, T c) := by
    rw [hsplit]
    intro hdiv
    exact hd_not_succ ((Nat.dvd_add_iff_left herase_dvd_succ).mpr hdiv)
  have hv_le : v ≤ padicValNat q (∑ c ∈ S, T c) :=
    (padicValNat_dvd_iff_le hsum_ne0).mp htot_dvd
  have hv_lt_succ : padicValNat q (∑ c ∈ S, T c) < v + 1 := by
    by_contra hge
    exact htot_not_succ ((padicValNat_dvd_iff_le hsum_ne0).mpr (Nat.not_lt.mp hge))
  omega

/-- **Exact Cross-Base Divisor Law (`q > p` with `q ∣ n`)**:
For **every odd prime `p`** (`Nat.Prime p ∧ p ≠ 2`), **every prime `q > p`**, and **every `n ≥ 1`
with `q ∣ n`**,
`v_q(τ_p(n)) = v_q((n - 1)!) + s_p(n - 1) · v_q(n)`. -/
theorem artinHasseTreeTau_crossBase_divisor_law {p q n : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq : Nat.Prime q) (hpq : p < q)
    (hn : 1 ≤ n) (hqn : q ∣ n) :
    padicValNat q (artinHasseTreeTau p n) =
      padicValNat q (n - 1).factorial + digitSumBase p (n - 1) * padicValNat q n := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hqp2 : p + 2 ≤ q := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with heq | hlt
    · exfalso
      have hp_mod2 : p % 2 = 1 :=
        (hp.eq_two_or_odd).resolve_left hp_odd
      have hq_even : 2 ∣ q := by
        rw [← heq, Nat.dvd_iff_mod_eq_zero]
        omega
      have hq2 : q = 2 := (hq.dvd_iff_eq (by decide)).mp hq_even
      omega
    · omega
  rcases artinHasseTreeTau_pos_and_selfPrime_bound hp hn with ⟨htau_pos, hcast, _⟩
  let M : ℕ := n * n * n
  have hexp_le : ∀ c ∈ artinHassePartitions p n, (∑ k : Fin n, (k : ℕ) * c k) ≤ M := by
    intro c hc
    have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
    calc ∑ k : Fin n, (k : ℕ) * c k
        ≤ ∑ _k : Fin n, n * n := Finset.sum_le_sum (fun k _ =>
          Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt (Finset.mem_range.mp (hmem k))))
      _ = M := by simp [M]; ring
  let termNat : (Fin n → ℕ) → ℕ := fun c =>
    ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) *
      (n ^ (∑ k : Fin n, c k)) * (p ^ (M - ∑ k : Fin n, (k : ℕ) * c k))
  have hclear_Q : ((p ^ M : ℕ) : ℚ) * (artinHasseTreeTau p n : ℚ) =
      ((∑ c ∈ artinHassePartitions p n, termNat c : ℕ) : ℚ) := by
    rw [hcast, artinHasseTreeTauRat_eq_multinomial_sum hp.two_le hn, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro c hc
    have hle := hexp_le c hc
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow_split : (p : ℚ) ^ M =
        (p : ℚ) ^ (M - ∑ k : Fin n, (k : ℕ) * c k) *
          (p : ℚ) ^ (∑ k : Fin n, (k : ℕ) * c k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [termNat]
    push_cast
    rw [hpow_split]
    field_simp
  have hclear_N : p ^ M * artinHasseTreeTau p n =
      ∑ c ∈ artinHassePartitions p n, termNat c := by
    exact_mod_cast hclear_Q
  -- Since q > p, v_q(p^M * τ_p(n)) = v_q(τ_p(n))
  have hnot_qp : ¬ (q ∣ p ^ M) := fun hdiv =>
    Nat.ne_of_gt hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdiv)).symm
  have hvp_clear : padicValNat q (p ^ M * artinHasseTreeTau p n) =
      padicValNat q (artinHasseTreeTau p n) := by
    rw [padicValNat.mul (pow_ne_zero M hp.ne_zero) (Nat.ne_of_gt htau_pos),
        padicValNat.eq_zero_of_not_dvd hnot_qp, zero_add]
  -- Evaluate v_q(termNat c) for every c ∈ artinHassePartitions p n
  have hterm_ne0 : ∀ c ∈ artinHassePartitions p n, termNat c ≠ 0 := by
    intro c hc
    have hdvd : (∏ k : Fin n, (c k).factorial) ∣ (n - 1).factorial :=
      dvd_trans ⟨_, rfl⟩ (artinHassePartition_factorial_dvd hp.two_le hc).2
    have hq_pos : 0 < (n - 1).factorial / ∏ k : Fin n, (c k).factorial :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
        (Finset.prod_pos (fun k _ => Nat.factorial_pos _))
    exact mul_ne_zero (mul_ne_zero (Nat.ne_of_gt hq_pos) (pow_ne_zero _ (by omega)))
      (pow_ne_zero _ hp.ne_zero)
  have hvp_prod_fac : ∀ c : Fin n → ℕ,
      padicValNat q (∏ k : Fin n, (c k).factorial) =
        ∑ k : Fin n, padicValNat q (c k).factorial := by
    intro c
    have haux : ∀ s : Finset (Fin n),
        padicValNat q (∏ k ∈ s, (c k).factorial) = ∑ k ∈ s, padicValNat q (c k).factorial := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, Finset.sum_cons,
            padicValNat.mul (Nat.factorial_ne_zero _)
              (Finset.prod_ne_zero_iff.mpr (fun k _ => Nat.factorial_ne_zero _)), ih]
    exact haux Finset.univ
  have hvp_term : ∀ c ∈ artinHassePartitions p n,
      padicValNat q (termNat c) + ∑ k : Fin n, padicValNat q (c k).factorial =
        padicValNat q (n - 1).factorial + (∑ k : Fin n, c k) * padicValNat q n := by
    intro c hc
    have hdvd : (∏ k : Fin n, (c k).factorial) ∣ (n - 1).factorial :=
      dvd_trans ⟨_, rfl⟩ (artinHassePartition_factorial_dvd hp.two_le hc).2
    have hq_ne0 : ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
        (Finset.prod_pos (fun k _ => Nat.factorial_pos _)))
    have hquot_mul : ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) *
        (∏ k : Fin n, (c k).factorial) = (n - 1).factorial :=
      Nat.div_mul_cancel hdvd
    have hvp_quot : padicValNat q ((n - 1).factorial / ∏ k : Fin n, (c k).factorial) +
        ∑ k : Fin n, padicValNat q (c k).factorial = padicValNat q (n - 1).factorial := by
      have hv := congrArg (padicValNat q) hquot_mul
      rw [padicValNat.mul hq_ne0
            (Finset.prod_ne_zero_iff.mpr (fun k _ => Nat.factorial_ne_zero _)),
          hvp_prod_fac c] at hv
      exact hv
    have hnot_qp' : ¬ (q ∣ p ^ (M - ∑ k : Fin n, (k : ℕ) * c k)) := fun hdiv =>
      Nat.ne_of_gt hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdiv)).symm
    simp only [termNat]
    rw [padicValNat.mul (mul_ne_zero hq_ne0 (pow_ne_zero _ (by omega))) (pow_ne_zero _ hp.ne_zero),
        padicValNat.eq_zero_of_not_dvd hnot_qp', add_zero,
        padicValNat.mul hq_ne0 (pow_ne_zero _ (by omega)),
        padicValNat.pow _ (by omega : n ≠ 0)]
    omega
  -- Greedy base-p partition achieves the unique strict valuation minimum
  rcases greedyBasePartition_mem_and_unique hp.two_le hn with ⟨hd_mem, hd_lt, hd_uniq⟩
  have hsum_d_eq : (∑ k : Fin n, greedyBasePartition p n k * p ^ (k : ℕ)) = n - 1 :=
    (Finset.mem_filter.mp hd_mem).2
  rcases (greedy_base_partition_padicVal_strict_dominance hp3 hq hqp2 n (greedyBasePartition p n)).2.2.1
    hd_lt with ⟨hd_sum_dig, hd_fac0⟩
  rw [hsum_d_eq] at hd_sum_dig
  have hvp_d : padicValNat q (termNat (greedyBasePartition p n)) =
      padicValNat q (n - 1).factorial + digitSumBase p (n - 1) * padicValNat q n := by
    have hv := hvp_term (greedyBasePartition p n) hd_mem
    have hsum0 : (∑ k : Fin n, padicValNat q (greedyBasePartition p n k).factorial) = 0 :=
      Finset.sum_eq_zero (fun k _ => hd_fac0 k)
    rw [hsum0, add_zero, hd_sum_dig] at hv
    exact hv
  have hvqn_pos : 1 ≤ padicValNat q n :=
    (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp (by simpa using hqn)
  have hstrict_min : ∀ c ∈ artinHassePartitions p n, c ≠ greedyBasePartition p n →
      padicValNat q (termNat (greedyBasePartition p n)) < padicValNat q (termNat c) := by
    intro c hc hc_ne
    have hex_ge : ∃ k : Fin n, p ≤ c k := by
      by_contra hall
      push_neg at hall
      exact hc_ne (hd_uniq c hc hall)
    have hsum_c_eq : (∑ k : Fin n, c k * p ^ (k : ℕ)) = n - 1 :=
      (Finset.mem_filter.mp hc).2
    have hdom := (greedy_base_partition_padicVal_strict_dominance hp3 hq hqp2 n c)
    have hdig_le : digitSumBase p (n - 1) ≤ ∑ k : Fin n, c k := by
      simpa [hsum_c_eq] using hdom.1
    have hlt_v : (∑ k : Fin n, padicValNat q (c k).factorial) <
        (∑ k : Fin n, c k) - digitSumBase p (n - 1) := by
      simpa [hsum_c_eq] using hdom.2.2.2 hex_ge
    have hgain : ((∑ k : Fin n, c k) - digitSumBase p (n - 1)) * 1 ≤
        ((∑ k : Fin n, c k) - digitSumBase p (n - 1)) * padicValNat q n :=
      Nat.mul_le_mul_left _ hvqn_pos
    have hmul_sub :
        ((∑ k : Fin n, c k) - digitSumBase p (n - 1)) * padicValNat q n +
          digitSumBase p (n - 1) * padicValNat q n =
        (∑ k : Fin n, c k) * padicValNat q n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdig_le]
    have hvc := hvp_term c hc
    rw [hvp_d]
    omega
  rw [← hvp_clear, hclear_N,
      padicValNat_sum_eq_of_unique_min hq hd_mem termNat
        (hterm_ne0 _ hd_mem) hstrict_min,
      hvp_d]

/-- **Concrete `p = 3` Benchmarks**:
Unconditionally verifies all concrete cross-prime examples at `p = 3`:
1. `n = 17, q = 17`: `s_3(16) = 4` and `v_17(τ_3(17)) = 4`;
2. `n = 19, q = 19`: `s_3(18) = 2` and `v_19(τ_3(19)) = 2`;
3. `n = 21, q = 7`: `s_3(20) = 4`, `v_7(20!) = 2`, and `v_7(τ_3(21)) = 6`;
4. `n = 27`: `Odd (τ_3(27))`, `v_2(τ_3(27)) = 0`, and `13 ≤ v_3(τ_3(27))`. -/
theorem artinHasse_p3_concrete_benchmarks :
    (digitSumBase 3 16 = 4 ∧ padicValNat 17 (artinHasseTreeTau 3 17) = 4) ∧
    (digitSumBase 3 18 = 2 ∧ padicValNat 19 (artinHasseTreeTau 3 19) = 2) ∧
    (digitSumBase 3 20 = 4 ∧ padicValNat 7 (20).factorial = 2 ∧
      padicValNat 7 (artinHasseTreeTau 3 21) = 6) ∧
    (Odd (artinHasseTreeTau 3 27) ∧ padicValNat 2 (artinHasseTreeTau 3 27) = 0 ∧
      13 ≤ padicValNat 3 (artinHasseTreeTau 3 27)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hq17 : Nat.Prime 17 := by decide
  have hq19 : Nat.Prime 19 := by decide
  have hq7 : Nat.Prime 7 := by decide
  haveI : Fact (Nat.Prime 17) := ⟨hq17⟩
  haveI : Fact (Nat.Prime 19) := ⟨hq19⟩
  haveI : Fact (Nat.Prime 7) := ⟨hq7⟩
  haveI : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hs16 : digitSumBase 3 16 = 4 := by
    rw [show (16 : ℕ) = 1 + 3 * (2 + 3 * (1 + 3 * 0)) by norm_num,
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_zero]
  have hs18 : digitSumBase 3 18 = 2 := by
    rw [show (18 : ℕ) = 0 + 3 * (0 + 3 * (2 + 3 * 0)) by norm_num,
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_zero]
  have hs20 : digitSumBase 3 20 = 4 := by
    rw [show (20 : ℕ) = 2 + 3 * (0 + 3 * (2 + 3 * 0)) by norm_num,
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
        digitSumBase_zero]
  have hv17_16fac : padicValNat 17 (16).factorial = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [hq17.dvd_factorial]
    omega
  have hv19_18fac : padicValNat 19 (18).factorial = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [hq19.dvd_factorial]
    omega
  have hv7_20fac : padicValNat 7 (20).factorial = 2 := by
    have hleg := sub_one_mul_padicValNat_factorial (p := 7) 20
    have hdig7 : digitSumBase 7 20 = 8 := by
      rw [show (20 : ℕ) = 6 + 7 * (2 + 7 * 0) by norm_num,
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_zero]
    unfold digitSumBase at hdig7
    omega
  have hv7_21 : padicValNat 7 21 = 1 := by
    have h21 : (21 : ℕ) = 7 * 3 := by norm_num
    rw [h21, padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv3_27fac : padicValNat 3 (27).factorial = 13 := by
    have hleg := sub_one_mul_padicValNat_factorial (p := 3) 27
    have hdig3 : digitSumBase 3 27 = 1 := by
      rw [show (27 : ℕ) = 0 + 3 * (0 + 3 * (0 + 3 * (1 + 3 * 0))) by norm_num,
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_of_div_add_mod (by norm_num) (by norm_num),
          digitSumBase_zero]
    unfold digitSumBase at hdig3
    omega
  refine ⟨⟨hs16, ?_⟩, ⟨hs18, ?_⟩, ⟨hs20, hv7_20fac, ?_⟩, ?_⟩
  · rw [artinHasseTreeTau_crossBase_divisor_law hp3 (by decide) hq17 (by decide) (by omega)
          (dvd_refl 17)]
    rw [hv17_16fac, hs16, padicValNat.self (by norm_num)]
  · rw [artinHasseTreeTau_crossBase_divisor_law hp3 (by decide) hq19 (by decide) (by omega)
          (dvd_refl 19)]
    rw [hv19_18fac, hs18, padicValNat.self (by norm_num)]
  · rw [artinHasseTreeTau_crossBase_divisor_law hp3 (by decide) hq7 (by decide) (by omega)
          ⟨3, by norm_num⟩]
    rw [hv7_20fac, hs20, hv7_21]
  · rcases artinHasseTreeTau_smallPrime_annihilation.2 (n := 27) (by omega) ⟨13, by norm_num⟩ with
      ⟨hodd27, hv2_27⟩
    have hv3_le := (artinHasseTreeTau_pos_and_selfPrime_bound hp3 (n := 27) (by omega)).2.2
    rw [hv3_27fac] at hv3_le
    exact ⟨hodd27, hv2_27, hv3_le⟩

/-!
## 4. Shtuka Prime-Ordinal Conservation & Unsieved `p = 3` Twin-Prime Lane Carry Bridge
-/

/-- The **Artin–Hasse `n`-divisor shtuka observable**
`A_p(n) = ∑_{q ∈ n.primeFactors} (ln q / (q - 1)) · (v_q(τ_p(n)) - v_q((n - 1)!))`,
measuring the shtuka prime-ordinal weight of `τ_p(n) / (n - 1)!` across the prime divisors of `n`. -/
def artinHasseDivisorShtukaObs (p n : ℕ) : ℝ :=
  ∑ q ∈ n.primeFactors,
    primeWeight q *
      ((padicValNat q (artinHasseTreeTau p n) : ℝ) - (padicValNat q (n - 1).factorial : ℝ))

private lemma shtukaOrdinalf_eq_sum_primeFactors {n : ℕ} (_hn : n ≠ 0) :
    shtukaOrdinalf n = ∑ q ∈ n.primeFactors, (padicValNat q n : ℝ) * primeWeight q := by
  unfold shtukaOrdinalf Finsupp.sum
  rw [Nat.support_factorization]
  apply Finset.sum_congr rfl
  intro q hq
  have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  rw [Nat.factorization_def n hqp]

/-- **Cayley vs. Artin–Hasse Shtuka Conservation Law**:
For every odd prime `p` and every `p`-rough integer `n ≥ 2` (`p < n.minFac`):
1. Cayley's tree count `n^(n - 1)` carries linear shtuka weight
   `shtukaOrdinalf (n^(n - 1)) = (n - 1) · shtukaOrdinalf n`;
2. Artin–Hasse's `n`-divisor core replaces `(n - 1)` by the logarithmic base-`p` digit sum
   `artinHasseDivisorShtukaObs p n = s_p(n - 1) · shtukaOrdinalf n`;
3. **Cross-Prime Legendre–Shtuka Conservation**:
   `(n - 1) · f(n) - A_p(n) = (p - 1) · v_p((n - 1)!) · f(n)`;
4. When `n = q > p` is prime, the exponent `(q - 1)` splits identically across `q` and `p`:
   `v_q(τ_p(q)) + (p - 1) · v_p((q - 1)!) = q - 1`. -/
theorem cayley_vs_artinHasse_shtuka_conservation :
    (∀ {p n : ℕ}, Nat.Prime p → p ≠ 2 → 2 ≤ n → p < n.minFac →
      shtukaOrdinalf (n ^ (n - 1)) = ((n : ℝ) - 1) * shtukaOrdinalf n ∧
      artinHasseDivisorShtukaObs p n = (digitSumBase p (n - 1) : ℝ) * shtukaOrdinalf n ∧
      ((n : ℝ) - 1) * shtukaOrdinalf n - artinHasseDivisorShtukaObs p n =
        ((p : ℝ) - 1) * (padicValNat p (n - 1).factorial : ℝ) * shtukaOrdinalf n) ∧
    (∀ {p q : ℕ}, Nat.Prime p → p ≠ 2 → Nat.Prime q → p < q →
      padicValNat q (artinHasseTreeTau p q) + (p - 1) * padicValNat p (q - 1).factorial = q - 1) := by
  refine ⟨?_, ?_⟩
  · intro p n hp hp_odd hn2 hp_min
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hn1 : 1 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    -- 1. Cayley shtuka identity f(n^(n - 1)) = (n - 1) * f(n)
    have hcay_f : shtukaOrdinalf (n ^ (n - 1)) = ((n : ℝ) - 1) * shtukaOrdinalf n := by
      have hpow_aux : ∀ k : ℕ, shtukaOrdinalf (n ^ k) = (k : ℝ) * shtukaOrdinalf n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, shtukaOrdinalf_mul (pow_ne_zero k hn0) hn0, ih]
          push_cast
          ring
      rw [hpow_aux (n - 1), Nat.cast_sub hn1, Nat.cast_one]
    -- 2. Artin-Hasse n-divisor shtuka identity A_p(n) = s_p(n - 1) * f(n)
    have hah_f : artinHasseDivisorShtukaObs p n =
        (digitSumBase p (n - 1) : ℝ) * shtukaOrdinalf n := by
      unfold artinHasseDivisorShtukaObs
      rw [shtukaOrdinalf_eq_sum_primeFactors hn0, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq_mem
      rcases Nat.mem_primeFactors.mp hq_mem with ⟨hq_prime, hq_dvd, _⟩
      have hpq : p < q := lt_of_lt_of_le hp_min (Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd)
      have hlaw := artinHasseTreeTau_crossBase_divisor_law hp hp_odd hq_prime hpq hn1 hq_dvd
      rw [hlaw]
      push_cast
      ring
    -- 3. Cross-prime conservation via Legendre's formula (p - 1) v_p((n - 1)!) = (n - 1) - s_p(n - 1)
    have hleg := sub_one_mul_padicValNat_factorial (p := p) (n - 1)
    have hdig_le : digitSumBase p (n - 1) ≤ n - 1 := digitSumBase_le_self hp.two_le (n - 1)
    have hleg_R : ((n : ℝ) - 1) - (digitSumBase p (n - 1) : ℝ) =
        ((p : ℝ) - 1) * (padicValNat p (n - 1).factorial : ℝ) := by
      have hleg_nat : (p - 1) * padicValNat p (n - 1).factorial + digitSumBase p (n - 1) = n - 1 := by
        unfold digitSumBase at hdig_le ⊢
        omega
      have hcast_eq : (((p - 1) * padicValNat p (n - 1).factorial +
          digitSumBase p (n - 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hleg_nat
      push_cast at hcast_eq
      rw [Nat.cast_sub hp.one_le, Nat.cast_sub hn1] at hcast_eq
      norm_num at hcast_eq
      linarith
    have hcons :
        ((n : ℝ) - 1) * shtukaOrdinalf n - artinHasseDivisorShtukaObs p n =
          ((p : ℝ) - 1) * (padicValNat p (n - 1).factorial : ℝ) * shtukaOrdinalf n := by
      rw [hah_f]
      calc ((n : ℝ) - 1) * shtukaOrdinalf n - (digitSumBase p (n - 1) : ℝ) * shtukaOrdinalf n
          = (((n : ℝ) - 1) - (digitSumBase p (n - 1) : ℝ)) * shtukaOrdinalf n := by ring
        _ = ((p : ℝ) - 1) * (padicValNat p (n - 1).factorial : ℝ) * shtukaOrdinalf n := by
            rw [hleg_R]
    exact ⟨hcay_f, hah_f, hcons⟩
  · intro p q hp hp_odd hq hpq
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    haveI : Fact (Nat.Prime q) := ⟨hq⟩
    have hlaw := artinHasseTreeTau_crossBase_divisor_law hp hp_odd hq hpq hq.one_le (dvd_refl q)
    have hvq_fac : padicValNat q (q - 1).factorial = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rw [hq.dvd_factorial]
      omega
    rw [hlaw, hvq_fac, zero_add, padicValNat.self hq.one_lt, mul_one]
    have hleg := sub_one_mul_padicValNat_factorial (p := p) (q - 1)
    have hdig_le : digitSumBase p (q - 1) ≤ q - 1 := digitSumBase_le_self hp.two_le (q - 1)
    unfold digitSumBase at hdig_le ⊢
    omega

/-- **Twin-Prime Lane `p = 3` Carry Law & Unsieved Reciprocal Shtuka Resolvent Recovery**:
1. On **every** twin-prime candidate lane `(6 k - 1, 6 k + 1)` (`k ≥ 1`), both `τ_3(6 k - 1)` and
   `τ_3(6 k + 1)` are strictly odd (`v_2 = 0`), and crossing the midpoint `6 k` triggers the exact
   base-`3` Legendre carry drop
   `s_3((6 k - 1) - 1) - s_3((6 k + 1) - 1) = 2 · v_3(k) ≥ 0`
   (strictly `≥ 2` whenever `3 ∣ k`, as at `(17, 19)` and `(53, 55)`);
2. On **every** integer `m ≥ 5` coprime to `6` (covering **both** rails `6 k - 1` and `6 k + 1`
   with **zero** growing `z`-sieve), `0 < s_3(m - 1)`, `0 < A_3(m)`, and normalizing the
   Artin–Hasse `p = 3` tree observable recovers our bounded reciprocal shtuka resolvent identically:
   `(s_3(m - 1) · ln m) / ((m - 1) · A_3(m)) = shtukaReciprocalResolvent m`. -/
theorem artinHasse_p3_resolvent_and_twinLane_carry_law :
    (∀ {k : ℕ}, 1 ≤ k →
      Odd (artinHasseTreeTau 3 (6 * k - 1)) ∧
      Odd (artinHasseTreeTau 3 (6 * k + 1)) ∧
      (digitSumBase 3 ((6 * k - 1) - 1) : ℤ) -
        (digitSumBase 3 ((6 * k + 1) - 1) : ℤ) = 2 * (padicValNat 3 k : ℤ)) ∧
    (∀ {m : ℕ}, 5 ≤ m → Nat.Coprime m 6 →
      0 < digitSumBase 3 (m - 1) ∧
      0 < artinHasseDivisorShtukaObs 3 m ∧
      ((digitSumBase 3 (m - 1) : ℝ) * Real.log (m : ℝ)) /
        (((m : ℝ) - 1) * artinHasseDivisorShtukaObs 3 m) = shtukaReciprocalResolvent m) := by
  have hp3 : Nat.Prime 3 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨hp3⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    have hn1_pos : 1 ≤ 6 * k - 1 := by omega
    have hn2_pos : 1 ≤ 6 * k + 1 := by omega
    have hodd1 : Odd (6 * k - 1) := ⟨3 * k - 1, by omega⟩
    have hodd2 : Odd (6 * k + 1) := ⟨3 * k, by omega⟩
    have htau_odd1 := (artinHasseTreeTau_smallPrime_annihilation.2 hn1_pos hodd1).1
    have htau_odd2 := (artinHasseTreeTau_smallPrime_annihilation.2 hn2_pos hodd2).1
    refine ⟨htau_odd1, htau_odd2, ?_⟩
    have hsub1 : (6 * k - 1) - 1 = 6 * k - 2 := by omega
    have hsub2 : (6 * k + 1) - 1 = 6 * k := by omega
    rw [hsub1, hsub2]
    have hleg1 := sub_one_mul_padicValNat_factorial (p := 3) (6 * k - 2)
    have hleg2 := sub_one_mul_padicValNat_factorial (p := 3) (6 * k)
    have hdig1_le : digitSumBase 3 (6 * k - 2) ≤ 6 * k - 2 :=
      digitSumBase_le_self (by norm_num) (6 * k - 2)
    have hdig2_le : digitSumBase 3 (6 * k) ≤ 6 * k :=
      digitSumBase_le_self (by norm_num) (6 * k)
    have hfac_step : (6 * k).factorial = (6 * k) * ((6 * k - 1) * (6 * k - 2).factorial) := by
      set m : ℕ := 6 * k - 2
      have h6k : 6 * k = m + 2 := by omega
      rw [h6k, Nat.factorial_succ, Nat.factorial_succ]
      rfl
    have hnot3_mid : ¬ (3 ∣ (6 * k - 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have hv3_6k : padicValNat 3 (6 * k) = 1 + padicValNat 3 k := by
      have h6 : 6 * k = 3 * (2 * k) := by ring
      rw [h6, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
          padicValNat.mul (by norm_num) (by omega),
          padicValNat.eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 2)), zero_add]
    have hv3_fac : padicValNat 3 (6 * k).factorial =
        1 + padicValNat 3 k + padicValNat 3 (6 * k - 2).factorial := by
      rw [hfac_step,
          padicValNat.mul (by omega) (mul_ne_zero (by omega) (Nat.factorial_ne_zero _)),
          padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
          padicValNat.eq_zero_of_not_dvd hnot3_mid, zero_add, hv3_6k]
    unfold digitSumBase at hdig1_le hdig2_le ⊢
    omega
  · intro m hm5 hcop6
    have hm2 : 2 ≤ m := by omega
    have hmin_gt3 : 3 < m.minFac := by
      have hmin_prime : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
      have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hnot2 : m.minFac ≠ 2 := by
        intro h2
        rw [h2] at hmin_dvd
        have hcd : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd hmin_dvd (by decide)
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop6] at hcd
        omega
      have hnot3 : m.minFac ≠ 3 := by
        intro h3
        rw [h3] at hmin_dvd
        have hcd : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd hmin_dvd (by decide)
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop6] at hcd
        omega
      have hge2 := hmin_prime.two_le
      have hnot4 : m.minFac ≠ 4 := fun h4 => by rw [h4] at hmin_prime; norm_num at hmin_prime
      omega
    have hs3_pos : 0 < digitSumBase 3 (m - 1) := by
      unfold digitSumBase
      have hne : (3 : ℕ).digits (m - 1) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hlast_pos : 0 < ((3 : ℕ).digits (m - 1)).getLast hne :=
        Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 3 (by omega))
      exact lt_of_lt_of_le hlast_pos (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.getLast_mem hne))
    have hah_eq := (cayley_vs_artinHasse_shtuka_conservation.1 hp3 (by decide) hm2 hmin_gt3).2.1
    have hf_pos : 0 < shtukaOrdinalf m := shtukaOrdinalf_pos hm2
    have hah_pos : 0 < artinHasseDivisorShtukaObs 3 m := by
      rw [hah_eq]
      exact mul_pos (Nat.cast_pos.mpr hs3_pos) hf_pos
    have hres_eq :
        ((digitSumBase 3 (m - 1) : ℝ) * Real.log (m : ℝ)) /
          (((m : ℝ) - 1) * artinHasseDivisorShtukaObs 3 m) =
        shtukaReciprocalResolvent m := by
      rw [hah_eq, (shtukaReciprocalResolvent_characterization hm2).1]
      have hs3R : (digitSumBase 3 (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs3_pos)
      have hm1R : (m : ℝ) - 1 ≠ 0 := by
        have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        linarith
      have hfR : shtukaOrdinalf m ≠ 0 := ne_of_gt hf_pos
      field_simp
    exact ⟨hs3_pos, hah_pos, hres_eq⟩

end

end F1.ThetaLinkModel
