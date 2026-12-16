import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ShtukaMultiplicity.QuadraticCharDwork_candidate
import ShtukaMultiplicity.UnitCircleCMDichotomy_candidate

/-!
# Borger `𝔽₁` (`Λ`-ring) Pólya lift of Lambert `W`, CM `p^r` lifting, two-leg multiplicity, and intrinsic Arakelov slope comparator

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka, `Λ`-Ring Lift & CM Geometry — Zero Tensor / Radix Vocabulary)**

This module investigates and formalizes whether **Borger's `𝔽₁` (`Λ`-ring) plethystic lift of
Lambert `W` to Pólya's generating function for unlabelled rooted trees** supplies the missing
multiplicity engine, and combines it with the unit-circle CM curves (`ℤ[i]` and `ℤ[ω]`),
two-leg shtuka multiplicity on `v^2 = u^3 - u`, and an intrinsic Arakelov / Bost product-formula
slope comparator for `ζ_ℚ(i)(s) = ζ(s) β(s)`:

1. **Pólya's unlabelled rooted trees as the Borger `𝔽₁` (`Λ`-ring) lift of Lambert `W`**:
   - Cayley's labelled tree series `T(x) = -W_0(-x) = ∑ n^(n-1) / n! x^n` satisfies
     `T(x) = x exp(ψ_1(T)(x))` (retaining only the `m = 1` Adams operator, leaving `1 / n!`
     denominators and `p`-adic convergence boundary `p^(-1/(p-1)) = e^(-a_p)`).
   - Replacing `exp` by Borger's `Λ`-ring plethystic exponential `exp(∑_{m ≥ 1} ψ_m(B)(x) / m)`
     where `ψ_m(x) = x^m` (`Polynomial.expand`, matching `F1.ThetaLinkModel.powerLink m`) yields
     Pólya's functional equation `B(x) = x exp(∑_{m ≥ 1} B(x^m) / m) = ∑_{n ≥ 1} t_n x^n ∈ ℤ[[x]]`.
   - Under the shtuka logarithmic variation `θ_X = X d/dX`, the fractional `1 / m` denominators
     cancel identically (`θ_X(ψ_m(f)) = m · ψ_m(θ_X f)`), producing Otter's Witt-ghost recurrence
     `(n - 1) t_n = ∑_{k = 1}^{n - 1} t_{n - k} c_k` (`c_k = ∑_{d ∣ k} d t_d`, OEIS A000081:
     `[1, 1, 2, 4, 9, 20, 48]`), together with Gauss–Witt prime-power congruences
     `p^r ∣ (c_{p^r} - c_{p^(r-1)})` for **every** prime `p` and **every** `r ≥ 1`.
   - **Adelic conservation & unique `p = 2` exclusion**: Clearing all `p`-adic `1 / n!`
     denominators shrinks the real convergence radius from `e^(-1)` to Otter's radius
     `ρ = e^(-1 - R) < e^(-1)` (`81 / 250 < ρ < 171 / 500`). Crucially, among all prime Cayley
     coordinates `x_p = a_p e^(-a_p)`, **`p = 2` is the unique prime outside Pólya's Otter disc**
     (`x_2 = (ln 2) / 2 > 171 / 500 > ρ`), whereas **every odd prime `p ≥ 3` lies strictly inside**
     (`x_p ≤ x_3 < 81 / 250 < ρ`).

2. **Borger `Λ`-ring Frobenius lifts on `ℤ[i]` and `ℤ[ω]` and Dieudonné–Dwork `p^r` multiplicity**:
   - **Universal Dieudonné–Dwork prime-power lifting**: In any commutative ring `A`, any ring
     endomorphism `ψ : A →+* A` lifting Frobenius modulo `p` (`p ∣ (ψ x - x^p)`) automatically
     amplifies to arbitrary prime-power multiplicity `p^r ∣ (ψ(a^(p^(r-1))) - a^(p^r))` (`r ≥ 1`).
   - On `ℤ[i]` (lemniscatic CM, `j = 1728`, `Δ = -64`), `ψ_n = id` (`n ≡ 1 mod 4`), `conj`
     (`n ≡ 3 mod 4`) is a commuting multiplicative family of ring endomorphisms lifting Frobenius
     to `p^r` multiplicity at **every odd prime `p`** (both split and inert!), while **no** ring
     endomorphism lifts Frobenius at the ramified prime `p = 2`.
   - On `ℤ[ω]` (`HalfQuadInt 1`, equianharmonic CM, `j = 0`, `Δ = -27`), `ψ_n = id` (`n ≡ 1 mod 3`),
     `conj` (`n ≡ 2 mod 3`) lifts Frobenius at **`p = 2` to arbitrary `2^r` multiplicity**, while
     **no** ring endomorphism lifts Frobenius at `p = 3`.

3. **Horizontal multiplicity: Order-`m` Belyi–Beta, the `m^2` Wronskian wall, and Stepanov–Bombieri two-leg multiplicity on `v^2 = u^3 - u`**:
   - Order-`m` Belyi–Beta homogeneous section `belyiBetaHomog m u v` achieving simultaneous
     multiplicity `m` at both legs (`u^m ∣ B_m(u, v)` and `(v - u)^m ∣ (v^(2m-1) - B_m(u, v))`),
     reflection duality `b_m(x) + b_m(1 - x) = 1`, uniform `[0, 1]` archimedean bound
     `0 ≤ b_m(x) ≤ 1`, and CM `p^m` divisibility on `ℤ[i]` across all odd primes.
   - Exact `4 × 4` confluent Wronskian determinant `det W_{2, 2}(x_1, x_2) = (x_2 - x_1)^4`,
     proving why square single-leg jet determinants scale both valuation and height by `m^2`.
   - **Stepanov–Bombieri Lemniscatic Two-Leg Multiplicity Theorem**: For every odd prime `p`,
     every multiplicity `1 ≤ m ≤ (p - 1) / 2` (in particular `m = ⌊√p⌋` for `p ≥ 5`), and
     every `a > 3 m`, constructs a **nonzero** polynomial `F ∈ (ZMod p)[X]` of linear-in-`m`
     degree `≤ p (a - 1) + (m - 1) + 3 ((p - 1) / 2)` built from the two Frobenius legs
     `X ↦ X^p` and `(X^3 - X)^((p - 1) / 2)` that vanishes to multiplicity `≥ m`
     (`(X - C u_0)^m ∣ F`) at **every** non-`2`-torsion affine point `(u_0, v_0)` of the
     lemniscatic curve `v^2 = u^3 - u` over `𝔽_p`.

4. **Intrinsic Arakelov / Bost product-formula slope comparator for `ζ_ℚ(i)(s) = ζ(s) β(s)`**:
   - Self-contained pure-Mathlib Hurwitz decomposition of `gaussianDedekindZeta`, right-half-strip
     equivalence with `RiemannHypothesis ∧ BetaCompletedRH`, and an intrinsic Arakelov
     multiplicity-sequence contradiction free of tensor-network vocabulary and external radices.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators Classical Matrix Polynomial ZMod
open F1.ExponentialCoverFlow Polynomial

/-!
## 1. Borger's `𝔽₁` (`Λ`-ring) lift of Lambert `W` to Pólya's unlabelled rooted trees
-/

/-- The shtuka logarithmic derivative `θ_X(f) = X · f'(X)` on `R[X]`. -/
def logDerivPoly {R : Type*} [CommSemiring R] (f : R[X]) : R[X] :=
  X * f.derivative

/-- **Adams–Kodaira–Spencer Denominator Cancellation**:
For Borger's `m`-th Adams Frobenius operator `ψ_m(f)(X) = f(X^m)` (`Polynomial.expand R m f`),
`θ_X(ψ_m(f)) = m · ψ_m(θ_X(f))`, cancelling the `1 / m` denominator in the plethystic exponent
`∑_{m ≥ 1} ψ_m(B) / m`. -/
theorem logDerivPoly_expand {R : Type*} [CommSemiring R] (m : ℕ) (f : R[X]) :
    logDerivPoly (expand R m f) = (m : R[X]) * expand R m (logDerivPoly f) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [logDerivPoly]
  · unfold logDerivPoly
    rw [derivative_expand, map_mul, expand_X]
    have hpow : X * (X ^ (m - 1) : R[X]) = X ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
    calc X * (expand R m f.derivative * ((m : R[X]) * X ^ (m - 1)))
        = (m : R[X]) * ((X * X ^ (m - 1)) * expand R m f.derivative) := by ring
      _ = (m : R[X]) * (X ^ m * expand R m f.derivative) := by rw [hpow]

/-- **Iterated Shtuka Logarithmic Variation under `τ_N` (`expand R N`)**:
Iterating `θ_X = X d/dX` `k` times extracts the exact `k`-th power scale `N^k`:
`θ_X^[k](f(X^N)) = N^k · (θ_X^[k] f)(X^N)`. -/
theorem iterate_logDerivPoly_expand {R : Type*} [CommSemiring R] (N k : ℕ) (f : R[X]) :
    (logDerivPoly^[k]) (expand R N f) =
      ((N : R[X]) ^ k) * expand R N ((logDerivPoly^[k]) f) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hconst : logDerivPoly (((N : R[X]) ^ k) * expand R N ((logDerivPoly^[k]) f)) =
          ((N : R[X]) ^ k) * logDerivPoly (expand R N ((logDerivPoly^[k]) f)) := by
        unfold logDerivPoly
        have hderiv0 : Polynomial.derivative ((N : R[X]) ^ k) = 0 := by
          rw [← Nat.cast_pow, ← C_eq_natCast, derivative_C]
        rw [derivative_mul, hderiv0, zero_mul, zero_add]
        ring
      rw [hconst, logDerivPoly_expand, pow_succ]
      ring

/-- Step-`m` prefix table of Pólya's unlabelled rooted tree counts (OEIS A000081),
defined by pure structural recursion using Otter's recurrence
`(n - 1) t_n = ∑_{k = 1}^{n - 1} t_{n - k} ∑_{d ∣ k} d t_d` (`t_0 = 0`, `t_1 = 1`). -/
def polyaTreeTable : ℕ → (ℕ → ℕ)
  | 0 => fun n => if n == 1 then 1 else 0
  | m + 1 =>
      let prev := polyaTreeTable m
      let nextVal :=
        ((List.range (m + 1)).map fun i =>
          let k := i + 1
          let ck := ((List.range k).map fun j =>
            let d := j + 1
            if k % d == 0 then d * prev d else 0).sum
          prev (m + 2 - k) * ck).sum / (m + 1)
      fun n => if n == m + 2 then nextVal else prev n

/-- Pólya's unlabelled rooted tree counts `t_n` (OEIS A000081). -/
def polyaTreeCount (n : ℕ) : ℕ :=
  polyaTreeTable n n

/-- Exact OEIS A000081 values `[t_1, t_2, t_3, t_4, t_5, t_6, t_7] = [1, 1, 2, 4, 9, 20, 48]`. -/
theorem polyaTreeCount_first_seven :
    [polyaTreeCount 1, polyaTreeCount 2, polyaTreeCount 3, polyaTreeCount 4,
      polyaTreeCount 5, polyaTreeCount 6, polyaTreeCount 7] =
      [1, 1, 2, 4, 9, 20, 48] :=
  rfl

/-- Step-`m` rational prefix table for Pólya's sequence, avoiding truncated integer division. -/
def polyaTreeRatTable : ℕ → (ℕ → ℚ)
  | 0 => fun n => if n = 1 then 1 else 0
  | m + 1 =>
      let prev := polyaTreeRatTable m
      let nextVal :=
        (∑ k ∈ Finset.Icc 1 (m + 1),
          prev (m + 2 - k) * ∑ d ∈ k.divisors, (d : ℚ) * prev d) / ((m + 1 : ℕ) : ℚ)
      fun n => if n = m + 2 then nextVal else prev n

/-- Division-free rational Pólya–Otter sequence satisfying `(n - 1) b_n = ∑_{k=1}^{n-1} b_{n-k} c_k`
for every `n ≥ 2` as an exact algebraic identity over `ℚ`. -/
def polyaTreeRat (n : ℕ) : ℚ :=
  polyaTreeRatTable (n - 1) n

private lemma polyaTreeRatTable_add_eq (a : ℕ) :
    ∀ (s : ℕ) {n : ℕ}, n ≤ a + 1 → polyaTreeRatTable (a + s) n = polyaTreeRatTable a n
  | 0, _, _ => rfl
  | s + 1, n, hn => by
      have hstep : a + (s + 1) = (a + s) + 1 := by omega
      rw [hstep, polyaTreeRatTable]
      dsimp only
      rw [if_neg (by omega : n ≠ a + s + 2)]
      exact polyaTreeRatTable_add_eq a s hn

private lemma polyaTreeRatTable_eq_polyaTreeRat {m n : ℕ} (hn : n ≤ m + 1) :
    polyaTreeRatTable m n = polyaTreeRat n := by
  unfold polyaTreeRat
  have hm : m = (n - 1) + (m - (n - 1)) := by omega
  conv_lhs => rw [hm]
  exact polyaTreeRatTable_add_eq (n - 1) (m - (n - 1)) (by omega)

/-- **Exact Pólya–Otter Plethystic Differential Recurrence**:
For every `n ≥ 2`, `(n - 1) b_n = ∑_{k = 1}^{n - 1} b_{n - k} ∑_{d ∣ k} d b_d`. -/
theorem polyaTreeRat_otter_recurrence {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℚ) * polyaTreeRat n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        polyaTreeRat (n - k) * ∑ d ∈ k.divisors, (d : ℚ) * polyaTreeRat d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : m + 2 - 1 = m + 1 := by omega
  have hval : polyaTreeRat (m + 2) =
      (∑ k ∈ Finset.Icc 1 (m + 1),
        polyaTreeRatTable m (m + 2 - k) *
          ∑ d ∈ k.divisors, (d : ℚ) * polyaTreeRatTable m d) / ((m + 1 : ℕ) : ℚ) := by
    unfold polyaTreeRat
    rw [hsub, polyaTreeRatTable]
    dsimp only
    rw [if_pos rfl]
  rw [hsub, hval, mul_div_cancel₀ _ hm_ne]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
  rw [polyaTreeRatTable_eq_polyaTreeRat (by omega : m + 2 - k ≤ m + 1)]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
  rw [polyaTreeRatTable_eq_polyaTreeRat (by omega : d ≤ m + 1)]

/-- The big Witt ghost vector `c_k(t) = ∑_{d ∣ k} d · t_d` associated to an integer sequence `t`. -/
def wittGhostSum (t : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, (d : ℤ) * t d

/-- Pólya's Witt ghost counts `c_k = ∑_{d ∣ k} d · t_d`. -/
def polyaGhostCount (k : ℕ) : ℤ :=
  wittGhostSum (fun d => (polyaTreeCount d : ℤ)) k

/-- **Gauss–Witt Prime-Power Multiplicity Congruence**:
For **every** integer sequence `t : ℕ → ℤ`, **every** prime `p`, and **every** multiplicity `r ≥ 1`,
`c_{p^r}(t) - c_{p^(r - 1)}(t) = p^r · t(p^r)`, so `p^r ∣ (c_{p^r}(t) - c_{p^(r - 1)}(t))`.
In particular, Pólya's Witt ghost sequence satisfies `p^r ∣ (polyaGhostCount (p^r) - polyaGhostCount (p^(r-1)))`
for every prime `p` and every `r ≥ 1`. -/
theorem wittGhostSum_prime_pow_sub (t : ℕ → ℤ) {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) :
    wittGhostSum t (p ^ r) - wittGhostSum t (p ^ (r - 1)) =
      (p : ℤ) ^ r * t (p ^ r) ∧
      (p : ℤ) ^ r ∣ wittGhostSum t (p ^ r) - wittGhostSum t (p ^ (r - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  have hsum : ∀ n : ℕ, wittGhostSum t (p ^ n) =
      ∑ j ∈ Finset.range (n + 1), (p : ℤ) ^ j * t (p ^ j) := by
    intro n
    unfold wittGhostSum
    rw [Nat.divisors_prime_pow hp n, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp
  have hdiff : wittGhostSum t (p ^ (m + 1)) - wittGhostSum t (p ^ m) =
      (p : ℤ) ^ (m + 1) * t (p ^ (m + 1)) := by
    rw [hsum (m + 1), hsum m, Finset.sum_range_succ]
    ring
  exact ⟨hdiff, ⟨t (p ^ (m + 1)), hdiff⟩⟩

theorem polyaGhostCount_prime_pow_dvd {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) :
    (p : ℤ) ^ r ∣ polyaGhostCount (p ^ r) - polyaGhostCount (p ^ (r - 1)) :=
  (wittGhostSum_prime_pow_sub (fun d => (polyaTreeCount d : ℤ)) hp hr).2

/-- **Adelic Conservation & Unique `p = 2` Exclusion from Pólya's Otter Convergence Disc**:
1. Clearing all `1 / n!` denominators via the higher Adams terms `R > 0` shrinks the real critical
   radius from Cayley's `e^(-1)` to `ρ = exp(-1 - R) < exp(-1)`.
2. Every critical radius `ρ ∈ (0, 1)` satisfying Pólya's critical-point balance `ρ = exp(-1 - R)`
   with the two-sided plethystic tail sandwich
   `(1 / 2) * (ρ^2 + ρ^4) + (1 / 3) * ρ^3 ≤ R ≤ ρ^2 / (1 - ρ^2)`
   lies strictly in `(81 / 250, 171 / 500) = (0.324, 0.342)`.
3. Comparing every prime's Cayley coordinate `x_p = realTreeForward (primeWeight p)` against `ρ`:
   - **`p = 2` lies strictly outside the Otter disc**: `ρ < 171 / 500 < realTreeForward (primeWeight 2)`;
   - **Every odd prime `p ≥ 3` lies strictly inside the Otter disc**:
     `realTreeForward (primeWeight p) < 81 / 250 < ρ`. -/
theorem polya_otter_radius_excludes_two_admits_odd_primes
    {ρ R : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hbal : ρ = Real.exp (-1 - R))
    (hR_low : (1 / 2 : ℝ) * (ρ ^ 2 + ρ ^ 4) + (1 / 3 : ℝ) * ρ ^ 3 ≤ R)
    (hR_high : R ≤ ρ ^ 2 / (1 - ρ ^ 2)) :
    ρ < Real.exp (-1) ∧
      (81 / 250 : ℝ) < ρ ∧
      ρ < (171 / 500 : ℝ) ∧
      (171 / 500 : ℝ) < realTreeForward (primeWeight 2) ∧
      ∀ p : ℕ, Nat.Prime p → p ≠ 2 → realTreeForward (primeWeight p) < (81 / 250 : ℝ) := by
  have hR_pos : 0 < R := by
    have : 0 < (1 / 2 : ℝ) * (ρ ^ 2 + ρ ^ 4) + (1 / 3 : ℝ) * ρ ^ 3 := by positivity
    linarith
  have hlt_exp_neg1 : ρ < Real.exp (-1) := by
    rw [hbal]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hρ_gt : (81 / 250 : ℝ) < ρ := by
    by_contra hle
    push_neg at hle
    have hρ2 : ρ ^ 2 ≤ (81 / 250 : ℝ) ^ 2 := by nlinarith
    have hden : 1 - (81 / 250 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by linarith
    have hden_pos : (0 : ℝ) < 1 - ρ ^ 2 := by nlinarith
    have hR_bound : R ≤ (81 / 250 : ℝ) ^ 2 / (1 - (81 / 250 : ℝ) ^ 2) := by
      refine le_trans hR_high ?_
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    have hexp_neg1 := Real.exp_neg_one_gt_d9
    have hexp_negR : 1 - R ≤ Real.exp (-R) := by
      have := Real.add_one_le_exp (-R)
      linarith
    have hprod : Real.exp (-1 - R) = Real.exp (-1) * Real.exp (-R) := by
      rw [show -1 - R = -1 + -R by ring, Real.exp_add]
    have h1sub_pos : 0 < 1 - R := by linarith
    have hlower : 0.36787944116 * (1 - (81 / 250 : ℝ) ^ 2 / (1 - (81 / 250 : ℝ) ^ 2)) ≤ ρ := by
      rw [hbal, hprod]
      have h1 : 1 - (81 / 250 : ℝ) ^ 2 / (1 - (81 / 250 : ℝ) ^ 2) ≤ 1 - R := by linarith
      have h2 : 0 ≤ 1 - (81 / 250 : ℝ) ^ 2 / (1 - (81 / 250 : ℝ) ^ 2) := by norm_num
      nlinarith [Real.exp_pos (-R)]
    linarith
  have hρ_lt : ρ < (171 / 500 : ℝ) := by
    by_contra hge
    push_neg at hge
    have hρ2 : (171 / 500 : ℝ) ^ 2 ≤ ρ ^ 2 := by nlinarith
    have hρ3 : (171 / 500 : ℝ) ^ 3 ≤ ρ ^ 3 := by
      have : (171 / 500 : ℝ) ^ 2 * (171 / 500 : ℝ) ≤ ρ ^ 2 * ρ :=
        mul_le_mul hρ2 hge (by norm_num) (by positivity)
      simpa [pow_succ] using this
    have hρ4 : (171 / 500 : ℝ) ^ 4 ≤ ρ ^ 4 := by
      have : ((171 / 500 : ℝ) ^ 2) ^ 2 ≤ (ρ ^ 2) ^ 2 := by nlinarith
      simpa [← pow_mul] using this
    have hR_ge : (786 / 10000 : ℝ) ≤ R := by linarith
    have hexp1 := Real.exp_one_gt_d9
    have hexpR : 1 + R ≤ Real.exp R := by
      have := Real.add_one_le_exp R
      linarith
    have hinv : ρ * (Real.exp 1 * Real.exp R) = 1 := by
      rw [hbal, show -1 - R = -(1 + R) by ring, ← Real.exp_add, Real.exp_neg,
        inv_mul_cancel₀ (ne_of_gt (Real.exp_pos (1 + R)))]
    have hbig : 1 < ρ * (Real.exp 1 * Real.exp R) := by
      have hfac : (2.7182818283 : ℝ) * (1 + 786 / 10000) < Real.exp 1 * Real.exp R := by
        nlinarith [Real.exp_pos 1, Real.exp_pos R]
      nlinarith
    linarith
  have hx2 : (171 / 500 : ℝ) < realTreeForward (primeWeight 2) := by
    have hw2 : primeWeight 2 = Real.log 2 := by
      unfold primeWeight
      norm_num
    have hF2 : realTreeForward (primeWeight 2) = Real.log 2 / 2 := by
      rw [hw2]
      unfold realTreeForward
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hF2]
    linarith [Real.log_two_gt_d9]
  refine ⟨hlt_exp_neg1, hρ_gt, hρ_lt, hx2, fun p hp hp2 => ?_⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hle3 : realTreeForward (primeWeight p) ≤ realTreeForward (primeWeight 3) := by
    rcases eq_or_lt_of_le hp3 with rfl | hlt
    · exact le_rfl
    · have hw_lt : primeWeight p < primeWeight 3 := primeWeight_strictAnti (by norm_num) hlt
      exact le_of_lt (strictMonoOn_realTreeForward_Iic
        (le_of_lt (primeWeight_lt_one (by omega)))
        (le_of_lt (primeWeight_lt_one (by norm_num))) hw_lt)
  have hx3 : realTreeForward (primeWeight 3) < (81 / 250 : ℝ) := by
    have hw3 : primeWeight 3 = Real.log 3 / 2 := by
      unfold primeWeight
      norm_num
    have hexp_half : Real.exp (-(Real.log 3 / 2)) = (Real.sqrt 3)⁻¹ := by
      have hsq : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
        rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have hsqrt_eq : Real.exp (Real.log 3 / 2) = Real.sqrt 3 := by
        rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos (Real.log 3 / 2))), hsq]
      rw [Real.exp_neg, hsqrt_eq]
    have hF3 : realTreeForward (primeWeight 3) = Real.log 3 / (2 * Real.sqrt 3) := by
      rw [hw3]
      unfold realTreeForward
      rw [hexp_half]
      ring
    have hlog3_lt : Real.log 3 < 10 / 9 := by
      have hpow : (3 : ℝ) ^ (9 : ℕ) < Real.exp 10 := by
        have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he10 : (2718 / 1000 : ℝ) ^ (10 : ℕ) < Real.exp 1 ^ (10 : ℕ) :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have hexp10 : Real.exp 1 ^ (10 : ℕ) = Real.exp 10 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [← hexp10]
        exact lt_trans (by norm_num) he10
      have hlog_pow := (Real.log_lt_iff_lt_exp (by positivity : (0 : ℝ) < (3 : ℝ) ^ (9 : ℕ))).mpr hpow
      rw [Real.log_pow] at hlog_pow
      norm_num at hlog_pow
      linarith
    have hsqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt3_pos : 0 < 2 * Real.sqrt 3 := by positivity
    rw [hF3, div_lt_iff₀ hsqrt3_pos]
    nlinarith
  exact lt_of_le_of_lt hle3 hx3

/-!
## 2. Borger `Λ`-ring Frobenius lifts on `ℤ[i]` & `ℤ[ω]` and Dieudonné–Dwork `p^r` multiplicity
-/

/-- Binomial congruence amplification in any commutative ring `A`:
if `p^k ∣ (u - v)` with `k ≥ 1`, then `p^(k + 1) ∣ (u^p - v^p)`. -/
theorem pow_succ_dvd_pow_sub_pow {A : Type*} [CommRing A] {p k : ℕ}
    (hk : 1 ≤ k) {u v : A} (hdvd : (p : A) ^ k ∣ u - v) :
    (p : A) ^ (k + 1) ∣ u ^ p - v ^ p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rcases hdvd with ⟨w, hw⟩
    obtain ⟨K, hK⟩ := Polynomial.powAddExpansion v (u - v) p
    have huv : v + (u - v) = u := by ring
    rw [huv] at hK
    have hdiff : u ^ p - v ^ p =
        (p : A) * v ^ (p - 1) * (u - v) + (u - v) ^ 2 * K := by
      linear_combination hK
    rw [hdiff, hw]
    have hterm1 : (p : A) ^ (k + 1) ∣ (p : A) * v ^ (p - 1) * ((p : A) ^ k * w) := by
      refine ⟨v ^ (p - 1) * w, ?_⟩
      rw [pow_succ]
      ring
    have hterm2 : (p : A) ^ (k + 1) ∣ ((p : A) ^ k * w) ^ 2 * K := by
      have h2k : ((p : A) ^ k * w) ^ 2 * K = (p : A) ^ (2 * k) * (w ^ 2 * K) := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
        ring
      rw [h2k]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : A) (by omega : k + 1 ≤ 2 * k)) _
    exact dvd_add hterm1 hterm2

/-- **Universal Dieudonné–Dwork Prime-Power Multiplicity Lifting**:
In **any** commutative ring `A`, if a ring endomorphism `ψ : A →+* A` lifts Frobenius modulo `p`
(`∀ x : A, p ∣ (ψ x - x^p)`), then for **every** multiplicity `r ≥ 1` and **every** `a : A`,
`p^r ∣ (ψ(a^(p^(r - 1))) - a^(p^r))`. -/
theorem frobLift_pow_prime_dvd {A : Type*} [CommRing A] (p : ℕ)
    (ψ : A →+* A) (hlift : ∀ x : A, (p : A) ∣ ψ x - x ^ p) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ a : A, (p : A) ^ r ∣ ψ (a ^ (p ^ (r - 1))) - a ^ (p ^ r) := by
  intro r hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m with
  | zero =>
      intro a
      simpa using hlift a
  | succ m ih =>
      intro a
      have hring : ψ (a ^ (p ^ (m + 1))) = (ψ (a ^ (p ^ m))) ^ p := by
        rw [pow_succ, pow_mul, map_pow]
      have ih_m : (p : A) ^ (m + 1) ∣ ψ (a ^ (p ^ m)) - a ^ (p ^ (m + 1)) := by
        simpa using ih (by omega) a
      have hlift_m : (p : A) ^ (m + 2) ∣
          (ψ (a ^ (p ^ m))) ^ p - (a ^ (p ^ (m + 1))) ^ p :=
        pow_succ_dvd_pow_sub_pow (by omega) ih_m
      have hrhs : (a ^ (p ^ (m + 1))) ^ p = a ^ (p ^ (m + 2)) := by
        rw [← pow_mul, ← pow_succ]
      change (p : A) ^ (m + 2) ∣ ψ (a ^ (p ^ (m + 1))) - a ^ (p ^ (m + 2))
      rwa [hring, ← hrhs]

/-- Complex conjugation on `GaussianInt = ℤ[i]` packaged as a ring endomorphism. -/
def gaussianConjRingHom : GaussianInt →+* GaussianInt where
  toFun := star
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Borger's `Λ`-ring Adams operations `ψ_n` on `ℤ[i]` (defined for odd `n` via `χ_4`):
`ψ_n = id` when `n % 4 ≠ 3`, and `ψ_n = conj` when `n % 4 = 3`. -/
def gaussianLambdaPsi (n : ℕ) : GaussianInt →+* GaussianInt :=
  if n % 4 = 3 then gaussianConjRingHom else RingHom.id GaussianInt

/-- Galois conjugation on `HalfQuadInt k = ℤ[ω_k]` packaged as a ring endomorphism. -/
def HalfQuadInt.conjRingHom (k : ℤ) : HalfQuadInt k →+* HalfQuadInt k where
  toFun := HalfQuadInt.conj
  map_one' := by ext <;> simp [HalfQuadInt.conj]
  map_mul' x y := by ext <;> simp [HalfQuadInt.conj] <;> ring
  map_zero' := by ext <;> simp [HalfQuadInt.conj]
  map_add' x y := by ext <;> simp [HalfQuadInt.conj] <;> ring

/-- Borger's `Λ`-ring Adams operations `ψ_n` on the Eisenstein integers `ℤ[ω] = HalfQuadInt 1`
(defined for `3 ∤ n` via `χ_3`): `ψ_n = id` when `n % 3 ≠ 2`, and `ψ_n = conj` when `n % 3 = 2`. -/
def eisensteinLambdaPsi (n : ℕ) : HalfQuadInt 1 →+* HalfQuadInt 1 :=
  if n % 3 = 2 then HalfQuadInt.conjRingHom 1 else RingHom.id (HalfQuadInt 1)

/-- **Gaussian `Λ`-Ring Structure & Arbitrary `p^r` Multiplicity Across All Odd Primes (plus `p = 2` Ramification Obstruction)**:
1. `gaussianLambdaPsi m` and `gaussianLambdaPsi n` commute for all `m, n`, and compose
   multiplicatively `ψ_{m n} = ψ_m ∘ ψ_n` on all odd `m, n`.
2. For **every** odd prime `p` (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`!),
   **every** multiplicity `r ≥ 1`, and **every** `z ∈ ℤ[i]`,
   `(p : ℤ[i])^r ∣ (gaussianLambdaPsi p (z^(p^(r - 1))) - z^(p^r))`.
3. At the ramified prime `p = 2`, **no** ring endomorphism `ψ : ℤ[i] →+* ℤ[i]` lifts Frobenius
   (`¬ ∀ z : ℤ[i], (2 : ℤ[i]) ∣ (ψ z - z^2)`). -/
theorem gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity :
    (∀ m n : ℕ, (gaussianLambdaPsi m).comp (gaussianLambdaPsi n) =
      (gaussianLambdaPsi n).comp (gaussianLambdaPsi m)) ∧
    (∀ m n : ℕ, m % 2 = 1 → n % 2 = 1 →
      gaussianLambdaPsi (m * n) = (gaussianLambdaPsi m).comp (gaussianLambdaPsi n)) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ {r : ℕ}, 1 ≤ r → ∀ z : GaussianInt,
      (p : GaussianInt) ^ r ∣ gaussianLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r)) ∧
    (¬ ∃ ψ : GaussianInt →+* GaussianInt,
      ∀ z : GaussianInt, (2 : GaussianInt) ∣ ψ z - z ^ 2) := by
  have hconj_inv : gaussianConjRingHom.comp gaussianConjRingHom = RingHom.id GaussianInt := by
    apply RingHom.ext
    intro z
    ext <;> simp [gaussianConjRingHom]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n
    unfold gaussianLambdaPsi
    by_cases hm : m % 4 = 3 <;> by_cases hn : n % 4 = 3 <;> simp [hm, hn]
  · intro m n hm hn
    unfold gaussianLambdaPsi
    have hm_cases : m % 4 = 1 ∨ m % 4 = 3 := by omega
    have hn_cases : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hm_cases with hm1 | hm3 <;> rcases hn_cases with hn1 | hn3
    · have hmn : (m * n) % 4 = 1 := by rw [Nat.mul_mod, hm1, hn1]
      simp [hm1, hn1, hmn]
    · have hmn : (m * n) % 4 = 3 := by rw [Nat.mul_mod, hm1, hn3]
      simp [hm1, hn3, hmn]
    · have hmn : (m * n) % 4 = 3 := by rw [Nat.mul_mod, hm3, hn1]
      simp [hm3, hn1, hmn]
    · have hmn : (m * n) % 4 = 1 := by rw [Nat.mul_mod, hm3, hn3]
      simp [hm3, hn3, hmn, hconj_inv]
  · intro p hp hp2 r hr z
    haveI : Fact p.Prime := ⟨hp⟩
    apply frobLift_pow_prime_dvd p (gaussianLambdaPsi p) _ hr z
    intro x
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp_mod4 with hp1 | hp3
    · unfold gaussianLambdaPsi
      rw [if_neg (by omega : p % 4 ≠ 3), RingHom.id_apply]
      have hleg : legendreSym p (-1) = 1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four, hp1]
        rfl
      have h := quad_split_frob_sub_self p hp2 1 hleg x
      obtain ⟨q, hq⟩ := h
      exact ⟨-q, by linear_combination -hq⟩
    · unfold gaussianLambdaPsi
      rw [if_pos hp3]
      change (p : GaussianInt) ∣ star x - x ^ p
      have hleg : legendreSym p (-1) = -1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four, hp3]
        rfl
      have h := quad_inert_frob_sub_star p hp2 1 hleg x
      obtain ⟨q, hq⟩ := h
      exact ⟨-q, by linear_combination -hq⟩
  · rintro ⟨ψ, hψ⟩
    let i : GaussianInt := ⟨0, 1⟩
    have hi_sq : i ^ 2 = -1 := by
      rw [sq]
      ext <;> simp [i]
    have hψ_sq : (ψ i) ^ 2 = -1 := by
      rw [← map_pow, hi_sq, map_neg, map_one]
    obtain ⟨q, hq⟩ := hψ i
    rw [hi_sq] at hq
    have hre : (ψ i).re = 2 * q.re - 1 := by
      have h := congrArg Zsqrtd.re hq
      simp at h
      omega
    have him : (ψ i).im = 2 * q.im := by
      have h := congrArg Zsqrtd.im hq
      simp at h
      omega
    have hsq_re : ((ψ i) ^ 2).re = (ψ i).re ^ 2 - (ψ i).im ^ 2 := by
      rw [sq]
      simp
      ring
    rw [hψ_sq] at hsq_re
    change (-1 : ℤ) = (ψ i).re ^ 2 - (ψ i).im ^ 2 at hsq_re
    rw [hre, him] at hsq_re
    have hmod : 4 * (q.re ^ 2 - q.re - q.im ^ 2) = -2 := by linear_combination -hsq_re
    omega

/-- **Eisenstein `Λ`-Ring Repair at `p = 2` (`2^r` Multiplicity) & Complementary `p = 3` Obstruction**:
1. `eisensteinLambdaPsi` is multiplicative across all `m, n` coprime to `3`.
2. At **`p = 2`** (inert in `ℤ[ω]`, where `ℤ[i]` ramified!), `eisensteinLambdaPsi 2 = conj` lifts
   Frobenius to **arbitrary prime-power multiplicity `2^r`**:
   `∀ r ≥ 1, ∀ z : HalfQuadInt 1, (2 : HalfQuadInt 1)^r ∣ (eisensteinLambdaPsi 2 (z^(2^(r - 1))) - z^(2^r))`.
3. Conversely, at `p = 3` (ramified in `ℤ[ω]`, `Δ = -27`), **no** ring endomorphism of `HalfQuadInt 1`
   lifts Frobenius modulo `3`. -/
theorem eisensteinLambdaPsi_repairs_two_and_ramifies_at_three :
    (∀ m n : ℕ, m % 3 ≠ 0 → n % 3 ≠ 0 →
      eisensteinLambdaPsi (m * n) = (eisensteinLambdaPsi m).comp (eisensteinLambdaPsi n)) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ z : HalfQuadInt 1,
      (2 : HalfQuadInt 1) ^ r ∣ eisensteinLambdaPsi 2 (z ^ (2 ^ (r - 1))) - z ^ (2 ^ r)) ∧
    (¬ ∃ ψ : HalfQuadInt 1 →+* HalfQuadInt 1,
      ∀ z : HalfQuadInt 1, (3 : HalfQuadInt 1) ∣ ψ z - z ^ 3) := by
  have hconj_inv : (HalfQuadInt.conjRingHom 1).comp (HalfQuadInt.conjRingHom 1) =
      RingHom.id (HalfQuadInt 1) := by
    apply RingHom.ext
    intro z
    ext <;> simp [HalfQuadInt.conjRingHom, HalfQuadInt.conj]
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm hn
    unfold eisensteinLambdaPsi
    have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hn_cases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm_cases with hm1 | hm2 <;> rcases hn_cases with hn1 | hn2
    · have hmn : (m * n) % 3 = 1 := by rw [Nat.mul_mod, hm1, hn1]
      simp [hm1, hn1, hmn]
    · have hmn : (m * n) % 3 = 2 := by rw [Nat.mul_mod, hm1, hn2]
      simp [hm1, hn2, hmn]
    · have hmn : (m * n) % 3 = 2 := by rw [Nat.mul_mod, hm2, hn1]
      simp [hm2, hn1, hmn]
    · have hmn : (m * n) % 3 = 1 := by rw [Nat.mul_mod, hm2, hn2]
      simp [hm2, hn2, hmn, hconj_inv]
  · intro r hr z
    apply frobLift_pow_prime_dvd 2 (eisensteinLambdaPsi 2) _ hr z
    intro x
    unfold eisensteinLambdaPsi
    dsimp [HalfQuadInt.conjRingHom]
    have heven : ∀ a : ℤ, ∃ q : ℤ, a - a ^ 2 = 2 * q := by
      intro a
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k - 2 * k ^ 2, by ring⟩
      · exact ⟨-2 * k ^ 2 - k, by ring⟩
    obtain ⟨qa, hqa⟩ := heven x.re
    obtain ⟨qb, hqb⟩ := heven (-x.im)
    refine ⟨⟨qa - qb, qb - x.re * x.im⟩, ?_⟩
    rw [sq]
    ext <;> simp [HalfQuadInt.conj]
    · linear_combination hqa - hqb
    · linear_combination hqb
  · rintro ⟨ψ, hψ⟩
    let w := HalfQuadInt.omega 1
    have hw_quad : w ^ 2 - w + 1 = 0 := by
      simpa using HalfQuadInt.omega_sq_sub_omega_add 1
    have hw_cube : w ^ 3 = -1 := by
      linear_combination (w + 1) * hw_quad
    have hψ_quad : (ψ w) ^ 2 - ψ w + 1 = 0 := by
      have h := congrArg ψ hw_quad
      simpa using h
    obtain ⟨q, hq⟩ := hψ w
    rw [hw_cube] at hq
    have h3re : (3 : HalfQuadInt 1).re = 3 := rfl
    have h3im : (3 : HalfQuadInt 1).im = 0 := rfl
    have hre : (ψ w).re = 3 * q.re - 1 := by
      have h := congrArg HalfQuadInt.re hq
      simp [h3re, h3im] at h
      omega
    have him : (ψ w).im = 3 * q.im := by
      have h := congrArg HalfQuadInt.im hq
      simp [h3re, h3im] at h
      omega
    have hq_re := congrArg HalfQuadInt.re hψ_quad
    rw [sq] at hq_re
    simp [hre, him] at hq_re
    have hmod : 3 * (q.re ^ 2 - q.re - q.im ^ 2) = -1 := by linarith
    omega

/-!
## 3. Order-`m` Belyi–Beta multiplicity, the `m^2` Wronskian wall, and Stepanov–Bombieri two-leg multiplicity on `v^2 = u^3 - u`
-/

/-- Homogeneous order-`m` Belyi–Beta polynomial
`B_m(u, v) = ∑_{j = 0}^{m - 1} C(2m - 1, m + j) u^(m + j) (v - u)^(m - 1 - j)`.
Generalizes `BelyiForcedSquare` (`m = 2`) to arbitrary simultaneous multiplicity `m ≥ 1` at both
`u = 0` (`u^m ∣ B_m(u, v)`) and the diagonal `u = v` (`(v - u)^m ∣ (v^(2m - 1) - B_m(u, v))`). -/
def belyiBetaHomog {R : Type*} [CommRing R] (m : ℕ) (u v : R) : R :=
  ∑ j ∈ Finset.range m,
    ((2 * m - 1).choose (m + j) : R) * u ^ (m + j) * (v - u) ^ (m - 1 - j)

/-- **Order-`m` Belyi–Beta Simultaneous Two-Leg Multiplicity & Reflection Duality**:
For every `m ≥ 1` and all `u, v` in any commutative ring `R`:
1. `u^m ∣ belyiBetaHomog m u v`;
2. `belyiBetaHomog m u v + belyiBetaHomog m (v - u) v = v^(2m - 1)` (yielding the reflection
   functional equation `b_m(x) + b_m(1 - x) = 1` at `v = 1`);
3. `(v - u)^m ∣ (v^(2m - 1) - belyiBetaHomog m u v)`. -/
theorem belyiBetaHomog_multiplicity {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (u v : R) :
    (u ^ m ∣ belyiBetaHomog m u v) ∧
    (belyiBetaHomog m u v + belyiBetaHomog m (v - u) v = v ^ (2 * m - 1)) ∧
    ((v - u) ^ m ∣ v ^ (2 * m - 1) - belyiBetaHomog m u v) := by
  have hdvd_left : ∀ a b : R, a ^ m ∣ belyiBetaHomog m a b := by
    intro a b
    refine ⟨∑ j ∈ Finset.range m,
      ((2 * m - 1).choose (m + j) : R) * a ^ j * (b - a) ^ (m - 1 - j), ?_⟩
    unfold belyiBetaHomog
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hduality : belyiBetaHomog m u v + belyiBetaHomog m (v - u) v = v ^ (2 * m - 1) := by
    have hv : v = u + (v - u) := by ring
    have hbinom : v ^ (2 * m - 1) =
        ∑ k ∈ Finset.range (2 * m),
          ((2 * m - 1).choose k : R) * u ^ k * (v - u) ^ (2 * m - 1 - k) := by
      conv_lhs => rw [hv]
      rw [add_pow]
      have hlen : 2 * m - 1 + 1 = 2 * m := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hbinom_split :
        (∑ k ∈ Finset.range (2 * m),
          ((2 * m - 1).choose k : R) * u ^ k * (v - u) ^ (2 * m - 1 - k)) =
        (∑ k ∈ Finset.range m,
          ((2 * m - 1).choose k : R) * u ^ k * (v - u) ^ (2 * m - 1 - k)) +
        (∑ j ∈ Finset.range m,
          ((2 * m - 1).choose (m + j) : R) * u ^ (m + j) * (v - u) ^ (2 * m - 1 - (m + j))) := by
      have h2m : Finset.range (2 * m) = Finset.range (m + m) := by
        congr 1
        omega
      rw [h2m]
      exact Finset.sum_range_add
        (fun k => ((2 * m - 1).choose k : R) * u ^ k * (v - u) ^ (2 * m - 1 - k)) m m
    rw [hbinom, hbinom_split]
    have hsecond :
        (∑ j ∈ Finset.range m,
          ((2 * m - 1).choose (m + j) : R) * u ^ (m + j) * (v - u) ^ (2 * m - 1 - (m + j))) =
        belyiBetaHomog m u v := by
      unfold belyiBetaHomog
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : 2 * m - 1 - (m + j) = m - 1 - j := by omega
      rw [hexp]
    have hfirst :
        (∑ k ∈ Finset.range m,
          ((2 * m - 1).choose k : R) * u ^ k * (v - u) ^ (2 * m - 1 - k)) =
        belyiBetaHomog m (v - u) v := by
      rw [← Finset.sum_range_reflect]
      unfold belyiBetaHomog
      have hsub_uv : v - (v - u) = u := by ring
      simp_rw [hsub_uv]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp1 : 2 * m - 1 - (m - 1 - j) = m + j := by omega
      have hle : m - 1 - j ≤ 2 * m - 1 := by omega
      have hchoose : (2 * m - 1).choose (m - 1 - j) = (2 * m - 1).choose (m + j) := by
        rw [← Nat.choose_symm hle, hexp1]
      rw [hchoose, hexp1]
      ring
    rw [hfirst, hsecond, add_comm]
  refine ⟨hdvd_left u v, hduality, ?_⟩
  have hsub : v ^ (2 * m - 1) - belyiBetaHomog m u v = belyiBetaHomog m (v - u) v := by
    linear_combination -hduality
  rw [hsub]
  exact hdvd_left (v - u) v

/-- **Uniform `[0, 1]` Archimedean Bound on `belyiBetaHomog m x 1`**:
For every `m ≥ 1` and `x ∈ [0, 1]`, `0 ≤ belyiBetaHomog m x 1 ≤ 1` (no archimedean height blow-up
as `m → ∞` on `[0, 1]`). -/
theorem belyiBetaHomog_unit_bound {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ belyiBetaHomog m x 1 ∧ belyiBetaHomog m x 1 ≤ 1 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ belyiBetaHomog m y 1 := by
    intro y hy0 hy1
    unfold belyiBetaHomog
    apply Finset.sum_nonneg
    intro j _
    have hy1_sub : 0 ≤ 1 - y := by linarith
    positivity
  have hpos_x := hnonneg x hx0 hx1
  have hpos_1x := hnonneg (1 - x) (by linarith) (by linarith)
  have hsum1 : belyiBetaHomog m x 1 + belyiBetaHomog m (1 - x) 1 = 1 := by
    simpa using (belyiBetaHomog_multiplicity hm x (1 : ℝ)).2.1
  exact ⟨hpos_x, by linarith⟩

/-- **CM `Λ`-Ring Order-`m` Belyi–Beta `p^m` Divisibility Across All Odd Primes**:
Pairing `u = gaussianLambdaPsi p z` and `v = z^p` in `belyiBetaHomog m u v` amplifies the
degree-`p` CM Frobenius congruence `p ∣ (z^p - ψ_p(z))` to **`p^m` divisibility** on `ℤ[i]` for
every odd prime `p` (both split and inert) and every multiplicity `m ≥ 1`! -/
theorem gaussian_belyiBetaHomog_prime_pow_dvd {p m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (z : GaussianInt) :
    (p : GaussianInt) ^ m ∣
      (z ^ p) ^ (2 * m - 1) - belyiBetaHomog m (gaussianLambdaPsi p z) (z ^ p) := by
  have h1 : (p : GaussianInt) ∣ gaussianLambdaPsi p z - z ^ p := by
    have h := gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2
      (r := 1) (by omega) z
    simpa using h
  have hneg : (p : GaussianInt) ∣ z ^ p - gaussianLambdaPsi p z := by
    rcases h1 with ⟨q, hq⟩
    exact ⟨-q, by linear_combination -hq⟩
  have hpow : (p : GaussianInt) ^ m ∣ (z ^ p - gaussianLambdaPsi p z) ^ m := pow_dvd_pow_of_dvd hneg m
  exact dvd_trans hpow ((belyiBetaHomog_multiplicity hm
    (gaussianLambdaPsi p z) (z ^ p)).2.2)

/-- The `4 × 4` single-variable confluent jet Wronskian matrix at two nodes `(x_1, x_2)` with
jet multiplicity `m = 2` (rows `{1, X, X^2, X^3}`, columns `{ev_{x_1}, ev'_{x_1}, ev_{x_2}, ev'_{x_2}}`). -/
def confluentWronskianTwoTwo {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 1, 0;
     x₁, 1, x₂, 1;
     x₁ ^ 2, 2 * x₁, x₂ ^ 2, 2 * x₂;
     x₁ ^ 3, 3 * x₁ ^ 2, x₂ ^ 3, 3 * x₂ ^ 2]

/-- **The Square Single-Leg Confluent Wronskian `m^2` Scaling Wall**:
`det (confluentWronskianTwoTwo x₁ x₂) = (x₂ - x₁)^4 = ((x₂ - x₁)^1)^(2^2)`:
imposing jet multiplicity `m = 2` in a square `1`-variable Vandermonde-Wronskian matrix multiplies
**both** the `p`-adic difference exponent and the archimedean polynomial degree by `m^2 = 4`,
leaving their slope ratio invariant. Breaking this `1`-leg scaling trap requires an asymmetric
**two-leg** evaluation (such as Stepanov–Bombieri below). -/
theorem det_confluentWronskianTwoTwo {R : Type*} [CommRing R] (x₁ x₂ : R) :
    (confluentWronskianTwoTwo x₁ x₂).det = (x₂ - x₁) ^ 4 := by
  have s1 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := rfl
  have s2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [confluentWronskianTwoTwo, Matrix.det_fin_three, s1, s2]
  ring

/-- The lemniscatic Euler polynomial `E_p(X) = (X^3 - X)^((p - 1) / 2) ∈ (ZMod p)[X]`, which
evaluates to `+1` on every non-`2`-torsion affine point `(u_0, v_0)` of `v^2 = u^3 - u` over `𝔽_p`. -/
def lemniscaticEulerPoly (p : ℕ) : (ZMod p)[X] :=
  (X ^ 3 - X) ^ ((p - 1) / 2)

private lemma lemniscaticEulerPoly_eval_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {u₀ v₀ : ZMod p} (hcurve : v₀ ^ 2 = u₀ ^ 3 - u₀) (hv₀ : v₀ ≠ 0) :
    (lemniscaticEulerPoly p).eval u₀ = 1 := by
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  unfold lemniscaticEulerPoly
  rw [eval_pow, eval_sub, eval_pow, eval_X, ← hcurve, ← pow_mul, hodd]
  exact ZMod.pow_card_sub_one_eq_one hv₀

private lemma lemniscaticEulerPoly_log_deriv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (X ^ 3 - X) * (lemniscaticEulerPoly p).derivative =
      C (((p - 1) / 2 : ℕ) : ZMod p) * (3 * X ^ 2 - 1) * lemniscaticEulerPoly p := by
  let q := (p - 1) / 2
  have hq : 1 ≤ q := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    have := hp.two_le
    dsimp [q]; omega
  unfold lemniscaticEulerPoly
  change (X ^ 3 - X) * Polynomial.derivative ((X ^ 3 - X : (ZMod p)[X]) ^ q) =
    C (q : ZMod p) * (3 * X ^ 2 - 1) * (X ^ 3 - X) ^ q
  rw [derivative_pow]
  have hd : (X ^ 3 - X : (ZMod p)[X]).derivative = 3 * X ^ 2 - 1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    simp [map_ofNat]
  have hpow : (X ^ 3 - X : (ZMod p)[X]) * (X ^ 3 - X) ^ (q - 1) = (X ^ 3 - X) ^ q := by
    rw [← pow_succ', Nat.sub_add_cancel hq]
  rw [hd, C_eq_natCast]
  calc (X ^ 3 - X : (ZMod p)[X]) * ((q : (ZMod p)[X]) * (X ^ 3 - X) ^ (q - 1) * (3 * X ^ 2 - 1))
      = (q : (ZMod p)[X]) * (3 * X ^ 2 - 1) * ((X ^ 3 - X) * (X ^ 3 - X) ^ (q - 1)) := by ring
    _ = (q : (ZMod p)[X]) * (3 * X ^ 2 - 1) * (X ^ 3 - X) ^ q := by rw [hpow]

private lemma lemniscaticEulerPoly_low_coeff {p : ℕ} [Fact p.Prime] :
    (∀ n < (p - 1) / 2, (lemniscaticEulerPoly p).coeff n = 0) ∧
      (lemniscaticEulerPoly p).coeff ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  let q := (p - 1) / 2
  have hfac : lemniscaticEulerPoly p = X ^ q * (X ^ 2 - 1) ^ q := by
    unfold lemniscaticEulerPoly
    change (X ^ 3 - X : (ZMod p)[X]) ^ q = X ^ q * (X ^ 2 - 1) ^ q
    rw [← mul_pow]
    congr 1
    ring
  rw [hfac]
  constructor
  · intro n hn
    rw [coeff_X_pow_mul', if_neg (not_le_of_gt hn)]
  · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp [q]

private def stepanovPolyP (p : ℕ) : ℕ → ℕ → (ZMod p)[X]
  | 0, j => X ^ j
  | k + 1, j =>
      (X ^ 3 - X) * (stepanovPolyP p k j).derivative -
        C (k : ZMod p) * (3 * X ^ 2 - 1) * stepanovPolyP p k j

private def stepanovPolyQ (p : ℕ) : ℕ → ℕ → (ZMod p)[X]
  | 0, j => X ^ j
  | k + 1, j =>
      (C (((p - 1) / 2 : ℕ) : ZMod p) - C (k : ZMod p)) * (3 * X ^ 2 - 1) *
          stepanovPolyQ p k j +
        (X ^ 3 - X) * (stepanovPolyQ p k j).derivative

private lemma natDegree_X_cubed_sub_X_le (R : Type*) [CommRing R] :
    (X ^ 3 - X : R[X]).natDegree ≤ 3 := by
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact natDegree_X_pow_le 3
  · exact le_trans natDegree_X_le (by omega)

private lemma natDegree_three_X_sq_sub_one_le (R : Type*) [CommRing R] :
    (3 * X ^ 2 - 1 : R[X]).natDegree ≤ 2 := by
  have h3 : (3 : R[X]) = C 3 := (map_ofNat C 3).symm
  have h1 : (1 : R[X]) = C 1 := rfl
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · rw [h3]
    exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le 2)
  · rw [h1, natDegree_C]
    omega

private lemma natDegree_mul_deriv_step_le {R : Type*} [CommRing R] (f : R[X]) :
    ((X ^ 3 - X) * f.derivative).natDegree ≤ f.natDegree + 2 := by
  by_cases hdf : f.derivative = 0
  · simp [hdf]
  · have hdeg_pos : 1 ≤ f.natDegree := by
      by_contra h0
      have hf0 : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hf0, derivative_C] at hdf
      exact hdf rfl
    have hderiv_le : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    refine le_trans (natDegree_mul_le (p := X ^ 3 - X) (q := f.derivative)) ?_
    have h3 := natDegree_X_cubed_sub_X_le R
    omega

private lemma natDegree_stepanovPolyP_le (p k j : ℕ) :
    (stepanovPolyP p k j).natDegree ≤ j + 2 * k := by
  induction k with
  | zero =>
      simpa [stepanovPolyP] using natDegree_X_pow_le j
  | succ k ih =>
      simp only [stepanovPolyP]
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · have := natDegree_mul_deriv_step_le (stepanovPolyP p k j)
        omega
      · rw [mul_assoc]
        refine le_trans (natDegree_C_mul_le _ _) ?_
        refine le_trans (natDegree_mul_le) ?_
        have h2 := natDegree_three_X_sq_sub_one_le (ZMod p)
        omega

private lemma natDegree_stepanovPolyQ_le (p k j : ℕ) :
    (stepanovPolyQ p k j).natDegree ≤ j + 2 * k := by
  induction k with
  | zero =>
      simpa [stepanovPolyQ] using natDegree_X_pow_le j
  | succ k ih =>
      simp only [stepanovPolyQ]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [← C_sub, mul_assoc]
        refine le_trans (natDegree_C_mul_le _ _) ?_
        refine le_trans (natDegree_mul_le) ?_
        have h2 := natDegree_three_X_sq_sub_one_le (ZMod p)
        omega
      · have := natDegree_mul_deriv_step_le (stepanovPolyQ p k j)
        omega

/-- Taylor–Hasse multiplicity criterion in any commutative ring `R`:
if `(hasseDeriv k F).eval r = 0` for all `k < m`, then `(X - C r)^m ∣ F`. -/
theorem pow_X_sub_C_dvd_of_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {F : R[X]} {r : R} {m : ℕ}
    (hzero : ∀ k < m, (hasseDeriv k F).eval r = 0) :
    (X - C r) ^ m ∣ F := by
  have hxm : X ^ m ∣ taylor r F := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [taylor_coeff]
    exact hzero k hk
  rcases hxm with ⟨Q, hQ⟩
  refine ⟨Q.comp (X - C r), ?_⟩
  have hinv : (taylor r F).comp (X - C r) = F := by
    rw [taylor_apply, comp_assoc]
    have hlin : (X + C r : R[X]).comp (X - C r) = X := by
      simp [add_comp]
    rw [hlin, comp_X]
  rw [← hinv, hQ, mul_comp, X_pow_comp]

/-- **Stepanov–Bombieri Lemniscatic Two-Leg Multiplicity Theorem (`v^2 = u^3 - u` over `𝔽_p`)**:
For every odd prime `p`, every multiplicity `m` with `1 ≤ m ≤ (p - 1) / 2` (in particular
`m = Nat.sqrt p` for all `p ≥ 5`), and every `a > 3 m`, there exists a **nonzero** polynomial
`F ∈ (ZMod p)[X]` built intrinsically from the two Frobenius legs `X ↦ X^p` and
`E_p(X) = (X^3 - X)^((p - 1) / 2)` such that:
1. `F ≠ 0`;
2. `F.natDegree ≤ p * (a - 1) + (m - 1) + 3 * ((p - 1) / 2)` (linear in `m`, breaking the
   `m^2` single-leg Wronskian wall without taking `m`-th powers);
3. For **every** non-`2`-torsion affine point `(u_0, v_0)` of the lemniscatic curve
   `v_0^2 = u_0^3 - u_0` (`v_0 ≠ 0`) over `ZMod p`, `F` vanishes at `u_0` to **multiplicity at
   least `m`**: `(X - C u_0)^m ∣ F`. -/
theorem stepanov_bombieri_lemniscatic_twoLeg_multiplicity
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (m a : ℕ) (hm1 : 1 ≤ m) (hm_half : m ≤ (p - 1) / 2) (ha : 3 * m < a) :
    ∃ F : (ZMod p)[X],
      F ≠ 0 ∧
      F.natDegree ≤ p * (a - 1) + (m - 1) + 3 * ((p - 1) / 2) ∧
      ∀ u₀ v₀ : ZMod p, v₀ ^ 2 = u₀ ^ 3 - u₀ → v₀ ≠ 0 → (X - C u₀) ^ m ∣ F := by
  have ha1 : 1 ≤ a := by omega
  have hp_pos : 0 < p := hp.out.pos
  let V := Bool × Fin m × Fin a → ZMod p
  let polyA (c : V) (j : Fin m) : (ZMod p)[X] :=
    ∑ i : Fin a, monomial i.1 (c (false, j, i))
  let polyB (c : V) (j : Fin m) : (ZMod p)[X] :=
    ∑ i : Fin a, monomial i.1 (c (true, j, i))
  let collapsedR (c : V) (k : ℕ) : (ZMod p)[X] :=
    ∑ j : Fin m, (stepanovPolyP p k j.1 * polyA c j + stepanovPolyQ p k j.1 * polyB c j)
  let Φ : (Bool × Fin m × Fin a → ZMod p) → (Fin m × Fin (a + 3 * m) → ZMod p) :=
    fun c kd => (collapsedR c kd.1.1).coeff kd.2.1
  have hcard :
      Fintype.card (Fin m × Fin (a + 3 * m) → ZMod p) <
        Fintype.card (Bool × Fin m × Fin a → ZMod p) := by
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, ZMod.card]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by nlinarith)
  obtain ⟨c₁, c₂, hc_neq, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
  let c : V := c₁ - c₂
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hc_neq
  have hc_ker : Φ c = 0 := by
    ext ⟨k, d⟩
    rw [Pi.zero_apply]
    have hA_sub : ∀ j, polyA (c₁ - c₂) j = polyA c₁ j - polyA c₂ j := by
      intro j
      dsimp [polyA]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact map_sub (monomial i.1) (c₁ (false, j, i)) (c₂ (false, j, i))
    have hB_sub : ∀ j, polyB (c₁ - c₂) j = polyB c₁ j - polyB c₂ j := by
      intro j
      dsimp [polyB]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact map_sub (monomial i.1) (c₁ (true, j, i)) (c₂ (true, j, i))
    have hR_sub : collapsedR (c₁ - c₂) k.1 = collapsedR c₁ k.1 - collapsedR c₂ k.1 := by
      dsimp [collapsedR]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA_sub j, hB_sub j]
      ring
    have happ := congrFun hΦ_eq (k, d)
    dsimp [Φ, c] at happ ⊢
    rw [hR_sub, coeff_sub, happ, sub_self]
  let P₁ : (ZMod p)[X] := ∑ j : Fin m, X ^ j.1 * expand (ZMod p) p (polyA c j)
  let P₂ : (ZMod p)[X] := ∑ j : Fin m, X ^ j.1 * expand (ZMod p) p (polyB c j)
  let F : (ZMod p)[X] := P₁ + lemniscaticEulerPoly p * P₂
  have hdeg_polyAB : ∀ (g : Fin a → ZMod p),
      (∑ i : Fin a, monomial i.1 (g i)).natDegree ≤ a - 1 := by
    intro g
    refine le_trans (natDegree_sum_le _ _) ?_
    simp only [Finset.fold_max_le]
    refine ⟨by omega, fun i _ => le_trans (natDegree_monomial_le (g i)) (by omega)⟩
  have hR_zero : ∀ k : Fin m, collapsedR c k.1 = 0 := by
    intro k
    have hdegR : (collapsedR c k.1).natDegree < a + 3 * m := by
      dsimp [collapsedR]
      refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (natDegree_mul_le) ?_
        have hP := natDegree_stepanovPolyP_le p k.1 j.1
        have hA : (polyA c j).natDegree ≤ a - 1 := hdeg_polyAB (fun i => c (false, j, i))
        have hj2 := j.2
        have hk2 := k.2
        omega
      · refine lt_of_le_of_lt (natDegree_mul_le) ?_
        have hQ := natDegree_stepanovPolyQ_le p k.1 j.1
        have hB : (polyB c j).natDegree ≤ a - 1 := hdeg_polyAB (fun i => c (true, j, i))
        have hj2 := j.2
        have hk2 := k.2
        omega
    ext d
    rw [coeff_zero]
    by_cases hd : d < a + 3 * m
    · have happ := congrFun hc_ker (k, ⟨d, hd⟩)
      exact happ
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdegR (by omega))
  have hcoeff_block : ∀ (g : Fin m → Fin a → ZMod p) (n : ℕ),
      (∑ j : Fin m, X ^ j.1 * expand (ZMod p) p (∑ i : Fin a, monomial i.1 (g j i))).coeff n =
        if hrem : n % p < m then
          if hquo : n / p < a then g ⟨n % p, hrem⟩ ⟨n / p, hquo⟩ else 0
        else 0 := by
    intro g n
    rw [finset_sum_coeff]
    have hterm : ∀ j : Fin m,
        (X ^ j.1 * expand (ZMod p) p (∑ i : Fin a, monomial i.1 (g j i))).coeff n =
          if n % p = j.1 then
            if hquo : n / p < a then g j ⟨n / p, hquo⟩ else 0
          else 0 := by
      intro j
      have hj_lt_p : j.1 < p := by omega
      rw [coeff_X_pow_mul']
      by_cases hjn : j.1 ≤ n
      · rw [if_pos hjn, coeff_expand hp_pos]
        by_cases hdvd : p ∣ n - j.1
        · rw [if_pos hdvd]
          rcases hdvd with ⟨q, hq⟩
          have hq' : n - j.1 = q * p := by rw [mul_comm p q] at hq; exact hq
          have hn_eq : n = j.1 + q * p := by omega
          have hmod : n % p = j.1 := by
            rw [hn_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt_p]
          have hdiv_n : n / p = q := by
            rw [hn_eq, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hj_lt_p, zero_add]
          have hdiv_sub : (n - j.1) / p = q := by
            rw [hq, Nat.mul_div_cancel_left q hp_pos]
          rw [if_pos hmod, hdiv_sub, ← hdiv_n, finset_sum_coeff]
          simp only [coeff_monomial]
          by_cases hquo : n / p < a
          · rw [dif_pos hquo, Finset.sum_eq_single ⟨n / p, hquo⟩]
            · simp
            · intro i _ hi
              rw [if_neg]
              intro heq
              exact hi (Fin.ext heq)
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · rw [dif_neg hquo]
            refine Finset.sum_eq_zero fun i _ => if_neg ?_
            have := i.2
            omega
        · have hmod_ne : n % p ≠ j.1 := by
            intro hmod
            apply hdvd
            refine ⟨n / p, ?_⟩
            have hdivmod := Nat.div_add_mod n p
            omega
          rw [if_neg hdvd, if_neg hmod_ne]
      · have hmod_ne : n % p ≠ j.1 := by
          have hmod_le : n % p ≤ n := Nat.mod_le n p
          omega
        rw [if_neg hjn, if_neg hmod_ne]
    simp_rw [hterm]
    by_cases hrem : n % p < m
    · rw [dif_pos hrem, Finset.sum_eq_single ⟨n % p, hrem⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro heq
        exact hj (Fin.ext heq.symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg hrem]
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      have := j.2
      omega
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hP₂_zero : P₂ = 0 := by
      by_contra hP₂_ne
      have hex : ∃ n, P₂.coeff n ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hP₂_ne
        ext n
        rw [hall n, coeff_zero]
      let n₀ := Nat.find hex
      have hn₀_ne : P₂.coeff n₀ ≠ 0 := Nat.find_spec hex
      have hn₀_min : ∀ t < n₀, P₂.coeff t = 0 := fun t ht => by
        by_contra hne
        exact Nat.find_min hex ht hne
      have hn₀_mod : n₀ % p < m := by
        by_contra hge
        have hc0 : P₂.coeff n₀ = 0 := by
          dsimp [P₂, polyB]
          rw [hcoeff_block (fun j i => c (true, j, i)) n₀, dif_neg hge]
        exact hn₀_ne hc0
      let q := (p - 1) / 2
      have hsum_mod : m ≤ (n₀ + q) % p := by
        have hodd : 2 * q + 1 = p := by
          have := hp.out.eq_two_or_odd.resolve_left hp2
          dsimp [q]; omega
        have hlt_p : n₀ % p + q < p := by omega
        have hdecomp : n₀ + q = p * (n₀ / p) + (n₀ % p + q) := by
          have := Nat.div_add_mod n₀ p
          omega
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
        omega
      have hP₁_at : P₁.coeff (n₀ + q) = 0 := by
        dsimp [P₁, polyA]
        rw [hcoeff_block (fun j i => c (false, j, i)) (n₀ + q),
          dif_neg (not_lt_of_ge hsum_mod)]
      have hlow := lemniscaticEulerPoly_low_coeff (p := p)
      have hEP₂_at : (lemniscaticEulerPoly p * P₂).coeff (n₀ + q) =
          (-1 : ZMod p) ^ q * P₂.coeff n₀ := by
        rw [coeff_mul, Finset.sum_eq_single (q, n₀)]
        · dsimp
          rw [hlow.2]
        · rintro ⟨u, v⟩ huv hne
          have huv_eq : u + v = n₀ + q := Finset.mem_antidiagonal.mp huv
          rcases lt_trichotomy u q with hlt | rfl | hgt
          · rw [hlow.1 u hlt, zero_mul]
          · exfalso
            apply hne
            exact Prod.ext rfl (by omega)
          · rw [hn₀_min v (by omega), mul_zero]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_antidiagonal]
          omega
      have hF_at : F.coeff (n₀ + q) ≠ 0 := by
        dsimp [F]
        rw [coeff_add, hP₁_at, zero_add, hEP₂_at]
        exact mul_ne_zero (pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)) hn₀_ne
      rw [hF0, coeff_zero] at hF_at
      exact hF_at rfl
    have hP₁_zero : P₁ = 0 := by
      dsimp [F] at hF0
      rw [hP₂_zero, mul_zero, add_zero] at hF0
      exact hF0
    apply hc_ne
    ext ⟨b, j, i⟩
    have hj_lt_p : j.1 < p := by omega
    have hmod_idx : (i.1 * p + j.1) % p = j.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt_p]
    have hdiv_idx : (i.1 * p + j.1) / p = i.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hj_lt_p, zero_add]
    cases b with
    | false =>
        have h0 : P₁.coeff (i.1 * p + j.1) = 0 := by rw [hP₁_zero, coeff_zero]
        dsimp [P₁, polyA] at h0
        rw [hcoeff_block (fun j' i' => c (false, j', i')) (i.1 * p + j.1)] at h0
        have hrem : (i.1 * p + j.1) % p < m := by rw [hmod_idx]; exact j.2
        have hquo : (i.1 * p + j.1) / p < a := by rw [hdiv_idx]; exact i.2
        rw [dif_pos hrem, dif_pos hquo] at h0
        have hj_eq : (⟨(i.1 * p + j.1) % p, hrem⟩ : Fin m) = j := Fin.ext hmod_idx
        have hi_eq : (⟨(i.1 * p + j.1) / p, hquo⟩ : Fin a) = i := Fin.ext hdiv_idx
        rw [hj_eq, hi_eq] at h0
        exact h0
    | true =>
        have h0 : P₂.coeff (i.1 * p + j.1) = 0 := by rw [hP₂_zero, coeff_zero]
        dsimp [P₂, polyB] at h0
        rw [hcoeff_block (fun j' i' => c (true, j', i')) (i.1 * p + j.1)] at h0
        have hrem : (i.1 * p + j.1) % p < m := by rw [hmod_idx]; exact j.2
        have hquo : (i.1 * p + j.1) / p < a := by rw [hdiv_idx]; exact i.2
        rw [dif_pos hrem, dif_pos hquo] at h0
        have hj_eq : (⟨(i.1 * p + j.1) % p, hrem⟩ : Fin m) = j := Fin.ext hmod_idx
        have hi_eq : (⟨(i.1 * p + j.1) / p, hquo⟩ : Fin a) = i := Fin.ext hdiv_idx
        rw [hj_eq, hi_eq] at h0
        exact h0
  have hF_deg : F.natDegree ≤ p * (a - 1) + (m - 1) + 3 * ((p - 1) / 2) := by
    have hP_deg : ∀ (g : Fin m → (ZMod p)[X]),
        (∀ j, (g j).natDegree ≤ a - 1) →
        (∑ j : Fin m, X ^ j.1 * expand (ZMod p) p (g j)).natDegree ≤ p * (a - 1) + (m - 1) := by
      intro g hg
      refine le_trans (natDegree_sum_le _ _) ?_
      simp only [Finset.fold_max_le]
      refine ⟨by omega, fun j _ => ?_⟩
      refine le_trans (natDegree_mul_le) ?_
      rw [natDegree_X_pow, natDegree_expand]
      have hgj := hg j
      have hj_lt : j.1 < m := j.2
      have hmul_le : (g j).natDegree * p ≤ p * (a - 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left p hgj
      omega
    have hE_deg : (lemniscaticEulerPoly p).natDegree ≤ 3 * ((p - 1) / 2) := by
      unfold lemniscaticEulerPoly
      refine le_trans (natDegree_pow_le) ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (natDegree_X_cubed_sub_X_le (ZMod p))
    dsimp [F, P₁, P₂]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · have := hP_deg (polyA c) (fun j => hdeg_polyAB _)
      omega
    · refine le_trans (natDegree_mul_le) ?_
      have := hP_deg (polyB c) (fun j => hdeg_polyAB _)
      omega
  have hderiv_iter : ∀ k : ℕ,
      (X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F) =
        (∑ j : Fin m, stepanovPolyP p k j.1 * expand (ZMod p) p (polyA c j)) +
          lemniscaticEulerPoly p *
            (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)) := by
    intro k
    induction k with
    | zero =>
        simp [F, P₁, P₂, stepanovPolyP, stepanovPolyQ]
    | succ k ih =>
        have hderiv_exp : ∀ g : (ZMod p)[X], (expand (ZMod p) p g).derivative = 0 := by
          intro g
          simp [derivative_expand]
        have hstep_lhs : (X ^ 3 - X) ^ (k + 1) * ((Polynomial.derivative^[k + 1]) F) =
            (X ^ 3 - X) * ((X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F)).derivative -
              C (k : ZMod p) * (3 * X ^ 2 - 1) *
                ((X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F)) := by
          rw [Function.iterate_succ_apply', derivative_mul, derivative_pow]
          have hd : (X ^ 3 - X : (ZMod p)[X]).derivative = 3 * X ^ 2 - 1 := by
            rw [derivative_sub, derivative_X_pow, derivative_X]
            simp [map_ofNat]
          rw [hd, C_eq_natCast]
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hpow : (X ^ 3 - X : (ZMod p)[X]) * (X ^ 3 - X) ^ (k - 1) = (X ^ 3 - X) ^ k := by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
            calc (X ^ 3 - X : (ZMod p)[X]) ^ (k + 1) * ((Polynomial.derivative^[k]) F).derivative
                = (X ^ 3 - X) * ((X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F).derivative) +
                    (k : (ZMod p)[X]) * (3 * X ^ 2 - 1) *
                      (((X ^ 3 - X) * (X ^ 3 - X) ^ (k - 1) - (X ^ 3 - X) ^ k) *
                        ((Polynomial.derivative^[k]) F)) := by
                      rw [hpow, sub_self, zero_mul, mul_zero, add_zero, pow_succ', mul_assoc]
              _ = (X ^ 3 - X) *
                    ((k : (ZMod p)[X]) * (X ^ 3 - X) ^ (k - 1) * (3 * X ^ 2 - 1) *
                        ((Polynomial.derivative^[k]) F) +
                      (X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F).derivative) -
                    (k : (ZMod p)[X]) * (3 * X ^ 2 - 1) *
                      ((X ^ 3 - X) ^ k * ((Polynomial.derivative^[k]) F)) := by
                      ring
        rw [hstep_lhs, ih]
        have hderiv_sumA :
            (∑ j : Fin m, stepanovPolyP p k j.1 * expand (ZMod p) p (polyA c j)).derivative =
              ∑ j : Fin m, (stepanovPolyP p k j.1).derivative * expand (ZMod p) p (polyA c j) := by
          rw [derivative_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [derivative_mul, hderiv_exp, mul_zero, add_zero]
        have hderiv_sumB :
            (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)).derivative =
              ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative * expand (ZMod p) p (polyB c j) := by
          rw [derivative_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [derivative_mul, hderiv_exp, mul_zero, add_zero]
        rw [derivative_add, derivative_mul, hderiv_sumA, hderiv_sumB]
        have hlogE := lemniscaticEulerPoly_log_deriv hp.out hp2
        have hE_term :
            (X ^ 3 - X) * ((lemniscaticEulerPoly p).derivative *
              ∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j) +
                lemniscaticEulerPoly p *
              ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative * expand (ZMod p) p (polyB c j)) =
            ((X ^ 3 - X) * (lemniscaticEulerPoly p).derivative) *
              (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)) +
            lemniscaticEulerPoly p * ((X ^ 3 - X) *
              ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative * expand (ZMod p) p (polyB c j)) := by
          ring
        have hsplit_sub :
            (X ^ 3 - X) *
              (∑ j : Fin m, (stepanovPolyP p k j.1).derivative * expand (ZMod p) p (polyA c j) +
                ((lemniscaticEulerPoly p).derivative *
                  ∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j) +
                lemniscaticEulerPoly p *
                  ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative *
                    expand (ZMod p) p (polyB c j))) -
              C (k : ZMod p) * (3 * X ^ 2 - 1) *
                ((∑ j : Fin m, stepanovPolyP p k j.1 * expand (ZMod p) p (polyA c j)) +
                  lemniscaticEulerPoly p *
                    (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j))) =
            ((X ^ 3 - X) *
              (∑ j : Fin m, (stepanovPolyP p k j.1).derivative * expand (ZMod p) p (polyA c j)) -
              C (k : ZMod p) * (3 * X ^ 2 - 1) *
                (∑ j : Fin m, stepanovPolyP p k j.1 * expand (ZMod p) p (polyA c j))) +
            (((X ^ 3 - X) * (lemniscaticEulerPoly p).derivative) *
              (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)) +
              lemniscaticEulerPoly p * ((X ^ 3 - X) *
                ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative *
                  expand (ZMod p) p (polyB c j)) -
              lemniscaticEulerPoly p * (C (k : ZMod p) * (3 * X ^ 2 - 1) *
                (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)))) := by
          ring
        rw [hsplit_sub, hlogE]
        congr 1
        · simp only [stepanovPolyP, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        · have hfactor :
              C (((p - 1) / 2 : ℕ) : ZMod p) * (3 * X ^ 2 - 1) * lemniscaticEulerPoly p *
                (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)) +
              lemniscaticEulerPoly p * ((X ^ 3 - X) *
                ∑ j : Fin m, (stepanovPolyQ p k j.1).derivative *
                  expand (ZMod p) p (polyB c j)) -
              lemniscaticEulerPoly p * (C (k : ZMod p) * (3 * X ^ 2 - 1) *
                (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j))) =
              lemniscaticEulerPoly p *
                ((C (((p - 1) / 2 : ℕ) : ZMod p) - C (k : ZMod p)) * (3 * X ^ 2 - 1) *
                  (∑ j : Fin m, stepanovPolyQ p k j.1 * expand (ZMod p) p (polyB c j)) +
                (X ^ 3 - X) *
                  (∑ j : Fin m, (stepanovPolyQ p k j.1).derivative *
                    expand (ZMod p) p (polyB c j))) := by
            ring
          rw [hfactor]
          congr 1
          simp only [stepanovPolyQ, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨F, hF_ne, hF_deg, fun u₀ v₀ hcurve hv₀ => ?_⟩
  apply pow_X_sub_C_dvd_of_hasseDeriv_eval_eq_zero
  intro k hk
  have hk_lt_p : k < p := by omega
  have hfac_ne : (k.factorial : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff k.factorial p).mp h0
    have hnot : ∀ t < p, ¬ p ∣ t.factorial := by
      intro t
      induction t with
      | zero =>
          intro _ hd
          exact hp.out.not_dvd_one hd
      | succ t iht =>
          intro hlt hd
          rw [Nat.factorial_succ] at hd
          rcases hp.out.dvd_mul.mp hd with h1 | h2
          · have hle := Nat.le_of_dvd (by omega) h1
            omega
          · exact iht (by omega) h2
    exact hnot k hk_lt_p hdvd
  have hu3_ne : u₀ ^ 3 - u₀ ≠ 0 := by
    rw [← hcurve]
    exact pow_ne_zero 2 hv₀
  have heval_exp : ∀ g : (ZMod p)[X], (expand (ZMod p) p g).eval u₀ = g.eval u₀ := by
    intro g
    rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, ZMod.pow_card]
  have heval_iter := congrArg (Polynomial.eval u₀) (hderiv_iter k)
  rw [eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_add, eval_mul,
    lemniscaticEulerPoly_eval_eq_one hp2 hcurve hv₀, one_mul, eval_finset_sum,
    eval_finset_sum] at heval_iter
  have hcollapse :
      (∑ x : Fin m, (stepanovPolyP p k x.1 * expand (ZMod p) p (polyA c x)).eval u₀) +
        (∑ x : Fin m, (stepanovPolyQ p k x.1 * expand (ZMod p) p (polyB c x)).eval u₀) =
      (collapsedR c k).eval u₀ := by
    dsimp [collapsedR]
    rw [eval_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eval_add, eval_mul, heval_exp]
  rw [hcollapse, hR_zero ⟨k, hk⟩, eval_zero] at heval_iter
  have hderiv_zero : ((Polynomial.derivative^[k]) F).eval u₀ = 0 :=
    (mul_eq_zero.mp heval_iter).resolve_left (pow_ne_zero k hu3_ne)
  have hsmul : (k.factorial : ZMod p) * (hasseDeriv k F).eval u₀ =
      ((Polynomial.derivative^[k]) F).eval u₀ := by
    have hf := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ZMod p) k) F
    have he := congrArg (Polynomial.eval u₀) hf
    simpa [eval_smul] using he
  rw [hderiv_zero] at hsmul
  exact (mul_eq_zero.mp hsmul).resolve_left hfac_ne

/-!
## 4. Intrinsic Arakelov / Bost product-formula slope comparator for `ζ_ℚ(i)(s) = ζ(s) β(s)`
-/

/-- The conductor-`4` quadratic Dirichlet character `χ_4 : (ℤ / 4 ℤ) → ℂ`. -/
def intrinsicChi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Meromorphically continued Dirichlet beta function `L(s, χ_4)` on `ℂ`. -/
def intrinsicBetaL (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction intrinsicChi4 s

/-- Symmetric completed Dirichlet beta function `2^(s + 1) Λ(s, χ_4)`. -/
def intrinsicCompletedBetaL (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (s + 1) * DirichletCharacter.completedLFunction intrinsicChi4 s

/-- Meromorphic Gaussian Dedekind zeta function `ζ_ℚ(i)(s) = ζ(s) L(s, χ_4)`. -/
def intrinsicGaussianDedekindZeta (s : ℂ) : ℂ :=
  riemannZeta s * intrinsicBetaL s

/-- Riemann hypothesis for the symmetric completed Dirichlet beta function. -/
def IntrinsicBetaCompletedRH : Prop :=
  ∀ s : ℂ, intrinsicCompletedBetaL s = 0 → s.re = 1 / 2

/-- Open right-half-strip nonvanishing target (`1 / 2 < Re s < 1`) for `ζ_ℚ(i)(s) = ζ(s) β(s)`. -/
def IntrinsicGaussianDedekindRightStripFree : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → intrinsicGaussianDedekindZeta s ≠ 0

private lemma intrinsicChi4_vals :
    intrinsicChi4 (0 : ZMod 4) = 0 ∧
      intrinsicChi4 (1 : ZMod 4) = 1 ∧
      intrinsicChi4 (2 : ZMod 4) = 0 ∧
      intrinsicChi4 (3 : ZMod 4) = -1 := by
  have h0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
  have h1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have h2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((ZMod.χ₄ (0 : ZMod 4) : ℤ) : ℂ) = 0; simp [h0]
  · change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℂ) = 1; simp [h1]
  · change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) = 0; simp [h2]
  · change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [h3]

private lemma intrinsicChi4_odd : intrinsicChi4.Odd := by
  change intrinsicChi4 (-1 : ZMod 4) = -1
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [h, intrinsicChi4_vals.2.2.2]

private lemma intrinsicChi4_ne_one : intrinsicChi4 ≠ 1 := by
  intro h
  have hodd := intrinsicChi4_odd
  rw [h] at hodd
  change (1 : DirichletCharacter ℂ 4) (-1) = -1 at hodd
  rw [MulChar.one_apply isUnit_neg_one] at hodd
  norm_num at hodd

/-- **Global Hurwitz Decomposition of `intrinsicGaussianDedekindZeta`**:
`ζ_ℚ(i)(s) = ζ(0, s) · 4^(-s) (ζ(1/4, s) - ζ(3/4, s))` on all of `ℂ`. -/
theorem intrinsicGaussianDedekindZeta_eq_hurwitz (s : ℂ) :
    intrinsicGaussianDedekindZeta s =
      HurwitzZeta.hurwitzZeta 0 s * ((4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
         HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s)) := by
  unfold intrinsicGaussianDedekindZeta intrinsicBetaL DirichletCharacter.LFunction ZMod.LFunction
  rw [HurwitzZeta.hurwitzZeta_zero]
  congr 1
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  rcases intrinsicChi4_vals with ⟨h0, h1, h2, h3⟩
  simp only [
    Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
    Finset.sum_singleton, h0, h1, h2, h3,
    zero_mul, one_mul, neg_one_mul, zero_add]
  have hq1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply]
    change (((((1 : ZMod 4).val : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) = _
    rw [show (1 : ZMod 4).val = 1 from rfl]
    norm_num
  have hq3 : ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply]
    change (((((3 : ZMod 4).val : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) = _
    rw [show (3 : ZMod 4).val = 3 from rfl]
    norm_num
  rw [hq1, hq3, ← sub_eq_add_neg]
  rfl

private lemma intrinsicCompletedBetaL_one_sub (s : ℂ) :
    intrinsicCompletedBetaL (1 - s) = intrinsicCompletedBetaL s := by
  have std1 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have hval : (1 : ZMod 4).val = 1 := rfl
    simp only [hval]
    norm_cast
    have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 1 / 4 =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have std3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have hval : (3 : ZMod 4).val = 3 := rfl
    simp only [hval]
    norm_cast
    have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 3 / 4 =
        ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    simp
  have hdft : 𝓕 (intrinsicChi4 : ZMod 4 → ℂ) =
      (-2 * Complex.I) • (intrinsicChi4 : ZMod 4 → ℂ) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, ZMod.dft_apply]
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv]
    rcases intrinsicChi4_vals with ⟨h0, h1, h2, h3⟩
    simp only [
      Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
      Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
      Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
      Finset.sum_singleton, h0, h1, h2, h3, mul_zero, mul_one, zero_add]
    have f0 : (⟨0, by omega⟩ : Fin 4) = (0 : ZMod 4) := rfl
    have f1 : (⟨1, by omega⟩ : Fin 4) = (1 : ZMod 4) := rfl
    have f2 : (⟨2, by omega⟩ : Fin 4) = (2 : ZMod 4) := rfl
    have f3 : (⟨3, by omega⟩ : Fin 4) = (3 : ZMod 4) := rfl
    fin_cases k <;> simp only [f0, f1, f2, f3]
    · simp [h0]
    · have e1 : -((1 : ZMod 4) * 1) = (3 : ZMod 4) := by decide
      have e3 : -((3 : ZMod 4) * 1) = (1 : ZMod 4) := by decide
      rw [e1, e3, std3, std1, h1]; ring
    · have e1 : -((1 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
      have e3 : -((3 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
      rw [e1, e3, h2]; ring
    · have e1 : -((1 : ZMod 4) * 3) = (1 : ZMod 4) := by decide
      have e3 : -((3 : ZMod 4) * 3) = (3 : ZMod 4) := by decide
      rw [e1, e3, std1, std3, h3]; ring
  unfold intrinsicCompletedBetaL DirichletCharacter.completedLFunction
  rw [ZMod.completedLFunction_one_sub_odd intrinsicChi4_odd.to_fun s, hdft]
  have hfun : ((-2 * Complex.I) • (intrinsicChi4 : ZMod 4 → ℂ)) =
      fun j => (-2 * Complex.I) * intrinsicChi4 j := by
    ext j; simp [smul_eq_mul]
  rw [hfun, ZMod.completedLFunction_const_mul]
  have hI : Complex.I * (-2 * Complex.I) = 2 := by
    calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have h4 : (4 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1) := by
    convert Complex.natCast_mul_natCast_cpow 2 2 (s - 1) using 1; norm_num
  have hpow : (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2 =
      (2 : ℂ) ^ (s + 1) := by
    have hadd1 := (Complex.cpow_add (x := (2 : ℂ)) (y := 1 - s + 1) (z := s - 1)
      (by norm_num : (2 : ℂ) ≠ 0)).symm
    have hsimp1 : (1 - s + 1) + (s - 1) = (1 : ℂ) := by ring
    rw [hsimp1, Complex.cpow_one] at hadd1
    have hadd2 := (Complex.cpow_add (x := (2 : ℂ)) (y := s - 1) (z := (2 : ℂ))
      (by norm_num : (2 : ℂ) ≠ 0)).symm
    have hsimp2 : (s - 1) + 2 = s + 1 := by ring
    have h2sq : (2 : ℂ) ^ (2 : ℂ) = 4 := by
      have := Complex.cpow_natCast (2 : ℂ) 2
      norm_num at this ⊢
    rw [hsimp2, h2sq] at hadd2
    calc (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2
        = ((2 : ℂ) ^ (1 - s + 1) * (2 : ℂ) ^ (s - 1)) * (2 : ℂ) ^ (s - 1) * 2 := by ring
      _ = 2 * (2 : ℂ) ^ (s - 1) * 2 := by rw [hadd1]
      _ = (2 : ℂ) ^ (s - 1) * 4 := by ring
      _ = (2 : ℂ) ^ (s + 1) := hadd2
  calc (2 : ℂ) ^ (1 - s + 1) *
        ((4 : ℂ) ^ (s - 1) * Complex.I * ((-2 * Complex.I) * ZMod.completedLFunction intrinsicChi4 s))
      = (2 : ℂ) ^ (1 - s + 1) * (4 : ℂ) ^ (s - 1) *
          (Complex.I * (-2 * Complex.I)) * ZMod.completedLFunction intrinsicChi4 s := by ring
    _ = ((2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2) *
          ZMod.completedLFunction intrinsicChi4 s := by rw [hI, h4]
    _ = (2 : ℂ) ^ (s + 1) * ZMod.completedLFunction intrinsicChi4 s := by rw [hpow]

/-- **Dedekind–Hurwitz Right-Half-Strip Equivalence**:
`IntrinsicGaussianDedekindRightStripFree ↔ (RiemannHypothesis ∧ IntrinsicBetaCompletedRH)`. -/
theorem intrinsicGaussianDedekindRightStripFree_iff :
    IntrinsicGaussianDedekindRightStripFree ↔
      (RiemannHypothesis ∧ IntrinsicBetaCompletedRH) := by
  have hbeta_iff : ∀ {s : ℂ}, -1 < s.re →
      (intrinsicBetaL s = 0 ↔ intrinsicCompletedBetaL s = 0) := by
    intro s hs
    have hgamma : Complex.Gammaℝ (s + 1) ≠ 0 := by
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor intrinsicChi4 s
      (Or.inr (by norm_num : (4 : ℕ) ≠ 1))
    rw [intrinsicChi4_odd.gammaFactor_def] at hrel
    change intrinsicBetaL s =
      DirichletCharacter.completedLFunction intrinsicChi4 s / Complex.Gammaℝ (s + 1) at hrel
    have htwo : (2 : ℂ) ^ (s + 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    rw [hrel, div_eq_zero_iff, intrinsicCompletedBetaL]
    constructor
    · rintro (hraw | hg)
      · simp [hraw]
      · exact absurd hg hgamma
    · intro hcomp
      exact Or.inl ((mul_eq_zero.mp hcomp).resolve_left htwo)
  have hbeta_ge1 : ∀ {s : ℂ}, 1 ≤ s.re → intrinsicCompletedBetaL s ≠ 0 := by
    intro s hs hz
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
      (.inl intrinsicChi4_ne_one) hs ((hbeta_iff (by linarith)).mpr hz)
  have hbeta_strip : IntrinsicBetaCompletedRH ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → intrinsicBetaL s ≠ 0 := by
    constructor
    · intro hRH s hhalf _hone hzero
      have hre := hRH s ((hbeta_iff (by linarith)).mp hzero)
      linarith
    · intro hfree s hcomp
      have hlt1 : s.re < 1 := by
        by_contra hge1
        exact hbeta_ge1 (le_of_not_gt hge1) hcomp
      have hgt0 : 0 < s.re := by
        by_contra hle0
        have hcomp' : intrinsicCompletedBetaL (1 - s) = 0 := by
          rwa [intrinsicCompletedBetaL_one_sub]
        exact hbeta_ge1 (by simp only [Complex.sub_re, Complex.one_re]; linarith) hcomp'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcomp' : intrinsicCompletedBetaL (1 - s) = 0 := by
          rwa [intrinsicCompletedBetaL_one_sub]
        exact hfree (1 - s)
          (by simp only [Complex.sub_re, Complex.one_re]; linarith)
          (by simp only [Complex.sub_re, Complex.one_re]; linarith)
          ((hbeta_iff (by simp only [Complex.sub_re, Complex.one_re]; linarith)).mpr hcomp')
      · exact hfree s hgt hlt1 ((hbeta_iff (by linarith)).mpr hcomp)
  have hzeta_strip : RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
    constructor
    · intro hRH s hhalf hone hzero
      have hnot_neg_even : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hs1 : s ≠ 1 := by rintro rfl; norm_num at hone
      have hre := hRH s hzero hnot_neg_even hs1
      linarith
    · intro hfree s hzero hnot_neg_even _hs1
      have hs0 : s ≠ 0 := by
        rintro rfl; rw [riemannZeta_zero] at hzero; norm_num at hzero
      have hgamma : Complex.Gammaℝ s ≠ 0 := by
        intro hg
        rw [Complex.Gammaℝ_eq_zero_iff] at hg
        rcases hg with ⟨m, hm⟩
        rcases m with _ | n
        · simp at hm; exact hs0 hm
        · apply hnot_neg_even
          exact ⟨n, by rw [hm]; push_cast; ring⟩
      have hcomp : completedRiemannZeta s = 0 := by
        have hdef := riemannZeta_def_of_ne_zero hs0
        rw [hzero] at hdef
        exact (div_eq_zero_iff.mp hdef.symm).resolve_right hgamma
      have hlt1 : s.re < 1 := by
        by_contra hge1
        exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge1) hzero
      have hgt0 : 0 < s.re := by
        by_contra hle0
        have hge1' : 1 ≤ (1 - s).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        have hs'_ne0 : 1 - s ≠ 0 := by
          intro h0; rw [h0] at hge1'; norm_num at hge1'
        have hzeta' : riemannZeta (1 - s) = 0 := by
          rw [riemannZeta_def_of_ne_zero hs'_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
        exact riemannZeta_ne_zero_of_one_le_re hge1' hzeta'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 1 / 2 < (1 - s).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        have h2 : (1 - s).re < 1 := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        have hs'_ne0 : 1 - s ≠ 0 := by
          intro h0; rw [h0] at h1; norm_num at h1
        have hzeta' : riemannZeta (1 - s) = 0 := by
          rw [riemannZeta_def_of_ne_zero hs'_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
        exact hfree (1 - s) h1 h2 hzeta'
      · exact hfree s hgt hlt1 hzero
  rw [hzeta_strip, hbeta_strip]
  unfold IntrinsicGaussianDedekindRightStripFree intrinsicGaussianDedekindZeta
  constructor
  · intro hfree
    exact ⟨fun s h1 h2 hz => hfree s h1 h2 (by simp [hz]),
      fun s h1 h2 hb => hfree s h1 h2 (by simp [hb])⟩
  · rintro ⟨hzeta, hbeta⟩ s h1 h2 hprod
    rcases mul_eq_zero.mp hprod with hz | hb
    · exact hzeta s h1 h2 hz
    · exact hbeta s h1 h2 hb

/-- **Gaussian-Integer Adelic Product-Formula Valuation Bound**:
For every nonzero Gaussian integer `γ ∈ ℤ[i]` and every finite set `S` of primes,
`∑_{p ∈ S} v_p(|Norm(γ)|) log p ≤ 2 * log ‖(γ : ℂ)‖` (the Arakelov / Artin conservation law on `ℤ[i]`). -/
theorem intrinsic_gaussianInt_valuation_sum_le_two_log_norm
    (S : Finset ℕ) {γ : GaussianInt} (hγ : γ ≠ 0)
    (hprimes : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (padicValNat p γ.norm.natAbs : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.log ‖(γ : ℂ)‖ := by
  have hnorm_eq : γ.norm = γ.re ^ 2 + γ.im ^ 2 := by
    simp only [Zsqrtd.norm]; ring
  have hnorm_pos : 0 < γ.norm := by
    rw [hnorm_eq]
    by_contra hle
    have hre0 : γ.re ^ 2 = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]
    have him0 : γ.im ^ 2 = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]
    apply hγ
    ext
    · exact eq_zero_of_pow_eq_zero hre0
    · exact eq_zero_of_pow_eq_zero him0
  have hnat_pos : 0 < γ.norm.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnorm_pos)
  let N := γ.norm.natAbs
  have hprod_dvd : (∏ p ∈ S, p ^ padicValNat p N) ∣ N := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q T hq ih =>
        rw [Finset.prod_cons]
        have hq_prime : Nat.Prime q := hprimes q (Finset.mem_cons_self q T)
        have hT_primes : ∀ p ∈ T, Nat.Prime p :=
          fun p hp => hprimes p (Finset.mem_cons_of_mem hp)
        haveI : Fact (Nat.Prime q) := ⟨hq_prime⟩
        have hq_dvd : q ^ padicValNat q N ∣ N := pow_padicValNat_dvd
        have hT_dvd : (∏ p ∈ T, p ^ padicValNat p N) ∣ N := ih hT_primes
        have hcop : Nat.Coprime (q ^ padicValNat q N) (∏ p ∈ T, p ^ padicValNat p N) := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hne : q ≠ p := fun heq => hq (heq ▸ hp)
          exact ((Nat.coprime_primes hq_prime (hT_primes p hp)).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hT_dvd
  have hprod_pos : 0 < (∏ p ∈ S, p ^ padicValNat p N : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).pos
    exact pow_pos hp_pos _
  have hle_real : ((∏ p ∈ S, p ^ padicValNat p N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hnat_pos hprod_dvd
  have hlog_le : Real.log ((∏ p ∈ S, p ^ padicValNat p N : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Nat.cast_prod] at hle_real ⊢
    exact Real.log_le_log (by simpa [Nat.cast_pow] using hprod_pos) hle_real
  have hlog_eq : Real.log ((∏ p ∈ S, p ^ padicValNat p N : ℕ) : ℝ) =
      ∑ p ∈ S, (padicValNat p N : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).pos
      exact ne_of_gt (by simpa [Nat.cast_pow] using pow_pos hp_pos (padicValNat p N))
  rw [hlog_eq] at hlog_le
  have hcast : (N : ℝ) = ‖(γ : ℂ)‖ ^ 2 := by
    have h1 : (N : ℤ) = γ.norm := Int.natAbs_of_nonneg (le_of_lt hnorm_pos)
    have h2 : (N : ℝ) = (γ.norm : ℝ) := by rw [← Int.cast_natCast, h1]
    rw [h2, hnorm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    push_cast; ring
  rw [hcast, Real.log_pow] at hlog_le
  norm_num at hlog_le
  exact hlog_le

/-- An intrinsic logarithmic prime-excess window `(S, w, L_0, η)` (free of any external radix `q`
or tensor vocabulary), asserting `∑_{p ∈ S} w_p log p ≥ L_0 / 2 + η` with `η > 0`. -/
structure LogPrimeWindowExcess where
  primes : Finset ℕ
  allPrime : ∀ p ∈ primes, Nat.Prime p
  weight : ℕ → ℝ
  logScale : ℝ
  margin : ℝ
  margin_pos : 0 < margin
  weightedPrimeSum_ge : logScale / 2 + margin ≤ ∑ p ∈ primes, weight p * Real.log (p : ℝ)

/-- An intrinsic Arakelov / Bost multiplicity sequence `(γ_m, D_m, B_m)_{m ≥ 1}` of nonzero
Gaussian-integer evaluation sections on a `LogPrimeWindowExcess W`:
- `p`-adic divisibility accumulates linearly in `m`: `v_p(|Norm(γ_m)|) ≥ m · D_m · w_p`;
- archimedean height grows at the `L_0 / 2` slope up to sublinear overhead `B_m / m → 0`:
  `2 log ‖γ_m‖_ℂ ≤ m · D_m · (L_0 / 2) + D_m · B_m`, with `∃ m ≥ 1, B_m < m · η`. -/
structure ArakelovMultiplicitySequence (W : LogPrimeWindowExcess) where
  witness : ℕ → GaussianInt
  witness_ne_zero : ∀ m : ℕ, 1 ≤ m → witness m ≠ 0
  degreeScale : ℕ → ℝ
  degreeScale_pos : ∀ m : ℕ, 1 ≤ m → 0 < degreeScale m
  overhead : ℕ → ℝ
  local_divisibility :
    ∀ m : ℕ, 1 ≤ m → ∀ p ∈ W.primes,
      (m : ℝ) * degreeScale m * W.weight p ≤ (padicValNat p (witness m).norm.natAbs : ℝ)
  archimedean_height :
    ∀ m : ℕ, 1 ≤ m →
      2 * Real.log ‖(witness m : ℂ)‖ ≤
        (m : ℝ) * degreeScale m * (W.logScale / 2) + degreeScale m * overhead m
  sublinear_crossover :
    ∃ m : ℕ, 1 ≤ m ∧ overhead m < (m : ℝ) * W.margin

/-- **Intrinsic Arakelov / Bost Product-Formula Contradiction**:
No `LogPrimeWindowExcess` can coexist with an `ArakelovMultiplicitySequence` on `ℤ[i]`. -/
theorem arakelov_multiplicity_contradicts_primeWindowExcess
    (W : LogPrimeWindowExcess) (M : ArakelovMultiplicitySequence W) : False := by
  rcases M.sublinear_crossover with ⟨m, hm, hcross⟩
  have hD_pos : 0 < M.degreeScale m := M.degreeScale_pos m hm
  have hadelic := intrinsic_gaussianInt_valuation_sum_le_two_log_norm
    W.primes (M.witness_ne_zero m hm) W.allPrime
  have hlocal_sum :
      ((m : ℝ) * M.degreeScale m) * ∑ p ∈ W.primes, W.weight p * Real.log (p : ℝ) ≤
        ∑ p ∈ W.primes, (padicValNat p (M.witness m).norm.natAbs : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      le_of_lt (Real.log_pos (by exact_mod_cast (W.allPrime p hp).one_lt))
    have hmul := mul_le_mul_of_nonneg_right (M.local_divisibility m hm p hp) hlog_nonneg
    simpa [mul_assoc] using hmul
  have hmD_nonneg : 0 ≤ (m : ℝ) * M.degreeScale m :=
    mul_nonneg (Nat.cast_nonneg m) (le_of_lt hD_pos)
  have hexcess :
      ((m : ℝ) * M.degreeScale m) * (W.logScale / 2 + W.margin) ≤
        ((m : ℝ) * M.degreeScale m) * ∑ p ∈ W.primes, W.weight p * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_left W.weightedPrimeSum_ge hmD_nonneg
  have harch := M.archimedean_height m hm
  have hineq : M.degreeScale m * ((m : ℝ) * W.margin) ≤ M.degreeScale m * M.overhead m := by
    nlinarith
  have hle : (m : ℝ) * W.margin ≤ M.overhead m := le_of_mul_le_mul_left hineq hD_pos
  linarith

/-- **Master Intrinsic Shtuka–Arakelov RH Reduction**:
If every hypothetical right-half-strip zero `ρ` (`1 / 2 < Re ρ < 1`) of the Hurwitz-decomposed
Gaussian Dedekind zeta function `ζ_ℚ(i)(s) = ζ(0, s) · 4^(-s) (ζ(1/4, s) - ζ(3/4, s))` induces a
`LogPrimeWindowExcess W` equipped with an `ArakelovMultiplicitySequence W` on `ℤ[i]`, then
**both** Mathlib's `RiemannHypothesis` and `IntrinsicBetaCompletedRH` hold. -/
theorem intrinsic_shtuka_arakelov_implies_riemannHypothesis_and_betaCompletedRH
    (h_explicit : ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 →
      intrinsicGaussianDedekindZeta ρ = 0 → Nonempty LogPrimeWindowExcess)
    (h_shtuka_mult : ∀ W : LogPrimeWindowExcess, Nonempty (ArakelovMultiplicitySequence W)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  rw [← intrinsicGaussianDedekindRightStripFree_iff]
  intro ρ hhalf hone hzero
  obtain ⟨W⟩ := h_explicit ρ hhalf hone hzero
  obtain ⟨M⟩ := h_shtuka_mult W
  exact arakelov_multiplicity_contradicts_primeWindowExcess W M

end
end F1.ThetaLinkModel
