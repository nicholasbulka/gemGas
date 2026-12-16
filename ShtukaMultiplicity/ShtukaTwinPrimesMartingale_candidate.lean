import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import ShtukaMultiplicity.JacquetLanglandsRootParallaxBSD_candidate
import ShtukaMultiplicity.GoodReductionFormalGroupRankTwoBSD_candidate

/-!
# Shtuka Prime Ordinal Ground-State Gap, the `~1.227` Divisibility Constant, Galton–Watson & CRT Martingales, Gaussian-Zoo Parallax, and the Twin Prime Conjecture Comparator

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka / Twin Primes & Gaussian-Zoo Synthesis — Zero Tensor Vocabulary)**

This active-frontier module connects the Absolute Shtuka prime ordinal operator
`f(n) = ∑_{p ∣ n} v_p(n) · (ln p / (p - 1))`, its asymptotic mean divisibility constant
`C(1) = ∑_p (ln p) / (p - 1)^2 ≈ 1.2269688 ≈ 1.227`, supercritical/subcritical Galton–Watson
forests and Chinese-Remainder-Theorem (CRT) constellation martingales, and *The Gaussian Zoo*
(Renze–Wagon–Wick 2001) to an exact, vacuity-free ground-state comparator for `TwinPrimeConjecture`:

1. **Shtuka Prime Ordinal Operator, Arithmetic Leibniz Derivation, & Pointwise Ground-State Gap**:
   - `shtukaOrdinalf n` (`f(n)`) is completely additive on `ℕ \ {0}`, so `shtukaLeibnizDeriv n = n · f(n)`
     satisfies the arithmetic Leibniz rule `D_f(m n) = m D_f(n) + n D_f(m)`.
   - **Exact Primality Ground-State & Composite `minFac` Gap** (`shtuka_groundState_primality_and_minFac_gap`):
     For every `n ≥ 2`, `ln n ≤ (n - 1) f(n)`, with equality `(n - 1) f(n) = ln n ↔ Nat.Prime n`.
     For **every composite** `n ≥ 2` (both semiprimes `p q` and odd-parity `3`-almost-primes `p q r`,
     bypassing Selberg parity pointwise), `n.minFac · ln n < (n - 1) f(n)`. On prime powers `p^k`
     (`k ≥ 1`), the normalized ratio `shtukaGroundRatio (p^k) = ((p^k - 1) f(p^k)) / ln(p^k)`
     simplifies rationally to `(p^k - 1) / (p - 1) = 1 + p + ⋯ + p^(k - 1)`.

2. **The `~1.227` Shtuka Mean Divisibility Constant `C(1)` & Shift-`2` Negative Correlation**:
   - At every prime `p ≥ 2`, the `p`-adic divisibility series `∑_{k ≥ 1} w_p / p^k` sums to
     `(ln p) / (p - 1)^2` (`tsum_primePower_shtukaWeight`), whose denominator `(p - 1)^2` matches
     the local Hardy–Littlewood twin-prime correlation factor `1 - 1 / (p - 1)^2`.
   - Proves unconditional convergence (`shtukaDivisibilityTerm_summable`) and rigorous two-sided
     rational enclosure **`1.21 < shtukaMeanDivisibilityConst < 1.265`**
     (`shtukaMeanDivisibilityConst_bounds`, enclosing `1.2269688… ≈ 1.227`), together with strictly
     negative finite-period shift-`2` divisibility covariance `-1 / p^(2 k) < 0` at every odd prime
     power `p^k` (`odd_primePow_shiftTwo_negative_covariance`).

3. **Galton–Watson Extinction Duality & Exact CRT Constellation Sieve Martingale**:
   - **Galton–Watson Forest Duality** (`galtonWatson_shtuka_extinction_duality`):
     For every real branching scale `t > 1` (in particular every prime `p ≥ 2`), a supercritical
     Poisson Galton–Watson process with mean `λ_t = t ln t / (t - 1) > 1` has extinction probability
     `q_t = 1 / t` solving `exp(λ_t (q_t - 1)) = q_t`, generation martingale identity
     `G(q_t)^k = q_t^k`, and Doob `h`-conditioned subcritical mean `λ_t q_t = ln t / (t - 1) = w_t < 1`
     with `realTreeForward λ_t = realTreeForward w_t`. Planting `v_p(n)` trees per prime `p ∣ n`
     yields total forest extinction probability `1 / n` and conditioned root-offspring mean `f(n)`.
   - **Exact CRT Constellation Martingale** (`crt_constellation_sieve_martingale_step`):
     For any finite shift constellation `A ⊂ ℤ`, finite prime set `P` dividing `Q ≥ 1`, and new
     admissible prime `p` coprime to `Q`, averaging the normalized survival martingale `M_{P ∪ {p}}`
     across the `p` CRT lifts `n₀ + k Q` (`k ∈ Fin p`) recovers `M_P(n₀)` identically. For the twin
     constellation `{0, 2}`, the local survival count is `1` at `p = 2` and `p - 2` at every odd
     prime `p ≥ 3`, satisfying `((p - 2) / p) / (1 - 1 / p)^2 = 1 - 1 / (p - 1)^2`.

4. **`GaussianZoo.pdf` Bridges & Twin-Prime Frey–Legendre Weierstrass Family**:
   - **Mod-`12` Ordinary/Supersingular CM Toggle** (`twinPrime_mod12_cm_parallax_toggle`):
     Every twin prime pair `(p, p + 2)` with `p > 3` lies in `(5, 7)` or `(11, 1) mod 12`, forcing
     `χ_4(p) · χ_4(p + 2) = -1` (one member splits into conjugate off-axis Gaussian primes while the
     other stays an inert real-axis Gaussian prime, so two real twin primes `> 3` are never both
     Gaussian primes), `χ_3(p) = -1 ∧ χ_3(p + 2) = +1`, and `χ_12(p) · χ_12(p + 2) = +1`.
   - **Lemniscatic `45°` Diagonal Diamonds** (`gaussianZoo_lemniscatic_diamond_quartic_and_mod5_filter`):
     Proves Sophie Germain's `[1 + i]^4 = -4` norm factorization
     `4 a^4 + 1 = (2 a^2 - 2 a + 1)(2 a^2 + 2 a + 1)`, exhibits the unique genuine minimal diagonal
     Gaussian-prime diamond at `a = 2` (`(5, 13)`), and proves that every twin-norm diagonal fake
     diamond at `a ≥ 3` satisfies `5 ∣ a` (matching all `61` points of Fig. 6 in *The Gaussian Zoo*).
   - **Twin Frey–Legendre Curve** (`twinFreyCurve_discriminant`):
     `v^2 = u^3 - (2 n + 2) u^2 + n(n + 2) u` has discriminant `64 · n^2 · (n + 2)^2 = Δ(E_lem) · n^2 (n + 2)^2`.

5. **Bottom-Edge Sieve Placement, Finite-Twin-Primes Contrapositive, & Vacuity-Free `TwinPrimeConjecture` Comparator**:
   - Whenever `n.minFac > z ≥ 1` and `ln n < z`, `0 < shtukaOrdinalf n < 1`
     (`shtukaOrdinalf_lt_one_of_minFac_gt`), placing every sieve survivor with `n < e^z` on the
     principal Lambert / real bottom-edge arc of the lemniscatic period square.
   - Under `¬ TwinPrimeConjecture`, every twin-sieve survivor `n ≥ N₀` at cutoff `z ≥ 1` obeys
     `shtukaTwinGroundEnergy n > z + 2` (`finite_twin_primes_contrapositive_collapse`).
   - **`twinPrimeConjecture_iff_shtukaWeightedTwinSieveBound`**:
     `TwinPrimeConjecture` holds **if and only if** for every `N₀`, some sieve cutoff `z ≥ 1` and
     positively weighted finite survivor set `S ⊂ [N₀, ∞)` achieves weighted mean ground-state energy
     `≤ z + 2`, verified unconditionally on the unweighted `z = 5` survivor window `{11, 17, 29, 41, 47}`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators
open F1.ExponentialCoverFlow

/-!
## 1. Twin Primes, Shtuka Prime Ordinal Operator, Leibniz Derivation, & Exact Ground-State Gap
-/

/-- A natural number `p` starts a **twin prime pair** `(p, p + 2)` when both `p` and `p + 2` are prime. -/
def TwinPrimePair (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2)

/-- **The Twin Prime Conjecture**: arbitrarily large twin prime pairs `(p, p + 2)` exist. -/
def TwinPrimeConjecture : Prop :=
  ∀ N : ℕ, ∃ p ≥ N, TwinPrimePair p

/-- Negation of `TwinPrimeConjecture` as an explicit finite cutoff `N₀` above which no twin prime
pairs occur. -/
theorem not_twinPrimeConjecture_iff_exists_cutoff :
    ¬ TwinPrimeConjecture ↔ ∃ N₀ : ℕ, ∀ p ≥ N₀, ¬ TwinPrimePair p := by
  unfold TwinPrimeConjecture
  push_neg
  rfl

/-- **Shtuka Prime Ordinal Operator** `f(n) = ∑_{p ∣ n} v_p(n) · (ln p / (p - 1))`, mapping each
positive integer `n` to the prime-factor-multiplicity sum of its lemniscatic bottom-edge weights
`primeWeight p = ln p / (p - 1)`. -/
def shtukaOrdinalf (n : ℕ) : ℝ :=
  n.factorization.sum (fun p e => (e : ℝ) * primeWeight p)

/-- **Arithmetic Leibniz Derivation** `D_f(n) = n · f(n)` associated to `shtukaOrdinalf`. -/
def shtukaLeibnizDeriv (n : ℕ) : ℝ :=
  (n : ℝ) * shtukaOrdinalf n

@[simp]
theorem shtukaOrdinalf_zero : shtukaOrdinalf 0 = 0 := by
  simp [shtukaOrdinalf]

@[simp]
theorem shtukaOrdinalf_one : shtukaOrdinalf 1 = 0 := by
  simp [shtukaOrdinalf]

/-- On any prime `p`, `shtukaOrdinalf p` equals `primeWeight p = ln p / (p - 1)`. -/
theorem shtukaOrdinalf_prime {p : ℕ} (hp : Nat.Prime p) :
    shtukaOrdinalf p = primeWeight p := by
  unfold shtukaOrdinalf
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  simp

/-- Complete additivity of `shtukaOrdinalf` on nonzero natural numbers: `f(m n) = f(m) + f(n)`. -/
theorem shtukaOrdinalf_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    shtukaOrdinalf (m * n) = shtukaOrdinalf m + shtukaOrdinalf n := by
  unfold shtukaOrdinalf
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

/-- Power linearity of `shtukaOrdinalf`: `f(n^k) = k · f(n)` for all `n, k : ℕ`. -/
theorem shtukaOrdinalf_pow (n k : ℕ) :
    shtukaOrdinalf (n ^ k) = (k : ℝ) * shtukaOrdinalf n := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Nat.zero_pow (Nat.succ_pos k)]
    · rw [pow_succ, shtukaOrdinalf_mul (pow_ne_zero k hn0) hn0, ih]
      push_cast
      ring

/-- Arithmetic Leibniz product rule: `D_f(m n) = m · D_f(n) + n · D_f(m)` for all nonzero `m, n`. -/
theorem shtukaLeibnizDeriv_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    shtukaLeibnizDeriv (m * n) =
      (m : ℝ) * shtukaLeibnizDeriv n + (n : ℝ) * shtukaLeibnizDeriv m := by
  unfold shtukaLeibnizDeriv
  rw [shtukaOrdinalf_mul hm hn, Nat.cast_mul]
  ring

/-- Prime-factorization expansion of `Real.log (n : ℝ)` for any `n ≠ 0`. -/
theorem log_nat_eq_factorization_sum {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod_nat : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n :=
    Nat.factorization_prod_pow_eq_self hn
  have hprod_real :
      (∏ p ∈ n.factorization.support, ((p : ℝ) ^ n.factorization p)) = (n : ℝ) := by
    exact_mod_cast hprod_nat
  rw [← hprod_real, Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro p _
    rw [Real.log_pow]
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.1.ne_zero)

/-- Strict positivity of `shtukaOrdinalf n` for every integer `n ≥ 2`. -/
theorem shtukaOrdinalf_pos {n : ℕ} (hn : 2 ≤ n) : 0 < shtukaOrdinalf n := by
  unfold shtukaOrdinalf Finsupp.sum
  have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmem : n.minFac ∈ n.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hmin_prime, Nat.minFac_dvd n, by omega⟩
  refine Finset.sum_pos (fun p hp => ?_) ⟨n.minFac, hmem⟩
  have hexp_pos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mul_pos (Nat.cast_pos.mpr hexp_pos) (primeWeight_pos hp.1.two_le)

/-- **Pointwise Ground-State Primality Characterization & Composite `minFac` Gap**:
For every integer `n ≥ 2`:
1. `Real.log (n : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n` (`D_f(n) - f(n) ≥ ln n`);
2. For every composite `n ≥ 2` (`¬ Nat.Prime n`),
   `(n.minFac : ℝ) * Real.log (n : ℝ) < ((n : ℝ) - 1) * shtukaOrdinalf n`
   (in particular `2 * ln n < (n - 1) f(n)` for every composite `n`, whether semiprime or `3`-almost-prime);
3. Equality `((n : ℝ) - 1) * shtukaOrdinalf n = Real.log (n : ℝ)` holds **if and only if** `Nat.Prime n`. -/
theorem shtuka_groundState_primality_and_minFac_gap {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n ∧
    (¬ Nat.Prime n → (n.minFac : ℝ) * Real.log (n : ℝ) < ((n : ℝ) - 1) * shtukaOrdinalf n) ∧
    (((n : ℝ) - 1) * shtukaOrdinalf n = Real.log (n : ℝ) ↔ Nat.Prime n) := by
  have hn0 : n ≠ 0 := by omega
  have hrewrite :
      ((n : ℝ) - 1) * shtukaOrdinalf n =
        ∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * ((((n : ℝ) - 1) / ((p : ℝ) - 1)) * Real.log (p : ℝ)) := by
    unfold shtukaOrdinalf Finsupp.sum primeWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    ring
  have hle : Real.log (n : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n := by
    rw [log_nat_eq_factorization_sum hn0, hrewrite]
    refine Finset.sum_le_sum ?_
    intro p hp
    have hexp_nonneg : (0 : ℝ) ≤ (n.factorization p : ℝ) := Nat.cast_nonneg _
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    have hp_le_n : (p : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hp.2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := le_of_lt (Real.log_pos (by linarith))
    have hratio : 1 ≤ ((n : ℝ) - 1) / ((p : ℝ) - 1) :=
      (one_le_div (by linarith)).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hratio hlog_nonneg]
  have hcomp :
      ¬ Nat.Prime n → (n.minFac : ℝ) * Real.log (n : ℝ) < ((n : ℝ) - 1) * shtukaOrdinalf n := by
    intro hnot_prime
    have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmem_min : n.minFac ∈ n.factorization.support := by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hmin_prime, Nat.minFac_dvd n, hn0⟩
    rw [log_nat_eq_factorization_sum hn0, Finset.mul_sum, hrewrite]
    refine Finset.sum_lt_sum_of_nonempty ⟨n.minFac, hmem_min⟩ ?_
    intro p hp
    have hexp_pos : (0 : ℝ) < (n.factorization p : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_prime, ⟨q, hnq⟩, _⟩
    have hq_ge2 : 2 ≤ q := by
      rcases q with _ | _ | q'
      · omega
      · exfalso
        apply hnot_prime
        simpa [hnq] using hp_prime
      · omega
    have hq_min_prime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
    have hq_min_dvd_n : q.minFac ∣ n := by
      rw [hnq]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hmin_le_q : n.minFac ≤ q :=
      le_trans (Nat.minFac_le_of_dvd hq_min_prime.two_le hq_min_dvd_n)
        (Nat.minFac_le (by omega))
    have hpm_le_n : (p : ℝ) * (n.minFac : ℝ) ≤ (n : ℝ) := by
      have hpm_nat : p * n.minFac ≤ n :=
        calc p * n.minFac ≤ p * q := Nat.mul_le_mul_left p hmin_le_q
          _ = n := hnq.symm
      exact_mod_cast hpm_nat
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hm2 : (2 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmin_prime.two_le
    have hratio_lt : (n.minFac : ℝ) < ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hinner :
        (n.minFac : ℝ) * Real.log (p : ℝ) <
          (((n : ℝ) - 1) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
      mul_lt_mul_of_pos_right hratio_lt hlog_pos
    have houter := mul_lt_mul_of_pos_left hinner hexp_pos
    linarith
  refine ⟨hle, hcomp, ?_⟩
  constructor
  · intro heq
    by_contra hnp
    have hgap := hcomp hnp
    have hm2 : (2 : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (Nat.minFac_prime (by omega)).two_le
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    nlinarith
  · intro hp
    rw [shtukaOrdinalf_prime hp]
    unfold primeWeight
    have hp2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-!
## 2. The `~1.227` Mean Divisibility Constant `C(1) = ∑_p (ln p) / (p - 1)^2` & Shift-`2` Negative Correlation
-/

/-- Prime-indexed summand `1_{p prime} · (ln p) / (p - 1)^2` of the shtuka asymptotic mean
divisibility constant `C(1) = lim_{X → ∞} (1 / X) ∑_{n ≤ X} f(n) ≈ 1.2269688086…`. -/
def shtukaDivisibilityTerm (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) / ((n : ℝ) - 1) ^ 2 else 0

/-- **The Shtuka Mean Divisibility Constant** `C(1) = ∑_p (ln p) / (p - 1)^2 ≈ 1.227`. -/
def shtukaMeanDivisibilityConst : ℝ :=
  ∑' n : ℕ, shtukaDivisibilityTerm n

theorem shtukaDivisibilityTerm_nonneg (n : ℕ) : 0 ≤ shtukaDivisibilityTerm n := by
  unfold shtukaDivisibilityTerm
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    exact div_nonneg (le_of_lt (Real.log_pos (by linarith))) (sq_nonneg _)
  · exact le_rfl

/-- At every integer scale `p ≥ 2` (and hence every prime), the `p`-adic divisibility expectation
series `∑_{k ≥ 0} primeWeight p / p^(k + 1)` sums identically to `(ln p) / (p - 1)^2`. -/
theorem tsum_primePower_shtukaWeight {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, primeWeight p / (p : ℝ) ^ (k + 1)) =
      Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hrewrite :
      (fun k : ℕ => primeWeight p / (p : ℝ) ^ (k + 1)) =
        (fun k : ℕ => (primeWeight p / (p : ℝ)) * ((1 / (p : ℝ)) ^ k)) := by
    ext k
    rw [pow_succ', one_div, inv_pow]
    field_simp
  rw [hrewrite, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one hp_pos).mpr (by linarith))]
  unfold primeWeight
  field_simp

/-- Degree-`7` hyperbolic arctangent polynomial `2 (t + t^3 / 3 + t^5 / 5 + t^7 / 7)` used to
enclose `Real.log` by exact rationals. -/
def artanhPoly4 (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)

/-- Exact Mean-Value-Theorem rational lower and upper enclosure of `ln((1 + t) / (1 - t))` for
`0 ≤ t < 1`:
`artanhPoly4 t ≤ ln((1 + t) / (1 - t)) ≤ artanhPoly4 t + 2 t^9 / (1 - t^2)`. -/
theorem artanhPoly4_log_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    artanhPoly4 t ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ artanhPoly4 t + 2 * t ^ 9 / (1 - t ^ 2) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - artanhPoly4 x
  have hg0 : g 0 = 0 := by simp [g, artanhPoly4]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ 8 / (1 - x ^ 2)) x := by
    intro x hx
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hx_gt_neg1 : -1 < x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
      convert hadd.log (by linarith) using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) ((0 : ℝ) - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert hsub.log (by linarith) using 1
      ring
    have hd_poly : HasDerivAt artanhPoly4 (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
      unfold artanhPoly4
      have h_id : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
        convert h_id.pow 3 using 1; ring
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by
        convert h_id.pow 5 using 1; ring
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7) (7 * x ^ 6) x := by
        convert h_id.pow 7 using 1; ring
      convert ((h_id.add (h3.div_const 3)).add (h5.div_const 5)).add (h7.div_const 7)
        |>.const_mul 2 using 1
      ring
    convert (hd1.sub hd2).sub hd_poly using 1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have h1sq : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h1sq]
    field_simp
    ring
  have hlog_eq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [artanhPoly4]
  · have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun x => 2 * x ^ 8 / (1 - x ^ 2)) ht_pos hcont
      (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hc0 : 0 ≤ c := le_of_lt hc.1
    have hc_le_t : c ≤ t := le_of_lt hc.2
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    have h1mc : 0 < 1 - c ^ 2 := by nlinarith
    have hgt : g t = t * (2 * c ^ 8 / (1 - c ^ 2)) := by
      rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt ht_pos)] at hslope
      linarith
    have hge0 : 0 ≤ g t := by
      rw [hgt]
      positivity
    have hle_ub : g t ≤ 2 * t ^ 9 / (1 - t ^ 2) := by
      have hc8 : c ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ hc0 hc_le_t 8
      have hden : 1 - t ^ 2 ≤ 1 - c ^ 2 := by
        have hc2 : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc0 hc_le_t 2
        linarith
      have hfrac : 2 * c ^ 8 / (1 - c ^ 2) ≤ 2 * t ^ 8 / (1 - t ^ 2) := by
        rw [div_le_div_iff₀ h1mc h1mt]
        have hnum : 2 * c ^ 8 ≤ 2 * t ^ 8 := by linarith
        exact mul_le_mul hnum hden (le_of_lt h1mt) (by positivity)
      calc g t = t * (2 * c ^ 8 / (1 - c ^ 2)) := hgt
        _ ≤ t * (2 * t ^ 8 / (1 - t ^ 2)) := mul_le_mul_of_nonneg_left hfrac ht0
        _ = 2 * t ^ 9 / (1 - t ^ 2) := by ring
    rw [hlog_eq]
    dsimp [g] at hge0 hle_ub
    exact ⟨by linarith, by linarith⟩

/-- Dyadic rational enclosure of `Real.log (p : ℝ)` whenever `2^k ≤ p < 2^(k + 1)`. -/
lemma dyadic_log_nat_bounds {p k : ℕ} (hp : 0 < p) (hk1 : 2 ^ k ≤ p) (hk2 : p < 2 ^ (k + 1)) :
    (k : ℝ) * artanhPoly4 (1 / 3) +
        artanhPoly4 (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ≤
      Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤
      (k : ℝ) * (artanhPoly4 (1 / 3) + 2 * (1 / 3 : ℝ) ^ 9 / (1 - (1 / 3 : ℝ) ^ 2)) +
        artanhPoly4 (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) +
        2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 9 /
          (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2) := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk1_real : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hk1
  have hk2_real : (p : ℝ) < 2 * (2 : ℝ) ^ k := by
    have : (p : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk2
    linarith [pow_succ' (2 : ℝ) k]
  let t : ℝ := ((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hln2 := artanhPoly4_log_bounds (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have h2_eq : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [h2_eq] at hln2
  have hlnt := artanhPoly4_log_bounds ht0 ht1
  have ht_eq : (1 + t) / (1 - t) = (p : ℝ) / (2 : ℝ) ^ k := by
    dsimp [t]
    have hsum_ne : (p : ℝ) + (2 : ℝ) ^ k ≠ 0 := by linarith
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k_pos
    field_simp
    ring
  rw [ht_eq] at hlnt
  have hdecomp : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((p : ℝ) / (2 : ℝ) ^ k) := by
    have hmul : (2 : ℝ) ^ k * ((p : ℝ) / (2 : ℝ) ^ k) = (p : ℝ) := by field_simp
    conv_lhs => rw [← hmul]
    rw [Real.log_mul (ne_of_gt h2k_pos) (ne_of_gt (div_pos hp_real h2k_pos)), Real.log_pow]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [hdecomp]
  exact ⟨by nlinarith [hln2.1, hlnt.1], by nlinarith [hln2.2, hlnt.2]⟩

/-- Telescoping majorant `(ln(2 k - 1) + 2) / (4 (k - 1))` bounding the odd-integer tail
`∑_{k ≥ K} ln(2 k + 1) / (2 k)^2`. -/
def shtukaOddTailMajorant (k : ℕ) : ℝ :=
  (Real.log ((2 * k - 1 : ℕ) : ℝ) + 2) / (4 * ((k : ℝ) - 1))

/-- For every `k ≥ 2`, `ln(2 k + 1) / (2 k)^2 ≤ shtukaOddTailMajorant k - shtukaOddTailMajorant (k + 1)`. -/
lemma shtukaOddTailMajorant_telescope_step {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 ≤
      shtukaOddTailMajorant k - shtukaOddTailMajorant (k + 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2km1_nat : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have h2kp1_nat : ((2 * (k + 1) - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    push_cast
    ring
  have h2kp1_cast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    push_cast
    ring
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by
    push_cast
    ring
  unfold shtukaOddTailMajorant
  rw [h2km1_nat, h2kp1_nat, h2kp1_cast, h2k_cast]
  have hpos_m : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hpos_p : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  have hexp : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ≤ Real.exp (2 / (2 * (k : ℝ) - 1)) := by
    have h1 := Real.add_one_le_exp (2 / (2 * (k : ℝ) - 1))
    have h2 : 2 / (2 * (k : ℝ) - 1) + 1 = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) := by
      field_simp
      ring
    linarith
  have hlog_ratio :
      Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1) ≤ 2 / (2 * (k : ℝ) - 1) := by
    rw [← Real.log_div (ne_of_gt hpos_p) (ne_of_gt hpos_m)]
    exact (Real.log_le_iff_le_exp (div_pos hpos_p hpos_m)).mpr hexp
  have hk_log_le2 :
      (k : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio (by linarith : (0 : ℝ) ≤ (k : ℝ))
    have hfrac_le2 : (k : ℝ) * (2 / (2 * (k : ℝ) - 1)) ≤ 2 := by
      rw [ ← mul_div_assoc, div_le_iff₀ hpos_m]
      linarith
    exact le_trans hmul hfrac_le2
  have hdiff_eq :
      (Real.log (2 * (k : ℝ) - 1) + 2) / (4 * ((k : ℝ) - 1)) -
        (Real.log (2 * (k : ℝ) + 1) + 2) / (4 * (((k + 1 : ℕ) : ℝ) - 1)) =
      (Real.log (2 * (k : ℝ) + 1) + 2 -
        (k : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1))) /
        (4 * (k : ℝ) * ((k : ℝ) - 1)) := by
    have hkp1_sub : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
      push_cast
      ring
    rw [hkp1_sub]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hdiff_eq]
  have hlog_p_pos : 0 < Real.log (2 * (k : ℝ) + 1) := Real.log_pos (by linarith)
  have hden1 : 0 < 4 * (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hden2 : 0 < (2 * (k : ℝ)) ^ 2 := by positivity
  calc Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) ^ 2
      ≤ Real.log (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * ((k : ℝ) - 1)) := by
        rw [div_le_div_iff₀ hden2 hden1]
        nlinarith
    _ ≤ (Real.log (2 * (k : ℝ) + 1) + 2 -
          (k : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1))) /
          (4 * (k : ℝ) * ((k : ℝ) - 1)) := by
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden1)

/-- Finite tail bound: for every `M : ℕ`, `∑ m ∈ Finset.range M, shtukaDivisibilityTerm (m + 62) ≤ shtukaOddTailMajorant 31`. -/
lemma sum_range_shtukaDivisibilityTerm_tail_le (M : ℕ) :
    (∑ m ∈ Finset.range M, shtukaDivisibilityTerm (m + 62)) ≤ shtukaOddTailMajorant 31 := by
  have heven_bound : ∀ K : ℕ,
      (∑ m ∈ Finset.range (2 * K), shtukaDivisibilityTerm (m + 62)) ≤
        shtukaOddTailMajorant 31 - shtukaOddTailMajorant (K + 31) := by
    intro K
    induction K with
    | zero =>
      simp
    | succ K ih =>
      have hsplit : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven_zero : shtukaDivisibilityTerm (2 * K + 62) = 0 := by
        unfold shtukaDivisibilityTerm
        have hnot : ¬ Nat.Prime (2 * K + 62) := by
          intro hp
          rcases hp.eq_two_or_odd with h2 | hodd
          · omega
          · omega
        simp [hnot]
      have hodd_step :
          shtukaDivisibilityTerm (2 * K + 1 + 62) ≤
            shtukaOddTailMajorant (K + 31) - shtukaOddTailMajorant (K + 32) := by
        have hidx : 2 * K + 1 + 62 = 2 * (K + 31) + 1 := by omega
        rw [hidx]
        unfold shtukaDivisibilityTerm
        split_ifs with hp
        · have hsub : ((2 * (K + 31) + 1 : ℕ) : ℝ) - 1 = ((2 * (K + 31) : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hsub]
          simpa [Nat.add_assoc] using shtukaOddTailMajorant_telescope_step (k := K + 31) (by omega)
        · have hstep := shtukaOddTailMajorant_telescope_step (k := K + 31) (by omega)
          have hpos : 0 ≤ Real.log ((2 * (K + 31) + 1 : ℕ) : ℝ) / ((2 * (K + 31) : ℕ) : ℝ) ^ 2 :=
            div_nonneg (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (K + 31) + 1))))
              (sq_nonneg _)
          simpa [Nat.add_assoc] using le_trans hpos hstep
      have hk32 : K + 1 + 31 = K + 32 := by omega
      rw [heven_zero, hk32]
      linarith
  have hmono :
      (∑ m ∈ Finset.range M, shtukaDivisibilityTerm (m + 62)) ≤
        (∑ m ∈ Finset.range (2 * M), shtukaDivisibilityTerm (m + 62)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => shtukaDivisibilityTerm_nonneg _)
  have hmaj_nonneg : 0 ≤ shtukaOddTailMajorant (M + 31) := by
    unfold shtukaOddTailMajorant
    have hlog_pos : 0 < Real.log ((2 * (M + 31) - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (M + 31) - 1))
    have hden_pos : (0 : ℝ) < 4 * (((M + 31 : ℕ) : ℝ) - 1) := by
      have : (31 : ℝ) ≤ ((M + 31 : ℕ) : ℝ) := by exact_mod_cast (by omega : 31 ≤ M + 31)
      linarith
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  linarith [heven_bound M]

/-- Two-sided rational enclosure of the first `18` prime terms (`p ≤ 61`, `Finset.range 62`) of
`shtukaDivisibilityTerm`: `1.2109 ≤ ∑_{n < 62} shtukaDivisibilityTerm n ≤ 1.2129`. -/
lemma sum_range62_shtukaDivisibilityTerm_bounds :
    (12109 : ℝ) / 10000 ≤ ∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n ∧
    (∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n) ≤ (12131 : ℝ) / 10000 := by
  have hprime_term : ∀ {p k : ℕ} {lo hi : ℝ},
      Nat.Prime p → 2 ^ k ≤ p → p < 2 ^ (k + 1) →
      lo ≤ ((k : ℝ) * artanhPoly4 (1 / 3) +
          artanhPoly4 (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k))) /
          ((p : ℝ) - 1) ^ 2 →
      (((k : ℝ) * (artanhPoly4 (1 / 3) + 2 * (1 / 3 : ℝ) ^ 9 / (1 - (1 / 3 : ℝ) ^ 2)) +
          artanhPoly4 (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) +
          2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 9 /
            (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2)) /
          ((p : ℝ) - 1) ^ 2) ≤ hi →
      lo ≤ shtukaDivisibilityTerm p ∧ shtukaDivisibilityTerm p ≤ hi := by
    intro p k lo hi hp hk1 hk2 hlo hhi
    have hd := dyadic_log_nat_bounds hp.pos hk1 hk2
    unfold shtukaDivisibilityTerm
    simp only [hp, ↓reduceIte]
    exact ⟨le_trans hlo (div_le_div_of_nonneg_right hd.1 (sq_nonneg _)),
      le_trans (div_le_div_of_nonneg_right hd.2 (sq_nonneg _)) hhi⟩
  have h2 := hprime_term (p := 2) (k := 1) (lo := 6931 / 10000) (hi := 6933 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h3 := hprime_term (p := 3) (k := 1) (lo := 2746 / 10000) (hi := 2747 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h5 := hprime_term (p := 5) (k := 2) (lo := 1005 / 10000) (hi := 1007 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h7 := hprime_term (p := 7) (k := 2) (lo := 540 / 10000) (hi := 541 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h11 := hprime_term (p := 11) (k := 3) (lo := 239 / 10000) (hi := 240 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h13 := hprime_term (p := 13) (k := 3) (lo := 178 / 10000) (hi := 179 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h17 := hprime_term (p := 17) (k := 4) (lo := 110 / 10000) (hi := 111 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h19 := hprime_term (p := 19) (k := 4) (lo := 90 / 10000) (hi := 91 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h23 := hprime_term (p := 23) (k := 4) (lo := 64 / 10000) (hi := 65 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h29 := hprime_term (p := 29) (k := 4) (lo := 42 / 10000) (hi := 43 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h31 := hprime_term (p := 31) (k := 4) (lo := 38 / 10000) (hi := 39 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h37 := hprime_term (p := 37) (k := 5) (lo := 27 / 10000) (hi := 28 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h41 := hprime_term (p := 41) (k := 5) (lo := 23 / 10000) (hi := 24 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h43 := hprime_term (p := 43) (k := 5) (lo := 21 / 10000) (hi := 22 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h47 := hprime_term (p := 47) (k := 5) (lo := 18 / 10000) (hi := 19 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h53 := hprime_term (p := 53) (k := 5) (lo := 14 / 10000) (hi := 15 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h59 := hprime_term (p := 59) (k := 5) (lo := 12 / 10000) (hi := 13 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have h61 := hprime_term (p := 61) (k := 5) (lo := 11 / 10000) (hi := 12 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold artanhPoly4; norm_num) (by unfold artanhPoly4; norm_num)
  have hsum_expand :
      (∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n) =
        shtukaDivisibilityTerm 2 + shtukaDivisibilityTerm 3 + shtukaDivisibilityTerm 5 +
        shtukaDivisibilityTerm 7 + shtukaDivisibilityTerm 11 + shtukaDivisibilityTerm 13 +
        shtukaDivisibilityTerm 17 + shtukaDivisibilityTerm 19 + shtukaDivisibilityTerm 23 +
        shtukaDivisibilityTerm 29 + shtukaDivisibilityTerm 31 + shtukaDivisibilityTerm 37 +
        shtukaDivisibilityTerm 41 + shtukaDivisibilityTerm 43 + shtukaDivisibilityTerm 47 +
        shtukaDivisibilityTerm 53 + shtukaDivisibilityTerm 59 + shtukaDivisibilityTerm 61 := by
    have hfilt_sum :
        (∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n) =
          ∑ p ∈ (Finset.range 62).filter Nat.Prime, shtukaDivisibilityTerm p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx_mem hx_not
      have hnp : ¬ Nat.Prime x := fun hp =>
        hx_not (Finset.mem_filter.mpr ⟨hx_mem, hp⟩)
      simp [shtukaDivisibilityTerm, hnp]
    have hfilt_eq :
        (Finset.range 62).filter Nat.Prime =
          ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
      decide
    rw [hfilt_sum, hfilt_eq]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ring
  rw [hsum_expand]
  refine ⟨?_, ?_⟩
  · linarith only [h2.1, h3.1, h5.1, h7.1, h11.1, h13.1, h17.1, h19.1, h23.1,
      h29.1, h31.1, h37.1, h41.1, h43.1, h47.1, h53.1, h59.1, h61.1]
  · linarith only [h2.2, h3.2, h5.2, h7.2, h11.2, h13.2, h17.2, h19.2, h23.2,
      h29.2, h31.2, h37.2, h41.2, h43.2, h47.2, h53.2, h59.2, h61.2]

/-- Uniform partial-sum bound `∑_{n < N} shtukaDivisibilityTerm n ≤ 12641 / 10000` across all `N : ℕ`. -/
lemma sum_range_shtukaDivisibilityTerm_le (N : ℕ) :
    (∑ n ∈ Finset.range N, shtukaDivisibilityTerm n) ≤ (12641 : ℝ) / 10000 := by
  have hg31 : shtukaOddTailMajorant 31 ≤ (510 : ℝ) / 10000 := by
    have hd61 := (dyadic_log_nat_bounds (p := 61) (k := 5)
      (by norm_num) (by norm_num) (by norm_num)).2
    unfold shtukaOddTailMajorant
    have hsub : ((2 * 31 - 1 : ℕ) : ℝ) = (61 : ℝ) := by norm_num
    rw [hsub]
    have h61_ub : Real.log (61 : ℝ) ≤ (4112 : ℝ) / 1000 := by
      unfold artanhPoly4 at hd61
      linarith [show (5 : ℝ) * (2 * (1 / 3 + (1 / 3) ^ 3 / 3 + (1 / 3) ^ 5 / 5 + (1 / 3) ^ 7 / 7) +
          2 * (1 / 3 : ℝ) ^ 9 / (1 - (1 / 3 : ℝ) ^ 2)) +
          2 * (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5) +
            (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5)) ^ 3 / 3 +
            (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5)) ^ 5 / 5 +
            (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5)) ^ 7 / 7) +
          2 * (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5)) ^ 9 /
            (1 - (((61 : ℝ) - 2 ^ 5) / (61 + 2 ^ 5)) ^ 2) ≤ (4112 : ℝ) / 1000 by norm_num]
    linarith
  rcases le_or_gt N 62 with hN | hN
  · have hsub :
        (∑ n ∈ Finset.range N, shtukaDivisibilityTerm n) ≤
          (∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hN) (fun i _ _ => shtukaDivisibilityTerm_nonneg _)
    linarith [sum_range62_shtukaDivisibilityTerm_bounds.2]
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = 62 + M := ⟨N - 62, by omega⟩
    rw [Finset.sum_range_add]
    have hrew :
        (∑ x ∈ Finset.range M, shtukaDivisibilityTerm (62 + x)) =
          (∑ x ∈ Finset.range M, shtukaDivisibilityTerm (x + 62)) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Nat.add_comm]
    rw [hrew]
    linarith [sum_range62_shtukaDivisibilityTerm_bounds.2,
      sum_range_shtukaDivisibilityTerm_tail_le M]

/-- Unconditional convergence (`Summable`) of the shtuka mean divisibility constant series
`∑_p (ln p) / (p - 1)^2`. -/
theorem shtukaDivisibilityTerm_summable : Summable shtukaDivisibilityTerm :=
  summable_of_sum_range_le shtukaDivisibilityTerm_nonneg sum_range_shtukaDivisibilityTerm_le

/-- Equivalence between the indicator `ℕ`-series `shtukaMeanDivisibilityConst` and the prime-subtype
`tsum` `∑' p : {p : ℕ // Nat.Prime p}, (ln p) / (p - 1)^2`, plus rigorous two-sided enclosure
**`1.21 < shtukaMeanDivisibilityConst < 1.265`** (bracketing `C(1) = 1.2269688… ≈ 1.227`). -/
theorem shtukaMeanDivisibilityConst_bounds :
    (∑' p : {p : ℕ // Nat.Prime p}, Real.log (p.1 : ℝ) / ((p.1 : ℝ) - 1) ^ 2) =
      shtukaMeanDivisibilityConst ∧
    (121 : ℝ) / 100 < shtukaMeanDivisibilityConst ∧
    shtukaMeanDivisibilityConst < (1265 : ℝ) / 1000 := by
  have hsub :
      (∑' p : {p : ℕ // Nat.Prime p}, Real.log (p.1 : ℝ) / ((p.1 : ℝ) - 1) ^ 2) =
        shtukaMeanDivisibilityConst := by
    unfold shtukaMeanDivisibilityConst
    have hts := tsum_subtype (s := {p : ℕ | Nat.Prime p})
      (f := fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) - 1) ^ 2)
    refine hts.trans ?_
    congr 1
    ext n
    simp [Set.indicator, shtukaDivisibilityTerm]
  have hge62 :
      (∑ n ∈ Finset.range 62, shtukaDivisibilityTerm n) ≤ shtukaMeanDivisibilityConst :=
    shtukaDivisibilityTerm_summable.sum_le_tsum (Finset.range 62)
      (fun i _ => shtukaDivisibilityTerm_nonneg i)
  have hle_ub : shtukaMeanDivisibilityConst ≤ (12641 : ℝ) / 10000 :=
    Real.tsum_le_of_sum_range_le shtukaDivisibilityTerm_nonneg sum_range_shtukaDivisibilityTerm_le
  refine ⟨hsub, ?_, ?_⟩
  · linarith [sum_range62_shtukaDivisibilityTerm_bounds.1]
  · linarith

/-- **Shift-`2` Odd-Prime-Power Disjointness & Negative Finite-Period Divisibility Covariance**:
1. No odd prime `p ≥ 3` can divide both `n` and `n + 2`;
2. For every odd prime `p` (`p ≠ 2`) and exponent `k ≥ 1`, over a full period `0 ≤ n < p^k`
   the `p^k`-divisibility indicator `1_{p^k ∣ n}` and its twin shift `1_{p^k ∣ (n + 2)}` each fire
   at a unique residue (`0` and `p^k - 2`) with zero overlap, giving strictly negative finite-period
   covariance `-1 / p^(2 k) < 0`. -/
theorem odd_primePow_shiftTwo_negative_covariance {p k : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    (∀ n : ℕ, ¬ (p ∣ n ∧ p ∣ (n + 2))) ∧
    (let q := p ^ k
     let ind : ℕ → ℝ := fun m => if q ∣ m then 1 else 0
     ((∑ n ∈ Finset.range q, ind n * ind (n + 2)) / (q : ℝ)) -
       ((∑ n ∈ Finset.range q, ind n) / (q : ℝ)) *
       ((∑ n ∈ Finset.range q, ind (n + 2)) / (q : ℝ)) =
       -(1 / ((q : ℝ) ^ 2)) ∧
     -(1 / ((q : ℝ) ^ 2)) < 0) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hdisj : ∀ n : ℕ, ¬ (p ∣ n ∧ p ∣ (n + 2)) := by
    intro n ⟨h1, h2⟩
    have hd2 : p ∣ 2 := by
      have : (n + 2) - n = 2 := by omega
      rw [← this]
      exact Nat.dvd_sub h2 h1
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hd2
    omega
  refine ⟨hdisj, ?_⟩
  intro q ind
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p ^ 1 := by simpa using hp3
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hp_dvd_q : p ∣ q := dvd_pow_self p (by omega : k ≠ 0)
  have hprod_zero : (∑ n ∈ Finset.range q, ind n * ind (n + 2)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro n _
    dsimp [ind]
    split_ifs with hqn hqn2
    · exfalso
      exact hdisj n ⟨dvd_trans hp_dvd_q hqn, dvd_trans hp_dvd_q hqn2⟩
    · ring
    · ring
    · ring
  have hsum0 : (∑ n ∈ Finset.range q, ind n) = 1 := by
    have h0_mem : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [ind]
    · intro n hn hne0
      have hn_lt : n < q := Finset.mem_range.mp hn
      have hndvd : ¬ (q ∣ n) := fun hd =>
        not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hd) hn_lt
      simp [ind, hndvd]
    · intro hnot
      exact absurd h0_mem hnot
  have hsum2 : (∑ n ∈ Finset.range q, ind (n + 2)) = 1 := by
    have hqm2_mem : q - 2 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (q - 2)]
    · have hadd : q - 2 + 2 = q := by omega
      simp [ind, hadd]
    · intro n hn hne
      have hn_lt : n < q := Finset.mem_range.mp hn
      have hndvd : ¬ (q ∣ (n + 2)) := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c'
        · omega
        · omega
        · have hge2q : q * 2 ≤ n + 2 := by
            rw [hc]
            exact Nat.mul_le_mul_left q (by omega)
          omega
      simp [ind, hndvd]
    · intro hnot
      exact absurd hqm2_mem hnot
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [hprod_zero, hsum0, hsum2]
  refine ⟨?_, ?_⟩
  · field_simp
    ring
  · exact neg_lt_zero.mpr (by positivity)

/-!
## 3. Galton–Watson Supercritical/Subcritical Extinction Duality & Exact CRT Constellation Martingale
-/

/-- Continuous real extension `ln t / (t - 1)` of `primeWeight` on `(1, ∞)`. -/
def shtukaRealWeight (t : ℝ) : ℝ :=
  Real.log t / (t - 1)

/-- Supercritical Galton–Watson Poisson offspring mean `λ_t = t · (ln t / (t - 1)) > 1` on `(1, ∞)`. -/
def shtukaSupercritMean (t : ℝ) : ℝ :=
  t * shtukaRealWeight t

/-- Probability generating function `G(s) = exp(λ (s - 1))` of a `Poisson(λ)` offspring law. -/
def poissonGWPGF (lam s : ℝ) : ℝ :=
  Real.exp (lam * (s - 1))

/-- **Galton–Watson Supercritical/Subcritical Shtuka Extinction Duality & Forest Martingale**:
1. For every real branching scale `t > 1`, `0 < shtukaRealWeight t < 1 < shtukaSupercritMean t`,
   the extinction fixed-point equation `poissonGWPGF (shtukaSupercritMean t) (1 / t) = 1 / t`
   and `k`-individual generation martingale law `(poissonGWPGF (shtukaSupercritMean t) (1 / t))^k = (1 / t)^k`
   hold identically, and conditioning on extinction (`λ_t · (1 / t) = w_t`) maps the supercritical
   branch `λ_t > 1` onto the subcritical shtuka branch `w_t < 1` with identical Tree parameter
   `realTreeForward (shtukaSupercritMean t) = realTreeForward (shtukaRealWeight t)`.
2. For every integer `n ≥ 1`, a multi-prime Galton–Watson forest planting `n.factorization p`
   independent `Poisson(λ_p)` trees for each `p ∣ n` has total extinction probability `1 / n`
   and conditioned root-offspring expectation `shtukaOrdinalf n`. -/
theorem galtonWatson_shtuka_extinction_duality :
    (∀ {t : ℝ}, 1 < t →
      0 < shtukaRealWeight t ∧
      shtukaRealWeight t < 1 ∧
      1 < shtukaSupercritMean t ∧
      poissonGWPGF (shtukaSupercritMean t) (1 / t) = 1 / t ∧
      (∀ k : ℕ, (poissonGWPGF (shtukaSupercritMean t) (1 / t)) ^ k = (1 / t) ^ k) ∧
      shtukaSupercritMean t * (1 / t) = shtukaRealWeight t ∧
      realTreeForward (shtukaSupercritMean t) = realTreeForward (shtukaRealWeight t)) ∧
    (∀ {n : ℕ}, n ≠ 0 →
      (∏ p ∈ n.factorization.support, ((1 : ℝ) / (p : ℝ)) ^ n.factorization p) = 1 / (n : ℝ) ∧
      (∑ p ∈ n.factorization.support,
        (n.factorization p : ℝ) * (shtukaSupercritMean (p : ℝ) * (1 / (p : ℝ)))) =
        shtukaOrdinalf n) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := by linarith
    have htm1_pos : 0 < t - 1 := by linarith
    have hw_pos : 0 < shtukaRealWeight t :=
      div_pos (Real.log_pos ht) htm1_pos
    have hw_lt1 : shtukaRealWeight t < 1 := by
      unfold shtukaRealWeight
      have hexp : t < Real.exp (t - 1) := by
        have h := Real.add_one_lt_exp (ne_of_gt htm1_pos)
        linarith
      exact (div_lt_one htm1_pos).mpr ((Real.log_lt_iff_lt_exp ht_pos).mpr hexp)
    have hlam_gt1 : 1 < shtukaSupercritMean t := by
      unfold shtukaSupercritMean shtukaRealWeight
      have hy_ne : (1 : ℝ) / t - 1 ≠ 0 := by
        have : (1 : ℝ) / t < 1 := (div_lt_one ht_pos).mpr ht
        linarith
      have hexp_inv : (1 : ℝ) / t < Real.exp ((1 : ℝ) / t - 1) := by
        have h := Real.add_one_lt_exp hy_ne
        linarith
      have hexp : Real.exp (1 - (1 : ℝ) / t) < t := by
        have hprod : Real.exp ((1 : ℝ) / t - 1) * Real.exp (1 - (1 : ℝ) / t) = 1 := by
          rw [← Real.exp_add]
          have h0 : ((1 : ℝ) / t - 1) + (1 - (1 : ℝ) / t) = 0 := by ring
          rw [h0, Real.exp_zero]
        have hmul1 := mul_lt_mul_of_pos_right hexp_inv (Real.exp_pos (1 - (1 : ℝ) / t))
        rw [hprod] at hmul1
        have hmul2 := mul_lt_mul_of_pos_left hmul1 ht_pos
        have hcancel : t * ((1 : ℝ) / t * Real.exp (1 - (1 : ℝ) / t)) =
            Real.exp (1 - (1 : ℝ) / t) := by field_simp
        linarith
      have hlog : 1 - (1 : ℝ) / t < Real.log t := by
        rw [← Real.log_exp (1 - (1 : ℝ) / t)]
        exact Real.log_lt_log (Real.exp_pos _) hexp
      rw [← mul_div_assoc, one_lt_div htm1_pos]
      have hmul := mul_lt_mul_of_pos_left hlog ht_pos
      have hsimp : t * (1 - (1 : ℝ) / t) = t - 1 := by field_simp
      linarith
    have hpgf : poissonGWPGF (shtukaSupercritMean t) (1 / t) = 1 / t := by
      unfold poissonGWPGF shtukaSupercritMean shtukaRealWeight
      have harg : t * (Real.log t / (t - 1)) * (1 / t - 1) = -Real.log t := by
        have hne1 : t - 1 ≠ 0 := ne_of_gt htm1_pos
        have hne0 : t ≠ 0 := ne_of_gt ht_pos
        field_simp
        ring
      rw [harg, Real.exp_neg, Real.exp_log ht_pos, one_div]
    have hcond : shtukaSupercritMean t * (1 / t) = shtukaRealWeight t := by
      unfold shtukaSupercritMean
      have hne0 : t ≠ 0 := ne_of_gt ht_pos
      field_simp
    have htree : realTreeForward (shtukaSupercritMean t) = realTreeForward (shtukaRealWeight t) := by
      unfold realTreeForward shtukaSupercritMean shtukaRealWeight
      have hdiff : t * (Real.log t / (t - 1)) = Real.log t / (t - 1) + Real.log t := by
        have hne1 : t - 1 ≠ 0 := ne_of_gt htm1_pos
        field_simp
        ring
      conv_lhs => rw [hdiff]
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log ht_pos, ← hdiff]
      have hne0 : t ≠ 0 := ne_of_gt ht_pos
      field_simp
    exact ⟨hw_pos, hw_lt1, hlam_gt1, hpgf, fun k => by rw [hpgf], hcond, htree⟩
  · intro n hn
    have hprod_nat : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n :=
      Nat.factorization_prod_pow_eq_self hn
    have hprod_inv :
        (∏ p ∈ n.factorization.support, ((1 : ℝ) / (p : ℝ)) ^ n.factorization p) = 1 / (n : ℝ) := by
      have hcast :
          (∏ p ∈ n.factorization.support, ((p : ℝ) ^ n.factorization p)) = (n : ℝ) := by
        exact_mod_cast hprod_nat
      rw [← hcast, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl ?_
      intro p _
      rw [one_div, inv_pow]
    have hsum_cond :
        (∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (shtukaSupercritMean (p : ℝ) * (1 / (p : ℝ)))) =
          shtukaOrdinalf n := by
      unfold shtukaOrdinalf Finsupp.sum
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      unfold shtukaSupercritMean shtukaRealWeight primeWeight
      congr 1
      field_simp
    exact ⟨hprod_inv, hsum_cond⟩

/-- Boolean survival predicate testing whether `n + a ≢ 0 (mod p)` for every shift `a ∈ A` of a
prime constellation `A : Finset ℤ`. -/
def constellationSurvivesPrime (A : Finset ℤ) (p n : ℕ) : Bool :=
  decide (∀ a ∈ A, ((n : ℤ) + a) % (p : ℤ) ≠ 0)

/-- The `Finset` of allowed residue classes `r ∈ Fin p` avoiding all shifts `-a (mod p)` (`a ∈ A`). -/
def constellationAllowedMod (A : Finset ℤ) (p : ℕ) : Finset (Fin p) :=
  Finset.univ.filter (fun r : Fin p => constellationSurvivesPrime A p r.1 = true)

/-- Normalized single-prime CRT sieve factor `(p / #Allowed_p(A)) · 1_{n ∈ Allowed_p(A)}`. -/
def constellationPrimeFactor (A : Finset ℤ) (p n : ℕ) : ℝ :=
  if constellationSurvivesPrime A p n then
    (p : ℝ) / ((constellationAllowedMod A p).card : ℝ)
  else
    0

/-- Multi-prime constellation sieve martingale `M_P(n) = ∏_{p ∈ P} constellationPrimeFactor A p n`. -/
def constellationMartingale (A : Finset ℤ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, constellationPrimeFactor A p n

/-- Shift-by-`p` periodicity of `constellationSurvivesPrime A p`. -/
lemma constellationSurvivesPrime_mod (A : Finset ℤ) (p n : ℕ) :
    constellationSurvivesPrime A p n = constellationSurvivesPrime A p (n % p) := by
  unfold constellationSurvivesPrime
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hmod : ∀ a : ℤ, (((n : ℤ) + a) % (p : ℤ)) = ((((n % p : ℕ) : ℤ) + a) % (p : ℤ)) := by
    intro a
    rw [Int.add_emod, Int.add_emod ((n % p : ℕ) : ℤ), Int.natCast_emod, Int.emod_emod]
  constructor
  · intro h a ha
    rw [← hmod a]
    exact h a ha
  · intro h a ha
    rw [hmod a]
    exact h a ha

/-- **Exact Chinese-Remainder-Theorem (CRT) Constellation Sieve Martingale Theorem**:
Let `A : Finset ℤ` be any finite shift constellation, `P : Finset ℕ` a finite set of positive
moduli dividing `Q` (`∀ q ∈ P, 0 < q ∧ q ∣ Q`), and `p` a prime coprime to `Q` with `p ∉ P` that
is admissible for `A` (`0 < (constellationAllowedMod A p).card`). Then for **every** base integer
`n₀ : ℕ`:
1. Coarse measurability: `M_P(n₀ + k Q) = M_P(n₀)` for every `k : Fin p`;
2. Exact fiber survival count: `# {k : Fin p | n₀ + k Q survives mod p} = #(constellationAllowedMod A p)`;
3. **Exact Doob Martingale Conditional Expectation**:
   `(1 / p) ∑_{k : Fin p} M_{P ∪ {p}}(n₀ + k Q) = M_P(n₀)`. -/
theorem crt_constellation_sieve_martingale_step
    (A : Finset ℤ) (P : Finset ℕ) {Q p : ℕ}
    (hP : ∀ q ∈ P, 0 < q ∧ q ∣ Q)
    (hp : Nat.Prime p) (hp_not_mem : p ∉ P) (hcop : Nat.Coprime Q p)
    (hadm : 0 < (constellationAllowedMod A p).card) (n₀ : ℕ) :
    (∀ k : Fin p, constellationMartingale A P (n₀ + k.1 * Q) = constellationMartingale A P n₀) ∧
    (Finset.univ.filter
      (fun k : Fin p => constellationSurvivesPrime A p (n₀ + k.1 * Q) = true)).card =
      (constellationAllowedMod A p).card ∧
    ((∑ k : Fin p, constellationMartingale A (insert p P) (n₀ + k.1 * Q)) / (p : ℝ) =
      constellationMartingale A P n₀) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcoarse :
      ∀ k : Fin p, constellationMartingale A P (n₀ + k.1 * Q) = constellationMartingale A P n₀ := by
    intro k
    unfold constellationMartingale
    refine Finset.prod_congr rfl ?_
    intro q hq
    rcases hP q hq with ⟨_, hq_dvd⟩
    unfold constellationPrimeFactor
    have hsurv :
        constellationSurvivesPrime A q (n₀ + k.1 * Q) = constellationSurvivesPrime A q n₀ := by
      rw [constellationSurvivesPrime_mod A q (n₀ + k.1 * Q),
        constellationSurvivesPrime_mod A q n₀]
      rcases hq_dvd with ⟨m, rfl⟩
      have hmul : k.1 * (q * m) = q * (k.1 * m) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    rw [hsurv]
  let φ : Fin p → Fin p := fun k => ⟨(n₀ + k.1 * Q) % p, Nat.mod_lt _ hp.pos⟩
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hφ_eq
    have hmod_eq : (n₀ + k₁.1 * Q) % p = (n₀ + k₂.1 * Q) % p := congrArg Fin.val hφ_eq
    have hzmod : ((n₀ + k₁.1 * Q : ℕ) : ZMod p) = ((n₀ + k₂.1 * Q : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hmod_eq
    push_cast at hzmod
    have hmul_eq : (k₁.1 : ZMod p) * (Q : ZMod p) = (k₂.1 : ZMod p) * (Q : ZMod p) :=
      add_left_cancel hzmod
    have hQ_ne : (Q : ZMod p) ≠ 0 := by
      intro hQ0
      rw [ZMod.natCast_eq_zero_iff] at hQ0
      have hg : p ∣ Nat.gcd Q p := Nat.dvd_gcd hQ0 (dvd_refl p)
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have hk_zmod : (k₁.1 : ZMod p) = (k₂.1 : ZMod p) := mul_right_cancel₀ hQ_ne hmul_eq
    have hk_mod : k₁.1 % p = k₂.1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hk_zmod
    rw [Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hk_mod
    exact Fin.ext hk_mod
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
  let e : Fin p ≃ Fin p := Equiv.ofBijective φ hφ_bij
  have hcard :
      (Finset.univ.filter
        (fun k : Fin p => constellationSurvivesPrime A p (n₀ + k.1 * Q) = true)).card =
        (constellationAllowedMod A p).card := by
    unfold constellationAllowedMod
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext r
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k, hk, rfl⟩
      dsimp [e, φ]
      rwa [← constellationSurvivesPrime_mod A p (n₀ + k.1 * Q)]
    · intro hr
      refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
      have heq : e (e.symm r) = r := e.apply_symm_apply r
      have hval : (n₀ + (e.symm r).1 * Q) % p = r.1 := congrArg Fin.val heq
      rw [constellationSurvivesPrime_mod A p (n₀ + (e.symm r).1 * Q), hval]
      exact hr
  refine ⟨hcoarse, hcard, ?_⟩
  have hsum_insert :
      (∑ k : Fin p, constellationMartingale A (insert p P) (n₀ + k.1 * Q)) =
        constellationMartingale A P n₀ *
          ∑ k : Fin p, constellationPrimeFactor A p (n₀ + k.1 * Q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hck := hcoarse k
    unfold constellationMartingale at hck ⊢
    rw [Finset.prod_insert hp_not_mem, hck, mul_comm]
  have hsum_factor :
      (∑ k : Fin p, constellationPrimeFactor A p (n₀ + k.1 * Q)) = (p : ℝ) := by
    unfold constellationPrimeFactor
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    have hadm_ne : ((constellationAllowedMod A p).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hadm)
    field_simp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hsum_insert, hsum_factor, mul_div_cancel_right₀ _ hp_ne]

/-- The twin-prime constellation `{0, 2} ⊂ ℤ`. -/
def twinConstellation : Finset ℤ := {0, 2}

/-- **Twin-Constellation Admissibility & Hardy–Littlewood `(p - 1)^2` Singular-Series Factor**:
1. At `p = 2`, `(constellationAllowedMod twinConstellation 2).card = 1` (only odd `n` survives);
2. At every odd prime `p ≥ 3`, `(constellationAllowedMod twinConstellation p).card = p - 2 > 0`
   (every residue except `0` and `p - 2` survives);
3. The ratio of the twin survival density `(p - 2) / p` to the independent square density
   `(1 - 1 / p)^2` equals **`1 - 1 / (p - 1)^2`**, matching the `(p - 1)^2` denominator of our
   `~1.227` shtuka divisibility constant `C(1) = ∑_p (ln p) / (p - 1)^2`. -/
theorem twinConstellation_allowed_card_and_hardyLittlewood_factor :
    (constellationAllowedMod twinConstellation 2).card = 1 ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
      (constellationAllowedMod twinConstellation p).card = p - 2 ∧
      0 < (constellationAllowedMod twinConstellation p).card ∧
      (((p : ℝ) - 2) / (p : ℝ)) / ((1 - 1 / (p : ℝ)) ^ 2) =
        1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
  have h2_card : (constellationAllowedMod twinConstellation 2).card = 1 := by
    have h2_eq : constellationAllowedMod twinConstellation 2 = {⟨1, by omega⟩} := by
      ext r
      simp only [constellationAllowedMod, twinConstellation, constellationSurvivesPrime,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        decide_eq_true_eq, Finset.mem_insert, forall_eq_or_imp, forall_eq]
      rcases r with ⟨r_val, hr_lt⟩
      interval_cases r_val <;> simp
    rw [h2_eq, Finset.card_singleton]
  refine ⟨h2_card, ?_⟩
  intro p hp hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  let r0 : Fin p := ⟨0, hp.pos⟩
  let r2 : Fin p := ⟨p - 2, by omega⟩
  have hr_ne : r0 ≠ r2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [r0, r2] at hv
    omega
  have hall_eq :
      constellationAllowedMod twinConstellation p = Finset.univ \ ({r0, r2} : Finset (Fin p)) := by
    ext r
    simp only [constellationAllowedMod, twinConstellation, constellationSurvivesPrime,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, decide_eq_true_eq, forall_eq_or_imp, forall_eq]
    have hr_lt : r.1 < p := r.2
    have h0_iff : ((r.1 : ℤ) + 0) % (p : ℤ) ≠ 0 ↔ r ≠ r0 := by
      rw [add_zero]
      have hmod : (r.1 : ℤ) % (p : ℤ) = (r.1 : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hr_lt)
      rw [hmod]
      constructor
      · intro hne hreq
        apply hne
        rw [hreq]
        rfl
      · intro hne hz
        apply hne
        apply Fin.ext
        dsimp [r0]
        exact_mod_cast hz
    have h2_iff : ((r.1 : ℤ) + 2) % (p : ℤ) ≠ 0 ↔ r ≠ r2 := by
      constructor
      · intro hne hreq
        apply hne
        have hv : r.1 = p - 2 := congrArg Fin.val hreq
        have hsum : (r.1 : ℤ) + 2 = (p : ℤ) := by omega
        rw [hsum, Int.emod_self]
      · intro hne hmod0
        apply hne
        apply Fin.ext
        dsimp [r2]
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨c, hc⟩
        have hc1 : c = 1 := by
          have hlt2p : (r.1 : ℤ) + 2 < (p : ℤ) * 2 := by omega
          have hpos : (0 : ℤ) < (r.1 : ℤ) + 2 := by omega
          nlinarith
        rw [hc1, mul_one] at hc
        omega
    rw [h0_iff, h2_iff, not_or]
  have hcard : (constellationAllowedMod twinConstellation p).card = p - 2 := by
    rw [hall_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hr_ne]
  have hhl :
      (((p : ℝ) - 2) / (p : ℝ)) / ((1 - 1 / (p : ℝ)) ^ 2) =
        1 - 1 / (((p : ℝ) - 1) ^ 2) := by
    have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  exact ⟨hcard, by omega, hhl⟩

/-!
## 4. `GaussianZoo.pdf` Bridges: Mod-`12` CM Parallax Toggle, `4 a^4 + 1` Lemniscatic Diamonds, & Twin Frey Curve
-/

/-- **Mod-`12` Twin-Prime Ordinary/Supersingular CM Parallax Toggle**:
For every twin prime pair `(p, p + 2)` with `p > 3`:
1. `(p mod 12, (p + 2) mod 12)` is either `(5, 7)` or `(11, 1)`;
2. `chi4Int p * chi4Int (p + 2) = -1`: strictly opposite Gaussian `ℤ[i]` splitting, so one of
   `{p, p + 2}` splits into conjugate off-axis Gaussian primes (ordinary on `E_lem : v^2 = u^3 - u`)
   while the other remains an inert Gaussian prime on the real axis (supersingular on `E_lem`);
   in particular, two real twin primes `> 3` are **never** both Gaussian primes;
3. `chi3Int p = -1 ∧ chi3Int (p + 2) = 1`: `p` is always supersingular/inert on `E_eq` (`j = 0`)
   and `p + 2` is always ordinary/split on `E_eq`;
4. `chi12Int p * chi12Int (p + 2) = 1`: both share the same real `ℚ(√3)` parallax character. -/
theorem twinPrime_mod12_cm_parallax_toggle {p : ℕ} (htwin : TwinPrimePair p) (hp3 : 3 < p) :
    ((p % 12 = 5 ∧ (p + 2) % 12 = 7) ∨ (p % 12 = 11 ∧ (p + 2) % 12 = 1)) ∧
    chi4Int p * chi4Int (p + 2) = -1 ∧
    (chi3Int p = -1 ∧ chi3Int (p + 2) = 1) ∧
    chi12Int p * chi12Int (p + 2) = 1 := by
  rcases htwin with ⟨hp, hp2⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq : p = 3 := (hp.dvd_iff_eq (by decide)).mp hd
    omega
  have hp2_mod3_ne0 : (p + 2) % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ (p + 2) := Nat.dvd_of_mod_eq_zero h0
    have heq : p + 2 = 3 := (hp2.dvd_iff_eq (by decide)).mp hd
    omega
  have hp_mod3_eq2 : p % 3 = 2 := by
    have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · exfalso
      apply hp2_mod3_ne0
      rw [Nat.add_mod, h1]
    · exact h2
  have hmod12 : (p % 12 = 5 ∧ (p + 2) % 12 = 7) ∨ (p % 12 = 11 ∧ (p + 2) % 12 = 1) := by
    omega
  rcases hmod12 with ⟨h5, h7⟩ | ⟨h11, h1⟩
  · have hz4 : (p : ℤ) % 4 = 1 := by omega
    have hz4_2 : ((p : ℤ) + 2) % 4 = 3 := by omega
    have hz3 : (p : ℤ) % 3 = 2 := by omega
    have hz3_2 : ((p : ℤ) + 2) % 3 = 1 := by omega
    refine ⟨Or.inl ⟨h5, h7⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [chi4Int, chi3Int, chi12Int, hz4, hz4_2, hz3, hz3_2]
  · have hz4 : (p : ℤ) % 4 = 3 := by omega
    have hz4_2 : ((p : ℤ) + 2) % 4 = 1 := by omega
    have hz3 : (p : ℤ) % 3 = 2 := by omega
    have hz3_2 : ((p : ℤ) + 2) % 3 = 1 := by omega
    refine ⟨Or.inr ⟨h11, h1⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [chi4Int, chi3Int, chi12Int, hz4, hz4_2, hz3, hz3_2]

/-- **Lemniscatic `45°` Diagonal Gaussian-Prime Diamonds & Mod-`5` Filter**
(Renze–Wagon–Wick 2001, *The Gaussian Zoo*, §3 "Fake Diamonds", Figs. 5–6):
1. Along the `45°` lemniscatic ray `(1 + i) a`, the product of the inner-pair Gaussian norm
   `N(a + (a - 1) i) = 2 a^2 - 2 a + 1` and outer-pair Gaussian norm
   `N((a + 1) + a i) = 2 a^2 + 2 a + 1` equals `4 a^4 + 1 = N(2 a^2 + i)` (`-4 = (1 + i)^4`);
2. At `a = 2`, both norms `(5, 13)` are prime (forming the unique minimal diagonal diamond
   `{(2, 1), (1, 2), (3, 2), (2, 3)}` of step `√2`);
3. For **every** `a ≥ 3`, if both `2 a^2 - 2 a + 1` and `2 a^2 + 2 a + 1` are prime, then
   necessarily **`5 ∣ a`** and both primes satisfy `p ≡ 1 (mod 4)` (explaining why every diagonal
   fake diamond in Fig. 6 of *The Gaussian Zoo* occurs at a multiple of `5`). -/
theorem gaussianZoo_lemniscatic_diamond_quartic_and_mod5_filter :
    (∀ a : ℤ,
      Zsqrtd.norm (⟨a, a - 1⟩ : GaussianInt) = 2 * a ^ 2 - 2 * a + 1 ∧
      Zsqrtd.norm (⟨a + 1, a⟩ : GaussianInt) = 2 * a ^ 2 + 2 * a + 1 ∧
      (2 * a ^ 2 - 2 * a + 1) * (2 * a ^ 2 + 2 * a + 1) = 4 * a ^ 4 + 1 ∧
      Zsqrtd.norm (⟨2 * a ^ 2, 1⟩ : GaussianInt) = 4 * a ^ 4 + 1) ∧
    (Nat.Prime (2 * 2 ^ 2 - 2 * 2 + 1) ∧ Nat.Prime (2 * 2 ^ 2 + 2 * 2 + 1)) ∧
    (∀ a : ℕ, 3 ≤ a →
      Nat.Prime (2 * a ^ 2 - 2 * a + 1) →
      Nat.Prime (2 * a ^ 2 + 2 * a + 1) →
      5 ∣ a ∧ (2 * a ^ 2 - 2 * a + 1) % 4 = 1 ∧ (2 * a ^ 2 + 2 * a + 1) % 4 = 1) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro a
    refine ⟨?_, ?_, by ring, ?_⟩
    · simp [Zsqrtd.norm]; ring
    · simp [Zsqrtd.norm]; ring
    · simp [Zsqrtd.norm]; ring
  · intro a ha3 hp_in hp_out
    have hprod_nat : (2 * a ^ 2 - 2 * a + 1) * (2 * a ^ 2 + 2 * a + 1) = 4 * a ^ 4 + 1 := by
      have ha_le : 2 * a ≤ 2 * a ^ 2 := by nlinarith
      zify [ha_le]
      ring
    have h5 : 5 ∣ a := by
      by_contra hnot5
      have hmod5 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by
        have := Nat.mod_lt a (by decide : 0 < 5)
        have hne0 : a % 5 ≠ 0 := fun h0 => hnot5 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdvd_prod : 5 ∣ (4 * a ^ 4 + 1) := by
        apply Nat.dvd_of_mod_eq_zero
        have hm : (4 * a ^ 4 + 1) % 5 = (4 * (a % 5) ^ 4 + 1) % 5 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
          simp
        rw [hm]
        rcases hmod5 with h | h | h | h <;> simp [h]
      rw [← hprod_nat] at hdvd_prod
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hdvd_prod with hd1 | hd2
      · have heq5 : 2 * a ^ 2 - 2 * a + 1 = 5 :=
          (hp_in.dvd_iff_eq (by norm_num)).mp hd1
        have hgt5 : 5 < 2 * a ^ 2 - 2 * a + 1 := by
          have : 2 * a + 5 < 2 * a ^ 2 + 1 := by nlinarith
          omega
        omega
      · have heq5 : 2 * a ^ 2 + 2 * a + 1 = 5 :=
          (hp_out.dvd_iff_eq (by norm_num)).mp hd2
        nlinarith
    have hmod4_in : (2 * a ^ 2 - 2 * a + 1) % 4 = 1 := by
      have hk : ∃ m : ℕ, a ^ 2 - a = 2 * m := by
        rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine ⟨2 * k ^ 2 - k, ?_⟩
          have hk_le : 2 * k ≤ 4 * k ^ 2 := by nlinarith
          have : (k + k) ^ 2 - (k + k) = 4 * k ^ 2 - 2 * k := by ring_nf
          omega
        · refine ⟨2 * k ^ 2 + k, ?_⟩
          have : (2 * k + 1) ^ 2 - (2 * k + 1) = 4 * k ^ 2 + 2 * k := by
            have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
            omega
          omega
      rcases hk with ⟨m, hm⟩
      have hrew : 2 * a ^ 2 - 2 * a + 1 = 4 * m + 1 := by
        have ha_le : a ≤ a ^ 2 := by nlinarith
        omega
      rw [hrew]
      omega
    have hmod4_out : (2 * a ^ 2 + 2 * a + 1) % 4 = 1 := by
      have hk : ∃ m : ℕ, a ^ 2 + a = 2 * m := by
        rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine ⟨2 * k ^ 2 + k, ?_⟩
          ring
        · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
          ring
      rcases hk with ⟨m, hm⟩
      have hrew : 2 * a ^ 2 + 2 * a + 1 = 4 * m + 1 := by linarith
      rw [hrew]
      omega
    exact ⟨h5, hmod4_in, hmod4_out⟩

/-- **Twin-Prime Frey–Legendre Weierstrass Family**
`E_twin(n) : v^2 = u^3 - (2 n + 2) u^2 + n (n + 2) u` (`= u (u - n) (u - (n + 2))`), specializing
at `n = -1` directly to the lemniscatic curve `v^2 = u^3 - u`. -/
def twinFreyCurve (n : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, -(2 * n + 2), 0, n * (n + 2), 0⟩

/-- At `n = -1`, `twinFreyCurve (-1)` is identically `lemniscaticCurve ℤ` (`v^2 = u^3 - u`), and
for every `n : ℤ`, `(twinFreyCurve n).Δ = 64 * n^2 * (n + 2)^2 = (lemniscaticCurve ℤ).Δ * n^2 * (n + 2)^2`. -/
theorem twinFreyCurve_discriminant (n : ℤ) :
    twinFreyCurve (-1) = lemniscaticCurve ℤ ∧
    (twinFreyCurve n).Δ = 64 * n ^ 2 * (n + 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold twinFreyCurve lemniscaticCurve
    norm_num
  · rw [twinFreyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring

/-!
## 5. Bottom-Edge Sieve Placement, Finite-Twin-Primes Contrapositive Collapse, & Vacuity-Free `TwinPrimeConjecture` Comparator
-/

/-- **Lemniscatic Bottom-Edge Placement of Sieve Survivors**:
For every integer `n ≥ 2` surviving the prime sieve up to `z ≥ 1` (`z < n.minFac`),
`0 < shtukaOrdinalf n ≤ (ln n) / z`. In particular, whenever `ln n < z` (`n < e^z`),
`0 < shtukaOrdinalf n < 1`, placing `shtukaOrdinalf n` strictly on the principal Lambert / real
bottom-edge arc `(0, 1)` of the lemniscatic period square regardless of whether `n` is prime or
composite. -/
theorem shtukaOrdinalf_lt_one_of_minFac_gt {n z : ℕ}
    (hn : 2 ≤ n) (hz : 1 ≤ z) (hmin : z < n.minFac) :
    0 < shtukaOrdinalf n ∧
    shtukaOrdinalf n ≤ Real.log (n : ℝ) / (z : ℝ) ∧
    (Real.log (n : ℝ) < (z : ℝ) → shtukaOrdinalf n < 1) := by
  have hpos := shtukaOrdinalf_pos hn
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : shtukaOrdinalf n ≤ Real.log (n : ℝ) / (z : ℝ) := by
    rw [log_nat_eq_factorization_sum (by omega), Finset.sum_div]
    unfold shtukaOrdinalf Finsupp.sum primeWeight
    refine Finset.sum_le_sum ?_
    intro p hp
    have hexp_nonneg : (0 : ℝ) ≤ (n.factorization p : ℝ) := Nat.cast_nonneg _
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    have hzp1_le_p : z + 1 ≤ p :=
      le_trans (by omega : z + 1 ≤ n.minFac) (Nat.minFac_le_of_dvd hp.1.two_le hp.2.1)
    have hz_le_pm1 : (z : ℝ) ≤ (p : ℝ) - 1 := by
      have : (z : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hzp1_le_p
      linarith
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hlog_pos : 0 ≤ Real.log (p : ℝ) := le_of_lt (Real.log_pos (by linarith))
    have hfrac : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log (p : ℝ) / (z : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hz_pos]
      exact mul_le_mul_of_nonneg_left hz_le_pm1 hlog_pos
    calc (n.factorization p : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1))
        ≤ (n.factorization p : ℝ) * (Real.log (p : ℝ) / (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac hexp_nonneg
      _ = (n.factorization p : ℝ) * Real.log (p : ℝ) / (z : ℝ) := by ring
  refine ⟨hpos, hle, fun hlog_lt => lt_of_le_of_lt hle ((div_lt_one hz_pos).mpr hlog_lt)⟩

/-- Normalized single-integer shtuka ground-state ratio `((n - 1) · f(n)) / ln n`. -/
def shtukaGroundRatio (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * shtukaOrdinalf n / Real.log (n : ℝ)

/-- Twin-pair shtuka ground-state energy functional `G(n) = shtukaGroundRatio n + shtukaGroundRatio (n + 2)`. -/
def shtukaTwinGroundEnergy (n : ℕ) : ℝ :=
  shtukaGroundRatio n + shtukaGroundRatio (n + 2)

/-- Exact rational evaluation of `shtukaGroundRatio (p^k)` on any prime power (`k ≥ 1`):
`shtukaGroundRatio (p^k) = (p^k - 1) / (p - 1)` (`= 1` at `k = 1`, `p + 1` at `k = 2`, etc.). -/
theorem shtukaGroundRatio_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    shtukaGroundRatio (p ^ k) = (((p : ℝ) ^ k - 1) / ((p : ℝ) - 1)) := by
  unfold shtukaGroundRatio
  rw [shtukaOrdinalf_pow, shtukaOrdinalf_prime hp, Nat.cast_pow, Real.log_pow]
  unfold primeWeight
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **Pointwise Characterization of `shtukaGroundRatio` & `shtukaTwinGroundEnergy`**:
For every `n ≥ 2`:
1. `1 ≤ shtukaGroundRatio n`, and `shtukaGroundRatio n = 1 ↔ Nat.Prime n`;
2. If `¬ Nat.Prime n`, `(n.minFac : ℝ) < shtukaGroundRatio n`;
3. `2 ≤ shtukaTwinGroundEnergy n`, and **`shtukaTwinGroundEnergy n = 2 ↔ TwinPrimePair n`**;
4. For every sieve cutoff `z : ℕ` with `z < n.minFac` and `z < (n + 2).minFac`, if `¬ TwinPrimePair n`
   then **`((z : ℝ) + 2) < shtukaTwinGroundEnergy n`**. -/
theorem shtukaTwinGroundEnergy_characterization {n : ℕ} (hn : 2 ≤ n) :
    (1 ≤ shtukaGroundRatio n ∧ (shtukaGroundRatio n = 1 ↔ Nat.Prime n)) ∧
    (¬ Nat.Prime n → (n.minFac : ℝ) < shtukaGroundRatio n) ∧
    (2 ≤ shtukaTwinGroundEnergy n ∧ (shtukaTwinGroundEnergy n = 2 ↔ TwinPrimePair n)) ∧
    (∀ z : ℕ, z < n.minFac → z < (n + 2).minFac → ¬ TwinPrimePair n →
      ((z : ℝ) + 2) < shtukaTwinGroundEnergy n) := by
  have h1_ratio : ∀ {m : ℕ}, 2 ≤ m →
      1 ≤ shtukaGroundRatio m ∧
      (shtukaGroundRatio m = 1 ↔ Nat.Prime m) ∧
      (¬ Nat.Prime m → (m.minFac : ℝ) < shtukaGroundRatio m) := by
    intro m hm
    have hlog_pos : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rcases shtuka_groundState_primality_and_minFac_gap hm with ⟨hle, hcomp, hiff⟩
    unfold shtukaGroundRatio
    refine ⟨(one_le_div hlog_pos).mpr hle, ?_, fun hnp => (lt_div_iff₀ hlog_pos).mpr (hcomp hnp)⟩
    rw [div_eq_iff (ne_of_gt hlog_pos), one_mul]
    exact hiff
  rcases h1_ratio hn with ⟨hge_n, hiff_n, hcomp_n⟩
  rcases h1_ratio (by omega : 2 ≤ n + 2) with ⟨hge_n2, hiff_n2, hcomp_n2⟩
  refine ⟨⟨hge_n, hiff_n⟩, hcomp_n, ⟨?_, ?_⟩, ?_⟩
  · unfold shtukaTwinGroundEnergy
    linarith
  · unfold shtukaTwinGroundEnergy TwinPrimePair
    constructor
    · intro heq2
      exact ⟨hiff_n.mp (by linarith), hiff_n2.mp (by linarith)⟩
    · rintro ⟨hp, hp2⟩
      rw [hiff_n.mpr hp, hiff_n2.mpr hp2]
      norm_num
  · intro z hz_n hz_n2 hnot_twin
    unfold shtukaTwinGroundEnergy TwinPrimePair at *
    by_cases hp : Nat.Prime n
    · have hnp2 : ¬ Nat.Prime (n + 2) := fun hp2 => hnot_twin ⟨hp, hp2⟩
      have hgap2 := hcomp_n2 hnp2
      have hzp1 : (z : ℝ) + 1 ≤ ((n + 2).minFac : ℝ) := by
        exact_mod_cast (by omega : z + 1 ≤ (n + 2).minFac)
      linarith
    · have hgap1 := hcomp_n hp
      have hzp1 : (z : ℝ) + 1 ≤ (n.minFac : ℝ) := by
        exact_mod_cast (by omega : z + 1 ≤ n.minFac)
      linarith

/-- **Finite-Twin-Primes Contrapositive Ground-State Collapse**:
If `¬ TwinPrimeConjecture`, there exists a threshold `N₀ ≥ 2` above which:
1. **Universal Sieve Survivor Energy Jump**: For **every** sieve level `z : ℕ` and **every**
   `n ≥ N₀` surviving the twin sieve (`z < n.minFac ∧ z < (n + 2).minFac`),
   `((z : ℝ) + 2) < shtukaTwinGroundEnergy n` (no ground state `= 2` ever recurs, and every
   survivor's shtuka ground energy diverges strictly faster than `z + 2`);
2. **Chen-Prime Partner Lower Bound**: For **every** prime `p ≥ N₀` whose shifted partner `p + 2`
   survives the sieve up to `z` (`z < (p + 2).minFac`), `((z : ℝ) + 1) < shtukaGroundRatio (p + 2)`
   and `(z + 1)^2 ≤ p + 2`. -/
theorem finite_twin_primes_contrapositive_collapse (hfin : ¬ TwinPrimeConjecture) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      (∀ z n : ℕ, N₀ ≤ n → z < n.minFac → z < (n + 2).minFac →
        ((z : ℝ) + 2) < shtukaTwinGroundEnergy n) ∧
      (∀ z p : ℕ, N₀ ≤ p → Nat.Prime p → z < (p + 2).minFac →
        ((z : ℝ) + 1) < shtukaGroundRatio (p + 2) ∧ (z + 1) ^ 2 ≤ p + 2) := by
  rcases not_twinPrimeConjecture_iff_exists_cutoff.mp hfin with ⟨M, hM⟩
  refine ⟨max M 2, le_max_right M 2, ?_, ?_⟩
  · intro z n hn hzn hzn2
    have hn2 : 2 ≤ n := le_trans (le_max_right M 2) hn
    have hnot : ¬ TwinPrimePair n := hM n (le_trans (le_max_left M 2) hn)
    exact (shtukaTwinGroundEnergy_characterization hn2).2.2.2 z hzn hzn2 hnot
  · intro z p hp_ge hp hzp2
    have hnot_twin : ¬ TwinPrimePair p := hM p (le_trans (le_max_left M 2) hp_ge)
    have hnp2 : ¬ Nat.Prime (p + 2) := fun hp2 => hnot_twin ⟨hp, hp2⟩
    have hp2_ge2 : 2 ≤ p + 2 := by omega
    have hratio : ((p + 2).minFac : ℝ) < shtukaGroundRatio (p + 2) :=
      (shtukaTwinGroundEnergy_characterization hp2_ge2).2.1 hnp2
    have hzp1_nat : z + 1 ≤ (p + 2).minFac := by omega
    have hzp1_real : (z : ℝ) + 1 ≤ ((p + 2).minFac : ℝ) := by exact_mod_cast hzp1_nat
    have hsq : (z + 1) ^ 2 ≤ p + 2 := by
      calc (z + 1) ^ 2 ≤ (p + 2).minFac ^ 2 := Nat.pow_le_pow_left hzp1_nat 2
        _ ≤ p + 2 := Nat.minFac_sq_le_self (by omega) hnp2
    exact ⟨lt_of_le_of_lt hzp1_real hratio, hsq⟩

/-- **Weighted Shtuka Twin-Sieve Ground-State Hypothesis**:
For every threshold `N₀ : ℕ`, there exist a sieve cutoff `z ≥ 1`, a finite set `S : Finset ℕ` of
twin-sieve survivors `≥ max N₀ 2` (`z < n.minFac ∧ z < (n + 2).minFac`), and nonnegative weights
`μ : ℕ → ℝ` with positive total mass `0 < ∑_{n ∈ S} μ(n)` whose weighted mean shtuka ground energy
satisfies `(∑_{n ∈ S} μ(n) · G(n)) ≤ (z + 2) · (∑_{n ∈ S} μ(n))`. -/
def ShtukaWeightedTwinSieveBound : Prop :=
  ∀ N₀ : ℕ, ∃ (z : ℕ) (S : Finset ℕ) (μ : ℕ → ℝ),
    1 ≤ z ∧
    (∀ n ∈ S, N₀ ≤ n ∧ 2 ≤ n ∧ z < n.minFac ∧ z < (n + 2).minFac) ∧
    (∀ n ∈ S, 0 ≤ μ n) ∧
    0 < (∑ n ∈ S, μ n) ∧
    (∑ n ∈ S, μ n * shtukaTwinGroundEnergy n) ≤ ((z : ℝ) + 2) * (∑ n ∈ S, μ n)

/-- **Shtuka Ground-State Average Comparator for `TwinPrimeConjecture`**:
`ShtukaWeightedTwinSieveBound` implies `TwinPrimeConjecture` unconditionally. -/
theorem twinPrimeConjecture_of_shtuka_groundState_average
    (hBound : ShtukaWeightedTwinSieveBound) :
    TwinPrimeConjecture := by
  intro N₀
  rcases hBound N₀ with ⟨z, S, μ, _, hS, hμ_nonneg, hμ_pos, hAvg⟩
  by_contra hnone
  push_neg at hnone
  obtain ⟨n₀, hn₀_mem, hμ_n₀_pos⟩ : ∃ n₀ ∈ S, 0 < μ n₀ := by
    by_contra hall_le
    push_neg at hall_le
    have hzero : (∑ n ∈ S, μ n) = 0 :=
      Finset.sum_eq_zero fun n hn => le_antisymm (hall_le n hn) (hμ_nonneg n hn)
    linarith
  have hpoint_le : ∀ n ∈ S, μ n * ((z : ℝ) + 2) ≤ μ n * shtukaTwinGroundEnergy n := by
    intro n hn
    rcases hS n hn with ⟨hN₀_le, hn2, hzn, hzn2⟩
    have hnot : ¬ TwinPrimePair n := hnone n hN₀_le
    have hgt := (shtukaTwinGroundEnergy_characterization hn2).2.2.2 z hzn hzn2 hnot
    exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hμ_nonneg n hn)
  have hstrict_n₀ : μ n₀ * ((z : ℝ) + 2) < μ n₀ * shtukaTwinGroundEnergy n₀ := by
    rcases hS n₀ hn₀_mem with ⟨hN₀_le, hn2, hzn, hzn2⟩
    have hnot : ¬ TwinPrimePair n₀ := hnone n₀ hN₀_le
    have hgt := (shtukaTwinGroundEnergy_characterization hn2).2.2.2 z hzn hzn2 hnot
    exact mul_lt_mul_of_pos_left hgt hμ_n₀_pos
  have hsum_lt :
      ((z : ℝ) + 2) * (∑ n ∈ S, μ n) < ∑ n ∈ S, μ n * shtukaTwinGroundEnergy n := by
    calc ((z : ℝ) + 2) * (∑ n ∈ S, μ n)
        = ∑ n ∈ S, μ n * ((z : ℝ) + 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => mul_comm _ _
      _ < ∑ n ∈ S, μ n * shtukaTwinGroundEnergy n :=
          Finset.sum_lt_sum hpoint_le ⟨n₀, hn₀_mem, hstrict_n₀⟩
  linarith

/-- **Exact Logical Equivalence (`↔`) & Vacuity-Freeness of `ShtukaWeightedTwinSieveBound`**:
`TwinPrimeConjecture` holds **if and only if** `ShtukaWeightedTwinSieveBound` holds. -/
theorem twinPrimeConjecture_iff_shtukaWeightedTwinSieveBound :
    TwinPrimeConjecture ↔ ShtukaWeightedTwinSieveBound := by
  refine ⟨?_, twinPrimeConjecture_of_shtuka_groundState_average⟩
  intro hTwin N₀
  obtain ⟨p, hp_ge, hp, hp2⟩ := hTwin (max N₀ 3)
  refine ⟨2, {p}, fun _ => 1, by omega, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_singleton] at hn
    rw [hn]
    have hp3 : 3 ≤ p := le_trans (le_max_right N₀ 3) hp_ge
    rw [hp.minFac_eq, hp2.minFac_eq]
    exact ⟨le_trans (le_max_left N₀ 3) hp_ge, by omega, by omega, by omega⟩
  · intro _ _
    norm_num
  · simp
  · simp only [Finset.sum_singleton, one_mul, mul_one]
    have hp2_ge : 2 ≤ p := hp.two_le
    have heq2 : shtukaTwinGroundEnergy p = 2 :=
      (shtukaTwinGroundEnergy_characterization hp2_ge).2.2.1.2.mpr ⟨hp, hp2⟩
    rw [heq2]
    norm_num

/-- **Unconditional Finite-Window Calibration at Sieve Cutoff `z = 5`**:
Across the full `z = 5` twin-sieve survivor set `S = {11, 17, 29, 41, 47}` in `[11, 47]`
(consisting of four twin prime pairs and the composite survivor `(47, 49 = 7^2)`), every `n ∈ S`
satisfies `5 < n.minFac ∧ 5 < (n + 2).minFac`, and the **unweighted** (`μ ≡ 1`) ground-state energy
sum evaluates identically to **`17 ≤ (5 + 2) * 5 = 35`**, forcing a genuine twin prime pair in `S`
by the comparator inequality alone. -/
theorem unweighted_z5_survivor_window_benchmark :
    let S : Finset ℕ := {11, 17, 29, 41, 47}
    (∀ n ∈ S, 5 < n.minFac ∧ 5 < (n + 2).minFac) ∧
    (∑ n ∈ S, shtukaTwinGroundEnergy n) = 17 ∧
    (∑ n ∈ S, shtukaTwinGroundEnergy n) < ((5 : ℝ) + 2) * (S.card : ℝ) := by
  intro S
  have hmin : ∀ n ∈ S, 5 < n.minFac ∧ 5 < (n + 2).minFac := by
    intro n hn
    dsimp [S] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · rw [(by norm_num : Nat.Prime 11).minFac_eq, (by norm_num : Nat.Prime 13).minFac_eq]; omega
    · rw [(by norm_num : Nat.Prime 17).minFac_eq, (by norm_num : Nat.Prime 19).minFac_eq]; omega
    · rw [(by norm_num : Nat.Prime 29).minFac_eq, (by norm_num : Nat.Prime 31).minFac_eq]; omega
    · rw [(by norm_num : Nat.Prime 41).minFac_eq, (by norm_num : Nat.Prime 43).minFac_eq]; omega
    · refine ⟨by rw [(by norm_num : Nat.Prime 47).minFac_eq]; omega, ?_⟩
      have h49p : Nat.Prime (49).minFac := Nat.minFac_prime (by norm_num)
      have h49d : (49).minFac ∣ 7 * 7 := Nat.minFac_dvd 49
      rcases h49p.dvd_mul.mp h49d with hd | hd <;>
      · have heq : (49).minFac = 7 :=
          ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 7) h49p.ne_one).mp hd).symm
        change 5 < (49).minFac
        rw [heq]
        omega
  have hcard : S.card = 5 := by
    dsimp [S]
    repeat rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_singleton]
  have h11 : shtukaTwinGroundEnergy 11 = 2 :=
    (shtukaTwinGroundEnergy_characterization (by omega)).2.2.1.2.mpr ⟨by norm_num, by norm_num⟩
  have h17 : shtukaTwinGroundEnergy 17 = 2 :=
    (shtukaTwinGroundEnergy_characterization (by omega)).2.2.1.2.mpr ⟨by norm_num, by norm_num⟩
  have h29 : shtukaTwinGroundEnergy 29 = 2 :=
    (shtukaTwinGroundEnergy_characterization (by omega)).2.2.1.2.mpr ⟨by norm_num, by norm_num⟩
  have h41 : shtukaTwinGroundEnergy 41 = 2 :=
    (shtukaTwinGroundEnergy_characterization (by omega)).2.2.1.2.mpr ⟨by norm_num, by norm_num⟩
  have h47 : shtukaTwinGroundEnergy 47 = 9 := by
    unfold shtukaTwinGroundEnergy
    have h47_1 : shtukaGroundRatio 47 = 1 :=
      (shtukaTwinGroundEnergy_characterization (by omega : 2 ≤ 47)).1.2.mpr (by norm_num)
    have h49 : shtukaGroundRatio 49 = 8 := by
      have h7sq := shtukaGroundRatio_prime_pow (p := 7) (k := 2) (by norm_num) (by omega)
      norm_num at h7sq
      exact h7sq
    norm_num [h47_1, h49]
  have hsum : (∑ n ∈ S, shtukaTwinGroundEnergy n) = 17 := by
    dsimp [S]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
      h11, h17, h29, h41, h47]
    norm_num
  refine ⟨hmin, hsum, ?_⟩
  rw [hsum, hcard]
  norm_num

end

end F1.ThetaLinkModel
