import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ShtukaMultiplicity.ShtukaTwinPrimesMartingale_candidate

/-!
# Swapped Mertens Prime-Power Identity, Selberg Squared-Möbius Sieve Weights, the `1 / (p - 2)` Chain-Multiplicative Main-Term Bridge, CM-Brandt Off-Diagonal Parallax Audit, and Conditional Elliott–Halberstam Dispersion Proofs of `TwinPrimeConjecture`

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka / Mertens–Selberg Dispersion & Parallax Audit — Zero Tensor Vocabulary)**

This active-frontier module formalizes the analytic-sieve and Mertens-sum architecture connecting
the shtuka ground-state twin-prime comparator (`ShtukaTwinPrimesMartingale_candidate`) and the
`1 / (p - 2)` chain-multiplicative operator (`weightMinusTwo`) to Selberg's squared-Möbius twin
sieve, biquadratic CM / Brandt off-diagonal parallax, and conditional dispersion proofs of
`TwinPrimeConjecture`:

1. **Exact Swapped Mertens Prime-Power Identity & Diagonal / Off-Diagonal Split**:
   - Proves `factorization_eq_sum_primePow_dvd`: for every prime `p` and `1 ≤ n ≤ B`,
     `(n.factorization p : ℝ) = ∑_{k ∈ Icc 1 B} 1_{p^k ∣ n}`.
   - Proves the **Exact Swapped Mertens Identity** (`swapped_mertens_sieve_survivor_identity`):
     for any finite set `S : Finset ℕ` of `z`-sieve survivors (`2 ≤ n ≤ B`, `z < n.minFac`) and
     any real weight `ν : ℕ → ℝ`,
     `∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{z < p ≤ B, p prime} (ln p / (p - 1)) ∑_{1 ≤ k ≤ B} ∑_{n ∈ S, p^k ∣ n} ν(n) (n - 1)`.
   - Proves the **Prime-Diagonal vs. Composite-Off-Diagonal Decomposition**
     (`swapped_mertens_diagonal_offDiagonal_split`):
     `∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{p ∈ S, p prime} ν(p) ln p + mertensCompositeOffDiag z B S ν`,
     where on the prime diagonal `n = p` (`k = 1`) the denominator `p - 1` cancels `(n - 1)`
     identically, leaving the pure composite Mertens off-diagonal sum over `p^k ∣ n ∧ p < n`.

2. **Selberg Squared-Möbius Sieve Weights `ν_n = (∑_{d ∣ n(n + 2)} λ_d)^2` & Bilinear Mertens Swap**:
   - Formalizes `selbergTwinAmplitude`, `selbergTwinWeight`, and `selbergMoebiusProfile` (built from
     Mathlib's `ArithmeticFunction.moebius` `μ(d)`), proving nonnegativity, exact bilinear LCM
     expansion `ν_n = ∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} 1_{lcm(d₁, d₂) ∣ n(n + 2)}`
     (`selbergTwinWeight_bilinear_lcm_expansion`), and the **Swapped Mertens–Selberg Bilinear
     Progression Identity** (`swapped_mertens_selberg_bilinear_identity`).

3. **`weightMinusTwo` (`1 / (p - 2)`) Chain-Multiplicative Operator & Exact Selberg Diagonalization Bridge**:
   - Formalizes `weightMinusTwo p = if p = 2 then 0 else 1 / (p - 2)` and its Leibniz derivation
     `primeOrdinalOperatorMinusTwo`, proving `D_{-2}(m n) = m D_{-2}(n) + n D_{-2}(m)` and the
     single-rail-to-twin-rail shift `ln p · weightMinusTwo p - primeWeight p = ln p / ((p - 1)(p - 2))`.
   - Defines the exact modular twin-divisor count `twinOmega d = #{r ∈ Fin d | d ∣ r(r + 2)}`,
     proving CRT multiplicativity (`twinOmega_mul_of_coprime`), `twinOmega 2 = 1`, `twinOmega p = 2`
     for every odd prime `p ≥ 3` (so `twinOmega p / (p - twinOmega p) = 2 · weightMinusTwo p`),
     exact full-period progression averaging (`selbergTwinWeight_fullPeriod_mainTerm`), and
     **Selberg's Exact Finite Quadratic-Form Diagonalization & Global Minimum**
     (`selberg_bilinear_mainTerm_diagonalization_and_optimum`):
     `min_{λ_1 = 1} ∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} (ω_2(lcm(d₁, d₂)) / lcm(d₁, d₂)) = (selbergTwinSumG R)⁻¹`,
     attained at `selbergOptimalLambda R`, where `selbergTwinSumG R` is the sum over squarefree
     `m ≤ R` of `∏_{2 < p ∣ m} (2 · weightMinusTwo p)`.

4. **Audit of CM-Brandt & Conductor-`12` Biquadratic Shtuka Parallax on Off-Diagonal Composites**:
   - *Coarse Mod-`12` Blindness* (`coarse_mod12_parallax_blind_on_survivors`):
     Every integer `n` surviving even the `z = 3` sieve (`3 < n.minFac ∧ 3 < (n + 2).minFac`)
     already satisfies the full twin-prime mod-`12` character signature (`χ_4(n) χ_4(n + 2) = -1`,
     `χ_3(n) = -1`, `χ_3(n + 2) = 1`, `χ_12(n) χ_12(n + 2) = 1`), so coarse residue characters give
     zero extra composite discrimination past `z = 3`.
   - *Factor-Level Biquadratic Shtuka Parallax & Pure Off-Diagonal Cube-Root (`z > B^(1/3)`) Gap*
     (`shtukaMod12Defect_five_seven_eq_character_parallax`,
     `swapped_mertens_mod12_five_pure_offDiagonal`,
     `biquadratic_parallax_cubeRoot_semiprime_gap_and_limits`):
     Pushing `{χ_4, χ_3, χ_12}` inside the additive operator `f` on the `(5, 7) mod 12` progression
     annihilates 100% of twin prime pairs to `0`, eliminates the prime diagonal `n = p`
     automatically (producing a **pure arithmetic-progression Mertens sum** truncated at
     `p ≤ B / (z + 1)`), and forces a strictly positive gap `> (z + 1) / 3` on **every** non-twin
     survivor as soon as `B + 2 < (z + 1)^3` (`z > (B + 2)^(1/3)`), while honestly exhibiting the
     `Ω = 3` (`5^3 ≡ 5 mod 12`) and `(11, 1) mod 12` (`13^2 ≡ 1 mod 12`) algebraic escape witnesses
     and the remaining Type-II range `p ≤ B / (z + 1) ≈ B^(2/3) > B^(1/2)`.

5. **Conditional Proofs of `TwinPrimeConjecture` from Explicit Elliott–Halberstam / Level-of-Distribution `> 1 / 2` Dispersion**:
   - Proves `twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion` (vacuity-free
     off-diagonal Mertens–Selberg equivalence), `level_of_distribution_gt_half_threshold_dichotomy`
     (Bombieri–Vinogradov `θ ≤ 1 / 2` obstruction vs. `θ > 1 / 2` simultaneous admissibility and
     Mertens main-term beat) + `twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion`
     (conditional proof of `TwinPrimeConjecture` from an explicit level-of-distribution `θ > 1 / 2`
     main-term + dispersion bound on `(n - 1) f(n)`), and
     `twinPrimeConjecture_of_biquadratic_cubeRoot_dispersion` (pure-progression cube-root
     `z > (B + 2)^(1/3)` reduction on the `(5, 7) mod 12` biquadratic CM-parallax sector).
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators
open F1.ExponentialCoverFlow

/-!
## 1. Exact Swapped Mertens Prime-Power Identity & Diagonal / Off-Diagonal Decomposition
-/

/-- Elementary exponential growth `k < p^k` for every base `p ≥ 2` and exponent `k : ℕ`. -/
lemma lt_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k < p ^ k := by
  have h2 : k < 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      calc k + 1 < 2 ^ k + 1 := Nat.add_lt_add_right ih 1
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpos _
        _ = 2 ^ (k + 1) := by ring
  exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp k)

/-- For every prime `p` and nonzero `n ≤ B`, the exponent `n.factorization p` equals the sum of
prime-power divisibility indicators `∑_{k ∈ Icc 1 B} (if p^k ∣ n then 1 else 0)`. -/
theorem factorization_eq_sum_primePow_dvd {p n B : ℕ}
    (hp : Nat.Prime p) (hn : n ≠ 0) (hnB : n ≤ B) :
    (n.factorization p : ℝ) =
      ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hv_le_n : padicValNat p n ≤ n := by
    have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
    have hpow_le : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    exact le_of_lt (lt_of_lt_of_le (lt_pow_of_two_le hp.two_le _) hpow_le)
  have hv_le_B : padicValNat p n ≤ B := le_trans hv_le_n hnB
  have hfilt :
      (Finset.Icc 1 B).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (padicValNat p n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, padicValNat_dvd_iff_le hn]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, Nat.factorization_def n hp]

/-- **General Swapped Mertens Prime-Power Identity**:
For any finite set `S : Finset ℕ` with `∀ n ∈ S, 1 ≤ n ∧ n ≤ B` and any weight `ν : ℕ → ℝ`,
`∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{2 ≤ p ≤ B, p prime} (ln p / (p - 1)) ∑_{1 ≤ k ≤ B} ∑_{n ∈ S, p^k ∣ n} ν(n) (n - 1)`. -/
theorem swapped_mertens_shtuka_identity (B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ B) :
    (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
      ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime,
        primeWeight p *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1) := by
  let P := (Finset.Icc 2 B).filter Nat.Prime
  have hpoint : ∀ n ∈ S,
      ν n * ((n : ℝ) - 1) * shtukaOrdinalf n =
        ∑ p ∈ P, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) := by
    intro n hn_mem
    rcases hS n hn_mem with ⟨hn1, hnB⟩
    have hn0 : n ≠ 0 := by omega
    unfold shtukaOrdinalf Finsupp.sum
    have hsub : n.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.two_le, ?_⟩, hp.1⟩
      exact le_trans (Nat.le_of_dvd (by omega) hp.2.1) hnB
    have hexpand :
        (∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * primeWeight p) =
          ∑ p ∈ P, (n.factorization p : ℝ) * primeWeight p := by
      refine Finset.sum_subset hsub ?_
      intro p _ hp_not
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not
      simp [hz]
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hpP
    have hp : Nat.Prime p := (Finset.mem_filter.mp hpP).2
    rw [factorization_eq_sum_primePow_dvd hp hn0 hnB]
    have hinner :
        (∑ k ∈ Finset.Icc 1 B, if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) =
          (ν n * ((n : ℝ) - 1)) * ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      split_ifs <;> ring
    rw [hinner]
    ring
  calc (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n)
      = ∑ n ∈ S, ∑ p ∈ P, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) :=
        Finset.sum_congr rfl hpoint
    _ = ∑ p ∈ P, ∑ n ∈ S, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ P, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_filter]

/-- **Swapped Mertens Identity on `z`-Sieve Survivors**:
Whenever every `n ∈ S` satisfies `2 ≤ n ≤ B` and `z < n.minFac`, all primes `p ≤ z` vanish from
the Mertens outer sum, yielding:
`∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{p ∈ (Ioc z B).filter Prime} (ln p / (p - 1)) ∑_{k ∈ Icc 1 B} ∑_{n ∈ S, p^k ∣ n} ν(n) (n - 1)`. -/
theorem swapped_mertens_sieve_survivor_identity (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac) :
    (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
      ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1) := by
  rw [swapped_mertens_shtuka_identity B S ν (fun n hn => ⟨by linarith [(hS n hn).1], (hS n hn).2.1⟩)]
  have hsub : (Finset.Ioc z B).filter Nat.Prime ⊆ (Finset.Icc 2 B).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hprime⟩
  symm
  have hcongr :
      (∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
          ∑ k ∈ Finset.Icc 1 B, ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1)) =
      (∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
        primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1)) := by
    rfl
  rw [hcongr]
  refine Finset.sum_subset hsub ?_
  intro p hp2 hp_not
  rcases Finset.mem_filter.mp hp2 with ⟨hIcc, hprime⟩
  have hp_le_z : p ≤ z := by
    by_contra hgt
    exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hIcc).2⟩, hprime⟩)
  have hzero_k :
      (∑ k ∈ Finset.Icc 1 B, ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hempty : S.filter (fun n => p ^ k ∣ n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hpk
      have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
      have hmin_le_p : n.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hp_dvd_n
      have hz_lt : z < n.minFac := (hS n hn).2.2
      omega
    simp [hempty]
  rw [hzero_k, mul_zero]

/-- **Composite Mertens Off-Diagonal Excess** on `z`-sieve survivors in `[2, B]`: the swapped
Mertens sum restricted strictly to proper prime-power divisors `p^k ∣ n ∧ p < n`. -/
def mertensCompositeOffDiag (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
    primeWeight p *
      ∑ k ∈ Finset.Icc 1 B,
        ∑ n ∈ S.filter (fun n => p ^ k ∣ n ∧ p < n), ν n * ((n : ℝ) - 1)

/-- Shifted partner `(n + 2)` **Composite Mertens Off-Diagonal Excess** across `n ∈ S`. -/
def mertensShiftedCompositeOffDiag (z B2 : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc z B2).filter Nat.Prime,
    primeWeight p *
      ∑ k ∈ Finset.Icc 1 B2,
        ∑ n ∈ S.filter (fun n => p ^ k ∣ (n + 2) ∧ p < n + 2), ν n * ((n : ℝ) + 1)

/-- **Exact Prime-Diagonal vs. Composite-Off-Diagonal Split of the Swapped Mertens Sum**:
For any `S : Finset ℕ` with `∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac` and any `ν : ℕ → ℝ`:
1. `mertensCompositeOffDiag z B S ν = ∑_{n ∈ S, ¬ Prime n} ν(n) (n - 1) f(n)`;
2. `∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{p ∈ S, Prime p} ν(p) ln p + mertensCompositeOffDiag z B S ν`. -/
theorem swapped_mertens_diagonal_offDiagonal_split (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac) :
    mertensCompositeOffDiag z B S ν =
      (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) ∧
    (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
      (∑ p ∈ S.filter Nat.Prime, ν p * Real.log (p : ℝ)) +
        mertensCompositeOffDiag z B S ν := by
  let S_comp := S.filter (fun n => ¬ Nat.Prime n)
  have hS_comp : ∀ n ∈ S_comp, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac :=
    fun n hn => hS n (Finset.mem_filter.mp hn).1
  have hfilter_eq : ∀ {p k : ℕ}, Nat.Prime p → 1 ≤ k →
      S.filter (fun n => p ^ k ∣ n ∧ p < n) = S_comp.filter (fun n => p ^ k ∣ n) := by
    intro p k hp hk1
    ext n
    simp only [S_comp, Finset.mem_filter]
    constructor
    · rintro ⟨hnS, hpk, hlt⟩
      refine ⟨⟨hnS, ?_⟩, hpk⟩
      intro hn_prime
      have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hn_prime).mp hp_dvd_n
      omega
    · rintro ⟨⟨hnS, hnot_p⟩, hpk⟩
      have hn2 : 2 ≤ n := (hS n hnS).1
      have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
      have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd_n
      have hp_ne_n : p ≠ n := fun heq => hnot_p (heq ▸ hp)
      exact ⟨hnS, hpk, lt_of_le_of_ne hp_le_n hp_ne_n⟩
  have hoff_eq :
      mertensCompositeOffDiag z B S ν =
        ∑ n ∈ S_comp, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n := by
    rw [swapped_mertens_sieve_survivor_identity z B S_comp ν hS_comp]
    unfold mertensCompositeOffDiag primeWeight
    refine Finset.sum_congr rfl ?_
    intro p hpP
    have hp : Nat.Prime p := (Finset.mem_filter.mp hpP).2
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [hfilter_eq hp (Finset.mem_Icc.mp hk).1]
  refine ⟨hoff_eq, ?_⟩
  rw [hoff_eq, ← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p hp_mem
  have hp : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
  have heq : ((p : ℝ) - 1) * shtukaOrdinalf p = Real.log (p : ℝ) :=
    (shtuka_groundState_primality_and_minFac_gap hp.two_le).2.2.mpr hp
  calc ν p * ((p : ℝ) - 1) * shtukaOrdinalf p
      = ν p * (((p : ℝ) - 1) * shtukaOrdinalf p) := by ring
    _ = ν p * Real.log (p : ℝ) := by rw [heq]

/-- Shifted partner `(n + 2)` diagonal/off-diagonal identity across `S`: whenever
`∀ n ∈ S, 2 ≤ n ∧ n + 2 ≤ B2 ∧ z < (n + 2).minFac`,
`mertensShiftedCompositeOffDiag z B2 S ν = ∑_{n ∈ S, ¬ Prime (n + 2)} ν(n) (n + 1) f(n + 2)`. -/
theorem swapped_mertens_shifted_offDiagonal_eq (z B2 : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hS2 : ∀ n ∈ S, 2 ≤ n ∧ n + 2 ≤ B2 ∧ z < (n + 2).minFac) :
    mertensShiftedCompositeOffDiag z B2 S ν =
      ∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)),
        ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by
  let ν_shift : ℕ → ℝ := fun m => if 2 ≤ m then ν (m - 2) else 0
  let T : Finset ℕ := S.image (· + 2)
  have hT : ∀ m ∈ T, 2 ≤ m ∧ m ≤ B2 ∧ z < m.minFac := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rcases hS2 n hn with ⟨_, hle, hmin⟩
    exact ⟨by omega, hle, hmin⟩
  have hbase := (swapped_mertens_diagonal_offDiagonal_split z B2 T ν_shift hT).1
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a + 2 = b + 2 → a = b := by
    intro a _ b _ hab
    omega
  have hlhs : mertensCompositeOffDiag z B2 T ν_shift = mertensShiftedCompositeOffDiag z B2 S ν := by
    unfold mertensCompositeOffDiag mertensShiftedCompositeOffDiag
    refine Finset.sum_congr rfl ?_
    intro p _
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    have hfilt_img :
        T.filter (fun m => p ^ k ∣ m ∧ p < m) =
          (S.filter (fun n => p ^ k ∣ (n + 2) ∧ p < n + 2)).image (· + 2) := by
      ext m
      simp only [T, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, hpk, hlt⟩
        exact ⟨n, ⟨hn, hpk, hlt⟩, rfl⟩
      · rintro ⟨n, ⟨hn, hpk, hlt⟩, rfl⟩
        exact ⟨⟨n, hn, rfl⟩, hpk, hlt⟩
    rw [hfilt_img, Finset.sum_image (fun a ha b hb h =>
      hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h)]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp [ν_shift]
    rw [Nat.add_sub_cancel]
    have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
  have hrhs :
      (∑ m ∈ T.filter (fun m => ¬ Nat.Prime m), ν_shift m * ((m : ℝ) - 1) * shtukaOrdinalf m) =
        ∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)),
          ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by
    have hfilt_img :
        T.filter (fun m => ¬ Nat.Prime m) =
          (S.filter (fun n => ¬ Nat.Prime (n + 2))).image (· + 2) := by
      ext m
      simp only [T, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, hnp⟩
        exact ⟨n, ⟨hn, hnp⟩, rfl⟩
      · rintro ⟨n, ⟨hn, hnp⟩, rfl⟩
        exact ⟨⟨n, hn, rfl⟩, hnp⟩
    rw [hfilt_img, Finset.sum_image (fun a ha b hb h =>
      hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h)]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp [ν_shift]
    rw [Nat.add_sub_cancel]
    have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
  rw [← hlhs, hbase, hrhs]

/-!
## 2. Selberg Squared-Möbius Sieve Weights `ν_n = (∑_{d ∣ n(n + 2)} λ_d)^2` & Bilinear Mertens Swap
-/

/-- Linear twin-sieve divisor amplitude `A_λ(n) = ∑_{d ∣ n(n + 2)} λ_d`. -/
def selbergTwinAmplitude (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (n * (n + 2)).divisors, lam d

/-- **Selberg Squared Twin-Sieve Weight** `ν_n = (∑_{d ∣ n(n + 2)} λ_d)^2 ≥ 0`. -/
def selbergTwinWeight (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (selbergTwinAmplitude lam n) ^ 2

/-- Canonical smoothed Möbius Selberg profile `λ_d = μ(d) · P(ln(R / d) / ln R)` supported on
`1 ≤ d ≤ R`, built directly from Mathlib's `ArithmeticFunction.moebius`. -/
def selbergMoebiusProfile (R : ℕ) (P : ℝ → ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ R then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      P (Real.log ((R : ℝ) / (d : ℝ)) / Real.log (R : ℝ))
  else
    0

theorem selbergTwinWeight_nonneg (lam : ℕ → ℝ) (n : ℕ) :
    0 ≤ selbergTwinWeight lam n :=
  sq_nonneg _

theorem selbergMoebiusProfile_support_and_norm (R : ℕ) (P : ℝ → ℝ) :
    (∀ d : ℕ, (d = 0 ∨ R < d) → selbergMoebiusProfile R P d = 0) ∧
    (1 < R → P 1 = 1 → selbergMoebiusProfile R P 1 = 1) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    unfold selbergMoebiusProfile
    have hnot : ¬ (1 ≤ d ∧ d ≤ R) := by omega
    simp [hnot]
  · intro hR hP1
    unfold selbergMoebiusProfile
    have hcond : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ R := ⟨le_rfl, by omega⟩
    rw [if_pos hcond, ArithmeticFunction.moebius_apply_one]
    have hlog_ne : Real.log (R : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hR))
    simp [div_self hlog_ne, hP1]

/-- **Exact Bilinear LCM Expansion of Selberg Squared Weights**:
Whenever `lam : ℕ → ℝ` is supported on `[1, R]` (`∀ d, (d = 0 ∨ R < d) → lam d = 0`), for every
`n ≥ 1`:
1. `selbergTwinAmplitude lam n = ∑_{d ∈ Icc 1 R} (if d ∣ n(n + 2) then lam d else 0)`;
2. `selbergTwinWeight lam n = ∑_{d₁ ∈ Icc 1 R} ∑_{d₂ ∈ Icc 1 R} lam d₁ * lam d₂ * 1_{lcm(d₁, d₂) ∣ n(n + 2)}`. -/
theorem selbergTwinWeight_bilinear_lcm_expansion {R : ℕ} {lam : ℕ → ℝ}
    (hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) {n : ℕ} (hn : 1 ≤ n) :
    selbergTwinAmplitude lam n =
      (∑ d ∈ Finset.Icc 1 R, if d ∣ n * (n + 2) then lam d else 0) ∧
    selbergTwinWeight lam n =
      ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        lam d₁ * lam d₂ * (if Nat.lcm d₁ d₂ ∣ n * (n + 2) then (1 : ℝ) else 0) := by
  have hprod_ne : n * (n + 2) ≠ 0 := by positivity
  have hamp :
      selbergTwinAmplitude lam n =
        ∑ d ∈ Finset.Icc 1 R, if d ∣ n * (n + 2) then lam d else 0 := by
    unfold selbergTwinAmplitude
    rw [← Finset.sum_filter]
    have h1 :
        ∑ d ∈ (n * (n + 2)).divisors, lam d =
          ∑ d ∈ ((n * (n + 2)).divisors.filter (fun d => d ≤ R)), lam d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro d hd hnot
      have hgt : R < d := by
        have : ¬ d ≤ R := fun hle => hnot (Finset.mem_filter.mpr ⟨hd, hle⟩)
        omega
      exact hsupp d (Or.inr hgt)
    rw [h1]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, hprod_ne, Ne,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hdvd, hleR⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact ⟨⟨hd_pos, hleR⟩, hdvd⟩
    · rintro ⟨⟨_, hleR⟩, hdvd⟩
      exact ⟨hdvd, hleR⟩
  refine ⟨hamp, ?_⟩
  unfold selbergTwinWeight
  rw [hamp, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d₁ _
  refine Finset.sum_congr rfl ?_
  intro d₂ _
  by_cases hd₁ : d₁ ∣ n * (n + 2)
  · by_cases hd₂ : d₂ ∣ n * (n + 2)
    · have hlcm : Nat.lcm d₁ d₂ ∣ n * (n + 2) := Nat.lcm_dvd hd₁ hd₂
      simp [hd₁, hd₂, hlcm]
    · have hnlcm : ¬ (Nat.lcm d₁ d₂ ∣ n * (n + 2)) :=
        fun hl => hd₂ (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl)
      simp [hd₁, hd₂, hnlcm]
  · have hnlcm : ¬ (Nat.lcm d₁ d₂ ∣ n * (n + 2)) :=
      fun hl => hd₁ (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl)
    simp [hd₁, hnlcm]

/-- **Swapped Mertens–Selberg Bilinear Progression Identity**:
For any `z`-sieve survivor set `S` (`2 ≤ n ≤ B`, `z < n.minFac`) and any Selberg profile `lam`
supported on `[1, R]`:
`∑_{n ∈ S} ν_n (n - 1) f(n) = ∑_{p > z} (ln p / (p - 1)) ∑_{k ≥ 1} ∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} ∑_{n ∈ S, p^k ∣ n, lcm(d₁, d₂) ∣ n(n + 2)} (n - 1)`. -/
theorem swapped_mertens_selberg_bilinear_identity {z B R : ℕ} (S : Finset ℕ) {lam : ℕ → ℝ}
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac)
    (hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) :
    (∑ n ∈ S, selbergTwinWeight lam n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
      ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
              lam d₁ * lam d₂ *
                ∑ n ∈ S.filter (fun n => p ^ k ∣ n ∧ Nat.lcm d₁ d₂ ∣ n * (n + 2)),
                  ((n : ℝ) - 1) := by
  rw [swapped_mertens_sieve_survivor_identity z B S (selbergTwinWeight lam) hS]
  refine Finset.sum_congr rfl ?_
  intro p _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  have hpoint :
      (∑ n ∈ S.filter (fun n => p ^ k ∣ n), selbergTwinWeight lam n * ((n : ℝ) - 1)) =
        ∑ n ∈ S.filter (fun n => p ^ k ∣ n),
          ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            lam d₁ * lam d₂ *
              (if Nat.lcm d₁ d₂ ∣ n * (n + 2) then ((n : ℝ) - 1) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro n hn_filt
    have hn1 : 1 ≤ n := by linarith [(hS n (Finset.mem_filter.mp hn_filt).1).1]
    rw [(selbergTwinWeight_bilinear_lcm_expansion hsupp hn1).2, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d₁ _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d₂ _
    split_ifs <;> ring
  rw [hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d₁ _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d₂ _
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_filter]

/-!
## 3. `weightMinusTwo` (`1 / (p - 2)`) Chain-Multiplicative Operator & Selberg Bilinear Main-Term Bridge
-/

/-- The `(p - 2)` twin-prime reciprocal weight from `ChainMultiplicativeConsolidated.lean`:
`weightMinusTwo 2 = 0` and `weightMinusTwo p = 1 / (p - 2)` for `p ≠ 2`. -/
def weightMinusTwo (p : ℕ) : ℝ :=
  if p = 2 then 0 else 1 / ((p : ℝ) - 2)

/-- Twin-rail logarithmic density operator `f_{-2}(n) = ∑_{p ∣ n} v_p(n) · ln p · weightMinusTwo p`. -/
def shtukaDensityMinusTwo (n : ℕ) : ℝ :=
  n.factorization.sum (fun p e => (e : ℝ) * Real.log (p : ℝ) * weightMinusTwo p)

/-- Chain-multiplicative twin operator `D_{-2}(n) = n · f_{-2}(n)` corresponding to
`primeOrdinalOperatorMinusTwo` in `ChainMultiplicativeConsolidated.lean`. -/
def primeOrdinalOperatorMinusTwo (n : ℕ) : ℝ :=
  (n : ℝ) * shtukaDensityMinusTwo n

/-- Complete additivity of `shtukaDensityMinusTwo`, arithmetic Leibniz / chain-multiplicative law
for `primeOrdinalOperatorMinusTwo`, and exact local bridge to `primeWeight p = ln p / (p - 1)`
and the CRT twin-martingale survival multiplier `p / (p - 2)` across all odd primes `p ≥ 3`. -/
theorem weightMinusTwo_chainMultiplicative_and_primeWeight_bridge :
    (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 →
      shtukaDensityMinusTwo (m * n) = shtukaDensityMinusTwo m + shtukaDensityMinusTwo n ∧
      primeOrdinalOperatorMinusTwo (m * n) =
        (m : ℝ) * primeOrdinalOperatorMinusTwo n + (n : ℝ) * primeOrdinalOperatorMinusTwo m) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
      0 < weightMinusTwo p ∧
      Real.log (p : ℝ) * weightMinusTwo p - primeWeight p =
        Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ∧
      1 + 2 * weightMinusTwo p = (p : ℝ) / ((p : ℝ) - 2)) := by
  refine ⟨?_, ?_⟩
  · intro m n hm hn
    have hadd :
        shtukaDensityMinusTwo (m * n) = shtukaDensityMinusTwo m + shtukaDensityMinusTwo n := by
      unfold shtukaDensityMinusTwo
      rw [Nat.factorization_mul hm hn]
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
    refine ⟨hadd, ?_⟩
    unfold primeOrdinalOperatorMinusTwo
    rw [hadd, Nat.cast_mul]
    ring
  · intro p hp hp2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    unfold weightMinusTwo primeWeight
    rw [if_neg hp2]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
    refine ⟨div_pos one_pos (by linarith), ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring

/-- Modular twin-divisor residue set `{r ∈ Fin d | d ∣ r(r + 2)}` and its cardinality `twinOmega d`
(`ω_2(d)` in Selberg's twin-prime sieve). -/
def twinDivisorResidues (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun r : Fin d => d ∣ r.1 * (r.1 + 2))

def twinOmega (d : ℕ) : ℕ :=
  (twinDivisorResidues d).card

/-- `d ∣ m * (m + 2)` depends only on `m mod d`. -/
lemma twin_dvd_iff_mod {d : ℕ} (_hd : 0 < d) (m : ℕ) :
    d ∣ m * (m + 2) ↔ d ∣ (m % d) * ((m % d) + 2) := by
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]

/-- Exact values of `twinOmega` at `1`, `2`, and every odd prime `p ≥ 3`, establishing the local
Selberg identity `twinOmega p / (p - twinOmega p) = 2 * weightMinusTwo p`. -/
theorem twinOmega_prime_values_and_weightMinusTwo :
    twinOmega 1 = 1 ∧
    twinOmega 2 = 1 ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
      twinOmega p = 2 ∧
      ((twinOmega p : ℝ) / ((p : ℝ) - (twinOmega p : ℝ))) = 2 * weightMinusTwo p) := by
  have h1 : twinOmega 1 = 1 := by
    have heq : twinDivisorResidues 1 = {⟨0, by omega⟩} := by
      ext r
      rcases r with ⟨rv, hrv⟩
      interval_cases rv
      simp [twinDivisorResidues]
    unfold twinOmega
    rw [heq, Finset.card_singleton]
  have h2 : twinOmega 2 = 1 := by
    have heq : twinDivisorResidues 2 = {⟨0, by omega⟩} := by
      ext r
      rcases r with ⟨rv, hrv⟩
      interval_cases rv <;> simp [twinDivisorResidues]
    unfold twinOmega
    rw [heq, Finset.card_singleton]
  refine ⟨h1, h2, ?_⟩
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
  have heq : twinDivisorResidues p = ({r0, r2} : Finset (Fin p)) := by
    ext r
    simp only [twinDivisorResidues, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [hp.dvd_mul]
    have hr_lt : r.1 < p := r.2
    have h0_iff : p ∣ r.1 ↔ r = r0 := by
      constructor
      · intro hd
        rcases eq_or_ne r.1 0 with h0 | hne0
        · exact Fin.ext h0
        · exfalso
          exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hd) hr_lt
      · rintro rfl
        simp [r0]
    have h2_iff : p ∣ (r.1 + 2) ↔ r = r2 := by
      constructor
      · rintro ⟨c, hc⟩
        rcases c with _ | _ | c'
        · omega
        · apply Fin.ext
          dsimp [r2]
          omega
        · exfalso
          have h2p : p * 2 ≤ r.1 + 2 := by
            rw [hc]
            exact Nat.mul_le_mul_left p (by omega)
          omega
      · rintro rfl
        dsimp [r2]
        exact ⟨1, by omega⟩
    rw [h0_iff, h2_iff]
  have hcard : twinOmega p = 2 := by
    unfold twinOmega
    rw [heq, Finset.card_pair hr_ne]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  unfold weightMinusTwo
  rw [if_neg hp2]
  push_cast
  ring

/-- **CRT Multiplicativity of `twinOmega`**: for coprime positive moduli `a, b`,
`twinOmega (a * b) = twinOmega a * twinOmega b`. -/
theorem twinOmega_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    twinOmega (a * b) = twinOmega a * twinOmega b := by
  let φ : Fin (a * b) → Fin a × Fin b :=
    fun r => (⟨r.1 % a, Nat.mod_lt _ ha⟩, ⟨r.1 % b, Nat.mod_lt _ hb⟩)
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hφ
    have hma : r₁.1 % a = r₂.1 % a := congrArg (fun x => x.1.1) hφ
    have hmb : r₁.1 % b = r₂.1 % b := congrArg (fun x => x.2.1) hφ
    rcases le_or_gt r₁.1 r₂.1 with hle | hgt
    · have hda : a ∣ (r₂.1 - r₁.1) := (Nat.modEq_iff_dvd' hle).mp hma
      have hdb : b ∣ (r₂.1 - r₁.1) := (Nat.modEq_iff_dvd' hle).mp hmb
      have hdab : a * b ∣ (r₂.1 - r₁.1) := hcop.mul_dvd_of_dvd_of_dvd hda hdb
      rcases eq_or_ne (r₂.1 - r₁.1) 0 with h0 | hne0
      · exact Fin.ext (by omega)
      · exfalso
        have hge : a * b ≤ r₂.1 - r₁.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdab
        have hlt2 : r₂.1 < a * b := r₂.2
        omega
    · have hda : a ∣ (r₁.1 - r₂.1) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hma.symm
      have hdb : b ∣ (r₁.1 - r₂.1) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmb.symm
      have hdab : a * b ∣ (r₁.1 - r₂.1) := hcop.mul_dvd_of_dvd_of_dvd hda hdb
      have hge : a * b ≤ r₁.1 - r₂.1 := Nat.le_of_dvd (by omega) hdab
      have hlt1 : r₁.1 < a * b := r₁.2
      omega
  have hcard_eq : Fintype.card (Fin (a * b)) = Fintype.card (Fin a × Fin b) := by
    simp [Fintype.card_prod]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let e : Fin (a * b) ≃ Fin a × Fin b := Equiv.ofBijective φ hφ_bij
  unfold twinOmega
  rw [← Finset.card_product, ← Finset.card_map e.toEmbedding]
  congr 1
  ext ⟨ra, rb⟩
  simp only [Finset.mem_map, Finset.mem_product, twinDivisorResidues, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨r, hdvd, heq⟩
    have hra : r.1 % a = ra.1 := congrArg (fun x => x.1.1) heq
    have hrb : r.1 % b = rb.1 := congrArg (fun x => x.2.1) heq
    have hda : a ∣ r.1 * (r.1 + 2) := dvd_trans (dvd_mul_right a b) hdvd
    have hdb : b ∣ r.1 * (r.1 + 2) := dvd_trans (dvd_mul_left b a) hdvd
    rw [twin_dvd_iff_mod ha, hra] at hda
    rw [twin_dvd_iff_mod hb, hrb] at hdb
    exact ⟨hda, hdb⟩
  · rintro ⟨hda, hdb⟩
    refine ⟨e.symm (ra, rb), ?_, e.apply_symm_apply (ra, rb)⟩
    have heq : e (e.symm (ra, rb)) = (ra, rb) := e.apply_symm_apply (ra, rb)
    have hra : (e.symm (ra, rb)).1 % a = ra.1 := congrArg (fun x => x.1.1) heq
    have hrb : (e.symm (ra, rb)).1 % b = rb.1 := congrArg (fun x => x.2.1) heq
    apply hcop.mul_dvd_of_dvd_of_dvd
    · rw [twin_dvd_iff_mod ha, hra]
      exact hda
    · rw [twin_dvd_iff_mod hb, hrb]
      exact hdb

/-- Over any single period `[X, X + d)` of length `d ≥ 1`, the number of integers `n` with
`d ∣ n(n + 2)` is identically `twinOmega d`. -/
lemma card_Ico_singlePeriod_twinDivisor {d : ℕ} (hd : 0 < d) (X : ℕ) :
    ((Finset.Ico X (X + d)).filter (fun n => d ∣ n * (n + 2))).card = twinOmega d := by
  let α : Fin d → Fin d := fun k => ⟨(X + k.1) % d, Nat.mod_lt _ hd⟩
  have hα_inj : Function.Injective α := by
    intro k₁ k₂ h
    have hm : (X + k₁.1) % d = (X + k₂.1) % d := congrArg Fin.val h
    haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    have hz : ((X + k₁.1 : ℕ) : ZMod d) = ((X + k₂.1 : ℕ) : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff' _ _ d).mpr hm
    push_cast at hz
    have hk : (k₁.1 : ZMod d) = (k₂.1 : ZMod d) := add_left_cancel hz
    have hkm : k₁.1 % d = k₂.1 % d := (ZMod.natCast_eq_natCast_iff' _ _ d).mp hk
    rw [Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hkm
    exact Fin.ext hkm
  let eα : Fin d ≃ Fin d := Equiv.ofBijective α
    ((Fintype.bijective_iff_injective_and_card α).mpr ⟨hα_inj, rfl⟩)
  have hico_card :
      ((Finset.Ico X (X + d)).filter (fun n => d ∣ n * (n + 2))).card =
        (Finset.univ.filter (fun k : Fin d => d ∣ (X + k.1) * ((X + k.1) + 2))).card := by
    let emb : Fin d ↪ ℕ := ⟨fun k => X + k.1, fun k₁ k₂ h => Fin.ext (Nat.add_left_cancel h)⟩
    rw [← Finset.card_map emb]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hX, hXd⟩, hdvd⟩
      exact ⟨⟨n - X, by omega⟩, by simpa [Nat.add_sub_of_le hX] using hdvd, Nat.add_sub_of_le hX⟩
    · rintro ⟨k, hdvd, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hdvd⟩
  rw [hico_card]
  unfold twinOmega twinDivisorResidues
  rw [← Finset.card_map eα.toEmbedding]
  congr 1
  ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨k, hdvd, rfl⟩
    dsimp [eα, α]
    exact (twin_dvd_iff_mod hd (X + k.1)).mp hdvd
  · intro hr
    refine ⟨eα.symm r, ?_, eα.apply_symm_apply r⟩
    have heq : eα (eα.symm r) = r := eα.apply_symm_apply r
    have hval : (X + (eα.symm r).1) % d = r.1 := congrArg Fin.val heq
    rw [twin_dvd_iff_mod hd (X + (eα.symm r).1), hval]
    exact hr

/-- Over `q` full periods `[X, X + q * d)` (`d ≥ 1`), `# {n ∈ Ico X (X + q d) | d ∣ n(n + 2)} = q * twinOmega d`. -/
lemma card_Ico_mulPeriod_twinDivisor {d : ℕ} (hd : 0 < d) (X q : ℕ) :
    ((Finset.Ico X (X + q * d)).filter (fun n => d ∣ n * (n + 2))).card = q * twinOmega d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : X + (q + 1) * d = (X + q * d) + d := by ring
    rw [hsplit]
    have hunion :
        Finset.Ico X ((X + q * d) + d) =
          Finset.Ico X (X + q * d) ∪ Finset.Ico (X + q * d) ((X + q * d) + d) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj :
        Disjoint
          ((Finset.Ico X (X + q * d)).filter (fun n => d ∣ n * (n + 2)))
          ((Finset.Ico (X + q * d) ((X + q * d) + d)).filter (fun n => d ∣ n * (n + 2))) := by
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := Finset.mem_Ico.mp hn1
      have h2 := Finset.mem_Ico.mp hn2
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_Ico_singlePeriod_twinDivisor hd (X + q * d)]
    ring

/-- **Exact Full-Period Bilinear Progression Main Term of Selberg Squared Weights**:
Over any interval `Ico X (X + M * Q)` (`1 ≤ X`, `1 ≤ M`, `1 ≤ Q`) where every pair
`1 ≤ d₁, d₂ ≤ R` has `lcm(d₁, d₂) ∣ Q` (e.g. `Q = lcm(1, …, R)`), for any `lam` supported on
`[1, R]`:
`(1 / (M Q)) ∑_{n ∈ Ico X (X + M Q)} selbergTwinWeight lam n = ∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} (ω_2(lcm(d₁, d₂)) / lcm(d₁, d₂))`. -/
theorem selbergTwinWeight_fullPeriod_mainTerm {X M Q R : ℕ}
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hQ : 1 ≤ Q) {lam : ℕ → ℝ}
    (hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0)
    (hdivQ : ∀ d₁ ∈ Finset.Icc 1 R, ∀ d₂ ∈ Finset.Icc 1 R, Nat.lcm d₁ d₂ ∣ Q) :
    (∑ n ∈ Finset.Ico X (X + M * Q), selbergTwinWeight lam n) / ((M * Q : ℕ) : ℝ) =
      ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        lam d₁ * lam d₂ *
          ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
  have hpoint :
      (∑ n ∈ Finset.Ico X (X + M * Q), selbergTwinWeight lam n) =
        ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ *
            (((Finset.Ico X (X + M * Q)).filter
              (fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2))).card : ℝ) := by
    have hexp : ∀ n ∈ Finset.Ico X (X + M * Q),
        selbergTwinWeight lam n =
          ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            lam d₁ * lam d₂ * (if Nat.lcm d₁ d₂ ∣ n * (n + 2) then (1 : ℝ) else 0) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn).1
      exact (selbergTwinWeight_bilinear_lcm_expansion hsupp hn1).2
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₂ _
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hpoint, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d₁ hd₁
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d₂ hd₂
  rcases hdivQ d₁ hd₁ d₂ hd₂ with ⟨c, hQc⟩
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
    Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
  have hMQ : M * Q = (M * c) * Nat.lcm d₁ d₂ := by
    rw [hQc]
    ring
  have hcard :
      ((Finset.Ico X (X + M * Q)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2))).card =
        (M * c) * twinOmega (Nat.lcm d₁ d₂) := by
    rw [hMQ]
    exact card_Ico_mulPeriod_twinDivisor hlcm_pos X (M * c)
  rw [hcard]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (c : ℝ) ≠ 0 := by
    intro hc0
    have hc_eq0 : c = 0 := Nat.cast_eq_zero.mp hc0
    rw [hc_eq0, mul_zero] at hQc
    omega
  have hl_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlcm_pos)
  rw [hMQ]
  push_cast
  field_simp

/-- Multiplicative Selberg diagonal factor `g_Sel(m) = ∏_{p ∈ m.primeFactors} (if p = 2 then 1 else 2 · weightMinusTwo p)`
governing the twin-prime Selberg quadratic form. -/
def selbergTwinFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, if p = 2 then 1 else 2 * weightMinusTwo p

/-- The Selberg twin denominator sum `G_Sel(R) = ∑_{1 ≤ m ≤ R, Squarefree m} selbergTwinFactor m`. -/
def selbergTwinSumG (R : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 R).filter Squarefree, selbergTwinFactor m

/-- **Optimal Selberg Twin-Sieve Möbius Weights** `λ_d^⋆` on `[1, R]`:
`λ_d^⋆ = (μ(d) · d / (ω_2(d) · G_Sel(R))) · ∑_{1 ≤ m ≤ R, Squarefree m, d ∣ m} selbergTwinFactor m`. -/
def selbergOptimalLambda (R d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ R ∧ Squarefree d then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((d : ℝ) / (twinOmega d : ℝ)) *
      (∑ m ∈ ((Finset.Icc 1 R).filter Squarefree).filter (fun m => d ∣ m),
        selbergTwinFactor m) /
      selbergTwinSumG R
  else
    0

lemma selbergTwinFactor_pos (m : ℕ) : 0 < selbergTwinFactor m := by
  unfold selbergTwinFactor
  refine Finset.prod_pos ?_
  intro p hp
  have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  split_ifs with h2
  · exact one_pos
  · have hw := (weightMinusTwo_chainMultiplicative_and_primeWeight_bridge.2 hprime h2).1
    linarith

lemma selbergTwinFactor_mul_of_coprime {a b : ℕ} (_ha : a ≠ 0) (_hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    selbergTwinFactor (a * b) = selbergTwinFactor a * selbergTwinFactor b := by
  unfold selbergTwinFactor
  rw [hcop.primeFactors_mul]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hpa).1
    have hda : p ∣ a := (Nat.mem_primeFactors.mp hpa).2.1
    have hdb : p ∣ b := (Nat.mem_primeFactors.mp hpb).2.1
    have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  exact Finset.prod_union hdisj

lemma twinOmega_pos_of_squarefree {d : ℕ} (hd : Squarefree d) : 0 < twinOmega d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hd.ne_zero
  | one => rw [twinOmega_prime_values_and_weightMinusTwo.1]; omega
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne1
      have hk2 : 2 ≤ k := by omega
      have hpp : p * p ∣ p ^ k := by
        calc p * p = p ^ 2 := by ring
          _ ∣ p ^ k := Nat.pow_dvd_pow p hk2
      exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) hpp
    subst hk1
    rw [pow_one]
    by_cases hp2 : p = 2
    · subst hp2; rw [twinOmega_prime_values_and_weightMinusTwo.2.1]; omega
    · rw [(twinOmega_prime_values_and_weightMinusTwo.2.2 hp hp2).1]; omega
  | coprime a b ha hb hcop iha ihb =>
    rcases Nat.squarefree_mul_iff.mp hd with ⟨_, hsqa, hsqb⟩
    rw [twinOmega_mul_of_coprime (zero_lt_one.trans ha) (zero_lt_one.trans hb) hcop]
    exact Nat.mul_pos (iha hsqa) (ihb hsqb)

/-- Möbius-divisor identity `∑_{m ∣ d} (1 / selbergTwinFactor m) = d / twinOmega d` for every
squarefree integer `d ≥ 1`. -/
lemma sum_divisors_inv_selbergTwinFactor_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (∑ m ∈ d.divisors, (1 / selbergTwinFactor m)) = (d : ℝ) / (twinOmega d : ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hd.ne_zero
  | one =>
    have h1 : selbergTwinFactor 1 = 1 := by simp [selbergTwinFactor]
    simp [h1, twinOmega_prime_values_and_weightMinusTwo.1]
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne1
      have hpp : p * p ∣ p ^ k := by
        calc p * p = p ^ 2 := by ring
          _ ∣ p ^ k := Nat.pow_dvd_pow p (by omega : 2 ≤ k)
      exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) hpp
    subst hk1
    rw [pow_one, hp.divisors, Finset.sum_pair hp.one_lt.ne]
    have hf1 : selbergTwinFactor 1 = 1 := by simp [selbergTwinFactor]
    have hfp : selbergTwinFactor p = (if p = 2 then 1 else 2 * weightMinusTwo p) := by
      unfold selbergTwinFactor
      rw [hp.primeFactors, Finset.prod_singleton]
    rw [hf1, hfp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [twinOmega_prime_values_and_weightMinusTwo.2.1]
      norm_num
    · rcases twinOmega_prime_values_and_weightMinusTwo.2.2 hp hp2 with ⟨hom, hrel⟩
      rw [if_neg hp2, ← hrel, hom]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp.two_le
        exact_mod_cast (by omega : 3 ≤ p)
      push_cast
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := zero_lt_one.trans ha
    have hb0 : 0 < b := zero_lt_one.trans hb
    rcases Nat.squarefree_mul_iff.mp hd with ⟨_, hsqa, hsqb⟩
    rw [twinOmega_mul_of_coprime ha0 hb0 hcop, Nat.cast_mul, Nat.cast_mul,
      ← div_mul_div_comm, ← iha hsqa, ← ihb hsqb, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hxa, hxb⟩
      exact Nat.mem_divisors.mpr
        ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hxa) (Nat.dvd_of_mem_divisors hxb),
          Nat.mul_ne_zero (Nat.ne_of_gt ha0) (Nat.ne_of_gt hb0)⟩
    · intro x₁ hx₁ x₂ hx₂ hmul
      dsimp at hmul
      rcases Finset.mem_product.mp hx₁ with ⟨hx1a, hx1b⟩
      rcases Finset.mem_product.mp hx₂ with ⟨hx2a, hx2b⟩
      have hc1 : Nat.Coprime x₁.1 x₂.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1a)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx2b)
      have hc2 : Nat.Coprime x₂.1 x₁.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx2a)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx1b)
      have hd12 : x₁.1 ∣ x₂.1 := by
        have hd_prod : x₁.1 ∣ x₂.1 * x₂.2 := ⟨x₁.2, hmul.symm⟩
        exact hc1.dvd_of_dvd_mul_right hd_prod
      have hd21 : x₂.1 ∣ x₁.1 := by
        have hd_prod : x₂.1 ∣ x₁.1 * x₁.2 := ⟨x₂.2, hmul⟩
        exact hc2.dvd_of_dvd_mul_right hd_prod
      have heq1 : x₁.1 = x₂.1 := Nat.dvd_antisymm hd12 hd21
      have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx1a
      have heq2 : x₁.2 = x₂.2 :=
        Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← heq1] at hmul; exact hmul)
      exact Prod.ext heq1 heq2
    · intro m hm
      have hm_dvd : m ∣ a * b := Nat.dvd_of_mem_divisors hm
      refine ⟨(Nat.gcd m a, Nat.gcd m b), ?_, ?_⟩
      · refine Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m a, Nat.ne_of_gt ha0⟩,
           Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m b, Nat.ne_of_gt hb0⟩⟩
      · dsimp
        rw [← hcop.gcd_mul m, Nat.gcd_eq_left hm_dvd]
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hxa, hxb⟩
      have hcop_x : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hxa)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hxb)
      rw [selbergTwinFactor_mul_of_coprime (Nat.ne_of_gt (Nat.pos_of_mem_divisors hxa))
        (Nat.ne_of_gt (Nat.pos_of_mem_divisors hxb)) hcop_x]
      ring

/-- For squarefree positive integers `d₁, d₂`, `twinOmega d₁ * twinOmega d₂ = twinOmega (gcd d₁ d₂) * twinOmega (lcm d₁ d₂)`. -/
lemma twinOmega_mul_eq_gcd_mul_lcm_of_squarefree {d₁ d₂ : ℕ}
    (hsq₁ : Squarefree d₁) (hsq₂ : Squarefree d₂) :
    twinOmega d₁ * twinOmega d₂ = twinOmega (Nat.gcd d₁ d₂) * twinOmega (Nat.lcm d₁ d₂) := by
  have hprod_pf : ∀ {n : ℕ}, Squarefree n → twinOmega n = ∏ p ∈ n.primeFactors, twinOmega p := by
    intro n hsq
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hsq.ne_zero
    | one => simp [twinOmega_prime_values_and_weightMinusTwo.1]
    | prime_pow p k hp hk =>
      have hk1 : k = 1 := by
        by_contra hne1
        have hpp : p * p ∣ p ^ k := by
          calc p * p = p ^ 2 := by ring
            _ ∣ p ^ k := Nat.pow_dvd_pow p (by omega : 2 ≤ k)
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hpp
      subst hk1
      rw [pow_one, hp.primeFactors, Finset.prod_singleton]
    | coprime a b ha hb hcop iha ihb =>
      rcases Nat.squarefree_mul_iff.mp hsq with ⟨_, hsqa, hsqb⟩
      have hdisj : Disjoint a.primeFactors b.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hpa).1
        have hg : p ∣ Nat.gcd a b :=
          Nat.dvd_gcd (Nat.mem_primeFactors.mp hpa).2.1 (Nat.mem_primeFactors.mp hpb).2.1
        rw [hcop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      rw [twinOmega_mul_of_coprime (zero_lt_one.trans ha) (zero_lt_one.trans hb) hcop,
        hcop.primeFactors_mul, Finset.prod_union hdisj, iha hsqa, ihb hsqb]
  have hd1_ne : d₁ ≠ 0 := hsq₁.ne_zero
  have hd2_ne : d₂ ≠ 0 := hsq₂.ne_zero
  have hsq_gcd : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
  have hsq_lcm : Squarefree (Nat.lcm d₁ d₂) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hd_prod : p * p ∣ d₁ * d₂ := dvd_trans hpp (Nat.lcm_dvd_mul d₁ d₂)
    haveI : Fact p.Prime := ⟨hp⟩
    have hv : 2 ≤ padicValNat p (d₁ * d₂) := by
      have hp2 : p ^ 2 ∣ d₁ * d₂ := by simpa [sq] using hd_prod
      exact (padicValNat_dvd_iff_le (Nat.mul_ne_zero hd1_ne hd2_ne)).mp hp2
    rw [padicValNat.mul hd1_ne hd2_ne] at hv
    have hv1 : padicValNat p d₁ ≤ 1 := by
      by_contra hgt1
      have hp2 : p * p ∣ d₁ := by
        have : p ^ 2 ∣ d₁ := (padicValNat_dvd_iff_le hd1_ne).mpr (by omega)
        simpa [sq] using this
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq₁ p hp) hp2
    have hv2 : padicValNat p d₂ ≤ 1 := by
      by_contra hgt1
      have hp2 : p * p ∣ d₂ := by
        have : p ^ 2 ∣ d₂ := (padicValNat_dvd_iff_le hd2_ne).mpr (by omega)
        simpa [sq] using this
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq₂ p hp) hp2
    have hpd1 : p ∣ d₁ := by
      simpa using (padicValNat_dvd_iff_le hd1_ne (n := 1)).mpr (by omega)
    have hpd2 : p ∣ d₂ := by
      simpa using (padicValNat_dvd_iff_le hd2_ne (n := 1)).mpr (by omega)
    have hpg : p ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd hpd1 hpd2
    have hp3_dvd : p ^ 3 ∣ d₁ * d₂ := by
      rcases hpg with ⟨g', hg'⟩
      rcases hpp with ⟨l', hl'⟩
      have hmul := (Nat.gcd_mul_lcm d₁ d₂).symm
      rw [hg', hl'] at hmul
      refine ⟨g' * l', ?_⟩
      calc d₁ * d₂ = p * g' * (p * p * l') := hmul
        _ = p ^ 3 * (g' * l') := by ring
    have hv3 : 3 ≤ padicValNat p (d₁ * d₂) :=
      (padicValNat_dvd_iff_le (Nat.mul_ne_zero hd1_ne hd2_ne)).mp hp3_dvd
    rw [padicValNat.mul hd1_ne hd2_ne] at hv3
    omega
  have hpf_inter : (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff, hd1_ne, hd2_ne,
      Nat.gcd_ne_zero_left hd1_ne, Ne, not_false_eq_true, and_true]
    tauto
  have hpf_union : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
    ext p
    have hlcm_ne : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero hd1_ne hd2_ne
    simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm_ne, hd1_ne, hd2_ne, Ne,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      rcases hp.dvd_mul.mp (dvd_trans hdvd (Nat.lcm_dvd_mul d₁ d₂)) with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left d₁ d₂)⟩
      · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right d₁ d₂)⟩
  rw [hprod_pf hsq₁, hprod_pf hsq₂, hprod_pf hsq_gcd, hprod_pf hsq_lcm, hpf_inter, hpf_union,
    mul_comm (∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, twinOmega p), Finset.prod_union_inter]

/-- Classical Möbius divisor-sum cancellation `∑_{d ∈ n.divisors} μ(d) = (if n = 1 then 1 else 0)`
for every `n > 0`. -/
lemma sum_divisors_moebius_real {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if n = 1 then 1 else 0 := by
  have hid : ∀ m > 0,
      (∑ i ∈ m.divisors, (if i = 1 then (1 : ℝ) else 0)) = (1 : ℝ) := by
    intro m hm
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hm)
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd h1 hnot
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)).mp hid n hn
  have hbij :
      (∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (1 : ℝ)) =
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
    · intro x₁ hx₁ x₂ hx₂ hf
      dsimp at hf
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
      have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx₁)
      have hs : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [h1, ← h2, hf])
      exact Prod.ext hf hs
    · intro d hd
      rcases Nat.dvd_of_mem_divisors hd with ⟨q, hnq⟩
      exact ⟨(d, q), Nat.mem_divisorsAntidiagonal.mpr ⟨hnq.symm, Nat.ne_of_gt hn⟩, rfl⟩
    · intro x _
      ring
  rw [← hbij, hinv]

/-- **Selberg's Exact Finite Twin-Sieve Diagonalization & Global Minimum via `weightMinusTwo`**:
For every sieve support `R ≥ 1`:
1. `0 < selbergTwinSumG R` and `selbergOptimalLambda R 1 = 1`;
2. **Exact Diagonalization**: For any `lam : ℕ → ℝ` supported on squarefree `1 ≤ d ≤ R`,
   `∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} (ω_2(lcm(d₁, d₂)) / lcm(d₁, d₂))`
   `= ∑_{1 ≤ m ≤ R, Squarefree m} (1 / selbergTwinFactor m) * (∑_{1 ≤ d ≤ R, m ∣ d} λ_d (ω_2(d) / d))^2`;
3. **Global Minimum via `weightMinusTwo`**: At `lam = selbergOptimalLambda R`, the quadratic form
   evaluates identically to `(selbergTwinSumG R)⁻¹`, and for every `lam` supported on squarefree
   `1 ≤ d ≤ R` with `lam 1 = 1`, `(selbergTwinSumG R)⁻¹ ≤ ∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} (ω_2(lcm(d₁, d₂)) / lcm(d₁, d₂))`. -/
theorem selberg_bilinear_mainTerm_diagonalization_and_optimum {R : ℕ} (hR : 1 ≤ R) :
    0 < selbergTwinSumG R ∧
    selbergOptimalLambda R 1 = 1 ∧
    (∀ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
      (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      ∑ m ∈ (Finset.Icc 1 R).filter Squarefree,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2) ∧
    (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
      selbergOptimalLambda R d₁ * selbergOptimalLambda R d₂ *
        ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      1 / selbergTwinSumG R ∧
    (∀ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
      lam 1 = 1 →
      1 / selbergTwinSumG R ≤
        ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by
  let SF := (Finset.Icc 1 R).filter Squarefree
  have h1_mem_SF : 1 ∈ SF :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩
  have hG_pos : 0 < selbergTwinSumG R :=
    Finset.sum_pos (fun m _ => selbergTwinFactor_pos m) ⟨1, h1_mem_SF⟩
  have hG_ne : selbergTwinSumG R ≠ 0 := ne_of_gt hG_pos
  have hopt_supp : ∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → selbergOptimalLambda R d = 0 := by
    intro d hd
    unfold selbergOptimalLambda
    have hnot : ¬ (1 ≤ d ∧ d ≤ R ∧ Squarefree d) := by
      rintro ⟨hd1, hdR, hsq⟩
      rcases hd with rfl | hgt | hnsq
      · omega
      · omega
      · exact hnsq hsq
    simp [hnot]
  have hopt1 : selbergOptimalLambda R 1 = 1 := by
    unfold selbergOptimalLambda
    rw [if_pos ⟨le_rfl, hR, squarefree_one⟩, ArithmeticFunction.moebius_apply_one,
      twinOmega_prime_values_and_weightMinusTwo.1]
    have hfilt1 :
        ((Finset.Icc 1 R).filter Squarefree).filter (fun m => 1 ∣ m) =
          (Finset.Icc 1 R).filter Squarefree :=
      Finset.filter_true_of_mem (fun _ _ => one_dvd _)
    rw [hfilt1]
    have hG_ne' : (∑ m ∈ (Finset.Icc 1 R).filter Squarefree, selbergTwinFactor m) ≠ 0 := hG_ne
    unfold selbergTwinSumG
    push_cast
    field_simp
  have hxi_restrict : ∀ (lam : ℕ → ℝ),
      (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
      ∀ m : ℕ,
        (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
          lam d * ((twinOmega d : ℝ) / (d : ℝ))) =
        ∑ d ∈ SF.filter (fun d => m ∣ d),
          lam d * ((twinOmega d : ℝ) / (d : ℝ)) := by
    intro lam hsupp m
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdSF, hmd⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdSF).1, hmd⟩
    · intro d hd hnot
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hmd⟩
      have hnsq : ¬ Squarefree d := fun hsq =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdIcc, hsq⟩, hmd⟩)
      rw [hsupp d (Or.inr (Or.inr hnsq)), zero_mul]
  have hdiag : ∀ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
      (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      ∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2 := by
    intro lam hsupp
    have hinner_sf : ∀ d₁ : ℕ,
        (∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        ∑ d₂ ∈ SF,
          lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      intro d₁
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro d₂ hd₂ hnot₂
      have hnsq₂ : ¬ Squarefree d₂ := fun hsq => hnot₂ (Finset.mem_filter.mpr ⟨hd₂, hsq⟩)
      rw [hsupp d₂ (Or.inr (Or.inr hnsq₂))]
      ring
    have houter_sf :
        (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        ∑ d₁ ∈ SF, ∑ d₂ ∈ SF,
          lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [Finset.sum_congr rfl (fun d₁ _ => hinner_sf d₁)]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro d₁ hd₁ hnot₁
      have hnsq₁ : ¬ Squarefree d₁ := fun hsq => hnot₁ (Finset.mem_filter.mpr ⟨hd₁, hsq⟩)
      rw [hsupp d₁ (Or.inr (Or.inr hnsq₁))]
      simp
    rw [houter_sf]
    have hterm : ∀ d₁ ∈ SF, ∀ d₂ ∈ SF,
        lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
          ∑ m ∈ SF,
            (if m ∣ d₁ ∧ m ∣ d₂ then
              (1 / selbergTwinFactor m) *
                (lam d₁ * ((twinOmega d₁ : ℝ) / (d₁ : ℝ))) *
                (lam d₂ * ((twinOmega d₂ : ℝ) / (d₂ : ℝ)))
            else 0) := by
      intro d₁ hd₁ d₂ hd₂
      rcases Finset.mem_filter.mp hd₁ with ⟨hd1_icc, hsq₁⟩
      rcases Finset.mem_filter.mp hd₂ with ⟨hd2_icc, hsq₂⟩
      have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd1_icc).1
      have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp hd2_icc).1
      have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
      have hl_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd1_pos hd2_pos
      have hsq_gcd : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
      have hom_g_pos : 0 < twinOmega (Nat.gcd d₁ d₂) := twinOmega_pos_of_squarefree hsq_gcd
      have hprod_d : (d₁ : ℝ) * (d₂ : ℝ) = (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) := by
        exact_mod_cast (Nat.gcd_mul_lcm d₁ d₂).symm
      have hprod_om :
          (twinOmega d₁ : ℝ) * (twinOmega d₂ : ℝ) =
            (twinOmega (Nat.gcd d₁ d₂) : ℝ) * (twinOmega (Nat.lcm d₁ d₂) : ℝ) := by
        exact_mod_cast twinOmega_mul_eq_gcd_mul_lcm_of_squarefree hsq₁ hsq₂
      have hratio :
          ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
            ((twinOmega d₁ : ℝ) / (d₁ : ℝ)) * ((twinOmega d₂ : ℝ) / (d₂ : ℝ)) *
              ((Nat.gcd d₁ d₂ : ℝ) / (twinOmega (Nat.gcd d₁ d₂) : ℝ)) := by
        have hd1_r : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd1_pos)
        have hd2_r : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd2_pos)
        have hg_r : (Nat.gcd d₁ d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
        have hl_r : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl_pos)
        have hom_r : (twinOmega (Nat.gcd d₁ d₂) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hom_g_pos)
        have hrw :
            ((twinOmega d₁ : ℝ) / (d₁ : ℝ)) * ((twinOmega d₂ : ℝ) / (d₂ : ℝ)) *
              ((Nat.gcd d₁ d₂ : ℝ) / (twinOmega (Nat.gcd d₁ d₂) : ℝ)) =
            (((twinOmega d₁ : ℝ) * (twinOmega d₂ : ℝ)) * (Nat.gcd d₁ d₂ : ℝ)) /
              (((d₁ : ℝ) * (d₂ : ℝ)) * (twinOmega (Nat.gcd d₁ d₂) : ℝ)) := by
          ring
        rw [hrw, hprod_om, hprod_d]
        field_simp
      rw [hratio, ← sum_divisors_inv_selbergTwinFactor_of_squarefree hsq_gcd]
      have hdiv_eq :
          (Nat.gcd d₁ d₂).divisors = SF.filter (fun m => m ∣ d₁ ∧ m ∣ d₂) := by
        ext m
        simp only [SF, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff,
          Nat.ne_of_gt hg_pos, Ne, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hm1, hm2⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hm1 hd1_pos,
            le_trans (Nat.le_of_dvd hd1_pos hm1) (Finset.mem_Icc.mp hd1_icc).2⟩,
            hsq₁.squarefree_of_dvd hm1⟩, hm1, hm2⟩
        · rintro ⟨_, hm1, hm2⟩
          exact ⟨hm1, hm2⟩
      rw [hdiv_eq, Finset.sum_filter (s := SF), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      split_ifs <;> ring
    calc (∑ d₁ ∈ SF, ∑ d₂ ∈ SF,
            lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)))
        = ∑ d₁ ∈ SF, ∑ d₂ ∈ SF, ∑ m ∈ SF,
            (if m ∣ d₁ ∧ m ∣ d₂ then
              (1 / selbergTwinFactor m) *
                (lam d₁ * ((twinOmega d₁ : ℝ) / (d₁ : ℝ))) *
                (lam d₂ * ((twinOmega d₂ : ℝ) / (d₂ : ℝ)))
            else 0) :=
          Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂))
      _ = ∑ m ∈ SF,
            (1 / selbergTwinFactor m) *
              (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
                lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2 := by
          conv_lhs =>
            arg 2
            ext d₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [hxi_restrict lam hsupp m, Finset.sum_filter (s := SF), sq,
            Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro d₁ _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro d₂ _
          (by_cases h1 : m ∣ d₁ <;> by_cases h2 : m ∣ d₂ <;> simp [h1, h2]); ring
  have hmu_sq : ∀ m : ℕ, Squarefree m → ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 = 1 := by
    intro m hm
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hm.ne_zero
    | one => simp
    | prime_pow p k hp hk =>
      have hk1 : k = 1 := by
        by_contra hne1
        have hpp : p * p ∣ p ^ k := by
          calc p * p = p ^ 2 := by ring
            _ ∣ p ^ k := Nat.pow_dvd_pow p (by omega : 2 ≤ k)
        exact (Nat.squarefree_iff_prime_squarefree.mp hm p hp) hpp
      subst hk1
      rw [pow_one, ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    | coprime a b _ _ hcop iha ihb =>
      rcases Nat.squarefree_mul_iff.mp hm with ⟨_, hsqa, hsqb⟩
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast
      calc (((ArithmeticFunction.moebius a : ℤ) : ℝ) *
              ((ArithmeticFunction.moebius b : ℤ) : ℝ)) ^ 2
          = ((ArithmeticFunction.moebius a : ℤ) : ℝ) ^ 2 *
              ((ArithmeticFunction.moebius b : ℤ) : ℝ) ^ 2 := by ring
        _ = 1 * 1 := by rw [iha hsqa, ihb hsqb]
        _ = 1 := by ring
  have hlin : ∀ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
      (∑ m ∈ SF,
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ)))) = lam 1 := by
    intro lam hsupp
    have h1 :
        (∑ m ∈ SF,
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ)))) =
        ∑ m ∈ SF, ∑ d ∈ SF,
          (if m ∣ d then
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
              (lam d * ((twinOmega d : ℝ) / (d : ℝ)))
          else 0) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [hxi_restrict lam hsupp m, Finset.sum_filter (s := SF), Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d _
      split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    have h2 : ∀ d ∈ SF,
        (∑ m ∈ SF,
          if m ∣ d then
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
              (lam d * ((twinOmega d : ℝ) / (d : ℝ)))
          else 0) =
        if d = 1 then lam 1 else 0 := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_icc, hsq_d⟩
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_icc).1
      have hfactor :
          (∑ m ∈ SF,
            if m ∣ d then
              ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
                (lam d * ((twinOmega d : ℝ) / (d : ℝ)))
            else 0) =
          (lam d * ((twinOmega d : ℝ) / (d : ℝ))) *
            ∑ m ∈ SF.filter (fun m => m ∣ d), ((ArithmeticFunction.moebius m : ℤ) : ℝ) := by
        rw [Finset.sum_filter (s := SF), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro m _
        split_ifs <;> ring
      have hdiv_eq : SF.filter (fun m => m ∣ d) = d.divisors := by
        ext m
        simp only [SF, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors,
          Nat.ne_of_gt hd_pos, Ne, not_false_eq_true, and_true]
        constructor
        · rintro ⟨_, hmd⟩
          exact hmd
        · intro hmd
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hmd hd_pos,
            le_trans (Nat.le_of_dvd hd_pos hmd) (Finset.mem_Icc.mp hd_icc).2⟩,
            hsq_d.squarefree_of_dvd hmd⟩, hmd⟩
      rw [hfactor, hdiv_eq, sum_divisors_moebius_real hd_pos]
      by_cases hd1 : d = 1
      · subst hd1
        simp [twinOmega_prime_values_and_weightMinusTwo.1]
      · simp [hd1]
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single 1]
    · simp
    · intro d _ hne; simp [hne]
    · intro hnot; exact absurd h1_mem_SF hnot
  have hxi_opt : ∀ m ∈ SF,
      (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
        selbergOptimalLambda R d * ((twinOmega d : ℝ) / (d : ℝ))) =
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m / selbergTwinSumG R := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, _⟩
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_icc).1
    rw [hxi_restrict (selbergOptimalLambda R) hopt_supp m]
    have hstep1 :
        (∑ d ∈ SF.filter (fun d => m ∣ d),
          selbergOptimalLambda R d * ((twinOmega d : ℝ) / (d : ℝ))) =
        ∑ d ∈ SF, ∑ k ∈ SF,
          (if m ∣ d ∧ d ∣ k then
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              (selbergTwinFactor k / selbergTwinSumG R)
          else 0) := by
      rw [Finset.sum_filter (s := SF)]
      refine Finset.sum_congr rfl ?_
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_icc, hsq_d⟩
      rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdR⟩
      by_cases hmd : m ∣ d
      · rw [if_pos hmd]
        unfold selbergOptimalLambda
        have hcond : 1 ≤ d ∧ d ≤ R ∧ Squarefree d := ⟨hd1, hdR, hsq_d⟩
        rw [if_pos hcond]
        change ((((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((d : ℝ) / (twinOmega d : ℝ)) *
            (∑ k ∈ SF.filter (fun k => d ∣ k), selbergTwinFactor k) / selbergTwinSumG R) *
          ((twinOmega d : ℝ) / (d : ℝ))) = _
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hom_ne : (twinOmega d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (twinOmega_pos_of_squarefree hsq_d))
        have hcancel :
            ((((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((d : ℝ) / (twinOmega d : ℝ)) *
              (∑ k ∈ SF.filter (fun k => d ∣ k), selbergTwinFactor k) / selbergTwinSumG R) *
              ((twinOmega d : ℝ) / (d : ℝ))) =
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              (∑ k ∈ SF.filter (fun k => d ∣ k), selbergTwinFactor k) / selbergTwinSumG R := by
          field_simp
        rw [hcancel, Finset.sum_filter (s := SF), mul_div_assoc, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hdk : d ∣ k <;> simp [hmd, hdk]
      · simp [hmd]
    rw [hstep1, Finset.sum_comm]
    have hinner_k : ∀ k ∈ SF,
        (∑ d ∈ SF,
          if m ∣ d ∧ d ∣ k then
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              (selbergTwinFactor k / selbergTwinSumG R)
          else 0) =
        if k = m then
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m / selbergTwinSumG R
        else 0 := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_icc, hsq_k⟩
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_icc).1
      have hpull :
          (∑ d ∈ SF,
            if m ∣ d ∧ d ∣ k then
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                (selbergTwinFactor k / selbergTwinSumG R)
            else 0) =
          (selbergTwinFactor k / selbergTwinSumG R) *
            ∑ d ∈ SF.filter (fun d => m ∣ d ∧ d ∣ k),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
        rw [Finset.sum_filter (s := SF), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro d _
        split_ifs <;> ring
      rw [hpull]
      by_cases hmk : m ∣ k
      · let q := k / m
        have hmq : m * q = k := Nat.mul_div_cancel' hmk
        have hq_pos : 0 < q := by
          by_contra hq0
          have h0 : q = 0 := Nat.eq_zero_of_not_pos hq0
          rw [h0, mul_zero] at hmq
          omega
        have hcop_mq : Nat.Coprime m q := (Nat.squarefree_mul_iff.mp (hmq.symm ▸ hsq_k)).1
        have hbij_q :
            (∑ d ∈ SF.filter (fun d => m ∣ d ∧ d ∣ k),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
              ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun e _ => m * e) ?_ ?_ ?_ ?_
          · intro e he
            have hed : e ∣ q := Nat.dvd_of_mem_divisors he
            have hmek : m * e ∣ k := hmq ▸ mul_dvd_mul_left m hed
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hmek hk_pos,
                  le_trans (Nat.le_of_dvd hk_pos hmek) (Finset.mem_Icc.mp hk_icc).2⟩,
                  hsq_k.squarefree_of_dvd hmek⟩,
                dvd_mul_right m e, hmek⟩
          · intro e₁ _ e₂ _ hme
            exact Nat.eq_of_mul_eq_mul_left hm_pos hme
          · intro d hd
            rcases (Finset.mem_filter.mp hd).2 with ⟨⟨e, rfl⟩, hdk⟩
            rw [← hmq] at hdk
            have heq_dvd : e ∣ q := (mul_dvd_mul_iff_left (Nat.ne_of_gt hm_pos)).mp hdk
            exact ⟨e, Nat.mem_divisors.mpr ⟨heq_dvd, Nat.ne_of_gt hq_pos⟩, rfl⟩
          · intro e he
            have hcop_me : Nat.Coprime m e :=
              hcop_mq.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me]
            push_cast
            ring
        rw [hbij_q, sum_divisors_moebius_real hq_pos]
        by_cases hkm : k = m
        · subst hkm
          have hq1 : q = 1 := Nat.div_self hm_pos
          rw [if_pos rfl, if_pos hq1]
          ring
        · have hq_ne1 : q ≠ 1 := by
            intro hq1
            apply hkm
            rw [← hmq, hq1, mul_one]
          rw [if_neg hkm, if_neg hq_ne1]
          ring
      · have hempty : SF.filter (fun d => m ∣ d ∧ d ∣ k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro d _ ⟨hmd, hdk⟩
          exact hmk (dvd_trans hmd hdk)
        have hkm : k ≠ m := fun heq => hmk (heq ▸ dvd_rfl)
        rw [hempty, Finset.sum_empty, mul_zero, if_neg hkm]
    rw [Finset.sum_congr rfl hinner_k, Finset.sum_eq_single m]
    · simp
    · intro k _ hne; simp [hne]
    · intro hnot; exact absurd hm hnot
  have hval_opt :
      (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergOptimalLambda R d₁ * selbergOptimalLambda R d₂ *
          ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      1 / selbergTwinSumG R := by
    rw [hdiag (selbergOptimalLambda R) hopt_supp]
    have hterm_opt : ∀ m ∈ SF,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            selbergOptimalLambda R d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2 =
        selbergTwinFactor m / (selbergTwinSumG R) ^ 2 := by
      intro m hm
      rw [hxi_opt m hm]
      have hsq_m : Squarefree m := (Finset.mem_filter.mp hm).2
      have hmu := hmu_sq m hsq_m
      have hgm_ne : selbergTwinFactor m ≠ 0 := ne_of_gt (selbergTwinFactor_pos m)
      calc (1 / selbergTwinFactor m) *
              (((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m /
                selbergTwinSumG R) ^ 2
          = ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 *
              ((1 / selbergTwinFactor m) * (selbergTwinFactor m) ^ 2 /
                (selbergTwinSumG R) ^ 2) := by ring
        _ = 1 * (selbergTwinFactor m / (selbergTwinSumG R) ^ 2) := by
              rw [hmu]
              congr 1
              field_simp
        _ = selbergTwinFactor m / (selbergTwinSumG R) ^ 2 := one_mul _
    rw [Finset.sum_congr rfl hterm_opt, ← Finset.sum_div]
    change selbergTwinSumG R / (selbergTwinSumG R) ^ 2 = 1 / selbergTwinSumG R
    field_simp
  refine ⟨hG_pos, hopt1, hdiag, hval_opt, ?_⟩
  intro lam hsupp hlam1
  rw [hdiag lam hsupp]
  have hsq_nonneg :
      0 ≤ ∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          ((∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ))) -
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m /
              selbergTwinSumG R) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro m _
    exact mul_nonneg (le_of_lt (one_div_pos.mpr (selbergTwinFactor_pos m))) (sq_nonneg _)
  have hexpand :
      (∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          ((∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ))) -
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m /
              selbergTwinSumG R) ^ 2) =
      (∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2) -
      (2 / selbergTwinSumG R) *
        (∑ m ∈ SF,
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ)))) +
      (∑ m ∈ SF, selbergTwinFactor m / (selbergTwinSumG R) ^ 2) := by
    have hpt : ∀ m ∈ SF,
        (1 / selbergTwinFactor m) *
          ((∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ))) -
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) * selbergTwinFactor m /
              selbergTwinSumG R) ^ 2 =
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2 -
        (2 / selbergTwinSumG R) *
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
              lam d * ((twinOmega d : ℝ) / (d : ℝ)))) +
        selbergTwinFactor m / (selbergTwinSumG R) ^ 2 := by
      intro m hm
      have hsq_m : Squarefree m := (Finset.mem_filter.mp hm).2
      have hmu := hmu_sq m hsq_m
      have hgm_ne : selbergTwinFactor m ≠ 0 := ne_of_gt (selbergTwinFactor_pos m)
      set Xm := ∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
        lam d * ((twinOmega d : ℝ) / (d : ℝ))
      set μm := ((ArithmeticFunction.moebius m : ℤ) : ℝ)
      field_simp
      nlinarith [hmu]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hlin lam hsupp, hlam1, ← Finset.sum_div] at hexpand
  have hG_div : (∑ m ∈ SF, selbergTwinFactor m) / (selbergTwinSumG R) ^ 2 =
      1 / selbergTwinSumG R := by
    change selbergTwinSumG R / (selbergTwinSumG R) ^ 2 = 1 / selbergTwinSumG R
    field_simp
  rw [hG_div] at hexpand
  have hcomb :
      (∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2) -
      (2 / selbergTwinSumG R) * 1 + 1 / selbergTwinSumG R =
      (∑ m ∈ SF,
        (1 / selbergTwinFactor m) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => m ∣ d),
            lam d * ((twinOmega d : ℝ) / (d : ℝ))) ^ 2) -
      1 / selbergTwinSumG R := by
    ring
  rw [hcomb] at hexpand
  linarith

/-!
## 4. Audit of CM-Brandt & Conductor-`12` Biquadratic Shtuka Parallax on Off-Diagonal Composites
-/

/-- **Coarse Mod-`12` CM-Parallax Blindness Past Sieve Cutoff `z = 3`**:
1. Every integer `n ≥ 2` surviving even the `z = 3` twin sieve (`3 < n.minFac ∧ 3 < (n + 2).minFac`),
   **whether twin prime or composite**, already lies in `(5, 7)` or `(11, 1) mod 12` and satisfies
   the full twin-prime conductor-`12` CM character signature (`χ_4(n) χ_4(n + 2) = -1`,
   `χ_3(n) = -1`, `χ_3(n + 2) = 1`, `χ_12(n) χ_12(n + 2) = 1`);
2. In particular, the doubly-composite survivor `(119, 121) = (7 · 17, 11^2)` satisfies
   `3 < (119).minFac ∧ 3 < (121).minFac ∧ ¬ TwinPrimePair 119` while exhibiting the identical coarse
   mod-`12` CM character signature. -/
theorem coarse_mod12_parallax_blind_on_survivors :
    (∀ {n : ℕ}, 2 ≤ n → 3 < n.minFac → 3 < (n + 2).minFac →
      ((n % 12 = 5 ∧ (n + 2) % 12 = 7) ∨ (n % 12 = 11 ∧ (n + 2) % 12 = 1)) ∧
      chi4Int n * chi4Int (n + 2) = -1 ∧
      (chi3Int n = -1 ∧ chi3Int (n + 2) = 1) ∧
      chi12Int n * chi12Int (n + 2) = 1) ∧
    (3 < (119).minFac ∧ 3 < (119 + 2).minFac ∧ ¬ TwinPrimePair 119) := by
  have hgen : ∀ {n : ℕ}, 2 ≤ n → 3 < n.minFac → 3 < (n + 2).minFac →
      ((n % 12 = 5 ∧ (n + 2) % 12 = 7) ∨ (n % 12 = 11 ∧ (n + 2) % 12 = 1)) ∧
      chi4Int n * chi4Int (n + 2) = -1 ∧
      (chi3Int n = -1 ∧ chi3Int (n + 2) = 1) ∧
      chi12Int n * chi12Int (n + 2) = 1 := by
    intro n _ hmin1 hmin2
    have hn_not2 : ¬ (2 ∣ n) := fun hd =>
      not_le_of_gt hmin1 (le_trans (Nat.minFac_le_of_dvd (by omega) hd) (by omega))
    have hn_not3 : ¬ (3 ∣ n) := fun hd =>
      not_le_of_gt hmin1 (Nat.minFac_le_of_dvd (by omega) hd)
    have hn2_not3 : ¬ (3 ∣ (n + 2)) := fun hd =>
      not_le_of_gt hmin2 (Nat.minFac_le_of_dvd (by omega) hd)
    have hodd : n % 2 = 1 := by
      have h0 : n % 2 ≠ 0 := fun h => hn_not2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hmod3_n : n % 3 ≠ 0 := fun h => hn_not3 (Nat.dvd_of_mod_eq_zero h)
    have hmod3_n2 : (n + 2) % 3 ≠ 0 := fun h => hn2_not3 (Nat.dvd_of_mod_eq_zero h)
    have hn_mod3_eq2 : n % 3 = 2 := by
      have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · exfalso
        apply hmod3_n2
        rw [Nat.add_mod, h1]
      · exact h2
    have hmod12 : (n % 12 = 5 ∧ (n + 2) % 12 = 7) ∨ (n % 12 = 11 ∧ (n + 2) % 12 = 1) := by
      omega
    rcases hmod12 with ⟨h5, h7⟩ | ⟨h11, h1⟩
    · have hz4 : (n : ℤ) % 4 = 1 := by omega
      have hz4_2 : ((n : ℤ) + 2) % 4 = 3 := by omega
      have hz3 : (n : ℤ) % 3 = 2 := by omega
      have hz3_2 : ((n : ℤ) + 2) % 3 = 1 := by omega
      refine ⟨Or.inl ⟨h5, h7⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [chi4Int, chi3Int, chi12Int, hz4, hz4_2, hz3, hz3_2]
    · have hz4 : (n : ℤ) % 4 = 3 := by omega
      have hz4_2 : ((n : ℤ) + 2) % 4 = 1 := by omega
      have hz3 : (n : ℤ) % 3 = 2 := by omega
      have hz3_2 : ((n : ℤ) + 2) % 3 = 1 := by omega
      refine ⟨Or.inr ⟨h11, h1⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [chi4Int, chi3Int, chi12Int, hz4, hz4_2, hz3, hz3_2]
  refine ⟨hgen, ?_, ?_, ?_⟩
  · have hp : Nat.Prime (119).minFac := Nat.minFac_prime (by norm_num)
    have hd : (119).minFac ∣ 7 * 17 := Nat.minFac_dvd 119
    rcases hp.dvd_mul.mp hd with h7 | h17
    · have heq : (119).minFac = 7 :=
        ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 7) hp.ne_one).mp h7).symm
      omega
    · have heq : (119).minFac = 17 :=
        ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 17) hp.ne_one).mp h17).symm
      omega
  · have hp : Nat.Prime (119 + 2).minFac := Nat.minFac_prime (by norm_num)
    have hd : (119 + 2).minFac ∣ 11 * 11 := Nat.minFac_dvd 121
    rcases hp.dvd_mul.mp hd with h11 | h11 <;>
    · have heq : (119 + 2).minFac = 11 :=
        ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 11) hp.ne_one).mp h11).symm
      omega
  · rintro ⟨hp119, _⟩
    exact absurd hp119 (by norm_num)

/-- Character-twisted prime ordinal operator
`f_χ(n) = ∑_{p ∣ n} v_p(n) · χ(p) · (ln p / (p - 1))`, pushing a conductor-`12` CM character inside
the additive prime-factor sum of `f(n)`. -/
def shtukaTwistedOrdinalf (χ : ℤ → ℤ) (n : ℕ) : ℝ :=
  n.factorization.sum (fun p e => (e : ℝ) * (χ (p : ℤ) : ℝ) * primeWeight p)

/-- Mod-`12` residue-defect prime ordinal operator `f_{≠ r}(n)`: sums `v_p(n) · (ln p / (p - 1))`
strictly over prime factors `p ∣ n` with `p % 12 ≠ r`. -/
def shtukaMod12Defect (r n : ℕ) : ℝ :=
  n.factorization.sum (fun p e => if p % 12 = r then 0 else (e : ℝ) * primeWeight p)

/-- Normalized `(5, 7) mod 12` biquadratic CM-parallax twin defect functional. -/
def biquadraticTwinParallaxEnergy (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * shtukaMod12Defect 5 n / Real.log (n : ℝ) +
  ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2) / Real.log ((n + 2 : ℕ) : ℝ)

lemma shtukaMod12Defect_nonneg (r n : ℕ) : 0 ≤ shtukaMod12Defect r n := by
  unfold shtukaMod12Defect Finsupp.sum
  refine Finset.sum_nonneg ?_
  intro p hp
  dsimp
  split_ifs
  · exact le_rfl
  · rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (primeWeight_pos hp.1.two_le))

/-- **Exact Factor-Level Conductor-`12` Biquadratic Character Decomposition of `shtukaMod12Defect`**:
For every `n ≥ 1` coprime to `6` (`3 < n.minFac`, or `n = 1`):
1. `4 * shtukaMod12Defect 5 n = 3 * f(n) - f_{χ_4}(n) + f_{χ_3}(n) + f_{χ_12}(n)`;
2. `4 * shtukaMod12Defect 7 n = 3 * f(n) + f_{χ_4}(n) - f_{χ_3}(n) + f_{χ_12}(n)`. -/
theorem shtukaMod12Defect_five_seven_eq_character_parallax {n : ℕ}
    (hmin : 3 < n.minFac) :
    4 * shtukaMod12Defect 5 n =
      3 * shtukaOrdinalf n - shtukaTwistedOrdinalf chi4Int n +
        shtukaTwistedOrdinalf chi3Int n + shtukaTwistedOrdinalf chi12Int n ∧
    4 * shtukaMod12Defect 7 n =
      3 * shtukaOrdinalf n + shtukaTwistedOrdinalf chi4Int n -
        shtukaTwistedOrdinalf chi3Int n + shtukaTwistedOrdinalf chi12Int n := by
  have hp_classes : ∀ p ∈ n.factorization.support,
      p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    have hp_gt3 : 3 < p :=
      lt_of_lt_of_le hmin (Nat.minFac_le_of_dvd hp.1.two_le hp.2.1)
    have hp_odd : p % 2 = 1 := hp.1.eq_two_or_odd.resolve_left (by omega)
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0
      have heq3 : p = 3 := (hp.1.dvd_iff_eq (by omega)).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega
  unfold shtukaMod12Defect shtukaOrdinalf shtukaTwistedOrdinalf Finsupp.sum
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rcases hp_classes p hp with h1 | h5 | h7 | h11
    · have hz4 : (p : ℤ) % 4 = 1 := by omega
      have hz3 : (p : ℤ) % 3 = 1 := by omega
      simp [h1, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 1 := by omega
      have hz3 : (p : ℤ) % 3 = 2 := by omega
      simp [h5, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 3 := by omega
      have hz3 : (p : ℤ) % 3 = 1 := by omega
      simp [h7, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 3 := by omega
      have hz3 : (p : ℤ) % 3 = 2 := by omega
      simp [h11, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rcases hp_classes p hp with h1 | h5 | h7 | h11
    · have hz4 : (p : ℤ) % 4 = 1 := by omega
      have hz3 : (p : ℤ) % 3 = 1 := by omega
      simp [h1, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 1 := by omega
      have hz3 : (p : ℤ) % 3 = 2 := by omega
      simp [h5, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 3 := by omega
      have hz3 : (p : ℤ) % 3 = 1 := by omega
      simp [h7, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring
    · have hz4 : (p : ℤ) % 4 = 3 := by omega
      have hz3 : (p : ℤ) % 3 = 2 := by omega
      simp [h11, chi4Int, chi3Int, chi12Int, hz4, hz3]; ring

/-- **Pure Off-Diagonal Swapped Mertens Sum on the `n ≡ 5 (mod 12)` Progression**:
Whenever every `n ∈ S` satisfies `2 ≤ n ≤ B`, `z < n.minFac`, and `n % 12 = 5`:
1. The prime diagonal `n = p` vanishes **identically** without any `p < n` filter;
2. Every contributing prime `p` (`p % 12 ≠ 5`) is automatically truncated from `B` down to
   `B / (z + 1)`:
   `∑_{n ∈ S} ν(n) (n - 1) f_{≠ 5}(n) = ∑_{z < p ≤ B / (z + 1), Prime p, p % 12 ≠ 5} (ln p / (p - 1)) ∑_{1 ≤ k ≤ B} ∑_{n ∈ S, p^k ∣ n} ν(n) (n - 1)`. -/
theorem swapped_mertens_mod12_five_pure_offDiagonal (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ n % 12 = 5) :
    (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaMod12Defect 5 n) =
      ∑ p ∈ (Finset.Ioc z (B / (z + 1))).filter (fun p => Nat.Prime p ∧ p % 12 ≠ 5),
        primeWeight p *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1) := by
  let P₅ := (Finset.Ioc z (B / (z + 1))).filter (fun p => Nat.Prime p ∧ p % 12 ≠ 5)
  have hpoint : ∀ n ∈ S,
      ν n * ((n : ℝ) - 1) * shtukaMod12Defect 5 n =
        ∑ p ∈ P₅, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) := by
    intro n hn_mem
    rcases hS n hn_mem with ⟨hn2, hnB, hz_min, hn_mod⟩
    have hn0 : n ≠ 0 := by omega
    unfold shtukaMod12Defect Finsupp.sum
    have hexpand :
        (∑ p ∈ n.factorization.support,
          if p % 12 = 5 then 0 else (n.factorization p : ℝ) * primeWeight p) =
        ∑ p ∈ P₅, (n.factorization p : ℝ) * primeWeight p := by
      calc (∑ p ∈ n.factorization.support,
              if p % 12 = 5 then 0 else (n.factorization p : ℝ) * primeWeight p)
          = ∑ p ∈ n.factorization.support.filter (fun p => p % 12 ≠ 5),
              (n.factorization p : ℝ) * primeWeight p := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro p _
              by_cases h5 : p % 12 = 5 <;> simp [h5]
        _ = ∑ p ∈ P₅, (n.factorization p : ℝ) * primeWeight p := by
              refine Finset.sum_subset ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp_supp, hp_ne5⟩
                rw [Nat.support_factorization, Nat.mem_primeFactors] at hp_supp
                rcases hp_supp with ⟨hprime, hp_dvd_n, _⟩
                have hz_lt_p : z < p :=
                  lt_of_lt_of_le hz_min (Nat.minFac_le_of_dvd hprime.two_le hp_dvd_n)
                rcases hp_dvd_n with ⟨q, hnq⟩
                have hq_ge2 : 2 ≤ q := by
                  rcases q with _ | _ | q'
                  · omega
                  · exfalso
                    simp only [zero_add, mul_one] at hnq
                    subst hnq
                    exact hp_ne5 hn_mod
                  · omega
                have hq_prime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
                have hq_dvd_n : q.minFac ∣ n :=
                  dvd_trans (Nat.minFac_dvd q) ⟨p, by linarith⟩
                have hzp1_le_q : z + 1 ≤ q := by
                  calc z + 1 ≤ n.minFac := by omega
                    _ ≤ q.minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_n
                    _ ≤ q := Nat.minFac_le (by omega)
                have hp_mul_le : p * (z + 1) ≤ B := by
                  calc p * (z + 1) ≤ p * q := Nat.mul_le_mul_left p hzp1_le_q
                    _ = n := hnq.symm
                    _ ≤ B := hnB
                have hp_le_div : p ≤ B / (z + 1) :=
                  (Nat.le_div_iff_mul_le (by omega : 0 < z + 1)).mpr hp_mul_le
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_Ioc.mpr ⟨hz_lt_p, hp_le_div⟩, hprime, hp_ne5⟩
              · intro p _ hp_not
                have hz0 : n.factorization p = 0 := by
                  by_contra hne0
                  have hp_in_P5 := (Finset.mem_filter.mp ‹p ∈ P₅›).2.2
                  exact hp_not (Finset.mem_filter.mpr
                    ⟨Finsupp.mem_support_iff.mpr hne0, hp_in_P5⟩)
                simp [hz0]
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hpP
    have hp : Nat.Prime p := (Finset.mem_filter.mp hpP).2.1
    rw [factorization_eq_sum_primePow_dvd hp hn0 hnB]
    have hinner :
        (∑ k ∈ Finset.Icc 1 B, if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) =
          (ν n * ((n : ℝ) - 1)) * ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      split_ifs <;> ring
    rw [hinner]
    ring
  calc (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaMod12Defect 5 n)
      = ∑ n ∈ S, ∑ p ∈ P₅, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) :=
        Finset.sum_congr rfl hpoint
    _ = ∑ p ∈ P₅, ∑ n ∈ S, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B, (if p ^ k ∣ n then ν n * ((n : ℝ) - 1) else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ P₅, primeWeight p *
          ∑ k ∈ Finset.Icc 1 B,
            ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_filter]

/-- Core cube-root semiprime defect gap on a single non-identity biquadratic residue class
`r ∈ {5, 7}`: whenever `3 ≤ z`, `2 ≤ m`, `z < m.minFac`, `m < (z + 1)^3`, `m % 12 = r`, and
`¬ Nat.Prime m`, `((z : ℝ) + 1) / 3 < ((m : ℝ) - 1) * shtukaMod12Defect r m / Real.log (m : ℝ)`. -/
lemma single_rail_biquadratic_cubeRoot_gap {r z m : ℕ}
    (hr : r = 5 ∨ r = 7) (hz : 3 ≤ z) (hm2 : 2 ≤ m) (hmin : z < m.minFac)
    (hcube : m < (z + 1) ^ 3) (hmod : m % 12 = r) (hnot_p : ¬ Nat.Prime m) :
    ((z : ℝ) + 1) / 3 < ((m : ℝ) - 1) * shtukaMod12Defect r m / Real.log (m : ℝ) := by
  let p := m.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  let q := m / p
  have hpq : p * q = m := Nat.mul_div_cancel' hp_dvd
  have hzp1_le_p : z + 1 ≤ p := by omega
  have hq_ge2 : 2 ≤ q := by
    rcases q with _ | _ | q'
    · omega
    · exfalso
      simp only [zero_add, mul_one] at hpq
      exact hnot_p (hpq ▸ hp_prime)
    · omega
  have hq_prime : Nat.Prime q := by
    by_contra hnot_q
    have hq_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnot_q
    have hqm_prime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
    have hqm_dvd : q.minFac ∣ m := dvd_trans (Nat.minFac_dvd q) ⟨p, by linarith⟩
    have hp_le_qm : p ≤ q.minFac := Nat.minFac_le_of_dvd hqm_prime.two_le hqm_dvd
    have hzp1_le_qm : z + 1 ≤ q.minFac := le_trans hzp1_le_p hp_le_qm
    have hcube_le : (z + 1) ^ 3 ≤ m := by
      calc (z + 1) ^ 3 = (z + 1) * (z + 1) ^ 2 := by ring
        _ ≤ p * q.minFac ^ 2 := Nat.mul_le_mul hzp1_le_p (Nat.pow_le_pow_left hzp1_le_qm 2)
        _ ≤ p * q := Nat.mul_le_mul_left p hq_sq
        _ = m := hpq
    omega
  have hzp1_le_q : z + 1 ≤ q :=
    le_trans hzp1_le_p (Nat.minFac_le_of_dvd hq_prime.two_le ⟨p, by linarith⟩)
  have hnot_both_r : ¬ (p % 12 = r ∧ q % 12 = r) := by
    rintro ⟨hpr, hqr⟩
    have hmul_mod : (p * q) % 12 = ((p % 12) * (q % 12)) % 12 := Nat.mul_mod p q 12
    rw [hpq, hmod, hpr, hqr] at hmul_mod
    rcases hr with rfl | rfl <;> omega
  obtain ⟨s, t, hs_prime, hst_eq, hzs, hzt, hs_ne_r⟩ :
      ∃ s t : ℕ, Nat.Prime s ∧ s * t = m ∧ z + 1 ≤ s ∧ z + 1 ≤ t ∧ s % 12 ≠ r := by
    by_cases hpr : p % 12 = r
    · have hqr : q % 12 ≠ r := fun h => hnot_both_r ⟨hpr, h⟩
      exact ⟨q, p, hq_prime, by linarith, hzp1_le_q, hzp1_le_p, hqr⟩
    · exact ⟨p, q, hp_prime, hpq, hzp1_le_p, hzp1_le_q, hpr⟩
  have hs_dvd : s ∣ m := ⟨t, hst_eq.symm⟩
  have hs_supp : s ∈ m.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hs_prime, hs_dvd, by omega⟩
  have hs_exp_ge1 : (1 : ℝ) ≤ (m.factorization s : ℝ) := by
    have hpos : 0 < m.factorization s := Finsupp.mem_support_iff.mp hs_supp |> Nat.pos_of_ne_zero
    exact_mod_cast hpos
  have hdef_ge : primeWeight s ≤ shtukaMod12Defect r m := by
    unfold shtukaMod12Defect Finsupp.sum
    have hsingle :
        (if s % 12 = r then 0 else (m.factorization s : ℝ) * primeWeight s) ≤
          ∑ u ∈ m.factorization.support,
            (if u % 12 = r then 0 else (m.factorization u : ℝ) * primeWeight u) := by
      refine Finset.single_le_sum
        (f := fun u => if u % 12 = r then (0 : ℝ) else (m.factorization u : ℝ) * primeWeight u)
        ?_ hs_supp
      intro u hu
      dsimp
      split_ifs
      · exact le_rfl
      · rw [Nat.support_factorization, Nat.mem_primeFactors] at hu
        exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (primeWeight_pos hu.1.two_le))
    rw [if_neg hs_ne_r] at hsingle
    have hpw_nonneg : 0 ≤ primeWeight s := le_of_lt (primeWeight_pos hs_prime.two_le)
    calc primeWeight s = 1 * primeWeight s := (one_mul _).symm
      _ ≤ (m.factorization s : ℝ) * primeWeight s :=
          mul_le_mul_of_nonneg_right hs_exp_ge1 hpw_nonneg
      _ ≤ _ := hsingle
  have hm_lt_s3 : (m : ℝ) < (s : ℝ) ^ 3 := by
    have hnat : m < s ^ 3 := lt_of_lt_of_le hcube (Nat.pow_le_pow_left hzs 3)
    exact_mod_cast hnat
  have hs_ge4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 4 ≤ s)
  have ht_ge_zp1 : (z : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hzt
  have hz_ge3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_s_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (m : ℝ) < 3 * Real.log (s : ℝ) := by
    have hlt := Real.log_lt_log hm_pos hm_lt_s3
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hm_cast : (m : ℝ) = (s : ℝ) * (t : ℝ) := by exact_mod_cast hst_eq.symm
  have hquot_gt : (z : ℝ) + 1 < ((m : ℝ) - 1) / ((s : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (s : ℝ) - 1), hm_cast]
    nlinarith
  have hlog_ratio_gt : (1 : ℝ) / 3 < Real.log (s : ℝ) / Real.log (m : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hlog_m_pos]
    linarith
  have hprod_gt :
      ((z : ℝ) + 1) / 3 <
        (((m : ℝ) - 1) / ((s : ℝ) - 1)) * (Real.log (s : ℝ) / Real.log (m : ℝ)) := by
    calc ((z : ℝ) + 1) / 3 = ((z : ℝ) + 1) * ((1 : ℝ) / 3) := by ring
      _ < (((m : ℝ) - 1) / ((s : ℝ) - 1)) * (Real.log (s : ℝ) / Real.log (m : ℝ)) :=
          mul_lt_mul'' hquot_gt hlog_ratio_gt (by linarith) (by norm_num)
  have hstep_le :
      (((m : ℝ) - 1) / ((s : ℝ) - 1)) * (Real.log (s : ℝ) / Real.log (m : ℝ)) ≤
        ((m : ℝ) - 1) * shtukaMod12Defect r m / Real.log (m : ℝ) := by
    have heq :
        (((m : ℝ) - 1) / ((s : ℝ) - 1)) * (Real.log (s : ℝ) / Real.log (m : ℝ)) =
          ((m : ℝ) - 1) * primeWeight s / Real.log (m : ℝ) := by
      unfold primeWeight
      ring
    rw [heq]
    have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdef_ge hm1_nonneg) (le_of_lt hlog_m_pos)
  exact lt_of_lt_of_le hprod_gt hstep_le

/-- **Audit of Factor-Level Biquadratic Shtuka Parallax: Cube-Root (`B + 2 < (z + 1)^3`) Gap vs.
`Ω = 3` and `(11, 1) mod 12` Algebraic Escapes**:
1. **Nonnegativity & Exact Twin-Prime Vanishing**: For every `n ≥ 2`,
   `0 ≤ biquadraticTwinParallaxEnergy n`, and whenever `n % 12 = 5` and `TwinPrimePair n`,
   `biquadraticTwinParallaxEnergy n = 0`;
2. **Cube-Root Semiprime Gap (`B + 2 < (z + 1)^3`)**: Whenever `3 ≤ z`, `2 ≤ n ≤ B`, `n % 12 = 5`,
   `z < n.minFac`, `z < (n + 2).minFac`, `B + 2 < (z + 1)^3`, and `¬ TwinPrimePair n`,
   **`((z : ℝ) + 1) / 3 < biquadraticTwinParallaxEnergy n`** (lowering the pointwise parity-free
   detection barrier from `(z + 1)^2` down to `(z + 1)^3` across the `(5, 7) mod 12` progression);
3. **`Ω = 3` Escape Below the Cube-Root Barrier**: At `n = 125 = 5^3` (`n + 2 = 127` prime, `z = 4`,
   where `B + 2 = 127 ≥ 125 = (4 + 1)^3`), `4 < (125).minFac ∧ 4 < (127).minFac`, `125 % 12 = 5`,
   `¬ TwinPrimePair 125`, yet **`biquadraticTwinParallaxEnergy 125 = 0`**;
4. **`(11, 1) mod 12` Semiprime (`Ω = 2`) Escape**: On the companion progression `(11, 1) mod 12`,
   because `1` is the identity of `(ℤ / 12 ℤ)ˣ` (`13^2 = 169 ≡ 1 mod 12`), the semiprime pair
   `(167, 169 = 13^2)` satisfies `12 < (167).minFac ∧ 12 < (169).minFac`, `167 % 12 = 11`,
   `¬ TwinPrimePair 167`, yet **`shtukaMod12Defect 11 167 = 0 ∧ shtukaMod12Defect 1 169 = 0`**. -/
theorem biquadratic_parallax_cubeRoot_semiprime_gap_and_limits :
    (∀ {n : ℕ}, 2 ≤ n →
      0 ≤ biquadraticTwinParallaxEnergy n ∧
      (n % 12 = 5 → TwinPrimePair n → biquadraticTwinParallaxEnergy n = 0)) ∧
    (∀ {z B n : ℕ}, 3 ≤ z → 2 ≤ n → n ≤ B → n % 12 = 5 →
      z < n.minFac → z < (n + 2).minFac → B + 2 < (z + 1) ^ 3 → ¬ TwinPrimePair n →
      ((z : ℝ) + 1) / 3 < biquadraticTwinParallaxEnergy n) ∧
    (4 < (125).minFac ∧ 4 < (125 + 2).minFac ∧ 125 % 12 = 5 ∧
      ¬ TwinPrimePair 125 ∧ biquadraticTwinParallaxEnergy 125 = 0) ∧
    (12 < (167).minFac ∧ 12 < (167 + 2).minFac ∧ 167 % 12 = 11 ∧
      ¬ TwinPrimePair 167 ∧ shtukaMod12Defect 11 167 = 0 ∧ shtukaMod12Defect 1 (167 + 2) = 0) := by
  have hprime_def0 : ∀ {r p : ℕ}, Nat.Prime p → p % 12 = r → shtukaMod12Defect r p = 0 := by
    intro r p hp hmod
    unfold shtukaMod12Defect
    rw [hp.factorization, Finsupp.sum_single_index (by simp)]
    simp [hmod]
  have h1 : ∀ {n : ℕ}, 2 ≤ n →
      0 ≤ biquadraticTwinParallaxEnergy n ∧
      (n % 12 = 5 → TwinPrimePair n → biquadraticTwinParallaxEnergy n = 0) := by
    intro n hn2
    have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog2 : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn2_nn : 0 ≤ (n : ℝ) + 1 := by linarith
    refine ⟨?_, ?_⟩
    · unfold biquadraticTwinParallaxEnergy
      exact add_nonneg
        (div_nonneg (mul_nonneg hn1_nn (shtukaMod12Defect_nonneg 5 n)) (le_of_lt hlog1))
        (div_nonneg (mul_nonneg hn2_nn (shtukaMod12Defect_nonneg 7 (n + 2))) (le_of_lt hlog2))
    · intro hmod5 ⟨hp1, hp2⟩
      have hmod7 : (n + 2) % 12 = 7 := by omega
      unfold biquadraticTwinParallaxEnergy
      rw [hprime_def0 hp1 hmod5, hprime_def0 hp2 hmod7]
      simp
  have h2 : ∀ {z B n : ℕ}, 3 ≤ z → 2 ≤ n → n ≤ B → n % 12 = 5 →
      z < n.minFac → z < (n + 2).minFac → B + 2 < (z + 1) ^ 3 → ¬ TwinPrimePair n →
      ((z : ℝ) + 1) / 3 < biquadraticTwinParallaxEnergy n := by
    intro z B n hz hn2 hnB hmod5 hmin1 hmin2 hcube hnot_twin
    have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog2 : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn2_nn : 0 ≤ (n : ℝ) + 1 := by linarith
    have hterm1_nn : 0 ≤ ((n : ℝ) - 1) * shtukaMod12Defect 5 n / Real.log (n : ℝ) :=
      div_nonneg (mul_nonneg hn1_nn (shtukaMod12Defect_nonneg 5 n)) (le_of_lt hlog1)
    have hterm2_nn : 0 ≤ ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg hn2_nn (shtukaMod12Defect_nonneg 7 (n + 2))) (le_of_lt hlog2)
    unfold biquadraticTwinParallaxEnergy
    by_cases hp1 : Nat.Prime n
    · have hnp2 : ¬ Nat.Prime (n + 2) := fun hp2 => hnot_twin ⟨hp1, hp2⟩
      have hgap2 := single_rail_biquadratic_cubeRoot_gap (r := 7) (Or.inr rfl) hz
        (by omega : 2 ≤ n + 2) hmin2 (by omega : n + 2 < (z + 1) ^ 3)
        (by omega : (n + 2) % 12 = 7) hnp2
      have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hgap2
      linarith
    · have hgap1 := single_rail_biquadratic_cubeRoot_gap (r := 5) (Or.inl rfl) hz
        hn2 hmin1 (by omega : n < (z + 1) ^ 3) hmod5 hp1
      linarith
  have h125_min : 4 < (125).minFac := by
    have hp : Nat.Prime (125).minFac := Nat.minFac_prime (by norm_num)
    have hd : (125).minFac ∣ 5 ^ 3 := Nat.minFac_dvd 125
    have hd5 : (125).minFac ∣ 5 := hp.dvd_of_dvd_pow hd
    have heq : (125).minFac = 5 :=
      ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 5) hp.ne_one).mp hd5).symm
    omega
  have h125_def : shtukaMod12Defect 5 125 = 0 := by
    have h125_eq : (125 : ℕ) = 5 ^ 3 := by norm_num
    unfold shtukaMod12Defect
    rw [h125_eq, (by norm_num : Nat.Prime 5).factorization_pow,
      Finsupp.sum_single_index (by simp)]
    simp
  have h169_min : 12 < (167 + 2).minFac := by
    have hp : Nat.Prime (167 + 2).minFac := Nat.minFac_prime (by norm_num)
    have hd : (167 + 2).minFac ∣ 13 ^ 2 := Nat.minFac_dvd 169
    have hd13 : (167 + 2).minFac ∣ 13 := hp.dvd_of_dvd_pow hd
    have heq : (167 + 2).minFac = 13 :=
      ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 13) hp.ne_one).mp hd13).symm
    omega
  have h169_def : shtukaMod12Defect 1 (167 + 2) = 0 := by
    have h169_eq : (167 + 2 : ℕ) = 13 ^ 2 := by norm_num
    unfold shtukaMod12Defect
    rw [h169_eq, (by norm_num : Nat.Prime 13).factorization_pow,
      Finsupp.sum_single_index (by simp)]
    simp
  refine ⟨h1, h2, ⟨h125_min, ?_, by omega, ?_, ?_⟩, ⟨?_, h169_min, by omega, ?_, ?_, h169_def⟩⟩
  · rw [(by norm_num : Nat.Prime 127).minFac_eq]; omega
  · rintro ⟨hp125, _⟩; exact absurd hp125 (by norm_num)
  · unfold biquadraticTwinParallaxEnergy
    rw [h125_def, hprime_def0 (by norm_num : Nat.Prime 127) (by omega)]
    simp
  · rw [(by norm_num : Nat.Prime 167).minFac_eq]; omega
  · rintro ⟨_, hp169⟩; exact absurd hp169 (by norm_num)
  · exact hprime_def0 (by norm_num : Nat.Prime 167) (by omega)

/-!
## 5. Conditional Proofs of `TwinPrimeConjecture` from Mertens–Selberg & Elliott–Halberstam `θ > 1 / 2` Dispersion
-/

/-- **Swapped Mertens Off-Diagonal Control of `shtukaTwinGroundEnergy`**:
For any `X ≥ 2`, `B z : ℕ`, `S : Finset ℕ` with `∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac`,
and nonnegative weights `ν : ℕ → ℝ` (`∀ n ∈ S, 0 ≤ ν n`):
`∑_{n ∈ S} ν(n) · G(n) ≤ 2 * ∑_{n ∈ S} ν(n) + (mertensCompositeOffDiag z B S ν + mertensShiftedCompositeOffDiag z (B + 2) S ν) / ln X`. -/
theorem mertens_offDiagonal_controls_twinGroundEnergy {X B z : ℕ} {S : Finset ℕ} {ν : ℕ → ℝ}
    (hX : 2 ≤ X)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac)
    (hν : ∀ n ∈ S, 0 ≤ ν n) :
    (∑ n ∈ S, ν n * shtukaTwinGroundEnergy n) ≤
      2 * (∑ n ∈ S, ν n) +
        (mertensCompositeOffDiag z B S ν +
          mertensShiftedCompositeOffDiag z (B + 2) S ν) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hS1 : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac :=
    fun n hn => ⟨le_trans hX (hS n hn).1, (hS n hn).2.1, (hS n hn).2.2.1⟩
  have hS2 : ∀ n ∈ S, 2 ≤ n ∧ n + 2 ≤ B + 2 ∧ z < (n + 2).minFac :=
    fun n hn => ⟨le_trans hX (hS n hn).1, Nat.add_le_add_right (hS n hn).2.1 2, (hS n hn).2.2.2⟩
  rw [(swapped_mertens_diagonal_offDiagonal_split z B S ν hS1).1,
    swapped_mertens_shifted_offDiagonal_eq z (B + 2) S ν hS2]
  have hrail1 : ∀ n ∈ S,
      ν n * shtukaGroundRatio n ≤
        ν n + (if ¬ Nat.Prime n then ν n * ((n : ℝ) - 1) * shtukaOrdinalf n else 0) /
          Real.log (X : ℝ) := by
    intro n hn
    have hnX : X ≤ n := (hS n hn).1
    have hn2 : 2 ≤ n := le_trans hX hnX
    have hνn : 0 ≤ ν n := hν n hn
    by_cases hp : Nat.Prime n
    · have hrat1 : shtukaGroundRatio n = 1 :=
        (shtukaTwinGroundEnergy_characterization hn2).1.2.mpr hp
      simp [hp, hrat1]
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      unfold shtukaGroundRatio
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hX_pos (by exact_mod_cast hnX)
      have hnum_nn : 0 ≤ ν n * ((n : ℝ) - 1) * shtukaOrdinalf n := by
        have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        exact mul_nonneg (mul_nonneg hνn hn1_nn) (le_of_lt (shtukaOrdinalf_pos hn2))
      have hdiv_le :
          (ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) / Real.log (n : ℝ) ≤
            (ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hlogX_pos hlog_le
      calc ν n * (((n : ℝ) - 1) * shtukaOrdinalf n / Real.log (n : ℝ))
          = (ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) / Real.log (n : ℝ) := by ring
        _ ≤ (ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) / Real.log (X : ℝ) := hdiv_le
        _ ≤ ν n + (ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) / Real.log (X : ℝ) := by linarith
  have hrail2 : ∀ n ∈ S,
      ν n * shtukaGroundRatio (n + 2) ≤
        ν n + (if ¬ Nat.Prime (n + 2) then ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) else 0) /
          Real.log (X : ℝ) := by
    intro n hn
    have hnX : X ≤ n := (hS n hn).1
    have hn2_ge2 : 2 ≤ n + 2 := by omega
    have hνn : 0 ≤ ν n := hν n hn
    by_cases hp2 : Nat.Prime (n + 2)
    · have hrat1 : shtukaGroundRatio (n + 2) = 1 :=
        (shtukaTwinGroundEnergy_characterization hn2_ge2).1.2.mpr hp2
      simp [hp2, hrat1]
    · simp only [hp2, not_false_eq_true, ↓reduceIte]
      unfold shtukaGroundRatio
      have hlog_le : Real.log (X : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ n + 2))
      have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hnum_nn : 0 ≤ ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) :=
        mul_nonneg (mul_nonneg hνn (by positivity)) (le_of_lt (shtukaOrdinalf_pos hn2_ge2))
      have hdiv_le :
          (ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) / Real.log ((n + 2 : ℕ) : ℝ) ≤
            (ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hlogX_pos hlog_le
      calc ν n * (((n : ℝ) + 1) * shtukaOrdinalf (n + 2) / Real.log ((n + 2 : ℕ) : ℝ))
          = (ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) / Real.log ((n + 2 : ℕ) : ℝ) := by ring
        _ ≤ (ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) / Real.log (X : ℝ) := hdiv_le
        _ ≤ ν n + (ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) / Real.log (X : ℝ) := by linarith
  have hsum_le :
      (∑ n ∈ S, ν n * shtukaTwinGroundEnergy n) ≤
        ∑ n ∈ S,
          (2 * ν n +
            ((if ¬ Nat.Prime n then ν n * ((n : ℝ) - 1) * shtukaOrdinalf n else 0) +
             (if ¬ Nat.Prime (n + 2) then ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) else 0)) /
              Real.log (X : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    unfold shtukaTwinGroundEnergy
    rw [mul_add, add_div]
    linarith [hrail1 n hn, hrail2 n hn]
  calc (∑ n ∈ S, ν n * shtukaTwinGroundEnergy n)
      ≤ _ := hsum_le
    _ = 2 * (∑ n ∈ S, ν n) +
          ((∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) +
           (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)),
              ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2))) / Real.log (X : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_filter, Finset.sum_filter]

/-- **General Mertens–Selberg Off-Diagonal Dispersion Hypothesis**:
For every threshold `N₀ : ℕ`, there exist window parameters `X B z R : ℕ`, a `z`-sieve survivor set
`S : Finset ℕ` in `[X, B]` (`X ≥ max N₀ 2`, `z ≥ 1`), and a Selberg profile `lam : ℕ → ℝ` supported
on `[1, R]` with positive Selberg survivor mass whose combined composite swapped-Mertens off-diagonal
sum does not exceed `z · ln X · ∑_{n ∈ S} ν_n`. -/
def MertensSelbergOffDiagonalDispersion : Prop :=
  ∀ N₀ : ℕ, ∃ (X B z R : ℕ) (S : Finset ℕ) (lam : ℕ → ℝ),
    N₀ ≤ X ∧ 2 ≤ X ∧ 1 ≤ z ∧
    (∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac) ∧
    (∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) ∧
    0 < (∑ n ∈ S, selbergTwinWeight lam n) ∧
    mertensCompositeOffDiag z B S (selbergTwinWeight lam) +
      mertensShiftedCompositeOffDiag z (B + 2) S (selbergTwinWeight lam) ≤
      (z : ℝ) * Real.log (X : ℝ) * (∑ n ∈ S, selbergTwinWeight lam n)

/-- **Conditional Proof & Vacuity-Free Equivalence (`↔`) for `MertensSelbergOffDiagonalDispersion`**:
`MertensSelbergOffDiagonalDispersion` holds if and only if `TwinPrimeConjecture` holds. -/
theorem twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion :
    TwinPrimeConjecture ↔ MertensSelbergOffDiagonalDispersion := by
  refine ⟨?_, ?_⟩
  · intro hTwin N₀
    obtain ⟨p, hp_ge, hp, hp2⟩ := hTwin (max N₀ 3)
    let lam : ℕ → ℝ := fun d => if d = 1 then 1 else 0
    have hsupp : ∀ d : ℕ, (d = 0 ∨ 1 < d) → lam d = 0 := by
      intro d hd
      dsimp [lam]
      have hne : d ≠ 1 := by omega
      simp [hne]
    have hS : ∀ n ∈ ({p} : Finset ℕ),
        p ≤ n ∧ n ≤ p ∧ 2 < n.minFac ∧ 2 < (n + 2).minFac := by
      intro n hn
      rw [Finset.mem_singleton] at hn
      rw [hn, hp.minFac_eq, hp2.minFac_eq]
      have hp3 : 3 ≤ p := le_trans (le_max_right N₀ 3) hp_ge
      omega
    have hwt_p : selbergTwinWeight lam p = 1 := by
      rw [(selbergTwinWeight_bilinear_lcm_expansion hsupp (by linarith [hp.two_le])).2]
      simp [lam]
    refine ⟨p, p, 2, 1, {p}, lam, le_trans (le_max_left N₀ 3) hp_ge, hp.two_le, by omega,
      hS, hsupp, ?_, ?_⟩
    · simp [hwt_p]
    · have hS1 : ∀ n ∈ ({p} : Finset ℕ), 2 ≤ n ∧ n ≤ p ∧ 2 < n.minFac :=
        fun n hn => ⟨le_trans hp.two_le (hS n hn).1, (hS n hn).2.1, (hS n hn).2.2.1⟩
      have hS2 : ∀ n ∈ ({p} : Finset ℕ), 2 ≤ n ∧ n + 2 ≤ p + 2 ∧ 2 < (n + 2).minFac :=
        fun n hn => ⟨le_trans hp.two_le (hS n hn).1, Nat.add_le_add_right (hS n hn).2.1 2, (hS n hn).2.2.2⟩
      rw [(swapped_mertens_diagonal_offDiagonal_split 2 p {p} (selbergTwinWeight lam) hS1).1,
        swapped_mertens_shifted_offDiagonal_eq 2 (p + 2) {p} (selbergTwinWeight lam) hS2]
      have he1 : ({p} : Finset ℕ).filter (fun n => ¬ Nat.Prime n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        rw [Finset.mem_singleton] at hn
        rw [hn]
        exact not_not.mpr hp
      have he2 : ({p} : Finset ℕ).filter (fun n => ¬ Nat.Prime (n + 2)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        rw [Finset.mem_singleton] at hn
        rw [hn]
        exact not_not.mpr hp2
      rw [he1, he2, Finset.sum_empty, Finset.sum_empty, add_zero, Finset.sum_singleton, hwt_p]
      have hlog_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp.one_lt)
      positivity
  · intro hDisp
    apply twinPrimeConjecture_of_shtuka_groundState_average
    intro N₀
    rcases hDisp N₀ with ⟨X, B, z, R, S, lam, hN₀X, hX2, hz1, hS, _hsupp, hmass, hoff⟩
    refine ⟨z, S, selbergTwinWeight lam, hz1, ?_, ?_, hmass, ?_⟩
    · intro n hn
      rcases hS n hn with ⟨hXn, _, hzn, hzn2⟩
      exact ⟨le_trans hN₀X hXn, le_trans hX2 hXn, hzn, hzn2⟩
    · intro n _
      exact selbergTwinWeight_nonneg lam n
    · have hctrl := mertens_offDiagonal_controls_twinGroundEnergy hX2 hS
        (fun n _ => selbergTwinWeight_nonneg lam n)
      have hlogX_pos : 0 < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hdiv :
          (mertensCompositeOffDiag z B S (selbergTwinWeight lam) +
            mertensShiftedCompositeOffDiag z (B + 2) S (selbergTwinWeight lam)) /
            Real.log (X : ℝ) ≤
          (z : ℝ) * (∑ n ∈ S, selbergTwinWeight lam n) := by
        rw [div_le_iff₀ hlogX_pos]
        linarith
      linarith

/-- **Level-of-Distribution `θ = 1 / 2` Threshold Dichotomy for Swapped Mertens–Selberg Moduli**:
1. **Bombieri–Vinogradov (`θ ≤ 1 / 2`) Obstruction**: For every `θ ≤ 1 / 2`, every `X ≥ 1`, every
   sub-square-root sieve cutoff `z ≥ 1` (`(z + 1)^2 ≤ X`), and every nontrivial Selberg support
   `R ≥ 2`, `X^θ < (2 X / z) · R^2` (so no sub-square-root cutoff `z` and nontrivial Selberg support
   `R ≥ 2` can fit the swapped-Mertens composite progression modulus inside `X^θ` when `θ ≤ 1 / 2`);
2. **Beyond-Square-Root (`θ > 1 / 2`) Admissibility & Main-Term Beat**: For every `θ > 1 / 2`, every
   Mertens main-term constant `C_M > 0`, and every threshold `N₀ : ℕ`, there exist `X ≥ max N₀ 4`,
   `z ≥ 2`, and Selberg support `R ≥ max N₀ 2` satisfying **all three** conditions simultaneously:
   - `(z + 1)^2 ≤ X` (strictly sub-square-root sieve cutoff—non-circular);
   - `(2 X / z) · R^2 ≤ X^θ` (combined swapped Mertens–Selberg bilinear modulus fits inside `X^θ`);
   - `C_M · X / z ≤ (1 / 4) · z · ln X` (swapped Mertens composite main term is beaten by `(1/4) z ln X`). -/
theorem level_of_distribution_gt_half_threshold_dichotomy :
    (∀ {θ : ℝ} {X z R : ℕ},
      θ ≤ 1 / 2 → 1 ≤ X → 1 ≤ z → 2 ≤ R → (z + 1) ^ 2 ≤ X →
      (X : ℝ) ^ θ < (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2) ∧
    (∀ {θ C_M : ℝ}, 1 / 2 < θ → 0 < C_M → ∀ N₀ : ℕ,
      ∃ X z R : ℕ,
        max N₀ 4 ≤ X ∧
        2 ≤ z ∧
        max N₀ 2 ≤ R ∧
        (z + 1) ^ 2 ≤ X ∧
        (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ ∧
        C_M * (X : ℝ) / (z : ℝ) ≤ (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro θ X z R hθ hX1 hz1 hR2 hsq
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hpow_le : (X : ℝ) ^ θ ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ
    have hsq_r : ((z : ℝ) + 1) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsq
    have hz_lt_sqrt : (z : ℝ) < Real.sqrt (X : ℝ) := by
      have hle : (z : ℝ) + 1 ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (z : ℝ) + 1)]
        exact Real.sqrt_le_sqrt hsq_r
      linarith
    have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_lt_div : Real.sqrt (X : ℝ) < (X : ℝ) / (z : ℝ) := by
      rw [lt_div_iff₀ hz_pos]
      calc Real.sqrt (X : ℝ) * (z : ℝ)
          < Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
            mul_lt_mul_of_pos_left hz_lt_sqrt hsqrt_pos
        _ = (X : ℝ) := Real.mul_self_sqrt (by positivity)
    have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) ^ 2 := by
      have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      nlinarith
    have hdiv_pos : 0 < (X : ℝ) / (z : ℝ) := div_pos (by positivity) hz_pos
    calc (X : ℝ) ^ θ ≤ Real.sqrt (X : ℝ) := hpow_le
      _ < (X : ℝ) / (z : ℝ) := hsqrt_lt_div
      _ < 8 * ((X : ℝ) / (z : ℝ)) := by linarith
      _ = (2 * (X : ℝ) / (z : ℝ)) * 4 := by ring
      _ ≤ (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hR_ge4 (by positivity)
  · intro θ C_M hθ hCM N₀
    let R : ℕ := max N₀ 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hδ_pos : 0 < 2 * (θ - 1 / 2) * Real.log 2 := by
      have : 0 < θ - 1 / 2 := by linarith
      positivity
    let B_bound : ℝ :=
      max ((max N₀ 4 : ℕ) : ℝ)
        (max ((8 * (R : ℝ) ^ 2) / (2 * (θ - 1 / 2) * Real.log 2))
             ((32 * C_M) / Real.log 2))
    obtain ⟨m, hm_gt⟩ := exists_nat_gt B_bound
    have hm_ge_N4 : max N₀ 4 ≤ m := by
      have hr : ((max N₀ 4 : ℕ) : ℝ) < (m : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hm_gt
      exact_mod_cast le_of_lt hr
    have hm4 : 4 ≤ m := le_trans (le_max_right N₀ 4) hm_ge_N4
    have hm_R : (8 * (R : ℝ) ^ 2) / (2 * (θ - 1 / 2) * Real.log 2) < (m : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
    have hm_CM : (32 * C_M) / Real.log 2 < (m : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
    let X : ℕ := 4 ^ m
    let z : ℕ := 2 ^ (m - 1) - 1
    have hm_le_X : m ≤ X := le_of_lt (lt_pow_of_two_le (by omega : 2 ≤ 4) m)
    have h2_m2_ge4 : 4 ≤ 2 ^ (m - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m - 2)
    have h2_m1_eq : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      have hexp : m - 1 = (m - 2) + 1 := by omega
      rw [hexp, pow_succ']
    have hz_ge_pow : 2 ^ (m - 2) ≤ z := by
      dsimp [z]
      omega
    have hz2 : 2 ≤ z := le_trans (by omega : 2 ≤ 4) (le_trans h2_m2_ge4 hz_ge_pow)
    have hzp1_sq_le_X : (z + 1) ^ 2 ≤ X := by
      have hzp1 : z + 1 = 2 ^ (m - 1) := by
        dsimp [z]
        omega
      rw [hzp1]
      dsimp [X]
      calc (2 ^ (m - 1)) ^ 2 = 2 ^ ((m - 1) * 2) := (pow_mul 2 (m - 1) 2).symm
        _ = 2 ^ (2 * (m - 1)) := by rw [mul_comm]
        _ = (2 ^ 2) ^ (m - 1) := pow_mul 2 2 (m - 1)
        _ = 4 ^ (m - 1) := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hX_cast : (X : ℝ) = (2 : ℝ) ^ (2 * m) := by
      dsimp [X]
      push_cast
      calc (4 : ℝ) ^ m = ((2 : ℝ) ^ 2) ^ m := by norm_num
        _ = (2 : ℝ) ^ (2 * m) := (pow_mul (2 : ℝ) 2 m).symm
    have hlogX : Real.log (X : ℝ) = 2 * (m : ℝ) * Real.log 2 := by
      rw [hX_cast, Real.log_pow]
      push_cast
      ring
    have hz_pos_r : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hz_ge_r : (2 : ℝ) ^ (m - 2) ≤ (z : ℝ) := by exact_mod_cast hz_ge_pow
    have hquot_X_z : (X : ℝ) / (z : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
      rw [div_le_iff₀ hz_pos_r, hX_cast]
      have hpow_split : (2 : ℝ) ^ (2 * m) = (4 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (m - 2) := by
        have hexp : 2 * m = 2 + m + (m - 2) := by omega
        rw [hexp, pow_add, pow_add]
        norm_num
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_left hz_ge_r (by positivity)
    have hmod_le : (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ := by
      have hlhs :
          (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 ≤ (8 * (R : ℝ) ^ 2) * (2 : ℝ) ^ m := by
        calc (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2
            = 2 * ((X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 := by ring
          _ ≤ 2 * (4 * (2 : ℝ) ^ m) * (R : ℝ) ^ 2 := by
              nlinarith [hquot_X_z, sq_nonneg (R : ℝ)]
          _ = (8 * (R : ℝ) ^ 2) * (2 : ℝ) ^ m := by ring
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hX_pos : (0 : ℝ) < (X : ℝ) := by rw [hX_cast]; positivity
      have hrpow_eq :
          (X : ℝ) ^ θ =
            (2 : ℝ) ^ m * Real.exp (2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2) := by
        rw [Real.rpow_def_of_pos hX_pos, hlogX]
        have hexp2m : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
          rw [← Real.exp_log h2m_pos, Real.log_pow]
        rw [hexp2m, ← Real.exp_add]
        congr 1
        ring
      have hexp_ge : 8 * (R : ℝ) ^ 2 ≤ Real.exp (2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2) := by
        have hmul_gt : 8 * (R : ℝ) ^ 2 < 2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2 := by
          have h1 := (div_lt_iff₀ hδ_pos).mp hm_R
          linarith
        have hlin_exp := Real.add_one_le_exp (2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2)
        linarith
      rw [hrpow_eq]
      calc (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2
          ≤ (8 * (R : ℝ) ^ 2) * (2 : ℝ) ^ m := hlhs
        _ ≤ Real.exp (2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2) * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hexp_ge (le_of_lt h2m_pos)
        _ = (2 : ℝ) ^ m * Real.exp (2 * (m : ℝ) * (θ - 1 / 2) * Real.log 2) := mul_comm _ _
    have hmain_beat :
        C_M * (X : ℝ) / (z : ℝ) ≤ (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ) := by
      have hlhs : C_M * (X : ℝ) / (z : ℝ) ≤ (4 * C_M) * (2 : ℝ) ^ m := by
        calc C_M * (X : ℝ) / (z : ℝ) = C_M * ((X : ℝ) / (z : ℝ)) := by ring
          _ ≤ C_M * (4 * (2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hquot_X_z (le_of_lt hCM)
          _ = (4 * C_M) * (2 : ℝ) ^ m := by ring
      have h2m_split : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
        have hexp : m = 2 + (m - 2) := by omega
        rw [hexp, pow_add]
        norm_num
      have hcm_lt : 32 * C_M < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hm_CM
      have hrhs : (4 * C_M) * (2 : ℝ) ^ m ≤ (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ) := by
        rw [hlogX, h2m_split]
        have h2m2_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 2) := by positivity
        have hlogX_nn : 0 ≤ 2 * (m : ℝ) * Real.log 2 := by positivity
        calc (4 * C_M) * (4 * (2 : ℝ) ^ (m - 2))
            = (16 * C_M) * (2 : ℝ) ^ (m - 2) := by ring
          _ ≤ ((1 / 2 : ℝ) * (m : ℝ) * Real.log 2) * (2 : ℝ) ^ (m - 2) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt h2m2_pos)
              linarith
          _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 2) * (2 * (m : ℝ) * Real.log 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (z : ℝ) * (2 * (m : ℝ) * Real.log 2) := by
              nlinarith
      exact le_trans hlhs hrhs
    exact ⟨X, z, R, le_trans hm_ge_N4 hm_le_X, hz2, le_rfl, hzp1_sq_le_X, hmod_le, hmain_beat⟩

/-- **Explicit Elliott–Halberstam / Level-of-Distribution `θ` Shtuka Dispersion Hypothesis**:
For every dyadic window `[X, 2 X]` (`X ≥ 4`), strictly sub-square-root sieve cutoff `z ≥ 2`
(`(z + 1)^2 ≤ X`), and Selberg sieve support `R ≥ 2` whose combined swapped-Mertens bilinear
progression modulus satisfies `((2 X / z) · R^2) ≤ X^θ`, there exists a Selberg profile
`lam : ℕ → ℝ` supported on `[1, R]` with positive survivor mass across
`S = (Icc X (2 X)).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)` such that each rail's
composite swapped-Mertens sum (`(n - 1) f(n)` and `(n + 1) f(n + 2)`) is bounded by the Mertens
composite main term `C_M · X / z` plus a dispersion remainder `(1 / 4) · z · ln X` times
`∑_{n ∈ S} selbergTwinWeight lam n`. -/
def ElliottHalberstamShtukaDispersion (θ C_M : ℝ) : Prop :=
  ∀ (X z R : ℕ),
    4 ≤ X →
    2 ≤ z →
    2 ≤ R →
    (z + 1) ^ 2 ≤ X →
    (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ →
    let S := (Finset.Icc X (2 * X)).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)
    ∃ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) ∧
      0 < (∑ n ∈ S, selbergTwinWeight lam n) ∧
      mertensCompositeOffDiag z (2 * X) S (selbergTwinWeight lam) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (∑ n ∈ S, selbergTwinWeight lam n) ∧
      mertensShiftedCompositeOffDiag z (2 * X + 2) S (selbergTwinWeight lam) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (∑ n ∈ S, selbergTwinWeight lam n)

/-- **Conditional Proof of `TwinPrimeConjecture` from Level-of-Distribution `θ > 1 / 2` Dispersion
on `(n - 1) f(n)`**:
For **any** level of distribution `θ > 1 / 2` and Mertens main-term constant `C_M > 0`,
`ElliottHalberstamShtukaDispersion θ C_M` implies `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion
    {θ C_M : ℝ} (hθ : 1 / 2 < θ) (hCM : 0 < C_M)
    (hEH : ElliottHalberstamShtukaDispersion θ C_M) :
    TwinPrimeConjecture := by
  apply twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion.mpr
  intro N₀
  obtain ⟨X, z, R, hX_ge, hz2, hR_ge, hsq, hmod, hbeat⟩ :=
    level_of_distribution_gt_half_threshold_dichotomy.2 hθ hCM N₀
  have hX4 : 4 ≤ X := le_trans (le_max_right N₀ 4) hX_ge
  have hR2 : 2 ≤ R := le_trans (le_max_right N₀ 2) hR_ge
  let S := (Finset.Icc X (2 * X)).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)
  obtain ⟨lam, hsupp, hmass, hoff1, hoff2⟩ := hEH X z R hX4 hz2 hR2 hsq hmod
  refine ⟨X, 2 * X, z, R, S, lam, le_trans (le_max_left N₀ 4) hX_ge, by omega, by omega,
    ?_, hsupp, hmass, ?_⟩
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hzn, hzn2⟩
    exact ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2, hzn, hzn2⟩
  · have hmass_nn : 0 ≤ ∑ n ∈ S, selbergTwinWeight lam n := le_of_lt hmass
    calc mertensCompositeOffDiag z (2 * X) S (selbergTwinWeight lam) +
            mertensShiftedCompositeOffDiag z (2 * X + 2) S (selbergTwinWeight lam)
        ≤ 2 * (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
            (∑ n ∈ S, selbergTwinWeight lam n) := by linarith
      _ ≤ ((z : ℝ) * Real.log (X : ℝ)) * (∑ n ∈ S, selbergTwinWeight lam n) := by
          apply mul_le_mul_of_nonneg_right _ hmass_nn
          linarith

/-- **Pure-Progression Cube-Root (`B + 2 < (z + 1)^3`) Conditional Proof on the `(5, 7) mod 12`
Biquadratic Shtuka-Parallax Sector**:
If for every `N₀ : ℕ` there exist `X B z : ℕ` with `max N₀ 2 ≤ X`, `3 ≤ z`, and **cube-root**
cutoff **`B + 2 < (z + 1)^3`** (`z > (B + 2)^(1/3)`), together with nonnegative weights `ν : ℕ → ℝ`
of positive mass on `S₅ = (Icc X B).filter (fun n => n % 12 = 5 ∧ z < n.minFac ∧ z < (n + 2).minFac)`
whose pure-progression `(5, 7) mod 12` swapped Mertens sums satisfy
`∑_{n ∈ S₅} ν(n) ((n - 1) f_{≠ 5}(n) + (n + 1) f_{≠ 7}(n + 2)) ≤ ((z + 1) / 3) · ln X · ∑_{n ∈ S₅} ν(n)`,
then there exist arbitrarily large twin prime pairs `(p, p + 2)` in the `(5, 7) mod 12` progression
(and hence `TwinPrimeConjecture` holds). -/
theorem twinPrimeConjecture_of_biquadratic_cubeRoot_dispersion
    (hCube : ∀ N₀ : ℕ, ∃ (X B z : ℕ) (ν : ℕ → ℝ),
      max N₀ 2 ≤ X ∧ 3 ≤ z ∧ B + 2 < (z + 1) ^ 3 ∧
      let S₅ := (Finset.Icc X B).filter
        (fun n => n % 12 = 5 ∧ z < n.minFac ∧ z < (n + 2).minFac)
      (∀ n ∈ S₅, 0 ≤ ν n) ∧
      0 < (∑ n ∈ S₅, ν n) ∧
      (∑ n ∈ S₅,
        ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n +
               ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) ≤
        (((z : ℝ) + 1) / 3) * Real.log (X : ℝ) * (∑ n ∈ S₅, ν n)) :
    (∀ N₀ : ℕ, ∃ p : ℕ, N₀ ≤ p ∧ p % 12 = 5 ∧ TwinPrimePair p) ∧
    TwinPrimeConjecture := by
  have h57 : ∀ N₀ : ℕ, ∃ p : ℕ, N₀ ≤ p ∧ p % 12 = 5 ∧ TwinPrimePair p := by
    intro N₀
    obtain ⟨X, B, z, ν, hX_ge, hz3, hcube, hν_nn, hν_pos, hsum_le⟩ := hCube N₀
    let S₅ := (Finset.Icc X B).filter
      (fun n => n % 12 = 5 ∧ z < n.minFac ∧ z < (n + 2).minFac)
    have hX2 : 2 ≤ X := le_trans (le_max_right N₀ 2) hX_ge
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    by_contra hnone
    push_neg at hnone
    obtain ⟨n₀, hn₀_mem, hν_n₀_pos⟩ : ∃ n₀ ∈ S₅, 0 < ν n₀ := by
      by_contra hall_le
      push_neg at hall_le
      have hzero : (∑ n ∈ S₅, ν n) = 0 :=
        Finset.sum_eq_zero fun n hn => le_antisymm (hall_le n hn) (hν_nn n hn)
      linarith
    have henergy_upper :
        (∑ n ∈ S₅, ν n * biquadraticTwinParallaxEnergy n) ≤
          (((z : ℝ) + 1) / 3) * (∑ n ∈ S₅, ν n) := by
      have hpt : ∀ n ∈ S₅,
          ν n * biquadraticTwinParallaxEnergy n ≤
            (ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n +
                    ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) /
              Real.log (X : ℝ) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, _, _, _⟩
        have hnX : X ≤ n := (Finset.mem_Icc.mp hIcc).1
        have hn2 : 2 ≤ n := le_trans hX2 hnX
        have hνn : 0 ≤ ν n := hν_nn n hn
        have hlog1 : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hX_pos (by exact_mod_cast hnX)
        have hlog2 : Real.log (X : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ n + 2))
        have hnum1_nn : 0 ≤ ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          exact mul_nonneg hνn (mul_nonneg (by linarith) (shtukaMod12Defect_nonneg 5 n))
        have hnum2_nn : 0 ≤ ν n * (((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2)) :=
          mul_nonneg hνn (mul_nonneg (by positivity) (shtukaMod12Defect_nonneg 7 (n + 2)))
        have hd1 := div_le_div_of_nonneg_left hnum1_nn hlogX_pos hlog1
        have hd2 := div_le_div_of_nonneg_left hnum2_nn hlogX_pos hlog2
        unfold biquadraticTwinParallaxEnergy
        calc ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n / Real.log (n : ℝ) +
                ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2) / Real.log ((n + 2 : ℕ) : ℝ))
            = (ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n)) / Real.log (n : ℝ) +
                (ν n * (((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) /
                  Real.log ((n + 2 : ℕ) : ℝ) := by ring
          _ ≤ (ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n)) / Real.log (X : ℝ) +
                (ν n * (((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) /
                  Real.log (X : ℝ) := add_le_add hd1 hd2
          _ = (ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n +
                  ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) / Real.log (X : ℝ) := by ring
      have h1 : (∑ n ∈ S₅, ν n * biquadraticTwinParallaxEnergy n) ≤
          (∑ n ∈ S₅, ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n +
              ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) / Real.log (X : ℝ) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum hpt
      have h2 :
          (∑ n ∈ S₅, ν n * (((n : ℝ) - 1) * shtukaMod12Defect 5 n +
              ((n : ℝ) + 1) * shtukaMod12Defect 7 (n + 2))) / Real.log (X : ℝ) ≤
          (((z : ℝ) + 1) / 3) * (∑ n ∈ S₅, ν n) := by
        rw [div_le_iff₀ hlogX_pos]
        linarith
      exact le_trans h1 h2
    have hpoint_ge : ∀ n ∈ S₅,
        ν n * (((z : ℝ) + 1) / 3) ≤ ν n * biquadraticTwinParallaxEnergy n := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hmod5, hzn, hzn2⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hnX, hnB⟩
      have hN₀_le : N₀ ≤ n := le_trans (le_max_left N₀ 2) (le_trans hX_ge hnX)
      have hnot_twin : ¬ TwinPrimePair n := hnone n hN₀_le hmod5
      have hgap := biquadratic_parallax_cubeRoot_semiprime_gap_and_limits.2.1
        hz3 (le_trans hX2 hnX) hnB hmod5 hzn hzn2 hcube hnot_twin
      exact mul_le_mul_of_nonneg_left (le_of_lt hgap) (hν_nn n hn)
    have hstrict_n₀ :
        ν n₀ * (((z : ℝ) + 1) / 3) < ν n₀ * biquadraticTwinParallaxEnergy n₀ := by
      rcases Finset.mem_filter.mp hn₀_mem with ⟨hIcc, hmod5, hzn, hzn2⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hnX, hnB⟩
      have hN₀_le : N₀ ≤ n₀ := le_trans (le_max_left N₀ 2) (le_trans hX_ge hnX)
      have hnot_twin : ¬ TwinPrimePair n₀ := hnone n₀ hN₀_le hmod5
      have hgap := biquadratic_parallax_cubeRoot_semiprime_gap_and_limits.2.1
        hz3 (le_trans hX2 hnX) hnB hmod5 hzn hzn2 hcube hnot_twin
      exact mul_lt_mul_of_pos_left hgap hν_n₀_pos
    have hsum_gt :
        (((z : ℝ) + 1) / 3) * (∑ n ∈ S₅, ν n) <
          ∑ n ∈ S₅, ν n * biquadraticTwinParallaxEnergy n := by
      calc (((z : ℝ) + 1) / 3) * (∑ n ∈ S₅, ν n)
          = ∑ n ∈ S₅, ν n * (((z : ℝ) + 1) / 3) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => mul_comm _ _
        _ < ∑ n ∈ S₅, ν n * biquadraticTwinParallaxEnergy n :=
            Finset.sum_lt_sum hpoint_ge ⟨n₀, hn₀_mem, hstrict_n₀⟩
    linarith
  refine ⟨h57, fun N₀ => ?_⟩
  obtain ⟨p, hp_ge, _, htwin⟩ := h57 N₀
  exact ⟨p, hp_ge, htwin⟩

end

end F1.ThetaLinkModel
