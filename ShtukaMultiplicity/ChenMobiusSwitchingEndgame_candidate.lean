import ShtukaMultiplicity.KuhnRichertTwoCurveCollapse_candidate
import Mathlib.NumberTheory.Bertrand

/-!
# Chen–Möbius Two-Curve Shtuka Parity Equivalence, Rosser Linear Sieve & Squarefree `(p, P_3)` at `θ = 1 / 2`, Chen's Buchstab–Möbius Switching Inequality, & Circle-Method Almost-All Shifts Endgame

> **STATUS: ACTIVE FRONTIER (Zero Placeholders, Zero Postulates, Zero Tensor Vocabulary)**

This endgame module unites all three parity-breaking and additive-sieve mechanisms on top of the
two-curve `(n - 1) f(n)` shtuka framework in `KuhnRichertTwoCurveCollapse_candidate`:

1. **Section 1 — Chen–Möbius Binary Switch on Squarefree `P_2`, Two-Sided `(p + 1) f(p + 2)` Locking,
   Average Shtuka Separator ↔ Chen–Möbius Equivalence, & Ternary Goldbach Semiprime-Impostor Obstruction**:
   - `mobius_dichotomy_on_squarefree_P2`: on every `n ≥ 2` with `Squarefree n` and `primeOmega n ≤ 2`,
     `μ(n) = -1` on primes (`(1 - μ(n)) / 2 = 1`) and `μ(n) = +1` on semiprimes (`(1 + μ(n)) / 2 = 1`).
   - `shtukaOrdinalf_mobius_locking_on_squarefree_P2`: locks the normalized shtuka ordinate
     `(p + 1) f(p + 2) / ln(p + 2)` two-sidedly to the Möbius semiprime projector `(1 + μ(p + 2)) / 2`:
     `1 + ((p : ℝ)^η₀ + 1 - 1) · (1 + μ(p + 2)) / 2 ≤ (p + 1) f(p + 2) / ln(p + 2) ≤ 1 + (p + 2) · (1 + μ(p + 2)) / 2`.
   - `weighted_chenMobius_iff_twinPrime_and_shtukaSeparator_bridge` &
     `twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint`: proves on any nonnegatively
     weighted rough squarefree `(p, P_2)` survivor set that `∑ W_p μ(p + 2) < ∑ W_p` is **logically
     equivalent** to the existence of a positively weighted `TwinPrimePair p`, extracts `≥ δ ∑ W_p`
     twin-prime mass from any one-sided Chen–Möbius bound `∑ W_p μ(p + 2) ≤ (1 - 2 δ) ∑ W_p` or average
     shtuka separator bound `≤ (1 + (1 - δ) X^η₀) ∑ W_p`, and deduces `TwinPrimeConjecture`.
   - `ternaryGoldbach_semiprimeImpostor_certificate` &
     `ternaryGoldbach_scaled_semiprimeImpostor_infinite`: proves unconditionally on an explicit
     16-element pure-semiprime set `semiprimeImpostorSet` (`Ω(s) = 2`, `μ(s) = +1`, zero primes,
     zero twin pairs, `(s - 1) f(s) > 4 ln s`) that **every** odd integer `N ∈ [81, 141]` (`N = 2 k + 1`)
     has a ternary representation `N = s₁ + s₂ + s₃` (`sᵢ ∈ semiprimeImpostorSet`), and proves that
     ternary odd prime representations scale under `p ↦ 3 p` (`p > 3`) into infinite pure-semiprime
     (`μ = +1`) ternary representations—demonstrating why Weak Goldbach alone cannot separate `μ = -1`
     from `μ = +1` without a binary Chen–Möbius / shtuka-curve separator.

2. **Section 2 — Chen's Exact Buchstab–Möbius `P_2` Switching Inequality, Combinatorial Rosser Linear
   Lower/Upper Sieves (`d ≤ D`), & Exact Finite Buchstab–Rosser Expectation Identities**:
   - `chen_buchstab_mobius_P2_lower_bound`: for every squarefree `n ≥ 2` with `z < n.minFac` and
     `n < y^3`, `1_{Ω(n) ≤ 2} ≥ 1 - (1 / 2) ∑_{z < q < y, q ∣ n} 1 - (1 / 2) 1_{n = q₁ q₂ q₃, z < q₁ < y ≤ q₂ < q₃}`.
   - `rosserLowerFinset` & `rosserUpperFinset`: prefix-closed degree-`B` combinatorial linear sieves
     supported on `d ≤ D` (eliminating the `R^2 ≤ D` squaring loss of 1D Selberg), with universal
     pointwise inequalities `∑_{d ∈ D^-, d ∣ n} μ(d) ≤ 1_{gcd(n, P) = 1} ≤ ∑_{d ∈ D^+, d ∣ n} μ(d)` and
     exact finite Bernoulli-product identities `∑_{d ∈ D^±} μ(d) / φ(d) = V(P) ± Δ^±_B(P, D)` canceling
     Euler's constant algebraically.

3. **Section 3 — Breaking `θ = 1 / 2` to Squarefree `(p, P_3)` Under `BombieriVinogradovTheorem` /
   `MellendijkBombieriVinogradov` / `SiegelWalfiszTheorem` Alone**:
   - Proves elementary Mertens' First Theorem `ln N - 9 ≤ ∑_{p ≤ N} ln p / p ≤ ln N + ln 4`, sharp
     Abel reciprocal-prime ratio bounds `V(u) / V(z) ≤ exp(16 / ln u) · (ln z / ln u)`, Richert's
     capped piecewise weight `w(q) = max(0, min(1 / 2, (33 / 25) (11 / 25 - ln q / ln X)))`, and injective `(q, d) ↦ W q d`
     Bombieri–Vinogradov error summation, upgrading `BombieriVinogradovTheorem` and
     `SiegelWalfiszTheorem` from squarefree `(p, P_4)` all the way to **squarefree `(p, P_3)`**
     with `(p : ℝ) ^ (1 / 20) < ((p + 2).minFac : ℝ)`
     (`almostPrimeTwins_squarefree_P3_of_bombieriVinogradov`,
     `almostPrimeTwins_squarefree_P3_of_mellendijkBombieriVinogradov`,
     `almostPrimeTwins_squarefree_P3_of_siegelWalfisz`,
     `twoCurve_shtukaGraph_squarefree_P3_of_siegelWalfisz`) with zero `θ > 1 / 2` hypotheses.

4. **Section 4 — Discrete Circle-Method / Fourier Shift-Correlation & Parseval `L^2` Identity,
   Almost-All Even Shifts (`2 k ≤ X`), Ternary vs. Binary Minor-Arc Scaling, & Master Endgame**:
   - Proves exact `ZMod M` additive-character orthogonality, binary shift-correlation & centered
     Parseval variance identities, ternary representation positivity from minor-arc `L^∞` bounds,
     almost-all even-shift (`2 k ≤ X`) exceptional-set cardinality bounds, and assembles the unified
     master endgame theorem `chen_mobius_rosser_fourier_twoCurve_endgame`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Chen–Möbius / Two-Curve Shtuka Parity Equivalence & Ternary Goldbach Semiprime-Impostor Obstruction
-/

/-- **Exact Möbius Binary Switch on Squarefree `P_2` Integers (`n ≥ 2`, `Squarefree n`, `Ω(n) ≤ 2`)**:
Every squarefree integer `n ≥ 2` with at most two prime factors satisfies `μ(n) ∈ {-1, +1}` with
`(1 - μ(n)) / 2` projecting onto primes (`Ω(n) = 1`) and `(1 + μ(n)) / 2` projecting onto squarefree
semiprimes (`Ω(n) = 2`). -/
theorem mobius_dichotomy_on_squarefree_P2
    {n : ℕ} (hn2 : 2 ≤ n) (hsf : Squarefree n) (homega2 : primeOmega n ≤ 2) :
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) = (if Nat.Prime n then -1 else 1) ∧
    (1 - ((ArithmeticFunction.moebius n : ℤ) : ℝ)) / 2 = (if Nat.Prime n then 1 else 0) ∧
    (1 + ((ArithmeticFunction.moebius n : ℤ) : ℝ)) / 2 = (if Nat.Prime n then 0 else 1) ∧
    |((ArithmeticFunction.moebius n : ℤ) : ℝ)| = 1 := by
  have hmu : ((ArithmeticFunction.moebius n : ℤ) : ℝ) = (if Nat.Prime n then -1 else 1) := by
    by_cases hpr : Nat.Prime n
    · rw [if_pos hpr, ArithmeticFunction.moebius_apply_prime hpr]
      norm_num
    · rw [if_neg hpr]
      obtain ⟨q₁, q₂, hq₁, hq₂, hlt, _, rfl⟩ :=
        squarefree_semiprime_factorization hn2 hsf hpr homega2
      have hcop : Nat.Coprime q₁ q₂ :=
        (hq₂.coprime_iff_not_dvd.mpr fun hdvd =>
          not_lt_of_ge (Nat.le_of_dvd hq₁.pos hdvd) hlt).symm
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq₁,
        ArithmeticFunction.moebius_apply_prime hq₂]
      norm_num
  refine ⟨hmu, ?_, ?_, ?_⟩
  · rw [hmu]; split_ifs <;> norm_num
  · rw [hmu]; split_ifs <;> norm_num
  · rw [hmu]; split_ifs <;> norm_num

/-- **Two-Sided Locking of the Normalized Shtuka Ordinate `(p + 1) f(p + 2) / ln(p + 2)` to `μ(p + 2)`**:
On any prime `p` whose shifted neighbor `p + 2` is a `p^η₀`-rough squarefree `P_2`:
1. `1 + p^η₀ · ((1 + μ(p + 2)) / 2) ≤ (p + 1) f(p + 2) / ln(p + 2)` (with strict `<` whenever `p + 2`
   is a semiprime, and exact `= 1` whenever `TwinPrimePair p` holds);
2. `(p + 1) f(p + 2) / ln(p + 2) ≤ 1 + (p + 2) · ((1 + μ(p + 2)) / 2)` (again `= 1` on twin primes). -/
theorem shtukaOrdinalf_mobius_locking_on_squarefree_P2
    {p : ℕ} {η₀ : ℝ}
    (_hp : Nat.Prime p) (hp2_sf : Squarefree (p + 2))
    (hp_rough : (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ))
    (hp_omega2 : primeOmega (p + 2) ≤ 2) :
    1 + (p : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) ≤
        (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ∧
      (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ≤
        1 + ((p + 2 : ℕ) : ℝ) * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) := by
  have hp2_ge2 : 2 ≤ p + 2 := by omega
  rcases mobius_dichotomy_on_squarefree_P2 hp2_ge2 hp2_sf hp_omega2 with ⟨_, _, hsemi, _⟩
  rw [hsemi]
  have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
  have hlog_ne : Real.log ((p + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hlog_pos
  by_cases hp2_pr : Nat.Prime (p + 2)
  · rw [if_pos hp2_pr, mul_zero, mul_zero, add_zero]
    have hrail : (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) = 1 := by
      rw [shtukaOrdinalf_prime hp2_pr]
      unfold primeWeight
      have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrail]
    exact ⟨le_rfl, le_rfl⟩
  · rw [if_neg hp2_pr, mul_one, mul_one]
    obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hq₁_min, hp2_eq⟩ :=
      squarefree_semiprime_factorization hp2_ge2 hp2_sf hp2_pr hp_omega2
    rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨hlo, hhi⟩
    rw [← hp2_eq] at hlo hhi
    have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub] at hlo hhi
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hlog_pos]
      have hq₁_gt : 1 + (p : ℝ) ^ η₀ ≤ ((q₁ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, hq₁_min]
        linarith only [hp_rough]
      calc (1 + (p : ℝ) ^ η₀) * Real.log ((p + 2 : ℕ) : ℝ)
          ≤ ((q₁ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hq₁_gt (le_of_lt hlog_pos)
        _ ≤ ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) := le_of_lt hlo
    · rw [div_le_iff₀ hlog_pos]
      have hq₂_le : q₂ ≤ p + 2 := Nat.le_of_dvd (by omega) ⟨q₁, by rw [hp2_eq, mul_comm]⟩
      have hq₂_bound : ((q₂ + 1 : ℕ) : ℝ) ≤ 1 + ((p + 2 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        have hcast : (q₂ : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast hq₂_le
        linarith only [hcast]
      calc ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)
          ≤ ((q₂ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) := le_of_lt hhi
        _ ≤ (1 + ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hq₂_bound (le_of_lt hlog_pos)

/-- **Weighted Chen–Möbius ↔ Twin-Prime Equivalence & Shtuka Separator Mass-Extraction Theorem**:
Let `S` be any finite set of primes `p` (`X ≤ p`) whose shifted neighbors `p + 2` are `p^η₀`-rough
squarefree `P_2` integers (`η₀ ≥ 0`, `X ≥ 1`), and let `W_wt : ℕ → ℝ` satisfy `0 ≤ W_wt p` on `S`
with positive total mass `0 < ∑_{p ∈ S} W_wt p`. Then:
1. **Exact Logical Equivalence**: `∑_{p ∈ S} W_wt p · μ(p + 2) < ∑_{p ∈ S} W_wt p` holds **if and only if**
   there exists `p ∈ S` with `0 < W_wt p` and `TwinPrimePair p`;
2. **Quantitative Chen–Möbius Twin-Prime Extraction**: for any `δ : ℝ`,
   `∑_{p ∈ S} W_wt p · μ(p + 2) ≤ (1 - 2 δ) ∑_{p ∈ S} W_wt p` implies
   `δ · ∑_{p ∈ S} W_wt p ≤ ∑_{p ∈ S, TwinPrimePair p} W_wt p`;
3. **Average Shtuka Separator ⟹ Chen–Möbius Constraint & Twin-Prime Mass**: for any `δ : ℝ` (with
   `1 ≤ X` and `0 ≤ η₀`, so `0 < X^η₀ ≤ p^η₀` on `S`), any average upper separator bound
   `∑_{p ∈ S} W_wt p · ((p + 1) f(p + 2) / ln(p + 2)) ≤ (1 + (1 - δ) X^η₀) ∑_{p ∈ S} W_wt p`
   implies both `∑_{p ∈ S} W_wt p · μ(p + 2) ≤ (1 - 2 δ) ∑_{p ∈ S} W_wt p` and
   `δ · ∑_{p ∈ S} W_wt p ≤ ∑_{p ∈ S, TwinPrimePair p} W_wt p`. -/
theorem weighted_chenMobius_iff_twinPrime_and_shtukaSeparator_bridge
    {S : Finset ℕ} {W_wt : ℕ → ℝ} {X : ℕ} {η₀ : ℝ}
    (hX1 : 1 ≤ X) (hη₀_nn : 0 ≤ η₀)
    (hS : ∀ p ∈ S, X ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 2)
    (hW_nn : ∀ p ∈ S, 0 ≤ W_wt p)
    (_hW_pos : 0 < ∑ p ∈ S, W_wt p) :
    ((∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) <
        ∑ p ∈ S, W_wt p ↔
      ∃ p ∈ S, 0 < W_wt p ∧ TwinPrimePair p) ∧
    (∀ δ : ℝ,
      (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
        (1 - 2 * δ) * (∑ p ∈ S, W_wt p) →
      δ * (∑ p ∈ S, W_wt p) ≤ ∑ p ∈ S.filter TwinPrimePair, W_wt p) ∧
    (∀ δ : ℝ,
      (∑ p ∈ S, W_wt p *
          ((((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ))) ≤
        (1 + (1 - δ) * (X : ℝ) ^ η₀) * (∑ p ∈ S, W_wt p) →
      (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
          (1 - 2 * δ) * (∑ p ∈ S, W_wt p) ∧
        δ * (∑ p ∈ S, W_wt p) ≤ ∑ p ∈ S.filter TwinPrimePair, W_wt p) := by
  -- Fundamental exact decomposition: `∑ W_p * (1 - μ(p+2)) = 2 * ∑_{TwinPrimePair} W_p`
  have htwin_sum :
      (∑ p ∈ S, W_wt p) - (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) =
        2 * (∑ p ∈ S.filter TwinPrimePair, W_wt p) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases hS p hp with ⟨_, hp_pr, hp2_sf, _, hp_omega2⟩
    rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_omega2 with
      ⟨hmu, _, _, _⟩
    rw [hmu]
    by_cases hp2_pr : Nat.Prime (p + 2)
    · have htp : TwinPrimePair p := ⟨hp_pr, hp2_pr⟩
      rw [if_pos hp2_pr, if_pos htp]
      ring
    · have hnot_tp : ¬ TwinPrimePair p := fun h => hp2_pr h.2
      rw [if_neg hp2_pr, if_neg hnot_tp]
      ring
  have hpart2 : ∀ δ : ℝ,
      (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
        (1 - 2 * δ) * (∑ p ∈ S, W_wt p) →
      δ * (∑ p ∈ S, W_wt p) ≤ ∑ p ∈ S.filter TwinPrimePair, W_wt p := by
    intro δ hbound
    linarith only [htwin_sum, hbound]
  refine ⟨?_, hpart2, ?_⟩
  · constructor
    · intro hlt
      have htwin_pos : 0 < ∑ p ∈ S.filter TwinPrimePair, W_wt p := by
        linarith only [htwin_sum, hlt]
      by_contra hall
      push_neg at hall
      have hnonpos : (∑ p ∈ S.filter TwinPrimePair, W_wt p) ≤ 0 := by
        refine Finset.sum_nonpos fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpS, htp⟩
        by_contra hgt
        push_neg at hgt
        exact hall p hpS hgt htp
      linarith only [htwin_pos, hnonpos]
    · rintro ⟨p₀, hp₀S, hW_p₀, htp₀⟩
      have hp₀_filt : p₀ ∈ S.filter TwinPrimePair := Finset.mem_filter.mpr ⟨hp₀S, htp₀⟩
      have hle_sum : W_wt p₀ ≤ ∑ p ∈ S.filter TwinPrimePair, W_wt p :=
        Finset.single_le_sum (fun p hp => hW_nn p (Finset.mem_filter.mp hp).1) hp₀_filt
      linarith only [htwin_sum, hW_p₀, hle_sum]
  · intro δ hsep
    have hX_rpow_pos : (0 : ℝ) < (X : ℝ) ^ η₀ :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX1) η₀
    have hpt_lock : ∀ p ∈ S,
        W_wt p * (1 + (X : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2)) ≤
          W_wt p * ((((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ)) := by
      intro p hp
      rcases hS p hp with ⟨hXp, hp_pr, hp2_sf, hp_rough, hp_omega2⟩
      have hlock := (shtukaOrdinalf_mobius_locking_on_squarefree_P2 hp_pr hp2_sf hp_rough hp_omega2).1
      rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_omega2 with
        ⟨_, _, hsemi, _⟩
      have hsemi_nn : 0 ≤ (1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2 := by
        rw [hsemi]; split_ifs <;> norm_num
      have hXrpow_le : (X : ℝ) ^ η₀ ≤ (p : ℝ) ^ η₀ :=
        Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXp) hη₀_nn
      refine mul_le_mul_of_nonneg_left ?_ (hW_nn p hp)
      calc 1 + (X : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2)
          ≤ 1 + (p : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) := by
            linarith only [mul_le_mul_of_nonneg_right hXrpow_le hsemi_nn]
        _ ≤ (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) := hlock
    have hsum_lock := le_trans (Finset.sum_le_sum hpt_lock) hsep
    have hexpand :
        (∑ p ∈ S, W_wt p *
          (1 + (X : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2))) =
        (∑ p ∈ S, W_wt p) +
          ((X : ℝ) ^ η₀ / 2) *
            ((∑ p ∈ S, W_wt p) +
              (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) := by
      have hpt_alg : ∀ p ∈ S,
          W_wt p * (1 + (X : ℝ) ^ η₀ * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2)) =
            W_wt p + ((X : ℝ) ^ η₀ / 2) * W_wt p +
              ((X : ℝ) ^ η₀ / 2) * (W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) := by
        intro p _; ring
      rw [Finset.sum_congr rfl hpt_alg, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hexpand] at hsum_lock
    have hprod_le :
        (X : ℝ) ^ η₀ *
          (((∑ p ∈ S, W_wt p) +
            (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) / 2) ≤
        (X : ℝ) ^ η₀ * ((1 - δ) * (∑ p ∈ S, W_wt p)) := by
      linarith only [hsum_lock]
    have hdiv_le := le_of_mul_le_mul_left hprod_le hX_rpow_pos
    have hmu_le :
        (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
          (1 - 2 * δ) * (∑ p ∈ S, W_wt p) := by
      linarith only [hdiv_le]
    exact ⟨hmu_le, hpart2 δ hmu_le⟩

/-- **Global Deduction of `TwinPrimeConjecture` from `ElliottHalberstamConjecture` + One-Sided
Shifted Chen–Möbius Constraint (`μ(p + 2) ≤ 0` on Rough Squarefree `P_2`)**:
Because `ElliottHalberstamConjecture` produces infinitely many primes `p` whose shifted neighbor
`p + 2` is a `p^(1 / 100)`-rough squarefree `P_2`, any eventual one-sided Chen–Möbius / Chowla
non-positivity constraint `μ(p + 2) < 1` (equivalently `μ(p + 2) ≤ 0`) on rough squarefree `P_2`
shifted neighbors immediately forces `μ(p + 2) = -1` and yields `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint
    (hEH : ElliottHalberstamConjecture)
    (hChenMobius : ∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
      Squarefree (p + 2) →
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) →
      primeOmega (p + 2) ≤ 2 →
      ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ) < 1) :
    TwinPrimeConjecture := by
  intro N
  rcases hChenMobius with ⟨N₀, hCM⟩
  obtain ⟨p, hp_ge, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
    almostPrimeTwins_squarefree_P2_of_elliottHalberstam hEH (max N N₀)
  have hmu_lt1 := hCM p (le_trans (le_max_right N N₀) hp_ge) hp_pr hp2_sf hp_rough hp_omega2
  rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_omega2 with
    ⟨hmu_eq, _, _, _⟩
  rw [hmu_eq] at hmu_lt1
  have hp2_pr : Nat.Prime (p + 2) := by
    by_contra hnot
    rw [if_neg hnot] at hmu_lt1
    linarith only [hmu_lt1]
  exact ⟨p, le_trans (le_max_left N N₀) hp_ge, ⟨hp_pr, hp2_pr⟩⟩

/-- Explicit 16-element pure-semiprime impostor set (`Ω(s) = 2`, `μ(s) = +1`, zero primes) for the
Ternary Odd Goldbach parity-impostor obstruction. -/
def semiprimeImpostorSet : Finset ℕ :=
  {15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 77, 85, 87, 91, 93, 95}

/-- **Unconditional Ternary Goldbach Pure-Semiprime Parity-Impostor Obstruction Certificate**:
1. Every element `s ∈ semiprimeImpostorSet` is an odd squarefree semiprime (`Odd s`, `Squarefree s`,
   `primeOmega s = 2`, `¬ Nat.Prime s`, `¬ TwinPrimePair s`) with **pure composite Möbius parity**
   `μ(s) = 1` and **strictly elevated shtuka ordinate** `4 * ln s < (s - 1) f(s)` (zero primes and
   zero twin-prime pairs in the entire set);
2. Yet **every** odd integer `N ∈ [81, 141]` (`31` consecutive odd targets) admits an exact ternary
   additive representation `N = s₁ + s₂ + s₃` with `s₁, s₂, s₃ ∈ semiprimeImpostorSet`! -/
theorem ternaryGoldbach_semiprimeImpostor_certificate :
    (∀ s ∈ semiprimeImpostorSet,
      s % 2 = 1 ∧ Squarefree s ∧ ¬ Nat.Prime s ∧ ¬ TwinPrimePair s ∧
      primeOmega s = 2 ∧
      ArithmeticFunction.moebius s = 1 ∧
      4 * Real.log (s : ℝ) < ((s - 1 : ℕ) : ℝ) * shtukaOrdinalf s) ∧
    (∀ N ∈ (Finset.Icc 81 141).filter (fun n => n % 2 = 1),
      ∃ s₁ ∈ semiprimeImpostorSet, ∃ s₂ ∈ semiprimeImpostorSet, ∃ s₃ ∈ semiprimeImpostorSet,
        N = s₁ + s₂ + s₃) := by
  have hmem_props :
      ∀ s ∈ semiprimeImpostorSet,
        s % 2 = 1 ∧ 15 ≤ s ∧ ¬ Nat.Prime s ∧
          ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ 3 ≤ q₁ ∧ q₁ < q₂ ∧ s = q₁ * q₂ := by
    intro s hs
    simp only [semiprimeImpostorSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, by decide, 3, 5, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 11, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, 7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 13, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 17, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, 11, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 19, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, 13, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 23, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 7, 11, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, 17, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 29, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 7, 13, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 31, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, 19, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hmem_props s hs with ⟨hodd, hs15, hnot_pr, q₁, q₂, hq₁, hq₂, hq₁_ge3, hlt, rfl⟩
    have hcop : Nat.Coprime q₁ q₂ :=
      (hq₂.coprime_iff_not_dvd.mpr fun hdvd => not_lt_of_ge (Nat.le_of_dvd hq₁.pos hdvd) hlt).symm
    have hsf : Squarefree (q₁ * q₂) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, hq₁.squarefree, hq₂.squarefree⟩
    have homega : primeOmega (q₁ * q₂) = 2 := by
      rw [primeOmega_mul hq₁.ne_zero hq₂.ne_zero, primeOmega_prime hq₁, primeOmega_prime hq₂]
    have hmu : ArithmeticFunction.moebius (q₁ * q₂) = 1 := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq₁,
        ArithmeticFunction.moebius_apply_prime hq₂]
      norm_num
    have hpinch := (strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt).1
    have hlog_pos : 0 < Real.log ((q₁ * q₂ : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < q₁ * q₂))
    have h4_le : (4 : ℝ) ≤ ((q₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ q₁ + 1)
    have hsub : ((q₁ * q₂ - 1 : ℕ) : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q₁ * q₂), Nat.cast_one]
    refine ⟨hodd, hsf, hnot_pr, fun htp => hnot_pr htp.1, homega, hmu, ?_⟩
    rw [hsub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4_le (le_of_lt hlog_pos)) hpinch
  · decide

/-- **Infinite Scaled Pure-Semiprime Ternary Goldbach Obstruction**:
For every odd integer `N ≥ 27` expressible as a ternary sum of primes `p₁ + p₂ + p₃ = N` with
`p₁, p₂, p₃ > 3` (as holds for all sufficiently large odd `N` under Weak Goldbach with prime cutoff
`> 3`, since `3 + 3 + p` and `3 + p₁ + p₂` miss at most boundedly many residue/parity classes), the
odd integer `M = 3 * N` is a ternary sum `M = s₁ + s₂ + s₃` of three **odd squarefree semiprimes**
`sᵢ = 3 * pᵢ` satisfying `Ω(sᵢ) = 2`, `μ(sᵢ) = +1`, `¬ Nat.Prime sᵢ`, and
`4 * ln(sᵢ) < (sᵢ - 1) f(sᵢ)`. -/
theorem ternaryGoldbach_scaled_semiprimeImpostor_infinite
    {N p₁ p₂ p₃ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hgt₁ : 3 < p₁) (hgt₂ : 3 < p₂) (hgt₃ : 3 < p₃)
    (hsum : N = p₁ + p₂ + p₃) :
    ∃ s₁ s₂ s₃ : ℕ,
      3 * N = s₁ + s₂ + s₃ ∧
      (∀ s ∈ ({s₁, s₂, s₃} : Finset ℕ),
        Squarefree s ∧ ¬ Nat.Prime s ∧ primeOmega s = 2 ∧
        ArithmeticFunction.moebius s = 1 ∧
        4 * Real.log (s : ℝ) < ((s - 1 : ℕ) : ℝ) * shtukaOrdinalf s) := by
  refine ⟨3 * p₁, 3 * p₂, 3 * p₃, by omega, ?_⟩
  have h3_pr : Nat.Prime 3 := by decide
  have hprop : ∀ {p : ℕ}, Nat.Prime p → 3 < p →
      Squarefree (3 * p) ∧ ¬ Nat.Prime (3 * p) ∧ primeOmega (3 * p) = 2 ∧
      ArithmeticFunction.moebius (3 * p) = 1 ∧
      4 * Real.log ((3 * p : ℕ) : ℝ) < ((3 * p - 1 : ℕ) : ℝ) * shtukaOrdinalf (3 * p) := by
    intro p hp hgt
    have hcop : Nat.Coprime 3 p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd => not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hgt).symm
    have hsf : Squarefree (3 * p) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, h3_pr.squarefree, hp.squarefree⟩
    have hnot_pr : ¬ Nat.Prime (3 * p) := by
      intro hpr
      rcases (Nat.dvd_prime hpr).mp (dvd_mul_right 3 p) with h1 | heq
      · omega
      · omega
    have homega : primeOmega (3 * p) = 2 := by
      rw [primeOmega_mul (by omega) hp.ne_zero, primeOmega_prime h3_pr, primeOmega_prime hp]
    have hmu : ArithmeticFunction.moebius (3 * p) = 1 := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime h3_pr,
        ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    have hpinch := (strict_semiprime_pred_mul_shtukaOrdinalf_pinch h3_pr hp hgt).1
    have hsub : ((3 * p - 1 : ℕ) : ℝ) = ((3 * p : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * p), Nat.cast_one]
    rw [hsub]
    have h4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hpinch
    exact ⟨hsf, hnot_pr, homega, hmu, hpinch⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact hprop hp₁ hgt₁
  · exact hprop hp₂ hgt₂
  · exact hprop hp₃ hgt₃

/-!
## 2. Chen's Buchstab–Möbius `P_2` Switching Inequality, Combinatorial Rosser Linear Sieves (`d ≤ D`), & Exact Finite Buchstab–Rosser Expectation Identities
-/

/-- Helper: every positive squarefree integer `n ≥ 1` equals the product `∏ p ∈ n.primeFactors, p`
of its distinct prime factors. -/
theorem prod_primeFactors_eq_of_squarefree {n : ℕ} (hn1 : 1 ≤ n) (hsf : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n := by
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  apply Nat.eq_of_dvd_of_div_eq_one hdvd
  by_contra hne
  let q := (n / ∏ p ∈ n.primeFactors, p).minFac
  have hq : Nat.Prime q := Nat.minFac_prime hne
  have hq_div : q ∣ (n / ∏ p ∈ n.primeFactors, p) := Nat.minFac_dvd _
  have hq_n : q ∣ n := dvd_trans hq_div (Nat.div_dvd_of_dvd hdvd)
  have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_n, by omega⟩
  have hq_prod : q ∣ ∏ p ∈ n.primeFactors, p := Finset.dvd_prod_of_mem (fun x => x) hq_mem
  rcases hq_div with ⟨k₁, hk₁⟩
  rcases hq_prod with ⟨k₂, hk₂⟩
  have hn_mul := Nat.div_mul_cancel hdvd
  rw [hk₁, hk₂] at hn_mul
  have hsq : q * q ∣ n := ⟨k₁ * k₂, by linarith⟩
  exact hq.ne_one (Nat.isUnit_iff.mp (hsf q hsq))

/-- **Chen's Exact Buchstab–Möbius `P_2` Switching Inequality on `z`-Rough Squarefree `n < y^3`**:
For every squarefree integer `n ≥ 2` with `z < n.minFac` and `n < y^3`, the `P_2` indicator
`(if primeOmega n ≤ 2 then 1 else 0)` is bounded below pointwise by:
`1 - (1 / 2) * #{q ∈ (z, y) | Prime q ∧ q ∣ n} - (1 / 2) * 1_{∃ q₁ q₂ q₃ primes, z < q₁ < y ≤ q₂ < q₃ ∧ n = q₁ * q₂ * q₃}`.
In particular:
- Every `Ω(n) ≥ 4` candidate has at most two prime factors `≥ y` (since `n < y^3`), hence at least
  two prime factors in `(z, y)`, so `1 - (1 / 2) * 2 ≤ 0`;
- Every `Ω(n) = 3` candidate either has `≥ 2` prime factors in `(z, y)` (`1 - (1 / 2) * 2 ≤ 0`), or
  has **uniquely** `z < q₁ < y ≤ q₂ < q₃` (`1 - (1 / 2) * 1 - (1 / 2) * 1 = 0`). -/
theorem chen_buchstab_mobius_P2_lower_bound
    {n z y : ℕ} (hn2 : 2 ≤ n) (hsf : Squarefree n)
    (hrough : z < n.minFac) (hlt_cube : n < y ^ 3) :
    1 - (1 / 2 : ℝ) *
        ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) -
      (1 / 2 : ℝ) *
        (if ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
            z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ n = q₁ * q₂ * q₃
          then (1 : ℝ) else 0) ≤
    (if primeOmega n ≤ 2 then (1 : ℝ) else 0) := by
  by_cases homega2 : primeOmega n ≤ 2
  · rw [if_pos homega2]
    have hnn1 : 0 ≤ (1 / 2 : ℝ) *
        ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) := by
      positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) *
        (if ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
            z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ n = q₁ * q₂ * q₃
          then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    linarith only [hnn1, hnn2]
  · rw [if_neg homega2]
    have homega_ge3 : 3 ≤ primeOmega n := by omega
    have hcard_pf : primeOmega n = n.primeFactors.card :=
      primeOmega_eq_card_primeFactors_of_squarefree (by omega) hsf
    have hpf_ge3 : 3 ≤ n.primeFactors.card := by omega
    let S_lt := n.primeFactors.filter (fun q => q < y)
    let S_ge := n.primeFactors.filter (fun q => y ≤ q)
    have hpart_card : S_lt.card + S_ge.card = n.primeFactors.card := by
      have heq_not : n.primeFactors.filter (fun q => ¬ (q < y)) = S_ge := by
        ext q; simp only [S_ge, Finset.mem_filter, not_lt]
      rw [← heq_not]
      exact Finset.card_filter_add_card_filter_not (fun q => q < y)
    have hS_lt_sub : S_lt ⊆ (Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_pf, hqy⟩
      rcases Nat.mem_primeFactors.mp hq_pf with ⟨hq_pr, hq_dvd, _⟩
      have hzq : z < q := lt_of_lt_of_le hrough (Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hzq, hqy⟩, hq_pr, hq_dvd⟩
    have hS_lt_le : S_lt.card ≤ ((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card :=
      Finset.card_le_card hS_lt_sub
    have hS_ge_le2 : S_ge.card ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ S_ge.card := by omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge3
      have hy3_le_prodT : y ^ 3 ≤ ∏ q ∈ T, q := by
        have hy_pow : y ^ 3 = ∏ _q ∈ T, y := by
          rw [Finset.prod_const, hT_card]
        rw [hy_pow]
        exact Finset.prod_le_prod' fun q hq => (Finset.mem_filter.mp (hT_sub hq)).2
      have hT_pf : T ⊆ n.primeFactors :=
        fun q hq => (Finset.mem_filter.mp (hT_sub hq)).1
      have hprodT_dvd : (∏ q ∈ T, q) ∣ (∏ q ∈ n.primeFactors, q) :=
        Finset.prod_dvd_prod_of_subset T n.primeFactors (fun x => x) hT_pf
      have hprod_eq : (∏ q ∈ n.primeFactors, q) = n :=
        prod_primeFactors_eq_of_squarefree (by omega) hsf
      rw [hprod_eq] at hprodT_dvd
      have hprodT_le_n : (∏ q ∈ T, q) ≤ n := Nat.le_of_dvd (by omega) hprodT_dvd
      omega
    by_cases hlt_ge2 : 2 ≤ S_lt.card
    · have hcard_ge2 : (2 : ℝ) ≤
          ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) := by
        exact_mod_cast (le_trans hlt_ge2 hS_lt_le)
      have hnn2 : 0 ≤ (1 / 2 : ℝ) *
          (if ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
              z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ n = q₁ * q₂ * q₃
            then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith only [hcard_ge2, hnn2]
    · -- Exactly `S_lt.card = 1` and `S_ge.card = 2`!
      have hlt_eq1 : S_lt.card = 1 := by omega
      have hge_eq2 : S_ge.card = 2 := by omega
      obtain ⟨q₁, hS_lt_eq⟩ := Finset.card_eq_one.mp hlt_eq1
      obtain ⟨a, b, hab_ne, hS_ge_eq⟩ := Finset.card_eq_two.mp hge_eq2
      let q₂ := min a b
      let q₃ := max a b
      have hq₂_lt_q₃ : q₂ < q₃ := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · simp [q₂, q₃, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
        · exact absurd rfl hab_ne
        · simp [q₂, q₃, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt]
      have hS_ge_pair : S_ge = {q₂, q₃} := by
        rw [hS_ge_eq]
        rcases le_total a b with hle | hle
        · simp [q₂, q₃, min_eq_left hle, max_eq_right hle]
        · simp [q₂, q₃, min_eq_right hle, max_eq_left hle, Finset.pair_comm]
      have hq₁_mem : q₁ ∈ S_lt := by rw [hS_lt_eq]; exact Finset.mem_singleton_self q₁
      have hq₂_mem : q₂ ∈ S_ge := by rw [hS_ge_pair]; simp
      have hq₃_mem : q₃ ∈ S_ge := by rw [hS_ge_pair]; simp
      rcases Finset.mem_filter.mp hq₁_mem with ⟨hq₁_pf, hq₁_lt_y⟩
      rcases Finset.mem_filter.mp hq₂_mem with ⟨hq₂_pf, hy_le_q₂⟩
      rcases Finset.mem_filter.mp hq₃_mem with ⟨hq₃_pf, _⟩
      have hq₁_pr : Nat.Prime q₁ := (Nat.mem_primeFactors.mp hq₁_pf).1
      have hq₂_pr : Nat.Prime q₂ := (Nat.mem_primeFactors.mp hq₂_pf).1
      have hq₃_pr : Nat.Prime q₃ := (Nat.mem_primeFactors.mp hq₃_pf).1
      have hzq₁ : z < q₁ :=
        lt_of_lt_of_le hrough (Nat.minFac_le_of_dvd hq₁_pr.two_le (Nat.mem_primeFactors.mp hq₁_pf).2.1)
      have hpf_union : n.primeFactors = S_lt ∪ S_ge := by
        ext x
        simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hx => by by_cases h : x < y; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, not_lt.mp h⟩,
          fun h => h.elim And.left And.left⟩
      have hn_eq_q123 : n = q₁ * q₂ * q₃ := by
        have hprod_eq := (prod_primeFactors_eq_of_squarefree (by omega) hsf).symm
        rw [hpf_union, hS_lt_eq, hS_ge_pair] at hprod_eq
        have h1_not : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2_not : q₂ ∉ ({q₃} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        have hunion_ins : ({q₁} : Finset ℕ) ∪ ({q₂, q₃} : Finset ℕ) = insert q₁ ({q₂, q₃} : Finset ℕ) := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        rw [hunion_ins, Finset.prod_insert h1_not, Finset.prod_insert h2_not,
          Finset.prod_singleton, ← mul_assoc] at hprod_eq
        exact hprod_eq
      have hexists :
          ∃ q₁' q₂' q₃' : ℕ, Nat.Prime q₁' ∧ Nat.Prime q₂' ∧ Nat.Prime q₃' ∧
            z < q₁' ∧ q₁' < y ∧ y ≤ q₂' ∧ q₂' < q₃' ∧ n = q₁' * q₂' * q₃' :=
        ⟨q₁, q₂, q₃, hq₁_pr, hq₂_pr, hq₃_pr, hzq₁, hq₁_lt_y, hy_le_q₂, hq₂_lt_q₃, hn_eq_q123⟩
      rw [if_pos hexists]
      have hcard_ge1 : (1 : ℝ) ≤
          ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card)
      linarith only [hcard_ge1]

/-- **Unified Structural Recursion for Rosser's Degree-`B` Combinatorial Linear Sieves (`d ≤ D`)**:
Given a strictly descending list of primes `L = [p₁, p₂, ..., p_m]` (`p₁ > p₂ > ... > p_m`),
exponent `B ≥ 2`, level `D`, and accumulated prefix product `acc`:
- `checkNow = false` (`rosserLower`, starting at `acc = 1`): imposes `acc * q ^ B ≤ D` at every
  **even** index `2 r` (`r ≥ 1`), giving a **lower-bound** linear sieve;
- `checkNow = true` (`rosserUpper`, starting at `acc = 1`): imposes `acc * q ^ B ≤ D` at every
  **odd** index `2 r - 1` (`r ≥ 1`), giving an **upper-bound** linear sieve. -/
def rosserSublists (checkNow : Bool) (B D acc : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | q :: qs =>
      let skip := rosserSublists checkNow B D acc qs
      if checkNow then
        if acc * q ^ B ≤ D then
          skip ++ (rosserSublists false B D (acc * q) qs).map (List.cons q)
        else
          skip
      else
        skip ++ (rosserSublists true B D (acc * q) qs).map (List.cons q)

/-- Pointwise sieve sum `∑_{T ∈ rosserSublists} 1_{∀ p ∈ T, p ∣ n} · (-1)^|T|`. -/
def rosserListSieveSum (checkNow : Bool) (B D acc : ℕ) (L : List ℕ) (n : ℕ) : ℝ :=
  ((rosserSublists checkNow B D acc L).map
    (fun T => if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.length else 0)).sum

/-- Main-term density sum `∑_{T ∈ rosserSublists} ∏_{p ∈ T} (-1 / (p - 1))`. -/
def rosserListMainTerm (checkNow : Bool) (B D acc : ℕ) (L : List ℕ) : ℝ :=
  ((rosserSublists checkNow B D acc L).map
    (fun T => (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod)).sum

/-- Exact local Mertens prime-sieve product `V(L) = ∏_{p ∈ L} (1 - 1 / (p - 1))`. -/
def rosserPrimeDensity : List ℕ → ℝ
  | [] => 1
  | q :: qs => (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs

/-- Exact recursive Buchstab–Rosser deficit (`checkNow = false`) / excess (`checkNow = true`)
measuring `|rosserListMainTerm - rosserPrimeDensity|`. -/
def rosserErr (checkNow : Bool) (B D acc : ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
      if checkNow then
        if acc * q ^ B ≤ D then
          rosserErr true B D acc qs +
            (1 / ((q : ℝ) - 1)) * rosserErr false B D (acc * q) qs
        else
          rosserErr true B D acc qs +
            (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs
      else
        rosserErr false B D acc qs +
          (1 / ((q : ℝ) - 1)) * rosserErr true B D (acc * q) qs

/-- Structural sublist property: every `T ∈ rosserSublists checkNow B D acc L` is a sublist of `L`. -/
theorem rosserSublists_sublist (checkNow : Bool) (B D acc : ℕ) :
    ∀ (L : List ℕ) {T : List ℕ}, T ∈ rosserSublists checkNow B D acc L → T.Sublist L
  | [], T, hT => by
      simp only [rosserSublists, List.mem_singleton] at hT
      subst hT; exact List.Sublist.slnil
  | q :: qs, T, hT => by
      cases checkNow
      · simp only [rosserSublists, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_map] at hT
        rcases hT with hskip | ⟨T', hT', rfl⟩
        · exact List.Sublist.cons q (rosserSublists_sublist false B D acc qs hskip)
        · exact List.Sublist.cons₂ q (rosserSublists_sublist true B D (acc * q) qs hT')
      · by_cases hcond : acc * q ^ B ≤ D
        · simp only [rosserSublists, ↓reduceIte, hcond, List.mem_append, List.mem_map] at hT
          rcases hT with hskip | ⟨T', hT', rfl⟩
          · exact List.Sublist.cons q (rosserSublists_sublist true B D acc qs hskip)
          · exact List.Sublist.cons₂ q (rosserSublists_sublist false B D (acc * q) qs hT')
        · simp only [rosserSublists, ↓reduceIte, hcond] at hT
          exact List.Sublist.cons q (rosserSublists_sublist true B D acc qs hT)

/-- **Linear Level Support Theorem (`acc * T.prod ≤ D`, No `R^2` Squaring Loss)**:
For `B ≥ 2` and any strictly descending list `L` (`L.Pairwise (· > ·)`) of positive integers:
- When `checkNow = true` and `acc ≤ D`, every `T ∈ rosserSublists true B D acc L` satisfies
  `acc * T.prod ≤ D`;
- When `checkNow = false`, `acc ≤ D`, and `∀ q ∈ L, acc * q ≤ D`, every
  `T ∈ rosserSublists false B D acc L` satisfies `acc * T.prod ≤ D`. -/
theorem rosserSublists_support_le {B D : ℕ} (hB2 : 2 ≤ B) :
    ∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 1 ≤ q) →
      (∀ {acc : ℕ}, acc ≤ D →
        ∀ {T : List ℕ}, T ∈ rosserSublists true B D acc L → acc * T.prod ≤ D) ∧
      (∀ {acc : ℕ}, acc ≤ D → (∀ q ∈ L, acc * q ≤ D) →
        ∀ {T : List ℕ}, T ∈ rosserSublists false B D acc L → acc * T.prod ≤ D)
  | [], _, _ => by
      refine ⟨fun hacc T hT => ?_, fun hacc _ T hT => ?_⟩
      · simp only [rosserSublists, List.mem_singleton] at hT; subst hT; simpa using hacc
      · simp only [rosserSublists, List.mem_singleton] at hT; subst hT; simpa using hacc
  | q :: qs, hpw, hpos => by
      rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
      have hpos_qs : ∀ r ∈ qs, 1 ≤ r := fun r hr => hpos r (List.mem_cons_of_mem q hr)
      have hq1 : 1 ≤ q := hpos q List.mem_cons_self
      rcases rosserSublists_support_le hB2 qs hpw_qs hpos_qs with ⟨ih_true, ih_false⟩
      refine ⟨?_, ?_⟩
      · intro acc hacc T hT
        by_cases hcond : acc * q ^ B ≤ D
        · simp only [rosserSublists, ↓reduceIte, hcond, List.mem_append, List.mem_map] at hT
          rcases hT with hskip | ⟨T', hT', rfl⟩
          · exact ih_true hacc hskip
          · have hq_le_qB : q ≤ q ^ B := by
              calc q = q ^ 1 := (pow_one q).symm
                _ ≤ q ^ B := Nat.pow_le_pow_right hq1 (by omega)
            have hacc_q_le : acc * q ≤ D :=
              le_trans (Nat.mul_le_mul_left acc hq_le_qB) hcond
            have hqs_le : ∀ r ∈ qs, (acc * q) * r ≤ D := by
              intro r hr
              have hr_lt_q : r < q := hq_gt r hr
              have hqr_le_qB : q * r ≤ q ^ B := by
                calc q * r ≤ q * q := Nat.mul_le_mul_left q (le_of_lt hr_lt_q)
                  _ = q ^ 2 := (sq q).symm
                  _ ≤ q ^ B := Nat.pow_le_pow_right hq1 hB2
              calc (acc * q) * r = acc * (q * r) := mul_assoc acc q r
                _ ≤ acc * q ^ B := Nat.mul_le_mul_left acc hqr_le_qB
                _ ≤ D := hcond
            have hih := ih_false hacc_q_le hqs_le hT'
            rwa [List.prod_cons, ← mul_assoc]
        · simp only [rosserSublists, ↓reduceIte, hcond] at hT
          exact ih_true hacc hT
      · intro acc hacc hqL T hT
        simp only [rosserSublists, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_map] at hT
        rcases hT with hskip | ⟨T', hT', rfl⟩
        · exact ih_false hacc (fun r hr => hqL r (List.mem_cons_of_mem q hr)) hskip
        · have hacc_q : acc * q ≤ D := hqL q List.mem_cons_self
          have hih := ih_true hacc_q hT'
          rwa [List.prod_cons, ← mul_assoc]

/-- **Distinctness (`List.Nodup`) of Divisor Products `T.prod` in `rosserSublists`**:
When `L` is a strictly descending list of primes, the divisor list
`(rosserSublists checkNow B D acc L).map List.prod` has no duplicates (`List.Nodup`), and every
`T ∈ rosserSublists checkNow B D acc L` yields a squarefree divisor `T.prod` whose prime factors
all belong to `L`. -/
theorem rosserSublists_map_prod_nodup (B D : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, Nat.Prime q) →
      ∀ (checkNow : Bool) (acc : ℕ),
        ((rosserSublists checkNow B D acc L).map List.prod).Nodup
  | [], _, _, checkNow, acc => by
      cases checkNow <;> simp [rosserSublists]
  | q :: qs, hpw, hpr, checkNow, acc => by
      rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
      have hpr_qs : ∀ r ∈ qs, Nat.Prime r := fun r hr => hpr r (List.mem_cons_of_mem q hr)
      have hq_pr : Nat.Prime q := hpr q List.mem_cons_self
      have hnot_dvd_qs : ∀ {T : List ℕ}, T.Sublist qs → ¬ (q ∣ T.prod) := by
        intro T hsub
        have hmem_T : ∀ r ∈ T, r ∈ qs := fun r hr => hsub.subset hr
        clear hsub
        induction T with
        | nil =>
            simp only [List.prod_nil]
            exact fun hd => not_lt_of_ge (Nat.le_of_dvd one_pos hd) hq_pr.one_lt
        | cons r rs ih =>
            simp only [List.prod_cons]
            have hr_mem : r ∈ qs := hmem_T r List.mem_cons_self
            have hr_lt_q : r < q := hq_gt r hr_mem
            intro hdvd
            rcases hq_pr.dvd_mul.mp hdvd with hqr | hql
            · exact not_lt_of_ge (Nat.le_of_dvd (hpr_qs r hr_mem).pos hqr) hr_lt_q
            · exact ih (fun x hx => hmem_T x (List.mem_cons_of_mem r hx)) hql
      have hjoin : ∀ (b1 b2 : Bool) (acc2 : ℕ),
          (((rosserSublists b1 B D acc qs) ++
              (rosserSublists b2 B D acc2 qs).map (List.cons q)).map List.prod).Nodup := by
        intro b1 b2 acc2
        rw [List.map_append, List.map_map]
        have hcomp : (List.prod ∘ List.cons q) = (fun x => q * x) ∘ List.prod := by
          funext T; simp [Function.comp]
        rw [hcomp, ← List.map_map]
        have hnd1 := rosserSublists_map_prod_nodup B D qs hpw_qs hpr_qs b1 acc
        have hnd2_raw := rosserSublists_map_prod_nodup B D qs hpw_qs hpr_qs b2 acc2
        have hnd2 : (((rosserSublists b2 B D acc2 qs).map List.prod).map (fun x => q * x)).Nodup :=
          hnd2_raw.map fun x₁ x₂ h => Nat.eq_of_mul_eq_mul_left hq_pr.pos h
        refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
        intro d₁ hd1 d₂ hd2 heq
        rcases List.mem_map.mp hd1 with ⟨T₁, hT₁, rfl⟩
        rcases List.mem_map.mp hd2 with ⟨k₂, _, hk₂_eq⟩
        exact hnot_dvd_qs (rosserSublists_sublist b1 B D acc qs hT₁)
          ⟨k₂, by rw [heq, hk₂_eq]⟩
      cases checkNow
      · simpa only [rosserSublists, Bool.false_eq_true, ↓reduceIte] using hjoin false true (acc * q)
      · by_cases hcond : acc * q ^ B ≤ D
        · simpa only [rosserSublists, ↓reduceIte, hcond] using hjoin true false (acc * q)
        · simpa only [rosserSublists, ↓reduceIte, hcond] using
            rosserSublists_map_prod_nodup B D qs hpw_qs hpr_qs true acc

/-- **Universal Combinatorial Rosser Linear Lower & Upper Sieve Inequalities**:
For **every** list `L : List ℕ`, exponent `B`, level `D`, accumulated product `acc`, and integer `n`:
`rosserListSieveSum false B D acc L n ≤ 1_{∀ p ∈ L, ¬ (p ∣ n)} ≤ rosserListSieveSum true B D acc L n`. -/
theorem rosserListSieveSum_lower_and_upper_bounds (B D : ℕ) :
    ∀ (L : List ℕ) (acc n : ℕ),
      rosserListSieveSum false B D acc L n ≤
          (if ∀ p ∈ L, ¬ (p ∣ n) then (1 : ℝ) else 0) ∧
        (if ∀ p ∈ L, ¬ (p ∣ n) then (1 : ℝ) else 0) ≤
          rosserListSieveSum true B D acc L n
  | [], acc, n => by
      simp [rosserListSieveSum, rosserSublists]
  | q :: qs, acc, n => by
      rcases rosserListSieveSum_lower_and_upper_bounds B D qs acc n with ⟨ih_lo_skip, ih_hi_skip⟩
      rcases rosserListSieveSum_lower_and_upper_bounds B D qs (acc * q) n with ⟨ih_lo_take, ih_hi_take⟩
      have hcons_sum : ∀ (b : Bool) (acc' : ℕ),
          (((rosserSublists b B D acc' qs).map (List.cons q)).map
              (fun T => if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.length else 0)).sum =
            if q ∣ n then -(rosserListSieveSum b B D acc' qs n) else 0 := by
        intro b acc'
        rw [List.map_map]
        by_cases hqn : q ∣ n
        · rw [if_pos hqn]
          unfold rosserListSieveSum
          have hfn :
              ((fun T : List ℕ => if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.length else 0) ∘ List.cons q) =
                (fun x : ℝ => (-1 : ℝ) * x) ∘
                  (fun T : List ℕ => if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.length else 0) := by
            funext T
            simp only [Function.comp, List.mem_cons, forall_eq_or_imp, hqn, true_and,
              List.length_cons, pow_succ]
            split_ifs <;> ring
          rw [hfn, ← List.map_map, List.sum_map_mul_left, List.map_id']
          ring
        · rw [if_neg hqn]
          have hzero :
              ((fun T : List ℕ => if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.length else 0) ∘ List.cons q) =
                fun _ => (0 : ℝ) := by
            funext T
            simp only [Function.comp, List.mem_cons, forall_eq_or_imp, hqn, false_and, ↓reduceIte]
          rw [hzero, List.map_const', List.sum_replicate, nsmul_zero]
      have hlo :
          rosserListSieveSum false B D acc (q :: qs) n ≤
            (if ∀ p ∈ q :: qs, ¬ (p ∣ n) then (1 : ℝ) else 0) := by
        unfold rosserListSieveSum
        simp only [rosserSublists, Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]
        change rosserListSieveSum false B D acc qs n +
            (((rosserSublists true B D (acc * q) qs).map (List.cons q)).map _).sum ≤ _
        rw [hcons_sum true (acc * q)]
        by_cases hqn : q ∣ n
        · have hnot_all : ¬ (∀ p ∈ q :: qs, ¬ (p ∣ n)) :=
            fun hall => hall q List.mem_cons_self hqn
          rw [if_pos hqn, if_neg hnot_all]
          linarith only [ih_lo_skip, ih_hi_take]
        · have hall_iff : (∀ p ∈ q :: qs, ¬ (p ∣ n)) ↔ (∀ p ∈ qs, ¬ (p ∣ n)) := by
            simp only [List.mem_cons, forall_eq_or_imp, hqn, not_false_eq_true, true_and]
          rw [if_neg hqn, add_zero]
          by_cases hqs : ∀ p ∈ qs, ¬ (p ∣ n)
          · rw [if_pos (hall_iff.mpr hqs)]
            simpa only [if_pos hqs] using ih_lo_skip
          · rw [if_neg (fun h => hqs (hall_iff.mp h))]
            simpa only [if_neg hqs] using ih_lo_skip
      have hhi :
          (if ∀ p ∈ q :: qs, ¬ (p ∣ n) then (1 : ℝ) else 0) ≤
            rosserListSieveSum true B D acc (q :: qs) n := by
        unfold rosserListSieveSum
        by_cases hcond : acc * q ^ B ≤ D
        · simp only [rosserSublists, ↓reduceIte, hcond, List.map_append, List.sum_append]
          change _ ≤ rosserListSieveSum true B D acc qs n +
              (((rosserSublists false B D (acc * q) qs).map (List.cons q)).map _).sum
          rw [hcons_sum false (acc * q)]
          by_cases hqn : q ∣ n
          · have hnot_all : ¬ (∀ p ∈ q :: qs, ¬ (p ∣ n)) :=
              fun hall => hall q List.mem_cons_self hqn
            rw [if_pos hqn, if_neg hnot_all]
            linarith only [ih_hi_skip, ih_lo_take]
          · have hall_iff : (∀ p ∈ q :: qs, ¬ (p ∣ n)) ↔ (∀ p ∈ qs, ¬ (p ∣ n)) := by
              simp only [List.mem_cons, forall_eq_or_imp, hqn, not_false_eq_true, true_and]
            rw [if_neg hqn, add_zero]
            by_cases hqs : ∀ p ∈ qs, ¬ (p ∣ n)
            · rw [if_pos (hall_iff.mpr hqs)]
              simpa only [if_pos hqs] using ih_hi_skip
            · rw [if_neg (fun h => hqs (hall_iff.mp h))]
              simpa only [if_neg hqs] using ih_hi_skip
        · simp only [rosserSublists, ↓reduceIte, hcond]
          change _ ≤ rosserListSieveSum true B D acc qs n
          by_cases hqn : q ∣ n
          · have hnot_all : ¬ (∀ p ∈ q :: qs, ¬ (p ∣ n)) :=
              fun hall => hall q List.mem_cons_self hqn
            rw [if_neg hnot_all]
            have hnn : 0 ≤ (if ∀ p ∈ qs, ¬ (p ∣ n) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            exact le_trans hnn ih_hi_skip
          · have hall_iff : (∀ p ∈ q :: qs, ¬ (p ∣ n)) ↔ (∀ p ∈ qs, ¬ (p ∣ n)) := by
              simp only [List.mem_cons, forall_eq_or_imp, hqn, not_false_eq_true, true_and]
            by_cases hqs : ∀ p ∈ qs, ¬ (p ∣ n)
            · rw [if_pos (hall_iff.mpr hqs)]
              simpa only [if_pos hqs] using ih_hi_skip
            · rw [if_neg (fun h => hqs (hall_iff.mp h))]
              simpa only [if_neg hqs] using ih_hi_skip
      exact ⟨hlo, hhi⟩

/-- **Exact Finite Buchstab–Rosser Main-Term Deficit & Excess Expectation Identities**:
For every list `L : List ℕ` (with `∀ q ∈ L, 2 ≤ q`), exponent `B`, level `D`, and `acc`:
1. `0 ≤ rosserPrimeDensity L` and `0 ≤ rosserErr checkNow B D acc L`;
2. `rosserListMainTerm false B D acc L = rosserPrimeDensity L - rosserErr false B D acc L`;
3. `rosserListMainTerm true B D acc L = rosserPrimeDensity L + rosserErr true B D acc L`. -/
theorem rosserListMainTerm_deficit_and_excess_identities (B D : ℕ) :
    ∀ (L : List ℕ), (∀ q ∈ L, 2 ≤ q) →
      0 ≤ rosserPrimeDensity L ∧
      (∀ (checkNow : Bool) (acc : ℕ), 0 ≤ rosserErr checkNow B D acc L) ∧
      (∀ acc : ℕ,
        rosserListMainTerm false B D acc L =
          rosserPrimeDensity L - rosserErr false B D acc L) ∧
      (∀ acc : ℕ,
        rosserListMainTerm true B D acc L =
          rosserPrimeDensity L + rosserErr true B D acc L)
  | [], _ => by
      refine ⟨by simp [rosserPrimeDensity], fun b _ => by cases b <;> simp [rosserErr],
        fun _ => by simp [rosserListMainTerm, rosserSublists, rosserPrimeDensity, rosserErr],
        fun _ => by simp [rosserListMainTerm, rosserSublists, rosserPrimeDensity, rosserErr]⟩
  | q :: qs, hge2 => by
      have hq2 : 2 ≤ q := hge2 q List.mem_cons_self
      have hqs2 : ∀ r ∈ qs, 2 ≤ r := fun r hr => hge2 r (List.mem_cons_of_mem q hr)
      rcases rosserListMainTerm_deficit_and_excess_identities B D qs hqs2 with
        ⟨hV_qs, herr_qs, hfalse_qs, htrue_qs⟩
      have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hinv_nn : 0 ≤ 1 / ((q : ℝ) - 1) := by
        have hpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_r]
        exact le_of_lt (one_div_pos.mpr hpos)
      have h1_sub_nn : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
        have hpos : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith only [hq_r]
        have hle1 : 1 / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith only [hq_r])).mpr hpos
        linarith only [hle1]
      have hV_cons : 0 ≤ rosserPrimeDensity (q :: qs) :=
        mul_nonneg h1_sub_nn hV_qs
      have hcons_mt : ∀ (b : Bool) (acc' : ℕ),
          (((rosserSublists b B D acc' qs).map (List.cons q)).map
              (fun T => (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod)).sum =
            -(1 / ((q : ℝ) - 1)) * rosserListMainTerm b B D acc' qs := by
        intro b acc'
        unfold rosserListMainTerm
        rw [List.map_map]
        have hfn :
            ((fun T : List ℕ => (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod) ∘ List.cons q) =
              (fun x : ℝ => -(1 / ((q : ℝ) - 1)) * x) ∘
                (fun T : List ℕ => (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod) := by
          funext T; simp [Function.comp]
        rw [hfn, ← List.map_map, List.sum_map_mul_left, List.map_id']
      refine ⟨hV_cons, ?_, ?_, ?_⟩
      · intro b acc
        cases b
        · simp only [rosserErr, Bool.false_eq_true, ↓reduceIte]
          exact add_nonneg (herr_qs false acc) (mul_nonneg hinv_nn (herr_qs true (acc * q)))
        · by_cases hcond : acc * q ^ B ≤ D
          · simp only [rosserErr, ↓reduceIte, hcond]
            exact add_nonneg (herr_qs true acc) (mul_nonneg hinv_nn (herr_qs false (acc * q)))
          · simp only [rosserErr, ↓reduceIte, hcond]
            exact add_nonneg (herr_qs true acc) (mul_nonneg hinv_nn hV_qs)
      · intro acc
        unfold rosserListMainTerm
        simp only [rosserSublists, Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]
        change rosserListMainTerm false B D acc qs +
            (((rosserSublists true B D (acc * q) qs).map (List.cons q)).map _).sum = _
        rw [hcons_mt true (acc * q), hfalse_qs acc, htrue_qs (acc * q)]
        simp only [rosserPrimeDensity, rosserErr, Bool.false_eq_true, ↓reduceIte]
        ring
      · intro acc
        unfold rosserListMainTerm
        by_cases hcond : acc * q ^ B ≤ D
        · simp only [rosserSublists, ↓reduceIte, hcond, List.map_append, List.sum_append]
          change rosserListMainTerm true B D acc qs +
              (((rosserSublists false B D (acc * q) qs).map (List.cons q)).map _).sum = _
          rw [hcons_mt false (acc * q), htrue_qs acc, hfalse_qs (acc * q)]
          simp only [rosserPrimeDensity, rosserErr, ↓reduceIte, hcond]
          ring
        · simp only [rosserSublists, ↓reduceIte, hcond]
          change rosserListMainTerm true B D acc qs = _
          rw [htrue_qs acc]
          simp only [rosserPrimeDensity, rosserErr, ↓reduceIte, hcond]
          ring

/-- **Exact Vanishing of `rosserErr` When `(acc * L.prod) * z^B ≤ D` (Zero-Error Bonferroni Regime)**:
Whenever every subset `T` of `L` satisfies `acc * q^B ≤ D` along the recursion (in particular, when
`L = []`, or globally whenever `acc * (∏_{p ∈ L} p) * (max L)^(B - 1) ≤ D`), `rosserErr` vanishes
identically (`= 0`) and `rosserListMainTerm` equals `rosserPrimeDensity L` with zero error. -/
theorem rosserErr_eq_zero_of_prod_pow_le {B D : ℕ} (hB1 : 1 ≤ B) :
    ∀ (L : List ℕ) (checkNow : Bool) (acc : ℕ),
      (∀ q ∈ L, 1 ≤ q) →
      (∀ q ∈ L, acc * L.prod * q ^ (B - 1) ≤ D) →
      rosserErr checkNow B D acc L = 0
  | [], checkNow, acc, _, _ => by
      cases checkNow <;> simp [rosserErr]
  | q :: qs, checkNow, acc, hpos, hbound => by
      have hq1 : 1 ≤ q := hpos q List.mem_cons_self
      have hpos_qs : ∀ r ∈ qs, 1 ≤ r := fun r hr => hpos r (List.mem_cons_of_mem q hr)
      have hlist_prod_pos : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) → 1 ≤ M.prod := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons r rs ih =>
            intro hM
            simp only [List.prod_cons]
            exact Nat.mul_pos (hM r List.mem_cons_self)
              (ih fun x hx => hM x (List.mem_cons_of_mem r hx))
      have hqs_prod_pos : 1 ≤ qs.prod := hlist_prod_pos qs hpos_qs
      have hbound_skip : ∀ r ∈ qs, acc * qs.prod * r ^ (B - 1) ≤ D := by
        intro r hr
        have h1 : acc * qs.prod * r ^ (B - 1) ≤ acc * (q * qs.prod) * r ^ (B - 1) := by
          apply Nat.mul_le_mul_right
          calc acc * qs.prod = 1 * (acc * qs.prod) := (one_mul _).symm
            _ ≤ q * (acc * qs.prod) := Nat.mul_le_mul_right _ hq1
            _ = acc * (q * qs.prod) := by ring
        exact le_trans h1 (by simpa only [List.prod_cons] using hbound r (List.mem_cons_of_mem q hr))
      have hbound_take : ∀ r ∈ qs, (acc * q) * qs.prod * r ^ (B - 1) ≤ D := by
        intro r hr
        have heq : (acc * q) * qs.prod = acc * (q :: qs).prod := by
          simp only [List.prod_cons]; ring
        rw [heq]
        exact hbound r (List.mem_cons_of_mem q hr)
      have hcond_q : acc * q ^ B ≤ D := by
        have hq_pow : q ^ B = q * q ^ (B - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hB1, pow_succ']
        have hle_prod : acc * q ^ B ≤ acc * (q * qs.prod) * q ^ (B - 1) := by
          rw [hq_pow]
          calc acc * (q * q ^ (B - 1))
              = (acc * q * 1) * q ^ (B - 1) := by ring
            _ ≤ (acc * q * qs.prod) * q ^ (B - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (acc * q) hqs_prod_pos)
            _ = acc * (q * qs.prod) * q ^ (B - 1) := by ring
        exact le_trans hle_prod (by simpa only [List.prod_cons] using hbound q List.mem_cons_self)
      cases checkNow
      · simp only [rosserErr, Bool.false_eq_true, ↓reduceIte,
          rosserErr_eq_zero_of_prod_pow_le hB1 qs false acc hpos_qs hbound_skip,
          rosserErr_eq_zero_of_prod_pow_le hB1 qs true (acc * q) hpos_qs hbound_take,
          mul_zero, add_zero]
      · simp only [rosserErr, ↓reduceIte, hcond_q,
          rosserErr_eq_zero_of_prod_pow_le hB1 qs true acc hpos_qs hbound_skip,
          rosserErr_eq_zero_of_prod_pow_le hB1 qs false (acc * q) hpos_qs hbound_take,
          mul_zero, add_zero]

/-!
## 3. Elementary Mertens First Theorem, Zero-Tuple Binomial Rosser Fundamental Lemma, & Squarefree `(p, P_3)` Twins at `θ = 1 / 2` (`BombieriVinogradovTheorem` / `SiegelWalfiszTheorem`)
-/

/-- Fast 3-base dyadic/rational logarithm upper bound (`2^k₂ * (17/16)^k₁₆ * (257/256)^k₂₅₆`):
for every `x > 0` and `k₂, k₁₆, k₂₅₆ : ℕ`,
`ln x ≤ k₂ * 0.6931471808 + k₁₆ / 16 + k₂₅₆ / 256 + (x / (2^k₂ * (17/16)^k₁₆ * (257/256)^k₂₅₆) - 1)`. -/
lemma log_le_dyadic_step {x : ℝ} (hx : 0 < x) (k₂ k₁₆ k₂₅₆ : ℕ) :
    Real.log x ≤
      (k₂ : ℝ) * 0.6931471808 + (k₁₆ : ℝ) / 16 + (k₂₅₆ : ℝ) / 256 +
        (x / ((2 : ℝ) ^ k₂ * (17 / 16 : ℝ) ^ k₁₆ * (257 / 256 : ℝ) ^ k₂₅₆) - 1) := by
  let base : ℝ := (2 : ℝ) ^ k₂ * (17 / 16 : ℝ) ^ k₁₆ * (257 / 256 : ℝ) ^ k₂₅₆
  have hb_pos : 0 < base := by dsimp [base]; positivity
  have hsplit : Real.log x = Real.log base + Real.log (x / base) := by
    rw [← Real.log_mul (ne_of_gt hb_pos) (ne_of_gt (div_pos hx hb_pos)),
      mul_div_cancel₀ x (ne_of_gt hb_pos)]
  have hlog_base :
      Real.log base ≤ (k₂ : ℝ) * 0.6931471808 + (k₁₆ : ℝ) / 16 + (k₂₅₆ : ℝ) / 256 := by
    dsimp [base]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hl2 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
    have hl16 : Real.log (17 / 16 : ℝ) ≤ 1 / 16 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 16)
      linarith only [h]
    have hl256 : Real.log (257 / 256 : ℝ) ≤ 1 / 256 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 257 / 256)
      linarith only [h]
    have hm2 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k₂)
    have hm16 := mul_le_mul_of_nonneg_left hl16 (Nat.cast_nonneg k₁₆)
    have hm256 := mul_le_mul_of_nonneg_left hl256 (Nat.cast_nonneg k₂₅₆)
    linarith only [hm2, hm16, hm256]
  have hrem := Real.log_le_sub_one_of_pos (div_pos hx hb_pos)
  rw [hsplit]
  linarith only [hlog_base, hrem]

/-- **Elementary Two-Sided Mertens First Theorem (`ln N - 9 ≤ ∑_{p ≤ N} ln p / p ≤ ln N + ln 4`)**:
Proved directly from `ArithmeticFunction.vonMangoldt_mul_zeta = ArithmeticFunction.log` and
prime-power geometric convergence `∑_{p ≥ 2} ln p / (p (p - 1)) ≤ 8`. -/
theorem mertens_first_theorem_twoSided {N : ℕ} (hN1 : 1 ≤ N) :
    Real.log (N : ℝ) - 9 ≤
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
        Real.log (N : ℝ) + Real.log 4 := by
  refine ⟨?_, ?_⟩
  · -- Step 1: `N * ln N - N ≤ ∑_{n ∈ Icc 1 N} ln n`
    have hfac_lo : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
      induction N with
      | zero => omega
      | succ m ih =>
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            have hih := ih hm_pos
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            have hm1_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hstep : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (div_pos hm1_r hm_r)
              have hsub : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
                push_cast; field_simp; ring
              rwa [hsub] at h
            rw [Real.log_div (ne_of_gt hm1_r) (ne_of_gt hm_r)] at hstep
            have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hm_r)
            rw [mul_one_div_cancel (ne_of_gt hm_r)] at hmul
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            have halg :
                ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) -
                  ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) =
                Real.log ((m + 1 : ℕ) : ℝ) +
                  ((m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) - 1) := by
              rw [hcast]; ring
            linarith only [hih, hmul, halg]
    -- Step 2: `∑_{n ∈ Icc 1 N} ln n ≤ N * ∑_{d ∈ Icc 1 N} Λ(d) / d`
    have hsum_von :
        (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) ≤
          (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
      have hlog_eq : ∀ n ∈ Finset.Icc 1 N,
          Real.log (n : ℝ) = ∑ d ∈ Finset.Icc 1 N,
            if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
        have hv : ArithmeticFunction.log n =
            (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
          rw [ArithmeticFunction.vonMangoldt_mul_zeta]
        simp only [ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply,
          ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at hv
        have hv_anti :
            (∑ x ∈ n.divisorsAntidiagonal,
              ArithmeticFunction.vonMangoldt x.1 * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℝ)) =
            ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod_x, _⟩
          have hx2 : x.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_x; omega
          simp [hx2]
        rw [hv, hv_anti, Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.vonMangoldt d),
          ← Finset.sum_filter]
        have hdiv_eq : n.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ n) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hdn, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1,
            le_trans (Nat.le_of_dvd hn1 hdn) hnN⟩, hdn⟩,
            fun ⟨_, hdn⟩ => ⟨hdn, by omega⟩⟩
        rw [hdiv_eq]
      rw [Finset.sum_congr rfl hlog_eq, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), n / d ∈ Finset.Icc 1 (N / d) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hn_icc, hdn⟩
          rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnN⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1,
            Nat.div_le_div_right hnN⟩
        have hinj : Set.InjOn (fun n => n / d) (((Finset.Icc 1 N).filter (fun n => d ∣ n)) : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          have hd₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
          have hd₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
        have hle_nat : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
          have hc := Finset.card_le_card_of_injOn (fun n => n / d)
            (fun n hn => Finset.mem_coe.mpr (hmaps n hn)) hinj
          simpa using hc
        have hmul_le : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N d
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        exact le_trans (by exact_mod_cast hle_nat) ((le_div_iff₀ hd_pos).mpr hmul_le)
      calc (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) * ArithmeticFunction.vonMangoldt d
          ≤ ((N : ℝ) / (d : ℝ)) * ArithmeticFunction.vonMangoldt d :=
            mul_le_mul_of_nonneg_right hcard_le ArithmeticFunction.vonMangoldt_nonneg
        _ = (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
    -- Step 3: Split `∑_{d ∈ Icc 1 N} Λ(d) / d` into primes + higher prime powers (`≤ 8`)
    have hsplit_pp :
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
          (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) + 8 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
      have hpr_eq :
          (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ => ⟨⟨hp.two_le, hpN⟩, hp⟩,
          fun ⟨⟨hp2, hpN⟩, hp⟩ => ⟨⟨by omega, hpN⟩, hp⟩⟩
      rw [hpr_eq]
      have hpr_sum :
          (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p / (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hpr_sum]
      refine add_le_add le_rfl ?_
      -- Bound higher prime powers `d ∈ (Icc 1 N).filter (¬ Prime)` with `Λ(d) ≠ 0`
      let P_N := (Finset.Icc 2 N).filter Nat.Prime
      let Pairs := P_N ×ˢ Finset.Icc 2 N
      have hnonpr_le :
          (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d),
              ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
            ∑ pk ∈ Pairs, Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := by
        rw [← Finset.sum_filter_ne_zero]
        have hsub_img :
            ((Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d)).filter
                (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ) ≠ 0) ⊆
              Pairs.image (fun pk => pk.1 ^ pk.2) := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hd_np, hne0⟩
          rcases Finset.mem_filter.mp hd_np with ⟨hd_icc, hnot_pr⟩
          rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdN⟩
          have hv_ne : ArithmeticFunction.vonMangoldt d ≠ 0 := fun h0 => hne0 (by rw [h0, zero_div])
          have hpp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv_ne
          rcases hpp with ⟨p, k, hp_pr_alg, hk_pos, hp_eq⟩
          have hp_pr : Nat.Prime p := Nat.prime_iff.mpr hp_pr_alg
          have hk2 : 2 ≤ k := by
            by_contra hlt2
            have hk1 : k = 1 := by omega
            rw [← hp_eq, hk1, pow_one] at hnot_pr
            exact hnot_pr hp_pr
          have hp_le_N : p ≤ N := by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp_pr.pos hk_pos
              _ = d := hp_eq
              _ ≤ N := hdN
          have hk_le_N : k ≤ N := by
            have hk_lt_2k : k < 2 ^ k := Nat.lt_two_pow_self
            have h2k_le_pk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
            omega
          exact Finset.mem_image.mpr
            ⟨(p, k), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_N⟩, hp_pr⟩,
               Finset.mem_Icc.mpr ⟨hk2, hk_le_N⟩⟩, hp_eq⟩
        calc (∑ d ∈ ((Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d)).filter
                  (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ) ≠ 0),
                ArithmeticFunction.vonMangoldt d / (d : ℝ))
            ≤ ∑ d ∈ Pairs.image (fun pk => pk.1 ^ pk.2),
                ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img
                (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
          _ ≤ ∑ pk ∈ Pairs, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) / (((pk.1 ^ pk.2 : ℕ) : ℝ)) :=
              Finset.sum_image_le_of_nonneg
                (fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
          _ = ∑ pk ∈ Pairs, Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := by
              refine Finset.sum_congr rfl fun pk hpk => ?_
              rcases Finset.mem_product.mp hpk with ⟨hp_mem, hk_mem⟩
              have hp_pr : Nat.Prime pk.1 := (Finset.mem_filter.mp hp_mem).2
              have hk2 : 2 ≤ pk.2 := (Finset.mem_Icc.mp hk_mem).1
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : pk.2 ≠ 0),
                ArithmeticFunction.vonMangoldt_apply_prime hp_pr, Nat.cast_pow]
      refine le_trans hnonpr_le ?_
      rw [Finset.sum_product]
      -- Geometric inner sum `∑_{k ∈ Icc 2 N} 1 / p^k ≤ 1 / (p * (p - 1))`
      have hgeom_p : ∀ p ∈ P_N,
          (∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k)) ≤
            4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        intro p hp
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
        have htele_k :
            (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k)) ≤
              1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          by_cases hN2 : 2 ≤ N
          · have hpt_k : ∀ k ∈ Finset.Icc 2 N,
                (1 : ℝ) / ((p : ℝ) ^ k) =
                  (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) ^ (k - 1)) - 1 / ((p : ℝ) ^ k)) := by
              intro k hk
              have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
              have hpow_k : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
              rw [hpow_k]
              have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
              have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
              have hpk_ne : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp_ne
              field_simp
            rw [Finset.sum_congr rfl hpt_k, ← Finset.mul_sum]
            have hsum_tele : ∀ M : ℕ, 2 ≤ M →
                (∑ k ∈ Finset.Icc 2 M, (1 / ((p : ℝ) ^ (k - 1)) - 1 / ((p : ℝ) ^ k))) =
                  1 / (p : ℝ) - 1 / ((p : ℝ) ^ M) := by
              intro M
              induction M with
              | zero => intro h; omega
              | succ m ih =>
                  intro hm
                  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h1 | hm2
                  · subst h1; simp
                  · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih hm2]
                    simp only [Nat.add_sub_cancel]; ring
            rw [hsum_tele N hN2]
            have hnn_rem : 0 ≤ 1 / ((p : ℝ) ^ N) := by positivity
            have hle_inv : 1 / (p : ℝ) - 1 / ((p : ℝ) ^ N) ≤ 1 / (p : ℝ) := by
              linarith only [hnn_rem]
            calc (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) - 1 / ((p : ℝ) ^ N))
                ≤ (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left hle_inv (by positivity)
              _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
                  have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
                  field_simp
          · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty hN2
            rw [hemp, Finset.sum_empty]; positivity
        have hlog_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
          have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
          have hlog_sq : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
            conv_lhs => rw [← Real.sq_sqrt (le_of_lt hp_pos), Real.log_pow]
            norm_num
          have hle1 := Real.log_le_sub_one_of_pos hsqrt_pos
          linarith only [hlog_sq, hle1]
        have hp_sub_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith only [hp2]
        have hrew :
            (∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k)) =
              Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
        rw [hrew]
        calc Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k))
            ≤ (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul hlog_sqrt htele_k
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ ≤ (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) / 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hp_sub_ge (le_of_lt hp_pos))
          _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
              have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
              have hsq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
                (Real.mul_self_sqrt (le_of_lt hp_pos)).symm
              conv_lhs => enter [2, 2, 1]; rw [hsq]
              conv_lhs => enter [2, 2, 2, 1]; rw [hsq]
              conv_rhs => enter [2, 1]; rw [hsq]
              field_simp; ring
      calc (∑ p ∈ P_N, ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k))
          ≤ ∑ p ∈ P_N, 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := Finset.sum_le_sum hgeom_p
        _ ≤ ∑ m ∈ Finset.Icc 2 N, 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ 8 := by
            by_cases hN2 : 2 ≤ N
            · have hsplit2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit2, Finset.sum_insert (by simp)]
              have hm2_le : 4 / (((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) ≤ 2 := by
                have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
                have hden : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) := by
                  push_cast; linarith only [hs1]
                exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden) (by norm_num)
              have htail3 :
                  (∑ m ∈ Finset.Icc 3 N, 4 / ((m : ℝ) * Real.sqrt (m : ℝ))) ≤ 6 := by
                have hrew4 :
                    (∑ m ∈ Finset.Icc 3 N, 4 / ((m : ℝ) * Real.sqrt (m : ℝ))) =
                      4 * (∑ m ∈ Finset.Icc (2 + 1) N, 1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hrew4]
                have hle_s : (∑ m ∈ Finset.Icc (2 + 1) N, 1 / ((m : ℝ) * Real.sqrt (m : ℝ))) ≤
                    2 / Real.sqrt ((2 : ℕ) : ℝ) :=
                  sum_inv_mul_sqrt_Icc_le (by omega)
                have hs43 : (4 / 3 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
                  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
                  exact Real.sqrt_le_sqrt (by norm_num)
                have hdiv_s : 2 / Real.sqrt ((2 : ℕ) : ℝ) ≤ 3 / 2 := by
                  calc 2 / Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 / (4 / 3 : ℝ) :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs43
                    _ = 3 / 2 := by norm_num
                have hmul4 := mul_le_mul_of_nonneg_left (le_trans hle_s hdiv_s) (by norm_num : (0 : ℝ) ≤ 4)
                linarith only [hmul4]
              linarith only [hm2_le, htail3]
            · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty hN2
              rw [hemp, Finset.sum_empty]; norm_num
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hcomb := le_trans hfac_lo (le_trans hsum_von
      (mul_le_mul_of_nonneg_left hsplit_pp (le_of_lt hN_pos)))
    have hprod_ge :
        (N : ℝ) * (Real.log (N : ℝ) - 9) ≤
          (N : ℝ) * (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
      linarith only [hcomb]
    exact le_of_mul_le_mul_left hprod_ge hN_pos
  · exact sum_prime_log_div_le hN1

/-- **Sharp Elementary Reciprocal-Prime Ratio Sum (`∑_{u < q ≤ z} 1 / (q - 2) ≤ ln(ln z / ln u) + 16 / ln u`)**:
Obtained by exact discrete summation by parts on `mertens_first_theorem_twoSided`, canceling the
`+1` and `-1` leading boundary terms identically. -/
theorem sum_prime_inv_sub_two_Ioc_le {u z : ℕ} (hu5 : 5 ≤ u) (huz : u ≤ z) :
    (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2)) ≤
      Real.log (Real.log (z : ℝ) / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ) := by
  have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hlogz_ge : Real.log (u : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast huz)
  have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hlogu_pos hlogz_ge
  rcases eq_or_lt_of_le huz with rfl | hu_lt_z
  · have hemp : Finset.Ioc u u = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, div_self (ne_of_gt hlogu_pos), Real.log_one]
    positivity
  · -- Part 1: `(1 / (q - 2) - 1 / q) ≤ 2 * (1 / (q - 3) - 1 / (q - 2))` telescopes to `≤ 2 / ln u`
    have hshift2 :
        (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤
          2 / Real.log (u : ℝ) := by
      have hpt : ∀ q ∈ Finset.Ioc u z,
          (1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ) ≤
            2 * (1 / (((q - 3 : ℕ) : ℝ)) - 1 / (((q - 2 : ℕ) : ℝ))) := by
        intro q hq
        have hqu : u < q := (Finset.mem_Ioc.mp hq).1
        have hq6 : 6 ≤ q := by omega
        have hqm3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
        have hqm2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
        rw [hqm3, hqm2]
        have hq_r : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
        have h1 : (1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ) = 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by
          have : (q : ℝ) ≠ 0 := by linarith only [hq_r]
          have : (q : ℝ) - 2 ≠ 0 := by linarith only [hq_r]
          field_simp; ring
        have h2 : 2 * (1 / ((q : ℝ) - 3) - 1 / ((q : ℝ) - 2)) =
            2 / (((q : ℝ) - 3) * ((q : ℝ) - 2)) := by
          have : (q : ℝ) - 3 ≠ 0 := by linarith only [hq_r]
          have : (q : ℝ) - 2 ≠ 0 := by linarith only [hq_r]
          field_simp; ring
        rw [h1, h2]
        refine div_le_div_of_nonneg_left (by norm_num) (by nlinarith only [hq_r]) ?_
        nlinarith only [hq_r]
      have hsub_nn : ∀ q ∈ Finset.Ioc u z, 0 ≤ (1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ) := by
        intro q hq
        have hqu : u < q := (Finset.mem_Ioc.mp hq).1
        have hq6 : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 6 ≤ q)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith only [hq6]) (by linarith only [hq6]))
      have htele_ioc : ∀ M : ℕ, u < M →
          (∑ q ∈ Finset.Ioc u M, 2 * (1 / (((q - 3 : ℕ) : ℝ)) - 1 / (((q - 2 : ℕ) : ℝ)))) =
            2 * (1 / (((u - 2 : ℕ) : ℝ)) - 1 / (((M - 2 : ℕ) : ℝ))) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ m ih =>
            intro hm
            rcases eq_or_lt_of_le (show u ≤ m by omega) with rfl | hum
            · have hioc : Finset.Ioc u (u + 1) = {u + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [hioc, Finset.sum_singleton]
              have h1 : u + 1 - 3 = u - 2 := by omega
              have h2 : u + 1 - 2 = u - 1 := by omega
              rw [h1, h2]
            · have hioc : Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hioc, Finset.sum_insert (by simp), ih hum]
              have h1 : m + 1 - 3 = m - 2 := by omega
              rw [h1]; ring
      have hlogu_le_um2 : Real.log (u : ℝ) ≤ ((u - 2 : ℕ) : ℝ) := by
        have h1 := log_le_dyadic_step (by positivity : (0 : ℝ) < (u : ℝ)) 2 0 0
        have hum2 : ((u - 2 : ℕ) : ℝ) = (u : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ u)]; norm_num
        rw [hum2]
        have hu_r : (5 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu5
        norm_num at h1
        linarith only [h1, hu_r]
      calc (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ)))
          ≤ ∑ q ∈ Finset.Ioc u z, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun q hq _ => hsub_nn q hq)
        _ ≤ ∑ q ∈ Finset.Ioc u z, 2 * (1 / (((q - 3 : ℕ) : ℝ)) - 1 / (((q - 2 : ℕ) : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = 2 * (1 / (((u - 2 : ℕ) : ℝ)) - 1 / (((z - 2 : ℕ) : ℝ))) := htele_ioc z hu_lt_z
        _ ≤ 2 / (((u - 2 : ℕ) : ℝ)) := by
            have hnn : 0 ≤ 2 * (1 / (((z - 2 : ℕ) : ℝ))) := by positivity
            have hexp : 2 * (1 / (((u - 2 : ℕ) : ℝ)) - 1 / (((z - 2 : ℕ) : ℝ))) =
                2 / (((u - 2 : ℕ) : ℝ)) - 2 * (1 / (((z - 2 : ℕ) : ℝ))) := by ring
            linarith only [hnn, hexp]
        _ ≤ 2 / Real.log (u : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hlogu_pos hlogu_le_um2
    -- Part 2: Exact discrete summation by parts on `S(k) = ∑_{2 ≤ p ≤ k, Prime p} ln p / p`
    let S : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
    have hsum_inv_q :
        (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
          Real.log (Real.log (z : ℝ) / Real.log (u : ℝ)) + 14 / Real.log (u : ℝ) := by
      have hdiff_S :
          (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) =
            ∑ k ∈ Finset.Ioc u z, (1 / Real.log (k : ℝ)) * (S k - S (k - 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : 2 ≤ k := le_trans (by omega) (Finset.mem_Ioc.mp hk).1
        have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
        have hicc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
        have hSk : S k - S (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
          dsimp [S]
          rw [hicc, Finset.filter_insert]
          by_cases hpr : Nat.Prime k
          · rw [if_pos hpr, if_pos hpr,
              Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), add_sub_cancel_right]
          · rw [if_neg hpr, if_neg hpr, sub_self]
        rw [hSk]
        split_ifs
        · field_simp
        · ring
      -- Exact summation-by-parts identity on `Finset.Ioc u M`
      have hsbp_ioc : ∀ M : ℕ, u < M →
          (∑ k ∈ Finset.Ioc u M, (1 / Real.log (k : ℝ)) * (S k - S (k - 1))) =
            S M / Real.log (M : ℝ) - S u / Real.log ((u + 1 : ℕ) : ℝ) +
              ∑ k ∈ Finset.Icc (u + 1) (M - 1),
                S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ m ih =>
            intro hm
            rcases eq_or_lt_of_le (show u ≤ m by omega) with rfl | hum
            · have hioc : Finset.Ioc u (u + 1) = {u + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              have hicc : Finset.Icc (u + 1) (u + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hioc, hicc, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]
              ring
            · have hioc : Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hicc : Finset.Icc (u + 1) (m + 1 - 1) = insert m (Finset.Icc (u + 1) (m - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot_m : m ∉ Finset.Icc (u + 1) (m - 1) := by
                simp only [Finset.mem_Icc]; omega
              rw [hioc, Finset.sum_insert (by simp), ih hum, hicc, Finset.sum_insert hnot_m,
                Nat.add_sub_cancel]
              ring
      rw [hdiff_S, hsbp_ioc z hu_lt_z]
      have hlog4_lt2 : Real.log (4 : ℝ) ≤ 2 := by
        have h := log_le_dyadic_step (by norm_num : (0 : ℝ) < 4) 2 0 0
        norm_num at h; linarith only [h]
      have hSz_hi : S z / Real.log (z : ℝ) ≤ 1 + 2 / Real.log (u : ℝ) := by
        have hz_hi := (mertens_first_theorem_twoSided (by omega : 1 ≤ z)).2
        have hSz2 : S z ≤ Real.log (z : ℝ) + 2 := by dsimp [S]; linarith only [hz_hi, hlog4_lt2]
        calc S z / Real.log (z : ℝ)
            ≤ (Real.log (z : ℝ) + 2) / Real.log (z : ℝ) :=
              div_le_div_of_nonneg_right hSz2 (le_of_lt hlogz_pos)
          _ = 1 + 2 / Real.log (z : ℝ) := by
              rw [add_div, div_self (ne_of_gt hlogz_pos)]
          _ ≤ 1 + 2 / Real.log (u : ℝ) :=
              add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hlogu_pos hlogz_ge)
      have hlog_u1_pos : 0 < Real.log ((u + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < u + 1))
      have hlog_u1_ge : Real.log (u : ℝ) ≤ Real.log ((u + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ u)
      have hSu_lo : -(S u / Real.log ((u + 1 : ℕ) : ℝ)) ≤ -1 + 10 / Real.log (u : ℝ) := by
        have hu_lo := (mertens_first_theorem_twoSided (by omega : 1 ≤ u)).1
        have hlog_u1_le : Real.log ((u + 1 : ℕ) : ℝ) ≤ Real.log (u : ℝ) + 1 := by
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega : 0 < u)
          have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
          have h := Real.log_le_sub_one_of_pos (div_pos hu1_pos hu_pos)
          rw [Real.log_div (ne_of_gt hu1_pos) (ne_of_gt hu_pos)] at h
          have hdiv : ((u + 1 : ℕ) : ℝ) / (u : ℝ) - 1 = 1 / (u : ℝ) := by
            have : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
            push_cast; field_simp; ring
          have h1u : 1 / (u : ℝ) ≤ 1 := (div_le_one hu_pos).mpr (by exact_mod_cast (by omega : 1 ≤ u))
          linarith only [h, hdiv, h1u]
        have h1 : Real.log ((u + 1 : ℕ) : ℝ) - 10 ≤ S u := by
          dsimp [S]; linarith only [hu_lo, hlog_u1_le]
        have hdiv1 := div_le_div_of_nonneg_right h1 (le_of_lt hlog_u1_pos)
        rw [sub_div, div_self (ne_of_gt hlog_u1_pos)] at hdiv1
        have h10 : 10 / Real.log ((u + 1 : ℕ) : ℝ) ≤ 10 / Real.log (u : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogu_pos hlog_u1_ge
        linarith only [hdiv1, h10]
      have hmid_le :
          (∑ k ∈ Finset.Icc (u + 1) (z - 1),
              S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) ≤
            Real.log (Real.log (z : ℝ) / Real.log (u : ℝ)) + 2 / Real.log (u : ℝ) := by
        have hpt_k : ∀ k ∈ Finset.Icc (u + 1) (z - 1),
            S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
              ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - 2 / Real.log ((k + 1 : ℕ) : ℝ)) -
                (Real.log (Real.log (k : ℝ)) - 2 / Real.log (k : ℝ))) := by
          intro k hk
          have hku : u + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hlk_pos : 0 < Real.log (k : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
          have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
          have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
          have hSk_hi : S k ≤ Real.log (k : ℝ) + 2 := by
            have hk_m := (mertens_first_theorem_twoSided (by omega : 1 ≤ k)).2
            dsimp [S]; linarith only [hk_m, hlog4_lt2]
          have hmul_hi := mul_le_mul_of_nonneg_right hSk_hi hdiff_nn
          have hlog_step :
              Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
                Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
            rw [Real.log_div (ne_of_gt hlk_pos) (ne_of_gt hlk1_pos)] at h
            have halg :
                Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
                  1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
              have : Real.log (k : ℝ) ≠ 0 := ne_of_gt hlk_pos
              field_simp
            linarith only [h, halg]
          have hexp_mul :
              (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
                Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
                  (2 / Real.log (k : ℝ) - 2 / Real.log ((k + 1 : ℕ) : ℝ)) := by ring
          linarith only [hmul_hi, hexp_mul, hlog_step]
        -- Telescope `F(k + 1) - F(k)` on `Finset.Icc (u + 1) (z - 1)`
        let F : ℕ → ℝ := fun m => Real.log (Real.log (m : ℝ)) - 2 / Real.log (m : ℝ)
        have htele_F : ∀ M : ℕ, u < M →
            (∑ k ∈ Finset.Icc (u + 1) (M - 1), (F (k + 1) - F k)) = F M - F (u + 1) := by
          intro M
          induction M with
          | zero => intro h; omega
          | succ m ih =>
              intro hm
              rcases eq_or_lt_of_le (show u ≤ m by omega) with rfl | hum
              · have hicc : Finset.Icc (u + 1) (u + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
                rw [hicc, Finset.sum_empty, sub_self]
              · have hicc : Finset.Icc (u + 1) (m + 1 - 1) = insert m (Finset.Icc (u + 1) (m - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : m ∉ Finset.Icc (u + 1) (m - 1) := by simp only [Finset.mem_Icc]; omega
                rw [hicc, Finset.sum_insert hnot, ih hum]; ring
        calc (∑ k ∈ Finset.Icc (u + 1) (z - 1),
                S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
            ≤ ∑ k ∈ Finset.Icc (u + 1) (z - 1), (F (k + 1) - F k) := Finset.sum_le_sum hpt_k
          _ = F z - F (u + 1) := htele_F z hu_lt_z
          _ ≤ Real.log (Real.log (z : ℝ) / Real.log (u : ℝ)) + 2 / Real.log (u : ℝ) := by
              dsimp [F]
              rw [Real.log_div (ne_of_gt hlogz_pos) (ne_of_gt hlogu_pos)]
              have hll : Real.log (Real.log (u : ℝ)) ≤ Real.log (Real.log ((u + 1 : ℕ) : ℝ)) :=
                Real.log_le_log hlogu_pos hlog_u1_ge
              have h2z_nn : 0 ≤ 2 / Real.log (z : ℝ) := by positivity
              have h2u : 2 / Real.log ((u + 1 : ℕ) : ℝ) ≤ 2 / Real.log (u : ℝ) :=
                div_le_div_of_nonneg_left (by norm_num) hlogu_pos hlog_u1_ge
              linarith only [hll, h2z_nn, h2u]
      have h14 : 2 / Real.log (u : ℝ) + 10 / Real.log (u : ℝ) + 2 / Real.log (u : ℝ) =
          14 / Real.log (u : ℝ) := by ring
      linarith only [hSz_hi, hSu_lo, hmid_le, h14]
    have hsplit_sum :
        (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2)) =
          (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) +
            (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => (sub_add_cancel _ _).symm
    rw [hsplit_sum]
    have h16 : 2 / Real.log (u : ℝ) + 14 / Real.log (u : ℝ) = 16 / Real.log (u : ℝ) := by ring
    linarith only [hshift2, hsum_inv_q, h16]

/-- **Sharp `rosserPrimeDensity` Suffix Ratio & Global Positivity / Lower Bound**:
For `L = ((Finset.Ioc w z).filter Nat.Prime).sort (· ≥ ·)` with `5 ≤ w ≤ z`:
1. For every `u` with `w ≤ u ≤ z`,
   `rosserPrimeDensity (L.filter (· ≤ u)) ≤ exp(16 / ln u) * (ln z / ln u) * rosserPrimeDensity L`;
2. Taking `u = w` (where `L.filter (· ≤ w) = []` has density `1`),
   `exp(-16 / ln w) * (ln w / ln z) ≤ rosserPrimeDensity L` and `0 < rosserPrimeDensity L`. -/
theorem rosserPrimeDensity_filter_le_ratio_and_pos {w z : ℕ} (hw5 : 5 ≤ w) (hwz : w ≤ z) :
    let L := ((Finset.Ioc w z).filter Nat.Prime).sort (· ≥ ·)
    (∀ u : ℕ, w ≤ u → u ≤ z →
      rosserPrimeDensity (L.filter (fun p => decide (p ≤ u))) ≤
        Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) *
          rosserPrimeDensity L) ∧
    Real.exp (-16 / Real.log (w : ℝ)) * (Real.log (w : ℝ) / Real.log (z : ℝ)) ≤
      rosserPrimeDensity L ∧
    0 < rosserPrimeDensity L := by
  intro L
  -- Helper: for any list `M` with `∀ p ∈ M, 3 ≤ p`, express `rosserPrimeDensity (M.filter pred)` vs `rosserPrimeDensity M`
  have hprod_eq : ∀ (M : List ℕ),
      rosserPrimeDensity M = (M.map (fun q : ℕ => 1 - 1 / ((q : ℝ) - 1))).prod := by
    intro M
    induction M with
    | nil => simp [rosserPrimeDensity]
    | cons q qs ih => simp [rosserPrimeDensity, ih]
  have hratio_list : ∀ (M : List ℕ) (u : ℕ), (∀ p ∈ M, 5 ≤ p) →
      rosserPrimeDensity (M.filter (fun p => decide (p ≤ u))) ≤
        Real.exp ((M.filter (fun p => decide (u < p))).map (fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 2))).sum *
          rosserPrimeDensity M := by
    intro M u
    induction M with
    | nil => intro _; simp [rosserPrimeDensity]
    | cons q qs ih =>
        intro hM5
        have hq5 : 5 ≤ q := hM5 q List.mem_cons_self
        have hqs5 : ∀ r ∈ qs, 5 ≤ r := fun r hr => hM5 r (List.mem_cons_of_mem q hr)
        have hih := ih hqs5
        have hq_r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
        have h1_sub_pos : 0 < 1 - 1 / ((q : ℝ) - 1) := by
          have h1 : 1 / ((q : ℝ) - 1) < 1 := (div_lt_one (by linarith only [hq_r])).mpr (by linarith only [hq_r])
          linarith only [h1]
        by_cases hqu : q ≤ u
        · have hnot_gt : ¬ (u < q) := not_lt.mpr hqu
          simp only [List.filter_cons, decide_eq_true (hqu), ↓reduceIte,
            decide_eq_false hnot_gt, Bool.false_eq_true, rosserPrimeDensity]
          have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt h1_sub_pos)
          linarith only [hmul]
        · have hgt : u < q := not_le.mp hqu
          simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hgt, List.map_cons, List.sum_cons, Real.exp_add, rosserPrimeDensity]
          have hinv_eq : (1 : ℝ) ≤ Real.exp ((1 : ℝ) / ((q : ℝ) - 2)) * (1 - 1 / ((q : ℝ) - 1)) := by
            have hexp_ge : 1 + 1 / ((q : ℝ) - 2) ≤ Real.exp ((1 : ℝ) / ((q : ℝ) - 2)) := by
              simpa only [add_comm] using Real.add_one_le_exp ((1 : ℝ) / ((q : ℝ) - 2))
            have halg : (1 + 1 / ((q : ℝ) - 2)) * (1 - 1 / ((q : ℝ) - 1)) = 1 := by
              have : (q : ℝ) - 2 ≠ 0 := by linarith only [hq_r]
              have : (q : ℝ) - 1 ≠ 0 := by linarith only [hq_r]
              field_simp; ring
            calc (1 : ℝ) = (1 + 1 / ((q : ℝ) - 2)) * (1 - 1 / ((q : ℝ) - 1)) := halg.symm
              _ ≤ Real.exp ((1 : ℝ) / ((q : ℝ) - 2)) * (1 - 1 / ((q : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right hexp_ge (le_of_lt h1_sub_pos)
          have hV_nn : 0 ≤ rosserPrimeDensity qs :=
            (rosserListMainTerm_deficit_and_excess_identities 2 1 qs
              (fun r hr => le_trans (by omega) (hqs5 r hr))).1
          calc rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u)))
              ≤ Real.exp ((qs.filter (fun p => decide (u < p))).map (fun r : ℕ => (1 : ℝ) / ((r : ℝ) - 2))).sum *
                  (1 * rosserPrimeDensity qs) := by simpa only [one_mul] using hih
            _ ≤ Real.exp ((qs.filter (fun p => decide (u < p))).map (fun r : ℕ => (1 : ℝ) / ((r : ℝ) - 2))).sum *
                  ((Real.exp ((1 : ℝ) / ((q : ℝ) - 2)) * (1 - 1 / ((q : ℝ) - 1))) *
                    rosserPrimeDensity qs) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hinv_eq hV_nn) (le_of_lt (Real.exp_pos _))
            _ = (Real.exp ((1 : ℝ) / ((q : ℝ) - 2)) *
                  Real.exp ((qs.filter (fun p => decide (u < p))).map (fun r : ℕ => (1 : ℝ) / ((r : ℝ) - 2))).sum) *
                  ((1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs) := by ring
  have hL5 : ∀ p ∈ L, 5 ≤ p := by
    intro p hp
    have hp_mem : p ∈ (Finset.Ioc w z).filter Nat.Prime := (Finset.mem_sort (· ≥ ·)).mp hp
    have hwp : w < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    omega
  have hratio_all : ∀ u : ℕ, w ≤ u → u ≤ z →
      rosserPrimeDensity (L.filter (fun p => decide (p ≤ u))) ≤
        Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) *
          rosserPrimeDensity L := by
    intro u hwu huz
    have hu5 : 5 ≤ u := le_trans hw5 hwu
    have h1 := hratio_list L u hL5
    -- Identify the filtered list sum with `Finset.sum` over `(Finset.Ioc u z).filter Nat.Prime`
    have hnd_L : L.Nodup := ((Finset.Ioc w z).filter Nat.Prime).sort_nodup (· ≥ ·)
    have hnd_filt : (L.filter (fun p => decide (u < p))).Nodup := hnd_L.filter _
    have htoFinset :
        (L.filter (fun p => decide (u < p))).toFinset = (Finset.Ioc u z).filter Nat.Prime := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [Finset.mem_sort (· ≥ ·)]
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨⟨_, hpz⟩, hpr⟩, hup⟩ => ⟨⟨hup, hpz⟩, hpr⟩,
        fun ⟨⟨hup, hpz⟩, hpr⟩ => ⟨⟨⟨lt_of_le_of_lt hwu hup, hpz⟩, hpr⟩, hup⟩⟩
    have hlist_sum_eq :
        ((L.filter (fun p => decide (u < p))).map (fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 2))).sum =
          ∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2) := by
      rw [← htoFinset, ← List.sum_toFinset (fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 2)) hnd_filt]
    rw [hlist_sum_eq] at h1
    have hsum_le := sum_prime_inv_sub_two_Ioc_le hu5 huz
    have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hexp_le :
        Real.exp (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2)) ≤
          Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) := by
      calc Real.exp (∑ q ∈ (Finset.Ioc u z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2))
          ≤ Real.exp (Real.log (Real.log (z : ℝ) / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ)) :=
            Real.exp_le_exp.mpr hsum_le
        _ = (Real.log (z : ℝ) / Real.log (u : ℝ)) * Real.exp (16 / Real.log (u : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (div_pos hlogz_pos hlogu_pos)]
        _ = Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) := mul_comm _ _
    have hVL_nn : 0 ≤ rosserPrimeDensity L :=
      (rosserListMainTerm_deficit_and_excess_identities 2 1 L
        (fun r hr => le_trans (by omega) (hL5 r hr))).1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hexp_le hVL_nn)
  -- Instantiate at `u = w` where `L.filter (· ≤ w) = []`
  have hfilt_w : L.filter (fun p => decide (p ≤ w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have hp_mem : p ∈ (Finset.Ioc w z).filter Nat.Prime := (Finset.mem_sort (· ≥ ·)).mp hp
    have hwp : w < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    simp [not_le.mpr hwp]
  have hw_inst := hratio_all w le_rfl hwz
  rw [hfilt_w] at hw_inst
  simp only [rosserPrimeDensity] at hw_inst
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hfac_pos : 0 < Real.exp (16 / Real.log (w : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ)) :=
    mul_pos (Real.exp_pos _) (div_pos hlogz_pos hlogw_pos)
  have hlo :
      Real.exp (-16 / Real.log (w : ℝ)) * (Real.log (w : ℝ) / Real.log (z : ℝ)) ≤
        rosserPrimeDensity L := by
    have hprod_id :
        (Real.exp (-16 / Real.log (w : ℝ)) * (Real.log (w : ℝ) / Real.log (z : ℝ))) *
          (Real.exp (16 / Real.log (w : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ))) = 1 := by
      have hexp_mul :
          Real.exp (-16 / Real.log (w : ℝ)) * Real.exp (16 / Real.log (w : ℝ)) = 1 := by
        rw [← Real.exp_add]
        have : -16 / Real.log (w : ℝ) + 16 / Real.log (w : ℝ) = 0 := by ring
        rw [this, Real.exp_zero]
      have hdiv_mul :
          (Real.log (w : ℝ) / Real.log (z : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ)) = 1 := by
        have : Real.log (w : ℝ) ≠ 0 := ne_of_gt hlogw_pos
        have : Real.log (z : ℝ) ≠ 0 := ne_of_gt hlogz_pos
        field_simp
      calc (Real.exp (-16 / Real.log (w : ℝ)) * (Real.log (w : ℝ) / Real.log (z : ℝ))) *
              (Real.exp (16 / Real.log (w : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ)))
          = (Real.exp (-16 / Real.log (w : ℝ)) * Real.exp (16 / Real.log (w : ℝ))) *
              ((Real.log (w : ℝ) / Real.log (z : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ))) := by ring
        _ = 1 * 1 := by rw [hexp_mul, hdiv_mul]
        _ = 1 := one_mul 1
    have hmul := mul_le_mul_of_nonneg_left hw_inst
      (le_of_lt (mul_pos (Real.exp_pos (-16 / Real.log (w : ℝ))) (div_pos hlogw_pos hlogz_pos)))
    rw [mul_one, ← mul_assoc, hprod_id, one_mul] at hmul
    exact hmul
  exact ⟨hratio_all, hlo, lt_of_lt_of_le (mul_pos (Real.exp_pos _) (div_pos hlogw_pos hlogz_pos)) hlo⟩

/-- Depth-graded component of `rosserErr`: counts violations occurring after **exact** prefix depth `m`
(`m` primes chosen before the violating prime `q`). -/
def rosserErrAtDepth : ℕ → Bool → ℕ → ℕ → ℕ → List ℕ → ℝ
  | _, _, _, _, _, [] => 0
  | m, checkNow, B, D, acc, q :: qs =>
      let skip := rosserErrAtDepth m checkNow B D acc qs
      if checkNow then
        if acc * q ^ B ≤ D then
          match m with
          | 0 => skip
          | m' + 1 => skip + (1 / ((q : ℝ) - 1)) * rosserErrAtDepth m' false B D (acc * q) qs
        else
          match m with
          | 0 => skip + (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs
          | _ + 1 => skip
      else
        match m with
        | 0 => skip
        | m' + 1 => skip + (1 / ((q : ℝ) - 1)) * rosserErrAtDepth m' true B D (acc * q) qs

/-- Exact finite decomposition `rosserErr checkNow B D acc L = ∑ m ∈ range (L.length + 1), rosserErrAtDepth m ...`. -/
theorem rosserErr_eq_sum_rosserErrAtDepth (B D : ℕ) :
    ∀ (L : List ℕ) (M : ℕ), L.length ≤ M →
      ∀ (checkNow : Bool) (acc : ℕ),
        rosserErr checkNow B D acc L =
          ∑ m ∈ Finset.range (M + 1), rosserErrAtDepth m checkNow B D acc L
  | [], M, _, checkNow, acc => by
      cases checkNow <;> simp [rosserErr, rosserErrAtDepth]
  | q :: qs, 0, hlen, _, _ => by
      simp only [List.length_cons] at hlen; omega
  | q :: qs, M' + 1, hlen, checkNow, acc => by
      have hlen_qs : qs.length ≤ M' := by simp only [List.length_cons] at hlen; omega
      have hvanish_top : ∀ (b : Bool) (a : ℕ), rosserErrAtDepth (M' + 1) b B D a qs = 0 := by
        clear hlen checkNow acc q
        revert M'
        induction qs with
        | nil => intros; simp [rosserErrAtDepth]
        | cons r rs ih =>
            intro M' hrs b a
            have h0 : rs.length < M' := by simp only [List.length_cons] at hrs; omega
            cases M' with
            | zero => omega
            | succ M'' =>
                have hlen_rs : rs.length ≤ M'' := by omega
                cases b
                · simp [rosserErrAtDepth, ih (M'' + 1) (by omega) false a, ih M'' hlen_rs true (a * r)]
                · by_cases hc : a * r ^ B ≤ D
                  · simp [rosserErrAtDepth, hc, ih (M'' + 1) (by omega) true a, ih M'' hlen_rs false (a * r)]
                  · simp [rosserErrAtDepth, hc, ih (M'' + 1) (by omega) true a]
      cases checkNow
      · simp only [rosserErr, Bool.false_eq_true, ↓reduceIte,
          rosserErr_eq_sum_rosserErrAtDepth B D qs (M' + 1) (by omega) false acc,
          rosserErr_eq_sum_rosserErrAtDepth B D qs M' hlen_qs true (acc * q)]
        rw [Finset.sum_range_succ' _ (M' + 1), Finset.sum_range_succ' _ (M' + 1)]
        simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_add_distrib]
        ring
      · by_cases hcond : acc * q ^ B ≤ D
        · simp only [rosserErr, ↓reduceIte, hcond,
            rosserErr_eq_sum_rosserErrAtDepth B D qs (M' + 1) (by omega) true acc,
            rosserErr_eq_sum_rosserErrAtDepth B D qs M' hlen_qs false (acc * q)]
          rw [Finset.sum_range_succ' _ (M' + 1), Finset.sum_range_succ' _ (M' + 1)]
          simp only [rosserErrAtDepth, ↓reduceIte, hcond, Finset.mul_sum]
          rw [Finset.sum_add_distrib]
          ring
        · simp only [rosserErr, ↓reduceIte, hcond,
            rosserErr_eq_sum_rosserErrAtDepth B D qs (M' + 1) (by omega) true acc]
          rw [Finset.sum_range_succ' _ (M' + 1), Finset.sum_range_succ' _ (M' + 1)]
          simp only [rosserErrAtDepth, ↓reduceIte, hcond]
          ring

/-- **Zero-Tuple Binomial Telescoping Bound on `rosserErrAtDepth` (`m ≥ 0`)**:
Let `B ≥ 2` and let `L` be a strictly descending list of primes `≥ 3` (`∀ q ∈ L, 3 ≤ q`), with real
remaining budget `R_rem ≥ 1` (`(acc : ℝ) * R_rem ≤ (D : ℝ)`):
1. **Even depth `m = 2 * r` (`checkNow = true`)**: setting
   `P_min := (R_rem ^ (((B - 2 : ℝ) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))` and `u_cut := Nat.floor P_min`,
   `rosserErrAtDepth (2 * r) true B D acc L ≤
     rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
       ((((L.filter (fun p => decide (u_cut < p))).map (fun p => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r) /
         ((2 * r).factorial : ℝ))`
   (and at `r = 0`, even sharper:
   `rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
     rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut)))`);
2. **Odd depth `m = 2 * r + 1` (`checkNow = false`)** when `∀ q ∈ L, (q : ℝ) ≤ Z_top` (`1 ≤ Z_top`,
   `Z_top ≤ R_rem`): setting
   `P_min := ((R_rem / Z_top) ^ (((B - 2 : ℝ) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))` and `u_cut := Nat.floor P_min`,
   `rosserErrAtDepth (2 * r + 1) false B D acc L ≤
     rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
       ((((L.filter (fun p => decide (u_cut < p))).map (fun p => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
         ((2 * r + 1).factorial : ℝ))`. -/
theorem rosserErrAtDepth_binomial_bounds {B D : ℕ} (hB2 : 2 ≤ B) :
    (∀ (r : ℕ) (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
      ∀ (acc : ℕ) (R_rem : ℝ), 1 ≤ acc → 1 ≤ R_rem → (acc : ℝ) * R_rem ≤ (D : ℝ) →
        let P_min : ℝ := (R_rem ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))
        let u_cut : ℕ := Nat.floor P_min
        (r = 0 →
          rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
            rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut)))) ∧
        rosserErrAtDepth (2 * r) true B D acc L ≤
          rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
            ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r) /
              ((2 * r).factorial : ℝ))) ∧
    (∀ (r : ℕ) (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
      ∀ (acc : ℕ) (R_rem Z_top : ℝ), 1 ≤ acc → 1 ≤ Z_top → Z_top ≤ R_rem →
        (∀ q ∈ L, (q : ℝ) ≤ Z_top) → (acc : ℝ) * R_rem ≤ (D : ℝ) →
        let P_min : ℝ := ((R_rem / Z_top) ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))
        let u_cut : ℕ := Nat.floor P_min
        rosserErrAtDepth (2 * r + 1) false B D acc L ≤
          rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
            ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
              ((2 * r + 1).factorial : ℝ))) := by
  have hbinom_step : ∀ {m : ℕ} {H θ : ℝ}, 1 ≤ m → 0 ≤ H → 0 ≤ θ →
      H ^ m / (m.factorial : ℝ) + θ * (H ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
        (H + θ) ^ m / (m.factorial : ℝ) := by
    intro m H θ hm1 hH hθ
    cases m with
    | zero => omega
    | succ k =>
        simp only [Nat.add_sub_cancel]
        induction k with
        | zero =>
            simp only [Nat.reduceAdd, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
              pow_zero, Nat.factorial_zero, mul_one]
            exact le_rfl
        | succ j ih =>
            have hpoly : ∀ n : ℕ, H ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * θ * H ^ n ≤ (H + θ) ^ (n + 1) := by
              intro n
              induction n with
              | zero => simp
              | succ t iht =>
                  have hHt : H ^ (t + 1) ≤ (H + θ) ^ (t + 1) :=
                    pow_le_pow_left₀ hH (by linarith only [hθ]) (t + 1)
                  have hm1 := mul_le_mul_of_nonneg_left iht hH
                  have hm2 := mul_le_mul_of_nonneg_left hHt hθ
                  have halg_l :
                      H * (H ^ (t + 1) + ((t + 1 : ℕ) : ℝ) * θ * H ^ t) + θ * H ^ (t + 1) =
                        H ^ (t + 2) + ((t + 2 : ℕ) : ℝ) * θ * H ^ (t + 1) := by
                    push_cast; ring
                  have halg_r : (H + θ) ^ (t + 2) = H * (H + θ) ^ (t + 1) + θ * (H + θ) ^ (t + 1) := by
                    rw [pow_succ']; ring
                  linarith only [hm1, hm2, halg_l, halg_r]
            have hp := hpoly (j + 1)
            have hfac_pos : (0 : ℝ) < ((j + 2).factorial : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos _)
            have hdiv := div_le_div_of_nonneg_right hp (le_of_lt hfac_pos)
            have hfac_split : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hrew :
                (H ^ (j + 2) + ((j + 2 : ℕ) : ℝ) * θ * H ^ (j + 1)) / ((j + 2).factorial : ℝ) =
                  H ^ (j + 2) / ((j + 2).factorial : ℝ) +
                    θ * (H ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
              rw [add_div, hfac_split]
              have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              have hj1f_ne : ((j + 1).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos _))
              field_simp
            rwa [hrew] at hdiv
  have hvanish_le_q : ∀ (q m : ℕ) (b : Bool) (M : List ℕ) (a : ℕ),
      (∀ p ∈ M, p ≤ q) → a * q ^ (m + B) ≤ D →
      rosserErrAtDepth m b B D a M = 0 := by
    intro q m
    induction m with
    | zero =>
        intro b M a hM haD
        cases b
        · induction M with
          | nil => simp [rosserErrAtDepth]
          | cons p ps ihM =>
              simp [rosserErrAtDepth, ihM (fun y hy => hM y (List.mem_cons_of_mem p hy))]
        · induction M with
          | nil => simp [rosserErrAtDepth]
          | cons p ps ihM =>
              have hpq : p ≤ q := hM p List.mem_cons_self
              have hc : a * p ^ B ≤ D :=
                le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hpq B))
                  (by simpa using haD)
              simp [rosserErrAtDepth, hc,
                ihM (fun y hy => hM y (List.mem_cons_of_mem p hy))]
    | succ m' ihm =>
        intro b M a hM haD
        induction M with
        | nil => simp [rosserErrAtDepth]
        | cons p ps ihM =>
            have hpq : p ≤ q := hM p List.mem_cons_self
            have hps : ∀ y ∈ ps, y ≤ q := fun y hy => hM y (List.mem_cons_of_mem p hy)
            have ha_take : (a * p) * q ^ (m' + B) ≤ D := by
              calc (a * p) * q ^ (m' + B)
                  ≤ (a * q) * q ^ (m' + B) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a hpq)
                _ = a * q ^ (m' + 1 + B) := by
                    have hq_exp : q * q ^ (m' + B) = q ^ (m' + 1 + B) := by
                      rw [show m' + 1 + B = (m' + B) + 1 by omega, pow_succ']
                    rw [mul_assoc, hq_exp]
                _ ≤ D := haD
            cases b
            · simp [rosserErrAtDepth, ihM hps, ihm true ps (a * p) hps ha_take]
            · by_cases hc : a * p ^ B ≤ D
              · simp [rosserErrAtDepth, hc, ihM hps, ihm false ps (a * p) hps ha_take]
              · simp [rosserErrAtDepth, hc, ihM hps]
  have hbernoulli_qpow : ∀ {q k : ℕ} {R : ℝ}, 1 ≤ R →
      q ≤ Nat.floor ((R ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ k)) ^ (1 / (B : ℝ))) →
      ((q ^ (2 * k + B) : ℕ) : ℝ) ≤ R := by
    intro q k R hR1 hqu
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    let P_m : ℝ := (R ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ k)) ^ (1 / (B : ℝ))
    have hP_nn : 0 ≤ P_m := by
      dsimp [P_m]; exact Real.rpow_nonneg (Real.rpow_nonneg (by linarith only [hR1]) _) _
    have hqu' : q ≤ Nat.floor P_m := hqu
    have hq_le_P : (q : ℝ) ≤ P_m := le_trans (by exact_mod_cast hqu') (Nat.floor_le hP_nn)
    let x : ℝ := 2 / (B : ℝ)
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hx_le1 : x ≤ 1 := by
      dsimp [x]
      have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      exact (div_le_one hB_pos).mpr h2B
    have hbern : (1 + (k : ℝ) * x) * (1 - x) ^ k ≤ 1 := by
      have h1 : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
        simpa only [mul_comm (k : ℝ) x] using
          one_add_mul_le_pow (by linarith only [hx_nn] : (-2 : ℝ) ≤ x) k
      calc (1 + (k : ℝ) * x) * (1 - x) ^ k
          ≤ (1 + x) ^ k * (1 - x) ^ k :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith only [hx_le1]) k)
        _ = (1 - x ^ 2) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ 1 ^ k := pow_le_pow_left₀ (by nlinarith only [hx_nn, hx_le1])
            (by nlinarith only [hx_nn]) k
        _ = 1 := one_pow k
    have hexp_eq :
        ((((B : ℝ) - 2) / (B : ℝ)) ^ k) * (1 / (B : ℝ)) * ((2 * k + B : ℕ) : ℝ) =
          (1 + (k : ℝ) * x) * (1 - x) ^ k := by
      dsimp [x]
      have h1mx : (((B : ℝ) - 2) / (B : ℝ)) = 1 - 2 / (B : ℝ) := by
        have : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
        field_simp
      rw [h1mx]; push_cast
      have : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
      field_simp; ring
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    calc (q : ℝ) ^ ((2 * k + B : ℕ) : ℝ)
        ≤ P_m ^ ((2 * k + B : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hq_le_P (Nat.cast_nonneg _)
      _ = R ^ (((((B : ℝ) - 2) / (B : ℝ)) ^ k) * (1 / (B : ℝ)) * ((2 * k + B : ℕ) : ℝ)) := by
          dsimp [P_m]
          rw [← Real.rpow_mul (Real.rpow_nonneg (by linarith only [hR1]) _),
            ← Real.rpow_mul (by linarith only [hR1]), ← mul_assoc]
      _ = R ^ ((1 + (k : ℝ) * x) * (1 - x) ^ k) := by rw [hexp_eq]
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 hbern
      _ = R := Real.rpow_one R
  have hmain : ∀ r : ℕ,
      (∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
        ∀ (acc : ℕ) (R_rem : ℝ), 1 ≤ acc → 1 ≤ R_rem → (acc : ℝ) * R_rem ≤ (D : ℝ) →
          let P_min : ℝ := (R_rem ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))
          let u_cut : ℕ := Nat.floor P_min
          (r = 0 →
            rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
              rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut)))) ∧
          rosserErrAtDepth (2 * r) true B D acc L ≤
            rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
              ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r) /
                ((2 * r).factorial : ℝ))) ∧
      (∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
        ∀ (acc : ℕ) (R_rem Z_top : ℝ), 1 ≤ acc → 1 ≤ Z_top → Z_top ≤ R_rem →
          (∀ q ∈ L, (q : ℝ) ≤ Z_top) → (acc : ℝ) * R_rem ≤ (D : ℝ) →
          let P_min : ℝ := ((R_rem / Z_top) ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ r)) ^ (1 / (B : ℝ))
          let u_cut : ℕ := Nat.floor P_min
          rosserErrAtDepth (2 * r + 1) false B D acc L ≤
            rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
              ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
                ((2 * r + 1).factorial : ℝ))) := by
    intro r
    induction r with
    | zero =>
        have heven0 : ∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
            ∀ (acc : ℕ) (R_rem : ℝ), 1 ≤ acc → 1 ≤ R_rem → (acc : ℝ) * R_rem ≤ (D : ℝ) →
              let P_min : ℝ := (R_rem ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ 0)) ^ (1 / (B : ℝ))
              let u_cut : ℕ := Nat.floor P_min
              rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
                rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) := by
          intro L
          induction L with
          | nil => intros; simp [rosserPrimeDensity, rosserErrAtDepth]
          | cons q qs ihL =>
              intro hpw hge3 acc R_rem hacc1 hR1 haccR P_min u_cut
              rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
              have hqs3 : ∀ p ∈ qs, 3 ≤ p := fun p hp => hge3 p (List.mem_cons_of_mem q hp)
              have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
              have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
              have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_r]
              have hih := ihL hpw_qs hqs3 acc R_rem hacc1 hR1 haccR
              have hV_qs_nn : 0 ≤ rosserPrimeDensity qs :=
                (rosserListMainTerm_deficit_and_excess_identities B D qs
                  (fun p hp => le_trans (by omega) (hqs3 p hp))).1
              by_cases hqu : q ≤ u_cut
              · have hqB_le_R : ((q ^ (2 * 0 + B) : ℕ) : ℝ) ≤ R_rem :=
                  hbernoulli_qpow hR1 hqu
                have hall_q : ∀ p ∈ q :: qs, p ≤ q := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hps
                  · exact le_rfl
                  · exact le_of_lt (hq_gt p hps)
                have haD : acc * q ^ (0 + B) ≤ D := by
                  have hm : ((acc * q ^ (0 + B) : ℕ) : ℝ) ≤ (D : ℝ) := by
                    rw [Nat.cast_mul]
                    exact le_trans
                      (mul_le_mul_of_nonneg_left (by simpa using hqB_le_R) (Nat.cast_nonneg acc))
                      haccR
                  exact_mod_cast hm
                have hfilt_all : (q :: qs).filter (fun p => decide (p ≤ u_cut)) = q :: qs := by
                  rw [List.filter_eq_self]
                  intro p hp
                  exact decide_eq_true (le_trans (hall_q p hp) hqu)
                rw [hvanish_le_q q 0 true (q :: qs) acc hall_q haD, add_zero, hfilt_all]
              · simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte]
                by_cases hcond : acc * q ^ B ≤ D
                · simp only [rosserErrAtDepth, ↓reduceIte, hcond, rosserPrimeDensity]
                  have hle_V : (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs ≤ rosserPrimeDensity qs := by
                    have hnn : 0 ≤ (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs :=
                      mul_nonneg (le_of_lt (one_div_pos.mpr hq1_pos)) hV_qs_nn
                    linarith only [hnn]
                  linarith only [hle_V, hih]
                · simp only [rosserErrAtDepth, ↓reduceIte, hcond, rosserPrimeDensity]
                  have hid : (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs +
                      (rosserErrAtDepth 0 true B D acc qs + (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs) =
                      rosserPrimeDensity qs + rosserErrAtDepth 0 true B D acc qs := by ring
                  rw [hid]; exact hih
        have heven0_full : ∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
            ∀ (acc : ℕ) (R_rem : ℝ), 1 ≤ acc → 1 ≤ R_rem → (acc : ℝ) * R_rem ≤ (D : ℝ) →
              let P_min : ℝ := (R_rem ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ 0)) ^ (1 / (B : ℝ))
              let u_cut : ℕ := Nat.floor P_min
              (0 = 0 →
                rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
                  rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut)))) ∧
              rosserErrAtDepth (2 * 0) true B D acc L ≤
                rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
                  ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * 0) /
                    ((2 * 0).factorial : ℝ)) := by
          intro L hpw hge3 acc R_rem hacc1 hR1 haccR P_min u_cut
          have h1 := heven0 L hpw hge3 acc R_rem hacc1 hR1 haccR
          have hVL_nn : 0 ≤ rosserPrimeDensity L :=
            (rosserListMainTerm_deficit_and_excess_identities B D L
              (fun p hp => le_trans (by omega) (hge3 p hp))).1
          refine ⟨fun _ => h1, ?_⟩
          simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          linarith only [h1, hVL_nn]
        refine ⟨heven0_full, ?_⟩
        intro L
        induction L with
        | nil => intros; simp [rosserErrAtDepth]
        | cons q qs ihL =>
            intro hpw hge3 acc R_rem Z_top hacc1 hZ1 hZR hqZ haccR P_min u_cut
            rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
            have hqs3 : ∀ p ∈ qs, 3 ≤ p := fun p hp => hge3 p (List.mem_cons_of_mem q hp)
            have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
            have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
            have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_r]
            have hqsZ : ∀ p ∈ qs, (p : ℝ) ≤ Z_top := fun p hp => hqZ p (List.mem_cons_of_mem q hp)
            have hq_le_Z : (q : ℝ) ≤ Z_top := hqZ q List.mem_cons_self
            have hih := ihL hpw_qs hqs3 acc R_rem Z_top hacc1 hZ1 hZR hqsZ haccR
            have hRZ1 : 1 ≤ R_rem / Z_top := (one_le_div (by linarith only [hZ1])).mpr hZR
            have haccq_R : ((acc * q : ℕ) : ℝ) * (R_rem / Z_top) ≤ (D : ℝ) := by
              rw [Nat.cast_mul]
              calc (acc : ℝ) * (q : ℝ) * (R_rem / Z_top)
                  ≤ (acc : ℝ) * Z_top * (R_rem / Z_top) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hq_le_Z (Nat.cast_nonneg acc))
                      (le_trans zero_le_one hRZ1)
                _ = (acc : ℝ) * R_rem := by
                    have : Z_top ≠ 0 := by linarith only [hZ1]
                    field_simp
                _ ≤ (D : ℝ) := haccR
            by_cases hqu : q ≤ u_cut
            · have hqB_le : ((q ^ (2 * 0 + B) : ℕ) : ℝ) ≤ R_rem / Z_top :=
                hbernoulli_qpow hRZ1 hqu
              have herr1_zero : ∀ (M : List ℕ), (∀ p ∈ M, p ≤ q) →
                  rosserErrAtDepth 1 false B D acc M = 0 := by
                intro M
                induction M with
                | nil => intro _; simp [rosserErrAtDepth]
                | cons r₁ rs ihM =>
                    intro hM
                    have hr₁_le : r₁ ≤ q := hM r₁ List.mem_cons_self
                    have hrs_le : ∀ p ∈ rs, p ≤ q := fun p hp => hM p (List.mem_cons_of_mem r₁ hp)
                    have haD : (acc * r₁) * q ^ (0 + B) ≤ D := by
                      rw [Nat.zero_add]
                      have hr₁_Z : (r₁ : ℝ) ≤ Z_top := le_trans (by exact_mod_cast hr₁_le) hq_le_Z
                      have hm : (((acc * r₁) * q ^ B : ℕ) : ℝ) ≤ (D : ℝ) := by
                        push_cast
                        calc (acc : ℝ) * (r₁ : ℝ) * (q : ℝ) ^ B
                            ≤ (acc : ℝ) * Z_top * (R_rem / Z_top) :=
                              mul_le_mul
                                (mul_le_mul_of_nonneg_left hr₁_Z (Nat.cast_nonneg acc))
                                (by simpa using hqB_le) (by positivity) (by positivity)
                          _ = (acc : ℝ) * R_rem := by
                              have : Z_top ≠ 0 := by linarith only [hZ1]
                              field_simp
                          _ ≤ (D : ℝ) := haccR
                      exact_mod_cast hm
                    simp [rosserErrAtDepth, ihM hrs_le, hvanish_le_q q 0 true rs (acc * r₁) hrs_le haD]
              have hall_le_q : ∀ p ∈ q :: qs, p ≤ q := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hps
                · exact le_rfl
                · exact le_of_lt (hq_gt p hps)
              rw [show 2 * 0 + 1 = 1 by rfl, herr1_zero (q :: qs) hall_le_q]
              have hVf_nn : 0 ≤ rosserPrimeDensity ((q :: qs).filter (fun p => decide (p ≤ u_cut))) :=
                (rosserListMainTerm_deficit_and_excess_identities B D _
                  (fun p hp => le_trans (by omega) (hge3 p (List.mem_of_mem_filter hp)))).1
              have hsum_nn : 0 ≤ (((((q :: qs).filter (fun p => decide (u_cut < p))).map
                  (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ 1 / ((1 : ℕ).factorial : ℝ)) := by
                have h1 : ∀ x ∈ (((q :: qs).filter (fun p => decide (u_cut < p))).map
                    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))), 0 ≤ x := by
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                    exact_mod_cast hge3 p (List.mem_of_mem_filter hp)
                  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                  exact le_of_lt (one_div_pos.mpr hp1)
                exact div_nonneg (pow_nonneg (List.sum_nonneg h1) 1) (by positivity)
              exact mul_nonneg hVf_nn hsum_nn
            · have hgt : u_cut < q := not_le.mp hqu
              have htake : rosserErrAtDepth 0 true B D (acc * q) qs ≤
                  rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut))) * 1 := by
                have ht := (heven0_full qs hpw_qs hqs3 (acc * q) (R_rem / Z_top)
                  (Nat.mul_pos hacc1 (by omega)) hRZ1 haccq_R).2
                simpa only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using ht
              simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true hgt, List.map_cons, List.sum_cons]
              simp only [Nat.mul_zero, Nat.zero_add, rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte]
              let V_f := rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut)))
              let H_qs := ((qs.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum
              let θ_q : ℝ := 1 / ((q : ℝ) - 1)
              have hVf_nn : 0 ≤ V_f :=
                (rosserListMainTerm_deficit_and_excess_identities B D _
                  (fun p hp => le_trans (by omega) (hqs3 p (List.mem_of_mem_filter hp)))).1
              have hH_nn : 0 ≤ H_qs := List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast hqs3 p (List.mem_of_mem_filter hp)
                have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                exact le_of_lt (one_div_pos.mpr hp1)
              have hθ_nn : 0 ≤ θ_q := le_of_lt (one_div_pos.mpr hq1_pos)
              have hb := hbinom_step (m := 1) (H := H_qs) (θ := θ_q) le_rfl hH_nn hθ_nn
              simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hb
              have hmul_b := mul_le_mul_of_nonneg_left hb hVf_nn
              have h1 : θ_q * rosserErrAtDepth 0 true B D (acc * q) qs ≤ θ_q * (V_f * 1) :=
                mul_le_mul_of_nonneg_left htake hθ_nn
              have hrew : θ_q + H_qs = H_qs + θ_q := add_comm _ _
              change rosserErrAtDepth 1 false B D acc qs +
                  θ_q * rosserErrAtDepth 0 true B D (acc * q) qs ≤
                V_f * ((θ_q + H_qs) ^ 1 / ((1 : ℕ).factorial : ℝ))
              rw [hrew]
              change rosserErrAtDepth 1 false B D acc qs ≤
                V_f * (H_qs ^ 1 / ((1 : ℕ).factorial : ℝ)) at hih
              nlinarith only [hih, h1, hmul_b]
    | succ r' ihr =>
        rcases ihr with ⟨_, ih_odd⟩
        have heven_succ : ∀ (L : List ℕ), L.Pairwise (· > ·) → (∀ q ∈ L, 3 ≤ q) →
            ∀ (acc : ℕ) (R_rem : ℝ), 1 ≤ acc → 1 ≤ R_rem → (acc : ℝ) * R_rem ≤ (D : ℝ) →
              let P_min : ℝ := (R_rem ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ (r' + 1))) ^ (1 / (B : ℝ))
              let u_cut : ℕ := Nat.floor P_min
              ((r' + 1) = 0 →
                rosserPrimeDensity L + rosserErrAtDepth 0 true B D acc L ≤
                  rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut)))) ∧
              rosserErrAtDepth (2 * (r' + 1)) true B D acc L ≤
                rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_cut))) *
                  ((((L.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r' + 1)) /
                    ((2 * (r' + 1)).factorial : ℝ)) := by
          intro L
          induction L with
          | nil =>
              intros
              refine ⟨fun h => by omega, ?_⟩
              have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
              simp [h2r, rosserErrAtDepth]
          | cons q qs ihL =>
              intro hpw hge3 acc R_rem hacc1 hR1 haccR P_min u_cut
              rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
              have hqs3 : ∀ p ∈ qs, 3 ≤ p := fun p hp => hge3 p (List.mem_cons_of_mem q hp)
              have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
              have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
              have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_r]
              have hih := (ihL hpw_qs hqs3 acc R_rem hacc1 hR1 haccR).2
              refine ⟨fun h => by omega, ?_⟩
              have hVf_all_nn : 0 ≤ rosserPrimeDensity ((q :: qs).filter (fun p => decide (p ≤ u_cut))) :=
                (rosserListMainTerm_deficit_and_excess_identities B D _
                  (fun p hp => le_trans (by omega) (hge3 p (List.mem_of_mem_filter hp)))).1
              have hH_all_nn : 0 ≤ (((((q :: qs).filter (fun p => decide (u_cut < p))).map
                  (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r' + 1)) /
                    ((2 * (r' + 1)).factorial : ℝ)) := by
                have h1 : ∀ x ∈ (((q :: qs).filter (fun p => decide (u_cut < p))).map
                    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))), 0 ≤ x := by
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                    exact_mod_cast hge3 p (List.mem_of_mem_filter hp)
                  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                  exact le_of_lt (one_div_pos.mpr hp1)
                exact div_nonneg (pow_nonneg (List.sum_nonneg h1) _) (by positivity)
              by_cases hqu : q ≤ u_cut
              · have hpow_q_le_R : ((q ^ (2 * (r' + 1) + B) : ℕ) : ℝ) ≤ R_rem :=
                  hbernoulli_qpow hR1 hqu
                have hall_q : ∀ p ∈ q :: qs, p ≤ q := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hps
                  · exact le_rfl
                  · exact le_of_lt (hq_gt p hps)
                have hacc_qpow : acc * q ^ (2 * (r' + 1) + B) ≤ D := by
                  have hm : ((acc * q ^ (2 * (r' + 1) + B) : ℕ) : ℝ) ≤ (D : ℝ) := by
                    rw [Nat.cast_mul]
                    exact le_trans (mul_le_mul_of_nonneg_left hpow_q_le_R (Nat.cast_nonneg acc)) haccR
                  exact_mod_cast hm
                rw [hvanish_le_q q (2 * (r' + 1)) true (q :: qs) acc hall_q hacc_qpow]
                exact mul_nonneg hVf_all_nn hH_all_nn
              · have hgt : u_cut < q := not_le.mp hqu
                have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
                by_cases hcond : acc * q ^ B ≤ D
                · have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
                  have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
                  have hBm2_nn : 0 ≤ (((B : ℝ) - 2) / (B : ℝ)) :=
                    div_nonneg (by linarith only [h2B]) (le_of_lt hB_pos)
                  let R_pow : ℝ := R_rem ^ (((B : ℝ) - 2) / (B : ℝ))
                  have hRpow_ge1 : 1 ≤ R_pow := Real.one_le_rpow hR1 hBm2_nn
                  let R_odd : ℝ := (q : ℝ) * R_pow
                  have hZ_le_Rodd : (q : ℝ) ≤ R_odd := by
                    dsimp [R_odd]; nlinarith only [hq_r, hRpow_ge1]
                  have hqs_le_q : ∀ p ∈ qs, (p : ℝ) ≤ (q : ℝ) :=
                    fun p hp => by exact_mod_cast le_of_lt (hq_gt p hp)
                  have hacc_pos_r : (0 : ℝ) < (acc : ℝ) := Nat.cast_pos.mpr hacc1
                  let U : ℝ := (D : ℝ) / (acc : ℝ)
                  have hR_le_U : R_rem ≤ U := (le_div_iff₀ hacc_pos_r).mpr (by linarith only [haccR])
                  have hU_ge1 : 1 ≤ U := le_trans hR1 hR_le_U
                  have hqB_le_U : (q : ℝ) ^ (B : ℝ) ≤ U := by
                    rw [Real.rpow_natCast]
                    have hc_r : (acc : ℝ) * (q : ℝ) ^ B ≤ (D : ℝ) := by exact_mod_cast hcond
                    exact (le_div_iff₀ hacc_pos_r).mpr (by linarith only [hc_r])
                  have hq_le_U1B : (q : ℝ) ≤ U ^ (1 / (B : ℝ)) := by
                    calc (q : ℝ) = ((q : ℝ) ^ (B : ℝ)) ^ (1 / (B : ℝ)) := by
                          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hB_pos),
                            Real.rpow_one]
                      _ ≤ U ^ (1 / (B : ℝ)) :=
                          Real.rpow_le_rpow (by positivity) hqB_le_U (by positivity)
                  have hq2_le_U2B : (q : ℝ) ^ 2 ≤ U ^ (2 / (B : ℝ)) := by
                    have h1 : (q : ℝ) ^ (2 : ℝ) ≤ (U ^ (1 / (B : ℝ))) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow (by positivity) hq_le_U1B (by norm_num)
                    rw [Real.rpow_ofNat] at h1
                    rw [← Real.rpow_mul (by linarith only [hU_ge1])] at h1
                    have h2div : (1 / (B : ℝ)) * 2 = 2 / (B : ℝ) := by ring
                    rwa [h2div] at h1
                  have hRpow_le_U : R_pow ≤ U ^ (((B : ℝ) - 2) / (B : ℝ)) :=
                    Real.rpow_le_rpow (by linarith only [hR1]) hR_le_U hBm2_nn
                  have haccq_Rodd : ((acc * q : ℕ) : ℝ) * R_odd ≤ (D : ℝ) := by
                    dsimp [R_odd]
                    rw [Nat.cast_mul]
                    have hprod_U : U ^ (2 / (B : ℝ)) * U ^ (((B : ℝ) - 2) / (B : ℝ)) = U := by
                      rw [← Real.rpow_add (by linarith only [hU_ge1])]
                      have hex : 2 / (B : ℝ) + ((B : ℝ) - 2) / (B : ℝ) = 1 := by
                        have : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
                        field_simp; ring
                      rw [hex, Real.rpow_one]
                    calc (acc : ℝ) * (q : ℝ) * ((q : ℝ) * R_pow)
                        = (acc : ℝ) * ((q : ℝ) ^ 2 * R_pow) := by ring
                      _ ≤ (acc : ℝ) * (U ^ (2 / (B : ℝ)) * U ^ (((B : ℝ) - 2) / (B : ℝ))) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul hq2_le_U2B hRpow_le_U
                              (Real.rpow_nonneg (by linarith only [hR1]) _) (by positivity))
                            (le_of_lt hacc_pos_r)
                      _ = (acc : ℝ) * U := by rw [hprod_U]
                      _ = (D : ℝ) := mul_div_cancel₀ (D : ℝ) (ne_of_gt hacc_pos_r)
                  have hPmin_eq :
                      ((R_odd / (q : ℝ)) ^ ((((B : ℝ) - 2) / (B : ℝ)) ^ r')) ^ (1 / (B : ℝ)) = P_min := by
                    dsimp [R_odd, R_pow, P_min]
                    congr 1
                    have hq_ne : (q : ℝ) ≠ 0 := by linarith only [hq_r]
                    rw [mul_div_cancel_left₀ _ hq_ne,
                      ← Real.rpow_mul (by linarith only [hR1]), ← pow_succ']
                  have htake_raw :
                      rosserErrAtDepth (2 * r' + 1) false B D (acc * q) qs ≤
                        rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut))) *
                          ((((qs.filter (fun p => decide (u_cut < p))).map
                              (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r' + 1) /
                            ((2 * r' + 1).factorial : ℝ)) := by
                    have ht := ih_odd qs hpw_qs hqs3 (acc * q) R_odd (q : ℝ)
                      (Nat.mul_pos hacc1 (by omega)) (by linarith only [hq_r]) hZ_le_Rodd
                      hqs_le_q haccq_Rodd
                    dsimp only at ht
                    rwa [hPmin_eq] at ht
                  simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte,
                    decide_eq_true hgt, List.map_cons, List.sum_cons]
                  conv_lhs => rw [h2r]
                  simp only [rosserErrAtDepth, ↓reduceIte, hcond]
                  rw [← h2r]
                  let V_f := rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut)))
                  let H_qs := ((qs.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum
                  let θ_q : ℝ := 1 / ((q : ℝ) - 1)
                  have hVf_nn : 0 ≤ V_f :=
                    (rosserListMainTerm_deficit_and_excess_identities B D _
                      (fun p hp => le_trans (by omega) (hqs3 p (List.mem_of_mem_filter hp)))).1
                  have hH_nn : 0 ≤ H_qs := List.sum_nonneg fun x hx => by
                    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                      exact_mod_cast hqs3 p (List.mem_of_mem_filter hp)
                    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                    exact le_of_lt (one_div_pos.mpr hp1)
                  have hθ_nn : 0 ≤ θ_q := le_of_lt (one_div_pos.mpr hq1_pos)
                  have hb := hbinom_step (m := 2 * (r' + 1)) (H := H_qs) (θ := θ_q) (by omega) hH_nn hθ_nn
                  have hsub_m : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
                  rw [hsub_m] at hb
                  have hmul_b := mul_le_mul_of_nonneg_left hb hVf_nn
                  have h1 : θ_q * rosserErrAtDepth (2 * r' + 1) false B D (acc * q) qs ≤
                      θ_q * (V_f * (H_qs ^ (2 * r' + 1) / ((2 * r' + 1).factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_left htake_raw hθ_nn
                  have hrew : θ_q + H_qs = H_qs + θ_q := add_comm _ _
                  change rosserErrAtDepth (2 * (r' + 1)) true B D acc qs +
                      θ_q * rosserErrAtDepth (2 * r' + 1) false B D (acc * q) qs ≤
                    V_f * ((θ_q + H_qs) ^ (2 * (r' + 1)) / ((2 * (r' + 1)).factorial : ℝ))
                  rw [hrew]
                  change rosserErrAtDepth (2 * (r' + 1)) true B D acc qs ≤
                    V_f * (H_qs ^ (2 * (r' + 1)) / ((2 * (r' + 1)).factorial : ℝ)) at hih
                  nlinarith only [hih, h1, hmul_b]
                · simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte,
                    decide_eq_true hgt, List.map_cons, List.sum_cons]
                  conv_lhs => rw [h2r]
                  simp only [rosserErrAtDepth, ↓reduceIte, hcond]
                  rw [← h2r]
                  let V_f := rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut)))
                  let H_qs := ((qs.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum
                  let θ_q : ℝ := 1 / ((q : ℝ) - 1)
                  have hVf_nn : 0 ≤ V_f :=
                    (rosserListMainTerm_deficit_and_excess_identities B D _
                      (fun p hp => le_trans (by omega) (hqs3 p (List.mem_of_mem_filter hp)))).1
                  have hH_nn : 0 ≤ H_qs := List.sum_nonneg fun x hx => by
                    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                      exact_mod_cast hqs3 p (List.mem_of_mem_filter hp)
                    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                    exact le_of_lt (one_div_pos.mpr hp1)
                  have hθ_nn : 0 ≤ θ_q := le_of_lt (one_div_pos.mpr hq1_pos)
                  have hpow_le : H_qs ^ (2 * (r' + 1)) ≤ (θ_q + H_qs) ^ (2 * (r' + 1)) :=
                    pow_le_pow_left₀ hH_nn (by linarith only [hθ_nn]) _
                  exact le_trans hih
                    (mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right hpow_le (by positivity)) hVf_nn)
        refine ⟨heven_succ, ?_⟩
        intro L
        induction L with
        | nil =>
            intros
            simp [rosserErrAtDepth]
        | cons q qs ihL =>
            intro hpw hge3 acc R_rem Z_top hacc1 hZ1 hZR hqZ haccR P_min u_cut
            rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
            have hqs3 : ∀ p ∈ qs, 3 ≤ p := fun p hp => hge3 p (List.mem_cons_of_mem q hp)
            have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
            have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
            have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_r]
            have hqsZ : ∀ p ∈ qs, (p : ℝ) ≤ Z_top := fun p hp => hqZ p (List.mem_cons_of_mem q hp)
            have hq_le_Z : (q : ℝ) ≤ Z_top := hqZ q List.mem_cons_self
            have hih := ihL hpw_qs hqs3 acc R_rem Z_top hacc1 hZ1 hZR hqsZ haccR
            have hRZ1 : 1 ≤ R_rem / Z_top := (one_le_div (by linarith only [hZ1])).mpr hZR
            have haccq_R : ((acc * q : ℕ) : ℝ) * (R_rem / Z_top) ≤ (D : ℝ) := by
              rw [Nat.cast_mul]
              calc (acc : ℝ) * (q : ℝ) * (R_rem / Z_top)
                  ≤ (acc : ℝ) * Z_top * (R_rem / Z_top) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hq_le_Z (Nat.cast_nonneg acc))
                      (le_trans zero_le_one hRZ1)
                _ = (acc : ℝ) * R_rem := by
                    have : Z_top ≠ 0 := by linarith only [hZ1]
                    field_simp
                _ ≤ (D : ℝ) := haccR
            by_cases hqu : q ≤ u_cut
            · have hqB_le : ((q ^ (2 * (r' + 1) + B) : ℕ) : ℝ) ≤ R_rem / Z_top :=
                hbernoulli_qpow hRZ1 hqu
              have herrodd_zero : ∀ (M : List ℕ), (∀ p ∈ M, p ≤ q) →
                  rosserErrAtDepth (2 * (r' + 1) + 1) false B D acc M = 0 := by
                intro M
                induction M with
                | nil => intro _; simp [rosserErrAtDepth]
                | cons r₁ rs ihM =>
                    intro hM
                    have hr₁_le : r₁ ≤ q := hM r₁ List.mem_cons_self
                    have hrs_le : ∀ p ∈ rs, p ≤ q := fun p hp => hM p (List.mem_cons_of_mem r₁ hp)
                    have haD : (acc * r₁) * q ^ (2 * (r' + 1) + B) ≤ D := by
                      have hr₁_Z : (r₁ : ℝ) ≤ Z_top := le_trans (by exact_mod_cast hr₁_le) hq_le_Z
                      have hm : (((acc * r₁) * q ^ (2 * (r' + 1) + B) : ℕ) : ℝ) ≤ (D : ℝ) := by
                        push_cast
                        calc (acc : ℝ) * (r₁ : ℝ) * (q : ℝ) ^ (2 * (r' + 1) + B)
                            ≤ (acc : ℝ) * Z_top * (R_rem / Z_top) :=
                              mul_le_mul
                                (mul_le_mul_of_nonneg_left hr₁_Z (Nat.cast_nonneg acc))
                                (by simpa using hqB_le) (by positivity) (by positivity)
                          _ = (acc : ℝ) * R_rem := by
                              have : Z_top ≠ 0 := by linarith only [hZ1]
                              field_simp
                          _ ≤ (D : ℝ) := haccR
                      exact_mod_cast hm
                    simp [rosserErrAtDepth, ihM hrs_le,
                      hvanish_le_q q (2 * (r' + 1)) true rs (acc * r₁) hrs_le haD]
              have hall_le_q : ∀ p ∈ q :: qs, p ≤ q := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hps
                · exact le_rfl
                · exact le_of_lt (hq_gt p hps)
              rw [herrodd_zero (q :: qs) hall_le_q]
              have hVf_nn : 0 ≤ rosserPrimeDensity ((q :: qs).filter (fun p => decide (p ≤ u_cut))) :=
                (rosserListMainTerm_deficit_and_excess_identities B D _
                  (fun p hp => le_trans (by omega) (hge3 p (List.mem_of_mem_filter hp)))).1
              have hsum_nn : 0 ≤ (((((q :: qs).filter (fun p => decide (u_cut < p))).map
                  (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r' + 1) + 1) /
                    ((2 * (r' + 1) + 1).factorial : ℝ)) := by
                have h1 : ∀ x ∈ (((q :: qs).filter (fun p => decide (u_cut < p))).map
                    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))), 0 ≤ x := by
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                    exact_mod_cast hge3 p (List.mem_of_mem_filter hp)
                  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                  exact le_of_lt (one_div_pos.mpr hp1)
                exact div_nonneg (pow_nonneg (List.sum_nonneg h1) _) (by positivity)
              exact mul_nonneg hVf_nn hsum_nn
            · have hgt : u_cut < q := not_le.mp hqu
              have htake :
                  rosserErrAtDepth (2 * (r' + 1)) true B D (acc * q) qs ≤
                    rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut))) *
                      ((((qs.filter (fun p => decide (u_cut < p))).map
                          (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r' + 1)) /
                        ((2 * (r' + 1)).factorial : ℝ)) := by
                exact (heven_succ qs hpw_qs hqs3 (acc * q) (R_rem / Z_top)
                  (Nat.mul_pos hacc1 (by omega)) hRZ1 haccq_R).2
              simp only [List.filter_cons, decide_eq_false hqu, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true hgt, List.map_cons, List.sum_cons]
              simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte]
              let V_f := rosserPrimeDensity (qs.filter (fun p => decide (p ≤ u_cut)))
              let H_qs := ((qs.filter (fun p => decide (u_cut < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum
              let θ_q : ℝ := 1 / ((q : ℝ) - 1)
              have hVf_nn : 0 ≤ V_f :=
                (rosserListMainTerm_deficit_and_excess_identities B D _
                  (fun p hp => le_trans (by omega) (hqs3 p (List.mem_of_mem_filter hp)))).1
              have hH_nn : 0 ≤ H_qs := List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast hqs3 p (List.mem_of_mem_filter hp)
                have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
                exact le_of_lt (one_div_pos.mpr hp1)
              have hθ_nn : 0 ≤ θ_q := le_of_lt (one_div_pos.mpr hq1_pos)
              have hb := hbinom_step (m := 2 * (r' + 1) + 1) (H := H_qs) (θ := θ_q) (by omega) hH_nn hθ_nn
              simp only [Nat.add_sub_cancel] at hb
              have hmul_b := mul_le_mul_of_nonneg_left hb hVf_nn
              have h1 : θ_q * rosserErrAtDepth (2 * (r' + 1)) true B D (acc * q) qs ≤
                  θ_q * (V_f * (H_qs ^ (2 * (r' + 1)) / ((2 * (r' + 1)).factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left htake hθ_nn
              have hrew : θ_q + H_qs = H_qs + θ_q := add_comm _ _
              change rosserErrAtDepth (2 * (r' + 1) + 1) false B D acc qs +
                  θ_q * rosserErrAtDepth (2 * (r' + 1)) true B D (acc * q) qs ≤
                V_f * ((θ_q + H_qs) ^ (2 * (r' + 1) + 1) / ((2 * (r' + 1) + 1).factorial : ℝ))
              rw [hrew]
              change rosserErrAtDepth (2 * (r' + 1) + 1) false B D acc qs ≤
                V_f * (H_qs ^ (2 * (r' + 1) + 1) / ((2 * (r' + 1) + 1).factorial : ℝ)) at hih
              nlinarith only [hih, h1, hmul_b]
  exact ⟨fun r L hpw hge3 acc R_rem hacc1 hR1 haccR => (hmain r).1 L hpw hge3 acc R_rem hacc1 hR1 haccR,
    fun r L hpw hge3 acc R_rem Z_top hacc1 hZ1 hZR hqZ haccR =>
      (hmain r).2 L hpw hge3 acc R_rem Z_top hacc1 hZ1 hZR hqZ haccR⟩

/-- Three-base rational-power upper bound for `Real.log x`: whenever `0 < x` and
`x ≤ 2 ^ k₂ * (129 / 128) ^ k₁₂₈ * (1025 / 1024) ^ k₁₀₂₄`, one has
`Real.log x ≤ k₂ * 0.6931471808 + k₁₂₈ / 128 + k₁₀₂₄ / 1024`. -/
private lemma log_le_2_128_1024 {x : ℝ} (hx : 0 < x) (k₂ k₁₂₈ k₁₀₂₄ : ℕ)
    (hle : x ≤ (2 : ℝ) ^ k₂ * (129 / 128 : ℝ) ^ k₁₂₈ * (1025 / 1024 : ℝ) ^ k₁₀₂₄) :
    Real.log x ≤ (k₂ : ℝ) * 0.6931471808 + (k₁₂₈ : ℝ) / 128 + (k₁₀₂₄ : ℝ) / 1024 := by
  have h1 := Real.log_le_log hx hle
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  have hlog2 : Real.log (2 : ℝ) ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hlog128 : Real.log (129 / 128 : ℝ) ≤ 1 / 128 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 129 / 128)
    linarith only [h]
  have hlog1024 : Real.log (1025 / 1024 : ℝ) ≤ 1 / 1024 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1025 / 1024)
    linarith only [h]
  have hm2 : (k₂ : ℝ) * Real.log (2 : ℝ) ≤ (k₂ : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k₂)
  have hm128 : (k₁₂₈ : ℝ) * Real.log (129 / 128 : ℝ) ≤ (k₁₂₈ : ℝ) / 128 := by
    have h := mul_le_mul_of_nonneg_left hlog128 (Nat.cast_nonneg k₁₂₈)
    linarith only [h]
  have hm1024 : (k₁₀₂₄ : ℝ) * Real.log (1025 / 1024 : ℝ) ≤ (k₁₀₂₄ : ℝ) / 1024 := by
    have h := mul_le_mul_of_nonneg_left hlog1024 (Nat.cast_nonneg k₁₀₂₄)
    linarith only [h]
  linarith only [h1, hm2, hm128, hm1024]

/-- Exact top-cap filter reduction for `rosserErrAtDepth _ true B D 1 L` on descending lists,
together with geometric `(5 / 8)^j` tail summation for `m₀ ≥ 9` and `(1 / 4)^K` factorial tail
summation for `m ≥ 4 * K`. -/
private lemma rosserErrAtDepth_even_topCap_and_tails :
    (∀ (B D : ℕ) (L : List ℕ), L.Pairwise (· > ·) →
      rosserPrimeDensity L + rosserErrAtDepth 0 true B D 1 L =
        rosserPrimeDensity (L.filter (fun p => decide (p ^ B ≤ D))) ∧
      ∀ m : ℕ, 1 ≤ m →
        rosserErrAtDepth m true B D 1 L =
          rosserErrAtDepth m true B D 1 (L.filter (fun p => decide (p ^ B ≤ D)))) ∧
    (∀ (m₀ N : ℕ) (C₀ : ℝ) (a : ℕ → ℝ),
      9 ≤ m₀ → 0 ≤ C₀ →
      (∀ j < N, a j ≤ C₀ * (3 / 2 : ℝ) ^ j *
        ((((9 / 40 : ℝ) * ((m₀ + 2 * j : ℕ) : ℝ)) ^ (m₀ + 2 * j)) /
          (((m₀ + 2 * j).factorial : ℝ)))) →
      (∑ j ∈ Finset.range N, a j) ≤
        (8 / 3 : ℝ) * C₀ *
          ((((9 / 40 : ℝ) * (m₀ : ℝ)) ^ m₀) / (m₀.factorial : ℝ))) ∧
    (∀ (K N : ℕ) (M_z : ℝ),
      0 ≤ M_z → M_z ≤ (K : ℝ) →
      (∑ j ∈ Finset.range N, M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ)) ≤
        (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B D L
    induction L with
    | nil =>
        intro _
        simp [rosserPrimeDensity, rosserErrAtDepth]
    | cons q qs ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
        rcases ih hpw_qs with ⟨ih0, ihm⟩
        by_cases hqB : q ^ B ≤ D
        · have hfilt_all : ∀ M : List ℕ, (∀ p ∈ M, p ≤ q) →
              M.filter (fun p => decide (p ^ B ≤ D)) = M := by
            intro M
            induction M with
            | nil => intro _; rfl
            | cons r rs ihr =>
                intro hM
                have hr_le : r ≤ q := hM r List.mem_cons_self
                have hrB : r ^ B ≤ D := le_trans (Nat.pow_le_pow_left hr_le B) hqB
                simp [hrB, ihr (fun p hp => hM p (List.mem_cons_of_mem r hp))]
          have hall_le : ∀ p ∈ q :: qs, p ≤ q := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hps
            · exact le_rfl
            · exact le_of_lt (hq_gt p hps)
          have herr0_zero : ∀ M : List ℕ, (∀ p ∈ M, p ≤ q) →
              rosserErrAtDepth 0 true B D 1 M = 0 := by
            intro M
            induction M with
            | nil => intro _; simp [rosserErrAtDepth]
            | cons r rs ihr =>
                intro hM
                have hrB : r ^ B ≤ D :=
                  le_trans (Nat.pow_le_pow_left (hM r List.mem_cons_self) B) hqB
                simp [rosserErrAtDepth, hrB, ihr (fun p hp => hM p (List.mem_cons_of_mem r hp))]
          rw [hfilt_all (q :: qs) hall_le]
          exact ⟨by rw [herr0_zero (q :: qs) hall_le, add_zero], fun _ _ => rfl⟩
        · simp only [List.filter_cons, decide_eq_false hqB, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · have h1q : ¬ (1 * q ^ B ≤ D) := by rwa [Nat.one_mul]
            simp only [rosserPrimeDensity, rosserErrAtDepth, ↓reduceIte, h1q]
            have hid :
                (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs +
                  (rosserErrAtDepth 0 true B D 1 qs + (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs) =
                rosserPrimeDensity qs + rosserErrAtDepth 0 true B D 1 qs := by ring
            rw [hid]; exact ih0
          · intro m hm1
            cases m with
            | zero => omega
            | succ m' =>
                have h1q : ¬ (1 * q ^ B ≤ D) := by rwa [Nat.one_mul]
                simp only [rosserErrAtDepth, ↓reduceIte, h1q]
                exact ihm (m' + 1) (by omega)
  · intro m₀ N C₀ a hm₀9 hC₀ ha
    let base : ℝ := (((9 / 40 : ℝ) * (m₀ : ℝ)) ^ m₀) / (m₀.factorial : ℝ)
    let term : ℕ → ℝ := fun j =>
      (3 / 2 : ℝ) ^ j *
        ((((9 / 40 : ℝ) * ((m₀ + 2 * j : ℕ) : ℝ)) ^ (m₀ + 2 * j)) /
          (((m₀ + 2 * j).factorial : ℝ)))
    have hterm_le : ∀ j : ℕ, term j ≤ base * (5 / 8 : ℝ) ^ j := by
      intro j
      induction j with
      | zero =>
          dsimp [term, base]
          simp
      | succ j ih =>
          let m : ℕ := m₀ + 2 * j
          have hm9 : 9 ≤ m := by dsimp [m]; omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1p_pow : (((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 2 := by
            have hrew : ((m + 2 : ℕ) : ℝ) / (m : ℝ) = 2 / (m : ℝ) + 1 := by
              push_cast
              have : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
              field_simp; ring
            rw [hrew]
            calc (2 / (m : ℝ) + 1) ^ m
                ≤ (Real.exp (2 / (m : ℝ))) ^ m :=
                  pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
              _ = Real.exp ((m : ℝ) * (2 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
              _ = Real.exp 2 := by
                  congr 1
                  have : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
                  field_simp
          have hexp2 : Real.exp 2 ≤ (2.7182818286 : ℝ) ^ (2 : ℕ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_d9) 2
          have hrat11 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 11 / 10 := by
            rw [div_le_iff₀ (by positivity)]
            have hm9_r : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
            push_cast; linarith only [hm9_r]
          have hstep_mult :
              (3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ) *
                (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                  ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m) ≤ 5 / 8 := by
            have h1 :
                (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                  ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m) ≤
                (11 / 10 : ℝ) * (2.7182818286 : ℝ) ^ (2 : ℕ) :=
              mul_le_mul hrat11 (le_trans h1p_pow hexp2) (by positivity) (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left h1
              (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ))
            have hnum :
                (3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ) *
                  ((11 / 10 : ℝ) * (2.7182818286 : ℝ) ^ (2 : ℕ)) ≤ 5 / 8 := by
              norm_num
            linarith only [h2, hnum]
          have hidx : m₀ + 2 * (j + 1) = m + 2 := by dsimp [m]; omega
          have hfac : ((m + 2).factorial : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
            push_cast; ring
          have hterm_eq :
              term (j + 1) =
                term j *
                  ((3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ) *
                    (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                      ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m)) := by
            dsimp [term]
            rw [hidx]
            change (3 / 2 : ℝ) ^ (j + 1) *
                ((((9 / 40 : ℝ) * ((m + 2 : ℕ) : ℝ)) ^ (m + 2)) / ((m + 2).factorial : ℝ)) =
              ((3 / 2 : ℝ) ^ j * ((((9 / 40 : ℝ) * (m : ℝ)) ^ m) / (m.factorial : ℝ))) *
                ((3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ) *
                  (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                    ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m))
            rw [hfac, pow_succ (3 / 2 : ℝ) j, div_pow (3 : ℝ) (2 : ℝ) j,
              mul_pow, mul_pow, div_pow ((m + 2 : ℕ) : ℝ) (m : ℝ) m,
              pow_add _ m 2, pow_add _ m 2]
            have hm_ne : ((m : ℝ) ^ m) ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
            have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
            have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hmf_ne : (m.factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos m))
            field_simp
          rw [hterm_eq]
          have hterm_nn : 0 ≤ term j := by dsimp [term]; positivity
          calc term j *
                ((3 / 2 : ℝ) * (9 / 40 : ℝ) ^ (2 : ℕ) *
                  (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                    ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ m))
              ≤ (base * (5 / 8 : ℝ) ^ j) * (5 / 8 : ℝ) :=
                mul_le_mul ih hstep_mult (by positivity)
                  (mul_nonneg (by dsimp [base]; positivity) (by positivity))
            _ = base * (5 / 8 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
    have hgeom : ∀ M : ℕ, (∑ j ∈ Finset.range M, (5 / 8 : ℝ) ^ j) ≤ 8 / 3 := by
      intro M
      have htel : ∀ M : ℕ,
          (3 / 8 : ℝ) * (∑ j ∈ Finset.range M, (5 / 8 : ℝ) ^ j) =
            1 - (5 / 8 : ℝ) ^ M := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
            ring
      have hnn : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ M := by positivity
      linarith only [htel M, hnn]
    calc (∑ j ∈ Finset.range N, a j)
        ≤ ∑ j ∈ Finset.range N, C₀ * (base * (5 / 8 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : a j ≤ C₀ * term j := by
            dsimp [term]
            linarith only [ha j (Finset.mem_range.mp hj)]
          exact le_trans hj_le (mul_le_mul_of_nonneg_left (hterm_le j) hC₀)
      _ = C₀ * base * ∑ j ∈ Finset.range N, (5 / 8 : ℝ) ^ j := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
      _ ≤ C₀ * base * (8 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (hgeom N)
            (mul_nonneg hC₀ (by dsimp [base]; positivity))
      _ = (8 / 3 : ℝ) * C₀ * base := by ring
  · intro K N M_z hMz_nn hMz_le
    have hpt : ∀ j : ℕ,
        M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ) ≤
          (1 / 4 : ℝ) ^ K * (1 / 3 : ℝ) ^ j := by
      intro j
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1 : M_z ^ (4 * K + j) ≤ (K : ℝ) ^ (4 * K + j) :=
        pow_le_pow_left₀ hMz_nn hMz_le _
      have h2 := Real.pow_div_factorial_le_exp (3 * (K : ℝ)) (by positivity) (4 * K + j)
      have hrew :
          (K : ℝ) ^ (4 * K + j) / ((4 * K + j).factorial : ℝ) =
            (1 / 3 : ℝ) ^ (4 * K + j) *
              ((3 * (K : ℝ)) ^ (4 * K + j) / ((4 * K + j).factorial : ℝ)) := by
        rw [one_div_pow, mul_pow]
        have h3_ne : ((3 : ℝ) ^ (4 * K + j)) ≠ 0 := by positivity
        field_simp
      have hexp3_le : Real.exp 3 ≤ 81 / 4 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have hlt := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_d9) 3
        linarith only [hlt, show (2.7182818286 : ℝ) ^ (3 : ℕ) ≤ 81 / 4 by norm_num]
      have hbase_K : ((1 / 81 : ℝ) * Real.exp 3) ^ K ≤ (1 / 4 : ℝ) ^ K :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hexp3_le]) K
      calc M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ)
          ≤ (K : ℝ) ^ (4 * K + j) / ((4 * K + j).factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (1 / 3 : ℝ) ^ (4 * K + j) * Real.exp (3 * (K : ℝ)) := by
            rw [hrew]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (((1 / 81 : ℝ) * Real.exp 3) ^ K) * (1 / 3 : ℝ) ^ j := by
            rw [pow_add, show (3 : ℝ) * (K : ℝ) = (K : ℝ) * 3 by ring,
              Real.exp_nat_mul, pow_mul (1 / 3 : ℝ) 4 K]
            norm_num
            ring
        _ ≤ (1 / 4 : ℝ) ^ K * (1 / 3 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right hbase_K (by positivity)
    have hgeom3 : ∀ M : ℕ, (∑ j ∈ Finset.range M, (1 / 3 : ℝ) ^ j) ≤ 3 / 2 := by
      intro M
      have htel : ∀ k : ℕ,
          (2 / 3 : ℝ) * (∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ j) =
            1 - (1 / 3 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
            ring
      have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ M := by positivity
      linarith only [htel M, hnn]
    calc (∑ j ∈ Finset.range N, M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ))
        ≤ ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ K * (1 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (1 / 4 : ℝ) ^ K * ∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) ^ K * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (hgeom3 N) (by positivity)
      _ = (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ K := mul_comm _ _

/-- **Degree-`6` Rosser Lower Sieve Main-Term Bound & Pointwise Shifted Upper Sieve Bound**:
For `L = ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)` at `z ≈ X^(3 / 50)` and `D ≈ X^(499 / 1000)`:
1. `rosserListMainTerm false 6 D 1 L ≥ (39 / 40) * rosserPrimeDensity L` (`= 0.975 · V(L)`);
2. For every `q > z` with `ln q ≤ (11 / 25) * L_X` (so `L_eff - ln q ≤ ln(D / q)` where
   `L_eff = (498 / 1000) * L_X`),
   `rosserListMainTerm true 6 (D / q) 1 L ≤
     ((if (z : ℝ) ^ 6 ≤ ((D / q : ℕ) : ℝ) then 1
       else (1002 / 1000) * (6 * ln z / (L_eff - ln q))) +
      (222 / 1000) * (6 * ln z / (L_eff - ln q))) * rosserPrimeDensity L`. -/
private lemma rosser_B6_common_setup
    {z : ℕ}
    (hz100 : 100 ≤ z)
    (hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ))
    (hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ)) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    let M_z : ℝ := Real.log (Real.log (z : ℝ) / Real.log 5) + 16 / Real.log 5
    let K : ℕ := Nat.ceil M_z
    L.Nodup ∧
    L.Pairwise (· > ·) ∧
    (∀ p ∈ L, 3 ≤ p) ∧
    (∀ p ∈ L, (p : ℝ) ≤ (z : ℝ)) ∧
    0 < rosserPrimeDensity L ∧
    (∀ u : ℕ, 5 ≤ u → u ≤ z →
      rosserPrimeDensity (L.filter (fun p => decide (p ≤ u))) ≤
        Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) *
          rosserPrimeDensity L) ∧
    (∀ (r D' : ℕ) (M : List ℕ) (a : ℕ),
      rosserErrAtDepth (2 * r) false 6 D' a M = 0 ∧
        rosserErrAtDepth (2 * r + 1) true 6 D' a M = 0) ∧
    (∀ (m : ℕ) (b : Bool) (D' : ℕ) (M : List ℕ) (a : ℕ),
      (∀ p ∈ M, 3 ≤ p) → 0 ≤ rosserErrAtDepth m b 6 D' a M) ∧
    1 ≤ K ∧ 0 ≤ M_z ∧ M_z ≤ (K : ℝ) ∧
    100000 ≤ (4 / 9 : ℝ) ^ K * Real.log (z : ℝ) ∧
    (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ K ≤ (1 / 2000 : ℝ) * rosserPrimeDensity L ∧
    (∀ (M : List ℕ) (u : ℕ) (Z_hi : ℝ),
      M.Nodup → (∀ p ∈ M, p ∈ L) → 5 ≤ u → (u : ℝ) ≤ Z_hi → (∀ p ∈ M, (p : ℝ) ≤ Z_hi) →
      (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤
        Real.log (Real.log Z_hi / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ)) ∧
    (∀ (M : List ℕ) (u : ℕ),
      M.Nodup → (∀ p ∈ M, p ∈ L) →
      (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤ M_z) ∧
    (∀ {P : ℝ}, 1 < P → 10000 ≤ Real.log P →
      5 ≤ Nat.floor P ∧
      (100 / 101 : ℝ) * Real.log P ≤ Real.log ((Nat.floor P : ℕ) : ℝ) ∧
      16 / Real.log ((Nat.floor P : ℕ) : ℝ) ≤ 1 / 500 ∧
      Real.exp (16 / Real.log ((Nat.floor P : ℕ) : ℝ)) ≤ 1002 / 1000) := by
  intro L M_z K
  have hlog5_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_ge : 4 ≤ Real.log (z : ℝ) := by
    have h1 : Real.log (16 : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ z))
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1
    have h2 := Real.log_two_gt_d9
    have he1 : (1 : ℝ) ≤ (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) :=
      one_le_pow₀ (Real.one_le_exp (by positivity))
    have hl5_1 : (1 : ℝ) ≤ Real.log 5 := by
      have h5 : Real.log (4 : ℝ) ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h5
      push_cast at h5; linarith only [h2, h5]
    have hm1 : (3000 : ℝ) ^ (3 : ℕ) * 1 * 1 ≤
        (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 := by
      gcongr
    linarith only [hRegB, hm1, show (4 : ℝ) ≤ (3000 : ℝ) ^ (3 : ℕ) * 1 * 1 by norm_num]
  have hnd_L : L.Nodup := ((Finset.Ioc 5 z).filter Nat.Prime).sort_nodup (· ≥ ·)
  have hpw_L : L.Pairwise (· > ·) := by
    have hstrict : ∀ M : List ℕ, M.Nodup → M.Pairwise (· ≥ ·) → M.Pairwise (· > ·) := by
      intro M; induction M with
      | nil => intros; exact List.Pairwise.nil
      | cons x xs ih =>
          intro hnd hge
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
          rcases List.pairwise_cons.mp hge with ⟨hx_ge, hge_xs⟩
          refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hnd_xs hge_xs⟩
          have hne : x ≠ y := fun h => hx_not (h ▸ hy)
          exact lt_of_le_of_ne (hx_ge y hy) (Ne.symm hne)
    exact hstrict L hnd_L (((Finset.Ioc 5 z).filter Nat.Prime).pairwise_sort (· ≥ ·))
  have hge3_L : ∀ p ∈ L, 3 ≤ p := by
    intro p hp
    have hm : p ∈ (Finset.Ioc 5 z).filter Nat.Prime := (Finset.mem_sort (· ≥ ·)).mp hp
    have h5 : 5 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    omega
  have hle_z_L : ∀ p ∈ L, (p : ℝ) ≤ (z : ℝ) := by
    intro p hp
    have hm : p ∈ (Finset.Ioc 5 z).filter Nat.Prime := (Finset.mem_sort (· ≥ ·)).mp hp
    exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
  rcases rosserPrimeDensity_filter_le_ratio_and_pos (w := 5) (z := z) (by omega) (by omega) with
    ⟨hV_ratio, hVL_lo, hVL_pos⟩
  change ∀ u : ℕ, 5 ≤ u → u ≤ z →
      rosserPrimeDensity (L.filter (fun p => decide (p ≤ u))) ≤
        Real.exp (16 / Real.log (u : ℝ)) * (Real.log (z : ℝ) / Real.log (u : ℝ)) *
          rosserPrimeDensity L at hV_ratio
  change Real.exp (-16 / Real.log (5 : ℝ)) * (Real.log (5 : ℝ) / Real.log (z : ℝ)) ≤
      rosserPrimeDensity L at hVL_lo
  change 0 < rosserPrimeDensity L at hVL_pos
  -- Parity vanishing of `rosserErrAtDepth`: `(2 * r, false)` and `(2 * r + 1, true)` vanish identically
  have hparity_zero : ∀ (r : ℕ) (D' : ℕ) (M : List ℕ) (a : ℕ),
      rosserErrAtDepth (2 * r) false 6 D' a M = 0 ∧
        rosserErrAtDepth (2 * r + 1) true 6 D' a M = 0 := by
    intro r
    induction r with
    | zero =>
        intro D' M
        have hf : ∀ (M : List ℕ) (a : ℕ), rosserErrAtDepth 0 false 6 D' a M = 0 := by
          intro M; induction M with
          | nil => intro _; simp [rosserErrAtDepth]
          | cons p ps ih => intro a; simp [rosserErrAtDepth, ih a]
        refine fun a => ⟨hf M a, ?_⟩
        revert a
        induction M with
        | nil => intro _; simp [rosserErrAtDepth]
        | cons p ps ih =>
            intro a
            by_cases hc : a * p ^ 6 ≤ D'
            · simp [rosserErrAtDepth, hc, ih a, hf ps (a * p)]
            · simp [rosserErrAtDepth, hc, ih a]
    | succ r ih =>
        intro D' M
        have hf : ∀ (M : List ℕ) (a : ℕ), rosserErrAtDepth (2 * (r + 1)) false 6 D' a M = 0 := by
          intro M; induction M with
          | nil => intro _; simp [rosserErrAtDepth]
          | cons p ps ihM =>
              intro a
              have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
              rw [h2]; simp [rosserErrAtDepth, ← h2, ihM a, (ih D' ps (a * p)).2]
        refine fun a => ⟨hf M a, ?_⟩
        revert a
        induction M with
        | nil => intro _; simp [rosserErrAtDepth]
        | cons p ps ihM =>
            intro a
            have h2 : 2 * (r + 1) + 1 = (2 * (r + 1)) + 1 := by omega
            by_cases hc : a * p ^ 6 ≤ D'
            · rw [h2]; simp [rosserErrAtDepth, hc, ihM a, hf ps (a * p)]
            · rw [h2]; simp [rosserErrAtDepth, hc, ihM a]
  -- Non-negativity of `rosserErrAtDepth`
  have herr_nn : ∀ (m : ℕ) (b : Bool) (D' : ℕ) (M : List ℕ) (a : ℕ),
      (∀ p ∈ M, 3 ≤ p) → 0 ≤ rosserErrAtDepth m b 6 D' a M := by
    intro m b D' M
    revert m b
    induction M with
    | nil => intros; simp [rosserErrAtDepth]
    | cons p ps ih =>
        intro m b a hM
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM p List.mem_cons_self
        have hps3 : ∀ x ∈ ps, 3 ≤ x := fun x hx => hM x (List.mem_cons_of_mem p hx)
        have hθ : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
          positivity
        cases b
        · cases m with
          | zero => simp [rosserErrAtDepth]; exact ih 0 false a hps3
          | succ m' =>
              simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte]
              exact add_nonneg (ih (m' + 1) false a hps3) (mul_nonneg hθ (ih m' true (a * p) hps3))
        · by_cases hc : a * p ^ 6 ≤ D'
          · cases m with
            | zero => simp [rosserErrAtDepth, hc]; exact ih 0 true a hps3
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                exact add_nonneg (ih (m' + 1) true a hps3) (mul_nonneg hθ (ih m' false (a * p) hps3))
          · cases m with
            | zero =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                have hVp : 0 ≤ rosserPrimeDensity ps :=
                  (rosserListMainTerm_deficit_and_excess_identities 6 D' ps
                    (fun x hx => le_trans (by omega) (hps3 x hx))).1
                exact add_nonneg (ih 0 true a hps3) (mul_nonneg hθ hVp)
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                exact ih (m' + 1) true a hps3
  -- Global harmonic sum bound `H_all ≤ M_z` and Regime A/B thresholds at `K = Nat.ceil M_z`
  have hlog5_le : Real.log (5 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    have h5 : (5 : ℝ) = 2 * (2 * (5 / 4)) := by norm_num
    rw [h5, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h, Real.log_two_lt_d9]
  have hMz_ge1 : 1 ≤ M_z := by
    dsimp [M_z]
    have h1 : (1 : ℝ) ≤ Real.log (z : ℝ) / Real.log 5 := (one_le_div hlog5_pos).mpr (by linarith)
    have h2 : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 5) := Real.log_nonneg h1
    have h3 : (8 : ℝ) ≤ 16 / Real.log 5 := by
      rw [le_div_iff₀ hlog5_pos]; linarith only [hlog5_le]
    linarith only [h2, h3]
  have hMz_nn : 0 ≤ M_z := by linarith only [hMz_ge1]
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (by linarith only [hMz_ge1])
  have hMz_le_K : M_z ≤ (K : ℝ) := Nat.le_ceil M_z
  have hK_lt : (K : ℝ) < M_z + 1 := Nat.ceil_lt_add_one hMz_nn
  -- Prove `100000 ≤ (4 / 9 : ℝ) ^ K * Real.log (z : ℝ)` (Regime A)
  have hRegA_K : 100000 ≤ (4 / 9 : ℝ) ^ K * Real.log (z : ℝ) := by
    have h94_6 : (9 / 4 : ℝ) ^ (6 : ℕ) ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : (2.7182818283 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_d9) 5
      linarith only [h1, show (9 / 4 : ℝ) ^ (6 : ℕ) ≤ (2.7182818283 : ℝ) ^ (5 : ℕ) by norm_num]
    have h94_6K : ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ) ≤
        (Real.log (z : ℝ) / Real.log 5) ^ (5 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) := by
      calc ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ)
          = ((9 / 4 : ℝ) ^ (6 : ℕ)) ^ K := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (Real.exp 5) ^ K := pow_le_pow_left₀ (by positivity) h94_6 K
        _ = Real.exp ((K : ℝ) * 5) := (Real.exp_nat_mul 5 K).symm
        _ ≤ Real.exp ((M_z + 1) * 5) :=
            Real.exp_le_exp.mpr (by linarith only [hK_lt])
        _ = Real.exp (5 * Real.log (Real.log (z : ℝ) / Real.log 5)) *
              Real.exp (5 * (16 / Real.log 5 + 1)) := by
            dsimp [M_z]
            rw [← Real.exp_add]
            congr 1; ring
        _ = (Real.log (z : ℝ) / Real.log 5) ^ (5 : ℕ) *
              Real.exp (5 * (16 / Real.log 5 + 1)) := by
            congr 1
            rw [show (5 : ℝ) * Real.log (Real.log (z : ℝ) / Real.log 5) =
              ((5 : ℕ) : ℝ) * Real.log (Real.log (z : ℝ) / Real.log 5) by norm_num,
              Real.exp_nat_mul, Real.exp_log (div_pos hlogz_pos hlog5_pos)]
    have hpow6 : (100000 : ℝ) ^ (6 : ℕ) ≤ ((4 / 9 : ℝ) ^ K * Real.log (z : ℝ)) ^ (6 : ℕ) := by
      have hprod1 : ((4 / 9 : ℝ) ^ K) ^ (6 : ℕ) * ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ) = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [mul_pow]
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ))]
      calc (100000 : ℝ) ^ (6 : ℕ) * ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ)
          ≤ (100000 : ℝ) ^ (6 : ℕ) *
              ((Real.log (z : ℝ) / Real.log 5) ^ (5 : ℕ) *
                Real.exp (5 * (16 / Real.log 5 + 1))) :=
            mul_le_mul_of_nonneg_left h94_6K (by positivity)
        _ = ((100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1))) *
              ((Real.log (z : ℝ)) ^ (5 : ℕ) / (Real.log 5) ^ (5 : ℕ)) := by
            rw [div_pow]; ring
        _ ≤ (Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ)) *
              ((Real.log (z : ℝ)) ^ (5 : ℕ) / (Real.log 5) ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_right hRegA (by positivity)
        _ = (Real.log (z : ℝ)) ^ (6 : ℕ) := by
            have : (Real.log 5) ^ (5 : ℕ) ≠ 0 := pow_ne_zero 5 (ne_of_gt hlog5_pos)
            field_simp
        _ = (((4 / 9 : ℝ) ^ K) ^ (6 : ℕ) * (Real.log (z : ℝ)) ^ (6 : ℕ)) * ((9 / 4 : ℝ) ^ K) ^ (6 : ℕ) := by
            rw [mul_comm (((4 / 9 : ℝ) ^ K) ^ (6 : ℕ)), mul_assoc, hprod1, mul_one]
    by_contra hlt
    push_neg at hlt
    have hlt6 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 6 ≠ 0)
    linarith only [hpow6, hlt6]
  -- Prove `(3 / 2 : ℝ) * (1 / 4 : ℝ) ^ K ≤ (1 / 2000 : ℝ) * rosserPrimeDensity L` (Regime B)
  have hRegB_K : (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ K ≤ (1 / 2000 : ℝ) * rosserPrimeDensity L := by
    have hexp4_le : Real.exp 4 ≤ 64 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_d9) 4
      linarith only [h1, show (2.7182818286 : ℝ) ^ (4 : ℕ) ≤ 64 by norm_num]
    have h14_3K : ((1 / 4 : ℝ) ^ K) ^ (3 : ℕ) ≤ (Real.log 5 / Real.log (z : ℝ)) ^ (4 : ℕ) := by
      have h64 : (1 / 64 : ℝ) ≤ Real.exp (-4) := by
        rw [Real.exp_neg]
        have hm := mul_le_mul_of_nonneg_right hexp4_le
          (by positivity : (0 : ℝ) ≤ (1 / 64 : ℝ) * (Real.exp 4)⁻¹)
        have h1 : Real.exp 4 * ((1 / 64 : ℝ) * (Real.exp 4)⁻¹) = 1 / 64 := by
          rw [← mul_assoc, mul_comm (Real.exp 4) (1 / 64 : ℝ), mul_assoc,
            mul_inv_cancel₀ (ne_of_gt (Real.exp_pos 4)), mul_one]
        have h2 : (64 : ℝ) * ((1 / 64 : ℝ) * (Real.exp 4)⁻¹) = (Real.exp 4)⁻¹ := by ring
        linarith only [hm, h1, h2]
      calc ((1 / 4 : ℝ) ^ K) ^ (3 : ℕ)
          = (1 / 64 : ℝ) ^ K := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (Real.exp (-4)) ^ K := pow_le_pow_left₀ (by norm_num) h64 K
        _ = Real.exp ((K : ℝ) * (-4)) := (Real.exp_nat_mul (-4) K).symm
        _ ≤ Real.exp (Real.log (Real.log (z : ℝ) / Real.log 5) * (-4)) := by
            apply Real.exp_le_exp.mpr
            have h1 : Real.log (Real.log (z : ℝ) / Real.log 5) ≤ M_z := by
              dsimp [M_z]; have : (0 : ℝ) ≤ 16 / Real.log 5 := by positivity
              linarith
            linarith only [h1, hMz_le_K]
        _ = (Real.log 5 / Real.log (z : ℝ)) ^ (4 : ℕ) := by
            have hinv : Real.log (Real.log 5 / Real.log (z : ℝ)) =
                - Real.log (Real.log (z : ℝ) / Real.log 5) := by
              rw [Real.log_div (ne_of_gt hlog5_pos) (ne_of_gt hlogz_pos),
                Real.log_div (ne_of_gt hlogz_pos) (ne_of_gt hlog5_pos)]
              ring
            rw [show Real.log (Real.log (z : ℝ) / Real.log 5) * (-4) =
                ((4 : ℕ) : ℝ) * Real.log (Real.log 5 / Real.log (z : ℝ)) by
                  rw [hinv]; push_cast; ring,
              Real.exp_nat_mul, Real.exp_log (div_pos hlog5_pos hlogz_pos)]
    have hVL_3 :
        (Real.exp (-16 / Real.log 5) * (Real.log 5 / Real.log (z : ℝ))) ^ (3 : ℕ) ≤
          (rosserPrimeDensity L) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hVL_lo 3
    have hpow3 :
        ((1 / 4 : ℝ) ^ K) ^ (3 : ℕ) ≤
          ((1 / 3000 : ℝ) * rosserPrimeDensity L) ^ (3 : ℕ) := by
      rw [mul_pow]
      calc ((1 / 4 : ℝ) ^ K) ^ (3 : ℕ)
          ≤ (Real.log 5 / Real.log (z : ℝ)) ^ (4 : ℕ) := h14_3K
        _ = (Real.log 5 / Real.log (z : ℝ)) *
              (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) *
                (Real.exp (-16 / Real.log 5) * (Real.log 5 / Real.log (z : ℝ))) ^ (3 : ℕ) := by
            rw [mul_pow, ← mul_assoc, mul_assoc (Real.log 5 / Real.log (z : ℝ)),
              ← mul_pow (Real.exp (16 / Real.log 5)) (Real.exp (-16 / Real.log 5)),
              ← Real.exp_add, show 16 / Real.log (5 : ℝ) + -16 / Real.log 5 = 0 by ring,
              Real.exp_zero, one_pow, mul_one, ← pow_succ']
        _ ≤ (1 / 3000 : ℝ) ^ (3 : ℕ) *
              (Real.exp (-16 / Real.log 5) * (Real.log 5 / Real.log (z : ℝ))) ^ (3 : ℕ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_mul_eq_mul_div, div_le_iff₀ hlogz_pos]
            have hm := mul_le_mul_of_nonneg_left hRegB (by norm_num : (0 : ℝ) ≤ (1 / 3000 : ℝ) ^ (3 : ℕ))
            linarith only [hm]
        _ ≤ (1 / 3000 : ℝ) ^ (3 : ℕ) * (rosserPrimeDensity L) ^ (3 : ℕ) :=
            mul_le_mul_of_nonneg_left hVL_3 (by positivity)
    have h14_le : (1 / 4 : ℝ) ^ K ≤ (1 / 3000 : ℝ) * rosserPrimeDensity L := by
      by_contra hlt
      push_neg at hlt
      have hlt3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith only [hpow3, hlt3]
    linarith only [h14_le]
  -- Helper: any subset of `L` with elements `> u` (`u ≥ 5`) and `≤ z_hi` (`u ≤ z_hi`) has
  -- `∑ 1 / (p - 1) ≤ ln(ln z_hi / ln u) + 16 / ln u`, and globally `≤ M_z`
  have hH_sub_le : ∀ (M : List ℕ) (u : ℕ) (Z_hi : ℝ),
      M.Nodup → (∀ p ∈ M, p ∈ L) → 5 ≤ u → (u : ℝ) ≤ Z_hi → (∀ p ∈ M, (p : ℝ) ≤ Z_hi) →
      (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤
        Real.log (Real.log Z_hi / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ) := by
    intro M u Z_hi hnd hsub hu5 huZ hMZ
    have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    by_cases hemp : M.filter (fun p => decide (u < p)) = []
    · rw [hemp]; simp only [List.map_nil, List.sum_nil]
      have h1 : (1 : ℝ) ≤ Real.log Z_hi / Real.log (u : ℝ) :=
        (one_le_div hlogu_pos).mpr (Real.log_le_log (by positivity) huZ)
      have h2 : 0 ≤ Real.log (Real.log Z_hi / Real.log (u : ℝ)) := Real.log_nonneg h1
      have h3 : (0 : ℝ) ≤ 16 / Real.log (u : ℝ) := by positivity
      linarith only [h2, h3]
    · let Z_nat : ℕ := min z (Nat.floor Z_hi)
      have hu_le_Znat : u ≤ Z_nat := by
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hemp
        have hp_u : u < p := of_decide_eq_true (List.mem_filter.mp hp).2
        have hp_z : (p : ℝ) ≤ (z : ℝ) := hle_z_L p (hsub p (List.mem_filter.mp hp).1)
        have hp_zn : p ≤ z := by exact_mod_cast hp_z
        exact le_min (by omega) (Nat.le_floor huZ)
      have hfilt_sub : ∀ p ∈ M.filter (fun p => decide (u < p)),
          p ∈ (Finset.Ioc u Z_nat).filter Nat.Prime := by
        intro p hp
        have hpM : p ∈ M := (List.mem_filter.mp hp).1
        have hpu : u < p := of_decide_eq_true (List.mem_filter.mp hp).2
        have hpL : p ∈ (Finset.Ioc 5 z).filter Nat.Prime :=
          (Finset.mem_sort (· ≥ ·)).mp (hsub p hpM)
        have hp_z : p ≤ z := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpL).1).2
        have hp_fl : p ≤ Nat.floor Z_hi := Nat.le_floor (hMZ p hpM)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpu, le_min hp_z hp_fl⟩,
          (Finset.mem_filter.mp hpL).2⟩
      let MF := (M.filter (fun p => decide (u < p))).toFinset
      have hnd_f : (M.filter (fun p => decide (u < p))).Nodup := hnd.filter _
      have hsum_eq :
          (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) =
            ∑ p ∈ MF, (1 : ℝ) / ((p : ℝ) - 1) := by
        dsimp [MF]
        rw [← List.sum_toFinset _ hnd_f]
      rw [hsum_eq]
      have hMF_sub : MF ⊆ (Finset.Ioc u Z_nat).filter Nat.Prime := fun p hp =>
        hfilt_sub p (List.mem_toFinset.mp hp)
      have hZnat_le : (Z_nat : ℝ) ≤ Z_hi :=
        le_trans (by exact_mod_cast min_le_right z (Nat.floor Z_hi))
          (Nat.floor_le (le_trans (by positivity) huZ))
      have hlog_mono : Real.log (Z_nat : ℝ) ≤ Real.log Z_hi :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hZnat_le
      calc (∑ p ∈ MF, (1 : ℝ) / ((p : ℝ) - 1))
          ≤ ∑ p ∈ (Finset.Ioc u Z_nat).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hMF_sub fun p hp _ => ?_)
              (Finset.sum_le_sum fun p hp => ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
              positivity
            · have hpu : u < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hp6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ p)
              exact one_div_le_one_div_of_le (by linarith only [hp6]) (by linarith only [hp6])
        _ ≤ Real.log (Real.log (Z_nat : ℝ) / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ) :=
            sum_prime_inv_sub_two_Ioc_le hu5 hu_le_Znat
        _ ≤ Real.log (Real.log Z_hi / Real.log (u : ℝ)) + 16 / Real.log (u : ℝ) := by
            have hlogZnat_pos : 0 < Real.log (Z_nat : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < Z_nat))
            gcongr
  have hH_global : ∀ (M : List ℕ) (u : ℕ),
      M.Nodup → (∀ p ∈ M, p ∈ L) →
      (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤ M_z := by
    intro M u hnd hsub
    have hsub_5 :
        ∀ p ∈ M.filter (fun p => decide (u < p)), p ∈ M.filter (fun p => decide (5 < p)) := by
      intro p hp
      have hpM := List.mem_of_mem_filter hp
      have hpL : p ∈ (Finset.Ioc 5 z).filter Nat.Prime := (Finset.mem_sort (· ≥ ·)).mp (hsub p hpM)
      exact List.mem_filter.mpr ⟨hpM, decide_eq_true (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpL).1).1⟩
    let MF_u := (M.filter (fun p => decide (u < p))).toFinset
    let MF_5 := (M.filter (fun p => decide (5 < p))).toFinset
    have h1 : (((M.filter (fun p => decide (u < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤
        (((M.filter (fun p => decide (5 < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) := by
      rw [← List.sum_toFinset _ (hnd.filter _), ← List.sum_toFinset _ (hnd.filter _)]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => List.mem_toFinset.mpr (hsub_5 p (List.mem_toFinset.mp hp))) (fun p hp _ => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hge3_L p (hsub p (List.mem_of_mem_filter (List.mem_toFinset.mp hp)))
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
      positivity
    exact le_trans h1
      (hH_sub_le M 5 (z : ℝ) hnd hsub le_rfl (by exact_mod_cast (by omega : 5 ≤ z))
        (fun p hp => hle_z_L p (hsub p hp)))
  -- Helper: whenever `10000 ≤ Real.log P`, `u := Nat.floor P` satisfies `5 ≤ u`,
  -- `(100 / 101) * Real.log P ≤ Real.log u`, `16 / Real.log u ≤ 1 / 500`, and `Real.exp (16 / Real.log u) ≤ 1002 / 1000`
  have hfloor_log_props : ∀ {P : ℝ}, 1 < P → 10000 ≤ Real.log P →
      5 ≤ Nat.floor P ∧
      (100 / 101 : ℝ) * Real.log P ≤ Real.log ((Nat.floor P : ℕ) : ℝ) ∧
      16 / Real.log ((Nat.floor P : ℕ) : ℝ) ≤ 1 / 500 ∧
      Real.exp (16 / Real.log ((Nat.floor P : ℕ) : ℝ)) ≤ 1002 / 1000 := by
    intro P hP1 hlogP
    have hP_gt : 10000 < P := by
      have h1 := Real.add_one_le_exp (Real.log P)
      rw [Real.exp_log (by linarith only [hP1])] at h1
      linarith only [h1, hlogP]
    have hu5 : 5 ≤ Nat.floor P := Nat.le_floor (show ((5 : ℕ) : ℝ) ≤ P by push_cast; linarith only [hP_gt])
    have hu_ge_half : (1 / 2 : ℝ) * P ≤ ((Nat.floor P : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one P
      linarith only [hfl, hP_gt]
    have hlog_u_ge : Real.log P - 1 ≤ Real.log ((Nat.floor P : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by linarith only [hP_gt]) hu_ge_half
      rw [Real.log_mul (by norm_num) (by linarith only [hP_gt]),
        show Real.log (1 / 2 : ℝ) = - Real.log 2 by rw [one_div, Real.log_inv]] at h1
      linarith only [h1, Real.log_two_lt_d9]
    have h101 : (100 / 101 : ℝ) * Real.log P ≤ Real.log ((Nat.floor P : ℕ) : ℝ) := by
      linarith only [hlogP, hlog_u_ge]
    have hlog_u_9000 : 9000 ≤ Real.log ((Nat.floor P : ℕ) : ℝ) := by linarith only [hlogP, h101]
    have h16 : 16 / Real.log ((Nat.floor P : ℕ) : ℝ) ≤ 1 / 501 := by
      rw [div_le_iff₀ (by linarith only [hlog_u_9000])]
      linarith only [hlog_u_9000]
    have hexp_1002 : Real.exp (16 / Real.log ((Nat.floor P : ℕ) : ℝ)) ≤ 1002 / 1000 := by
      calc Real.exp (16 / Real.log ((Nat.floor P : ℕ) : ℝ))
          ≤ Real.exp (1 / 501 : ℝ) := Real.exp_le_exp.mpr h16
        _ ≤ 501 / 500 := by
            have hm := Real.add_one_le_exp (-(1 / 501 : ℝ))
            rw [Real.exp_neg] at hm
            have hmul := mul_le_mul_of_nonneg_left hm
              (by positivity : (0 : ℝ) ≤ (501 / 500 : ℝ) * Real.exp (1 / 501 : ℝ))
            have h1 : ((501 / 500 : ℝ) * Real.exp (1 / 501 : ℝ)) * (-(1 / 501 : ℝ) + 1) =
                Real.exp (1 / 501 : ℝ) := by ring
            have h2 : ((501 / 500 : ℝ) * Real.exp (1 / 501 : ℝ)) * (Real.exp (1 / 501 : ℝ))⁻¹ =
                501 / 500 := by
              rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one]
            rw [h1, h2] at hmul
            exact hmul
        _ ≤ 1002 / 1000 := by norm_num
    exact ⟨hu5, h101, le_trans h16 (by norm_num), hexp_1002⟩
  exact ⟨hnd_L, hpw_L, hge3_L, hle_z_L, hVL_pos, hV_ratio, hparity_zero, herr_nn,
    hK1, hMz_nn, hMz_le_K, hRegA_K, hRegB_K, hH_sub_le, hH_global, hfloor_log_props⟩

private lemma rosser_B6_lower_mainTerm
    {D z : ℕ} {L_X : ℝ}
    (hz100 : 100 ≤ z) (hz_le_D : z ≤ D)
    (hLX_lo : 100000 ≤ L_X)
    (hlogz_lo : (3 / 50 : ℝ) * L_X - 1 ≤ Real.log (z : ℝ))
    (hlogz_hi : Real.log (z : ℝ) ≤ (3 / 50 : ℝ) * L_X)
    (hlogD_lo : (4985 / 10000 : ℝ) * L_X ≤ Real.log (D : ℝ))
    (hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ))
    (hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ)) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    (39 / 40 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 6 D 1 L := by
  intro L
  have hD1 : 1 ≤ D := by omega
  have hlogz_ge : 5999 ≤ Real.log (z : ℝ) := by linarith only [hLX_lo, hlogz_lo]
  have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := by linarith only [hlogz_ge]
  let M_z : ℝ := Real.log (Real.log (z : ℝ) / Real.log 5) + 16 / Real.log 5
  let K : ℕ := Nat.ceil M_z
  rcases rosser_B6_common_setup hz100 hRegA hRegB with
    ⟨hnd_L, hpw_L, hge3_L, hle_z_L, hVL_pos, hV_ratio, hparity_zero, herr_nn,
     hK1, hMz_nn, hMz_le_K, hRegA_K, hRegB_K, hH_sub_le, hH_global, hfloor_log_props⟩
  rcases rosserErrAtDepth_binomial_bounds (B := 6) (D := D) (by omega) with ⟨_, hbin_odd_D⟩
  rcases rosserErrAtDepth_even_topCap_and_tails with ⟨_, hgeomTail, hfactTail⟩
  have hlog32_cert : Real.log (3 / 2 : ℝ) ≤ 431 / 1024 := by
    have h := log_le_2_128_1024 (by norm_num : (0 : ℝ) < 3 / 2) 0 50 17 (by norm_num)
    linarith only [h]
  have hLower : (39 / 40 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 6 D 1 L := by
    have hid_low := (rosserListMainTerm_deficit_and_excess_identities 6 D L
      (fun p hp => le_trans (by omega) (hge3_L p hp))).2.2.1 1
    rw [hid_low]
    let M_tot : ℕ := max L.length (4 * K)
    rw [rosserErr_eq_sum_rosserErrAtDepth 6 D L M_tot (le_max_left _ _) false 1]
    have h4K_le : 4 * K ≤ M_tot + 1 := le_trans (le_max_right _ _) (Nat.le_succ _)
    rw [← Finset.sum_range_add_sum_Ico _ h4K_le]
    -- Tail `m ∈ Ico (4 * K) (M_tot + 1)`
    have htail_B :
        (∑ m ∈ Finset.Ico (4 * K) (M_tot + 1), rosserErrAtDepth m false 6 D 1 L) ≤
          (1 / 2000 : ℝ) * rosserPrimeDensity L := by
      have hrew_ico :
          (∑ m ∈ Finset.Ico (4 * K) (M_tot + 1), rosserErrAtDepth m false 6 D 1 L) =
            ∑ j ∈ Finset.range (M_tot + 1 - 4 * K), rosserErrAtDepth (4 * K + j) false 6 D 1 L := by
        simpa [add_comm] using (Finset.sum_Ico_eq_sum_range (fun m => rosserErrAtDepth m false 6 D 1 L) (4 * K) (M_tot + 1))
      rw [hrew_ico]
      have hpt_B : ∀ j : ℕ,
          rosserErrAtDepth (4 * K + j) false 6 D 1 L ≤
            M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ) := by
        intro j
        rcases Nat.even_or_odd (4 * K + j) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, (hparity_zero r D L 1).1]
          positivity
        · rw [hr]
          have hb := hbin_odd_D r L hpw_L hge3_L 1 (z : ℝ) (z : ℝ) le_rfl
            (by exact_mod_cast (by omega : 1 ≤ z)) le_rfl hle_z_L
            (by rw [Nat.cast_one, one_mul]; exact_mod_cast hz_le_D)
          push_cast at hb
          have hzz : (z : ℝ) / (z : ℝ) = 1 := div_self (by positivity)
          have hfl1 : Nat.floor (((((z : ℝ) / (z : ℝ)) ^ ((((6 : ℝ) - 2) / (6 : ℝ)) ^ r)) ^ (1 / (6 : ℝ)))) = 1 := by
            rw [hzz, Real.one_rpow, Real.one_rpow, Nat.floor_one]
          simp only [hfl1] at hb
          have hemp1 : L.filter (fun p => decide (p ≤ 1)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              have := hge3_L p hp; simp; omega
          rw [hemp1, show rosserPrimeDensity [] = 1 by rfl, one_mul] at hb
          exact le_trans hb (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by
              apply List.sum_nonneg; intro x hx
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3_L p (List.mem_of_mem_filter hp)
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
              positivity)
              (hH_global L 1 hnd_L (fun _ h => h)) _) (by positivity))
      exact le_trans (Finset.sum_le_sum fun j _ => hpt_B j)
        (le_trans (hfactTail K (M_tot + 1 - 4 * K) M_z hMz_nn hMz_le_K) hRegB_K)
    -- Prefix `m ∈ range (4 * K)` reduces to `r ∈ range (2 * K)` at odd `m = 2 * r + 1`
    have hpref_eq :
        (∑ m ∈ Finset.range (4 * K), rosserErrAtDepth m false 6 D 1 L) =
          ∑ r ∈ Finset.range (2 * K), rosserErrAtDepth (2 * r + 1) false 6 D 1 L := by
      have hpair : ∀ n : ℕ,
          (∑ m ∈ Finset.range (2 * n), rosserErrAtDepth m false 6 D 1 L) =
            ∑ r ∈ Finset.range n, rosserErrAtDepth (2 * r + 1) false 6 D 1 L := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
            rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihn,
              (hparity_zero n D L 1).1, Finset.sum_range_succ]
            ring
      rw [show 4 * K = 2 * (2 * K) by omega, hpair (2 * K)]
    rw [hpref_eq]
    -- Bound each `r < 2 * K`: `r = 0` vanishes; `r = 1, 2, 3` explicit; `r ∈ [4, 2 * K)` geometric
    have hDz_log : (73 / 10 : ℝ) * Real.log (z : ℝ) ≤ Real.log ((D : ℝ) / (z : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      linarith only [hlogD_lo, hlogz_hi, hLX_lo]
    have hDz_ge1 : (1 : ℝ) ≤ (D : ℝ) / (z : ℝ) := by
      have h1 : (0 : ℝ) ≤ Real.log ((D : ℝ) / (z : ℝ)) := by linarith only [hDz_log, hlogz_pos]
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_zero, Real.exp_log (div_pos (by positivity) (by positivity))] at h2
    have hr_bound : ∀ r : ℕ, r < 2 * K →
        (r = 0 → rosserErrAtDepth 1 false 6 D 1 L = 0) ∧
        (r = 1 → rosserErrAtDepth 3 false 6 D 1 L ≤ (3 / 1000 : ℝ) * rosserPrimeDensity L) ∧
        (r = 2 → rosserErrAtDepth 5 false 6 D 1 L ≤ (2 / 1000 : ℝ) * rosserPrimeDensity L) ∧
        (r = 3 → rosserErrAtDepth 7 false 6 D 1 L ≤ (1 / 1000 : ℝ) * rosserPrimeDensity L) ∧
        (4 ≤ r →
          rosserErrAtDepth (2 * r + 1) false 6 D 1 L ≤
            ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ (4 : ℕ) *
              rosserPrimeDensity L) *
              (3 / 2 : ℝ) ^ (r - 4) *
                ((((9 / 40 : ℝ) * ((9 + 2 * (r - 4) : ℕ) : ℝ)) ^ (9 + 2 * (r - 4))) /
                  (((9 + 2 * (r - 4)).factorial : ℝ)))) := by
      intro r hr_lt
      have hb := hbin_odd_D r L hpw_L hge3_L 1 (D : ℝ) (z : ℝ) le_rfl
        (by exact_mod_cast (by omega : 1 ≤ z)) (by exact_mod_cast hz_le_D) hle_z_L
        (by rw [Nat.cast_one, one_mul])
      push_cast at hb
      have h6_rew : (((6 : ℝ) - 2) / (6 : ℝ)) = 2 / 3 := by norm_num
      simp only [h6_rew] at hb
      let P_r : ℝ := (((D : ℝ) / (z : ℝ)) ^ ((2 / 3 : ℝ) ^ r)) ^ (1 / (6 : ℝ))
      let u_r : ℕ := Nat.floor P_r
      change rosserErrAtDepth (2 * r + 1) false 6 D 1 L ≤
        rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_r))) *
          ((((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
            ((2 * r + 1).factorial : ℝ)) at hb
      have hPr_pos : 0 < P_r := by
        dsimp [P_r]
        exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _) _
      have hlogPr :
          (73 / 60 : ℝ) * (2 / 3 : ℝ) ^ r * Real.log (z : ℝ) ≤ Real.log P_r := by
        dsimp [P_r]
        rw [Real.log_rpow (Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _),
          Real.log_rpow (div_pos (by positivity) (by positivity))]
        have h1 := mul_le_mul_of_nonneg_left hDz_log
          (by positivity : (0 : ℝ) ≤ (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ r)
        linarith only [h1]
      have h23_ge : (4 / 9 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ r := by
        have h1 : (2 / 3 : ℝ) ^ (2 * K) ≤ (2 / 3 : ℝ) ^ r :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hr_lt)
        have h2 : (2 / 3 : ℝ) ^ (2 * K) = (4 / 9 : ℝ) ^ K := by rw [pow_mul]; norm_num
        linarith only [h1, h2]
      have hlogPr_100k : 100000 ≤ Real.log P_r := by
        have h1 := mul_le_mul_of_nonneg_right h23_ge (le_of_lt hlogz_pos)
        have h2 : 100000 ≤ (2 / 3 : ℝ) ^ r * Real.log (z : ℝ) := le_trans hRegA_K h1
        have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 73 / 60)
        linarith only [h3, hlogPr]
      have hPr_gt1 : 1 < P_r := by
        have h := Real.add_one_le_exp (Real.log P_r)
        rw [Real.exp_log hPr_pos] at h; linarith only [h, hlogPr_100k]
      rcases hfloor_log_props hPr_gt1 (by linarith only [hlogPr_100k]) with
        ⟨hur5, h101_ur, h16_ur, hexp_ur⟩
      change 5 ≤ u_r at hur5
      -- When `u_r ≥ z`, the filter `(u_r < p)` on `L` is empty!
      by_cases hur_ge_z : z ≤ u_r
      · have hemp_gt : L.filter (fun p => decide (u_r < p)) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by
            have hpz : p ≤ z := by exact_mod_cast hle_z_L p hp
            simp; omega
        have herr0 : rosserErrAtDepth (2 * r + 1) false 6 D 1 L = 0 := by
          rw [hemp_gt] at hb
          simp only [List.map_nil, List.sum_nil, zero_pow (by omega : 2 * r + 1 ≠ 0),
            zero_div, mul_zero] at hb
          exact le_antisymm hb (herr_nn (2 * r + 1) false D L 1 hge3_L)
        refine ⟨fun hr0 => by subst hr0; exact herr0,
          fun hr1 => by subst hr1; rw [herr0]; positivity,
          fun hr2 => by subst hr2; rw [herr0]; positivity,
          fun hr3 => by subst hr3; rw [herr0]; positivity,
          fun _ => by rw [herr0]; positivity⟩
      · have hur_le_z : u_r ≤ z := le_of_lt (not_le.mp hur_ge_z)
        have hr_ne0 : r ≠ 0 := by
          intro hr0
          subst hr0
          simp only [pow_zero, mul_one] at hlogPr
          have hgt : Real.log ((z + 1 : ℕ) : ℝ) < Real.log P_r := by
            have hz1 : Real.log ((z + 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) + 1 := by
              have hle2 : ((z + 1 : ℕ) : ℝ) ≤ 2 * (z : ℝ) := by
                push_cast; have : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz100
                linarith
              have h1 := Real.log_le_log (by positivity) hle2
              rw [Real.log_mul (by norm_num) (by positivity)] at h1
              linarith only [h1, Real.log_two_lt_d9]
            linarith only [hz1, hlogPr, hlogz_ge]
          have hPgt : ((z + 1 : ℕ) : ℝ) < P_r := by
            by_contra hle; push_neg at hle
            exact not_le_of_gt hgt (Real.log_le_log hPr_pos hle)
          have hge : z + 1 ≤ u_r := Nat.le_floor (le_of_lt hPgt)
          omega
        have hlog_ur_pos : 0 < Real.log (u_r : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < u_r))
        have hrat_ur :
            Real.log (z : ℝ) / Real.log (u_r : ℝ) ≤
              (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r := by
          rw [div_le_iff₀ hlog_ur_pos]
          have h1 := mul_le_mul_of_nonneg_left hlogPr (by norm_num : (0 : ℝ) ≤ 100 / 101)
          have h2 : (100 / 101 : ℝ) * ((73 / 60 : ℝ) * (2 / 3 : ℝ) ^ r * Real.log (z : ℝ)) ≤
              Real.log (u_r : ℝ) := le_trans h1 h101_ur
          have hmul := mul_le_mul_of_nonneg_left h2
            (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r)
          have hcancel :
              ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                ((100 / 101 : ℝ) * ((73 / 60 : ℝ) * (2 / 3 : ℝ) ^ r * Real.log (z : ℝ))) =
              Real.log (z : ℝ) := by
            have hp : (3 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
            calc ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                  ((100 / 101 : ℝ) * ((73 / 60 : ℝ) * (2 / 3 : ℝ) ^ r * Real.log (z : ℝ)))
                = ((3 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ r) * Real.log (z : ℝ) := by ring
              _ = Real.log (z : ℝ) := by rw [hp, one_mul]
          rw [hcancel] at hmul
          linarith only [hmul]
        have hV_ur :
            rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_r))) ≤
              (1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                rosserPrimeDensity L := by
          calc rosserPrimeDensity (L.filter (fun p => decide (p ≤ u_r)))
              ≤ Real.exp (16 / Real.log (u_r : ℝ)) *
                  (Real.log (z : ℝ) / Real.log (u_r : ℝ)) * rosserPrimeDensity L :=
                hV_ratio u_r hur5 hur_le_z
            _ ≤ (1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                  rosserPrimeDensity L := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul hexp_ur hrat_ur (by positivity) (by norm_num))
                  (le_of_lt hVL_pos)
        have hH_ur :
            (((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤
              Real.log ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) + 1 / 500 := by
          calc (((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum)
              ≤ Real.log (Real.log (z : ℝ) / Real.log (u_r : ℝ)) + 16 / Real.log (u_r : ℝ) :=
                hH_sub_le L u_r (z : ℝ) hnd_L (fun _ h => h) hur5
                  (by exact_mod_cast hur_le_z) hle_z_L
            _ ≤ Real.log ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) + 1 / 500 :=
                add_le_add (Real.log_le_log (div_pos hlogz_pos hlog_ur_pos) hrat_ur) h16_ur
        have hH_nn : 0 ≤ (((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) := by
          apply List.sum_nonneg; intro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3_L p (List.mem_of_mem_filter hp)
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
          positivity
        have hcomb : ∀ {H_max C_out : ℝ},
            Real.log ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) + 1 / 500 ≤ H_max →
            (1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
              (H_max ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) ≤ C_out →
            rosserErrAtDepth (2 * r + 1) false 6 D 1 L ≤ C_out * rosserPrimeDensity L := by
          intro H_max C_out hHm hCo
          have hHm_nn : 0 ≤ H_max := le_trans hH_nn (le_trans hH_ur hHm)
          have hdiv_le :
              (((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
                ((2 * r + 1).factorial : ℝ) ≤
              H_max ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hH_nn (le_trans hH_ur hHm) (2 * r + 1))
              (Nat.cast_nonneg _)
          have h1 := mul_le_mul hV_ur hdiv_le (by positivity) (by positivity)
          have h2 := le_trans hb h1
          have h3 := mul_le_mul_of_nonneg_right hCo (le_of_lt hVL_pos)
          have halg :
              ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                  rosserPrimeDensity L) * (H_max ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) =
                ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                  (H_max ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ))) * rosserPrimeDensity L := by
            ring
          rw [halg] at h2
          exact le_trans h2 h3
        refine ⟨fun hr0 => (hr_ne0 hr0).elim, ?_, ?_, ?_, ?_⟩
        · intro hr1; subst hr1
          apply hcomb (H_max := 23 / 100)
          · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (60 / 73) * (3 / 2) ^ 1)
              0 26 18 (by norm_num)
            linarith only [hc]
          · norm_num [Nat.factorial]
        · intro hr2; subst hr2
          apply hcomb (H_max := 64 / 100)
          · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (60 / 73) * (3 / 2) ^ 2)
              0 78 19 (by norm_num)
            linarith only [hc]
          · norm_num [Nat.factorial]
        · intro hr3; subst hr3
          apply hcomb (H_max := 104 / 100)
          · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (60 / 73) * (3 / 2) ^ 3)
              1 41 19 (by norm_num)
            linarith only [hc]
          · norm_num [Nat.factorial]
        · intro hr4
          have hH_940 :
              Real.log ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) + 1 / 500 ≤
                (9 / 40 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) := by
            have hle1 : (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r ≤ (3 / 2 : ℝ) ^ r := by
              have h0 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ r := by positivity
              nlinarith only [h0]
            have hl1 := Real.log_le_log (by positivity) hle1
            rw [Real.log_pow] at hl1
            have hl2 := mul_le_mul_of_nonneg_left hlog32_cert (Nat.cast_nonneg r)
            push_cast
            linarith only [hl1, hl2]
          have hidx : 2 * r + 1 = 9 + 2 * (r - 4) := by omega
          have hpow_r : (3 / 2 : ℝ) ^ r = (3 / 2 : ℝ) ^ (4 : ℕ) * (3 / 2 : ℝ) ^ (r - 4) := by
            rw [← pow_add, show 4 + (r - 4) = r by omega]
          have hdiv_le :
              (((L.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * r + 1) /
                ((2 * r + 1).factorial : ℝ) ≤
              ((9 / 40 : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hH_nn (le_trans hH_ur hH_940) (2 * r + 1))
              (Nat.cast_nonneg _)
          have h1 := mul_le_mul hV_ur hdiv_le (by positivity) (by positivity)
          calc rosserErrAtDepth (2 * r + 1) false 6 D 1 L
              ≤ ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ r) *
                  rosserPrimeDensity L) *
                    (((9 / 40 : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) :=
                le_trans hb h1
            _ = ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ (4 : ℕ) *
                  rosserPrimeDensity L) *
                  (3 / 2 : ℝ) ^ (r - 4) *
                    ((((9 / 40 : ℝ) * ((9 + 2 * (r - 4) : ℕ) : ℝ)) ^ (9 + 2 * (r - 4))) /
                      (((9 + 2 * (r - 4)).factorial : ℝ))) := by
                rw [hpow_r, hidx]; ring
    -- Sum `r ∈ range (2 * K)` by splitting at `4` (since `K ≥ 1`, `4 ≤ 2 * K` or `2 * K < 4`)
    have hpref_bound :
        (∑ r ∈ Finset.range (2 * K), rosserErrAtDepth (2 * r + 1) false 6 D 1 L) ≤
          (24 / 1000 : ℝ) * rosserPrimeDensity L := by
      let f_low : ℕ → ℝ := fun r => rosserErrAtDepth (2 * r + 1) false 6 D 1 L
      have hf_ext :
          (∑ r ∈ Finset.range (2 * K), f_low r) ≤
            (∑ r ∈ Finset.range 4, if r < 2 * K then f_low r else 0) +
              (∑ j ∈ Finset.range (2 * K - 4), f_low (4 + j)) := by
        by_cases h4 : 4 ≤ 2 * K
        · rw [← Finset.sum_range_add_sum_Ico _ h4]
          have h1 : (∑ r ∈ Finset.range 4, f_low r) =
              ∑ r ∈ Finset.range 4, if r < 2 * K then f_low r else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have : r < 2 * K := lt_of_lt_of_le (Finset.mem_range.mp hr) h4
            rw [if_pos this]
          have h2 : (∑ r ∈ Finset.Ico 4 (2 * K), f_low r) =
              ∑ j ∈ Finset.range (2 * K - 4), f_low (4 + j) := by
            simpa [add_comm] using (Finset.sum_Ico_eq_sum_range f_low 4 (2 * K))
          rw [h1, h2]
        · have hsub0 : 2 * K - 4 = 0 := by omega
          rw [hsub0, Finset.range_zero, Finset.sum_empty, add_zero]
          conv_rhs => rw [← Finset.sum_filter]
          have hfilt_eq : (Finset.range 4).filter (fun r => r < 2 * K) = Finset.range (2 * K) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt_eq]
      have hfirst4 :
          (∑ r ∈ Finset.range 4, if r < 2 * K then f_low r else 0) ≤
            (6 / 1000 : ℝ) * rosserPrimeDensity L := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have h0 : (if 0 < 2 * K then f_low 0 else 0) ≤ 0 := by
          split_ifs with h
          · exact le_of_eq ((hr_bound 0 h).1 rfl)
          · exact le_rfl
        have h1 : (if 1 < 2 * K then f_low 1 else 0) ≤ (3 / 1000 : ℝ) * rosserPrimeDensity L := by
          split_ifs with h
          · exact (hr_bound 1 h).2.1 rfl
          · positivity
        have h2 : (if 2 < 2 * K then f_low 2 else 0) ≤ (2 / 1000 : ℝ) * rosserPrimeDensity L := by
          split_ifs with h
          · exact (hr_bound 2 h).2.2.1 rfl
          · positivity
        have h3 : (if 3 < 2 * K then f_low 3 else 0) ≤ (1 / 1000 : ℝ) * rosserPrimeDensity L := by
          split_ifs with h
          · exact (hr_bound 3 h).2.2.2.1 rfl
          · positivity
        linarith only [h0, h1, h2, h3]
      have hgeom_low :
          (∑ j ∈ Finset.range (2 * K - 4), f_low (4 + j)) ≤
            (18 / 1000 : ℝ) * rosserPrimeDensity L := by
        let C₀_low : ℝ :=
          (1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ (4 : ℕ) *
            rosserPrimeDensity L
        have hg := hgeomTail 9 (2 * K - 4) C₀_low (fun j => f_low (4 + j)) (by omega)
          (by dsimp [C₀_low]; positivity)
          (fun j hj => by
            have hlt : 4 + j < 2 * K := by omega
            have hb4 := (hr_bound (4 + j) hlt).2.2.2.2 (by omega)
            have hsub4 : 4 + j - 4 = j := by omega
            dsimp [f_low, C₀_low] at hb4 ⊢
            rwa [hsub4] at hb4)
        have hnum :
            (8 / 3 : ℝ) *
              ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (60 / 73 : ℝ) * (3 / 2 : ℝ) ^ (4 : ℕ)) *
                ((((9 / 40 : ℝ) * (9 : ℝ)) ^ (9 : ℕ)) / ((9 : ℕ).factorial : ℝ)) ≤
              18 / 1000 := by
          norm_num [Nat.factorial]
        have hm := mul_le_mul_of_nonneg_right hnum (le_of_lt hVL_pos)
        dsimp [C₀_low] at hg
        linarith only [hg, hm]
      dsimp [f_low] at hf_ext hfirst4 hgeom_low
      linarith only [hf_ext, hfirst4, hgeom_low]
    linarith only [hpref_bound, htail_B, hVL_pos]
  exact hLower

private lemma rosser_B6_pointwise_upper_mainTerm
    {D z : ℕ} {L_X : ℝ}
    (hz100 : 100 ≤ z) (hz_le_D : z ≤ D)
    (hLX_lo : 100000 ≤ L_X)
    (hlogz_lo : (3 / 50 : ℝ) * L_X - 1 ≤ Real.log (z : ℝ))
    (hlogz_hi : Real.log (z : ℝ) ≤ (3 / 50 : ℝ) * L_X)
    (hlogD_lo : (4985 / 10000 : ℝ) * L_X ≤ Real.log (D : ℝ))
    (hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ))
    (hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ)) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    let L_eff : ℝ := (498 / 1000 : ℝ) * L_X
    ∀ q : ℕ, z < q → Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X →
      rosserListMainTerm true 6 (D / q) 1 L ≤
        ((if (z : ℝ) ^ (6 : ℕ) ≤ ((D / q : ℕ) : ℝ) then (1 : ℝ)
          else (1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) +
         (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
          rosserPrimeDensity L := by
  intro L L_eff
  have hD1 : 1 ≤ D := by omega
  have hlogz_ge : 5999 ≤ Real.log (z : ℝ) := by linarith only [hLX_lo, hlogz_lo]
  have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := by linarith only [hlogz_ge]
  let M_z : ℝ := Real.log (Real.log (z : ℝ) / Real.log 5) + 16 / Real.log 5
  let K : ℕ := Nat.ceil M_z
  rcases rosser_B6_common_setup hz100 hRegA hRegB with
    ⟨hnd_L, hpw_L, hge3_L, hle_z_L, hVL_pos, hV_ratio, hparity_zero, herr_nn,
     hK1, hMz_nn, hMz_le_K, hRegA_K, hRegB_K, hH_sub_le, hH_global, hfloor_log_props⟩
  rcases rosserErrAtDepth_even_topCap_and_tails with ⟨htopCap, hgeomTail, hfactTail⟩
  have hlog32_cert : Real.log (3 / 2 : ℝ) ≤ 431 / 1024 := by
    have h := log_le_2_128_1024 (by norm_num : (0 : ℝ) < 3 / 2) 0 50 17 (by norm_num)
    linarith only [h]
  intro q hzq hlogq_hi
  let D_q : ℕ := D / q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hLdq_pos : 0 < L_eff - Real.log (q : ℝ) := by
    dsimp [L_eff]; linarith only [hlogq_hi, hLX_lo]
  -- Show `1 ≤ D_q` and `L_eff - ln q ≤ Real.log (D_q : ℝ)`
  have hDq_ge_exp : Real.exp (L_eff - Real.log (q : ℝ)) ≤ (D_q : ℝ) := by
    have hDq_div : (2 : ℝ) * Real.exp (L_eff - Real.log (q : ℝ)) ≤ (D : ℝ) / (q : ℝ) := by
      have hlog_div :
          Real.log 2 + (L_eff - Real.log (q : ℝ)) ≤ Real.log ((D : ℝ) / (q : ℝ)) := by
        rw [Real.log_div (ne_of_gt hD_pos) (ne_of_gt hq_pos)]
        dsimp [L_eff]
        linarith only [hlogD_lo, hLX_lo, Real.log_two_lt_d9]
      have hexp := Real.exp_le_exp.mpr hlog_div
      rwa [Real.exp_add, Real.exp_log (by norm_num),
        Real.exp_log (div_pos hD_pos hq_pos)] at hexp
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L_eff - Real.log (q : ℝ)) :=
      Real.one_le_exp (le_of_lt hLdq_pos)
    have hfl : (D : ℝ) / (q : ℝ) - 1 ≤ (D_q : ℝ) := by
      have hmod := Nat.div_add_mod D q
      have hlt := Nat.mod_lt D (by omega : 0 < q)
      have h1 : (D : ℝ) ≤ (q : ℝ) * ((D_q : ℝ) + 1) := by
        dsimp [D_q]
        have hn : D ≤ q * (D / q + 1) := by nlinarith only [hmod, hlt]
        exact_mod_cast hn
      rw [div_sub_one (ne_of_gt hq_pos), div_le_iff₀ hq_pos]
      linarith only [h1]
    linarith only [hDq_div, hexp_ge1, hfl]
  have hDq1 : 1 ≤ D_q := by
    have h1 : (1 : ℝ) ≤ (D_q : ℝ) := le_trans (Real.one_le_exp (le_of_lt hLdq_pos)) hDq_ge_exp
    exact_mod_cast h1
  have hlogDq_lo : L_eff - Real.log (q : ℝ) ≤ Real.log (D_q : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hDq_ge_exp
    rwa [Real.log_exp] at h1
  have hLdq_ge_z : (29 / 30 : ℝ) * Real.log (z : ℝ) ≤ L_eff - Real.log (q : ℝ) := by
    dsimp [L_eff]; linarith only [hlogq_hi, hlogz_hi]
  rcases rosserErrAtDepth_binomial_bounds (B := 6) (D := D_q) (by omega) with ⟨hbin_even_Dq, _⟩
  have hid_up := (rosserListMainTerm_deficit_and_excess_identities 6 D_q L
    (fun p hp => le_trans (by omega) (hge3_L p hp))).2.2.2 1
  rw [hid_up]
  let M_tot : ℕ := max L.length (4 * K)
  rw [rosserErr_eq_sum_rosserErrAtDepth 6 D_q L M_tot (le_max_left _ _) true 1]
  have h4K_le : 4 * K ≤ M_tot + 1 := le_trans (le_max_right _ _) (Nat.le_succ _)
  rw [← Finset.sum_range_add_sum_Ico _ h4K_le]
  -- Regime B tail `m ∈ Ico (4 * K) (M_tot + 1)`
  have htail_up_B :
      (∑ m ∈ Finset.Ico (4 * K) (M_tot + 1), rosserErrAtDepth m true 6 D_q 1 L) ≤
        (1 / 2000 : ℝ) * rosserPrimeDensity L := by
    have hrew_ico :
        (∑ m ∈ Finset.Ico (4 * K) (M_tot + 1), rosserErrAtDepth m true 6 D_q 1 L) =
          ∑ j ∈ Finset.range (M_tot + 1 - 4 * K), rosserErrAtDepth (4 * K + j) true 6 D_q 1 L := by
      simpa [add_comm] using (Finset.sum_Ico_eq_sum_range (fun m => rosserErrAtDepth m true 6 D_q 1 L) (4 * K) (M_tot + 1))
    rw [hrew_ico]
    have hpt_B : ∀ j : ℕ,
        rosserErrAtDepth (4 * K + j) true 6 D_q 1 L ≤
          M_z ^ (4 * K + j) / ((4 * K + j).factorial : ℝ) := by
      intro j
      rcases Nat.even_or_odd (4 * K + j) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, ← two_mul]
        have hb := (hbin_even_Dq r L hpw_L hge3_L 1 1 le_rfl le_rfl
          (by rw [Nat.cast_one, one_mul]; exact_mod_cast hDq1)).2
        push_cast at hb
        have hfl1 : Nat.floor (((1 : ℝ) ^ ((((6 : ℝ) - 2) / (6 : ℝ)) ^ r)) ^ (1 / (6 : ℝ))) = 1 := by
          rw [Real.one_rpow, Real.one_rpow, Nat.floor_one]
        simp only [hfl1] at hb
        have hemp1 : L.filter (fun p => decide (p ≤ 1)) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by have := hge3_L p hp; simp; omega
        rw [hemp1, show rosserPrimeDensity [] = 1 by rfl, one_mul] at hb
        exact le_trans hb (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by
            apply List.sum_nonneg; intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3_L p (List.mem_of_mem_filter hp)
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
            positivity)
            (hH_global L 1 hnd_L (fun _ h => h)) _) (by positivity))
      · rw [hr, (hparity_zero r D_q L 1).2]; positivity
    exact le_trans (Finset.sum_le_sum fun j _ => hpt_B j)
      (le_trans (hfactTail K (M_tot + 1 - 4 * K) M_z hMz_nn hMz_le_K) hRegB_K)
  -- Prefix `m ∈ range (4 * K)` reduces to `m = 0` + `r ∈ range (2 * K - 1)` at `m = 2 * (r + 1)`
  have hpref_up_eq :
      (∑ m ∈ Finset.range (4 * K), rosserErrAtDepth m true 6 D_q 1 L) =
        rosserErrAtDepth 0 true 6 D_q 1 L +
          ∑ r ∈ Finset.range (2 * K - 1), rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L := by
    have hpair : ∀ n : ℕ, 1 ≤ n →
        (∑ m ∈ Finset.range (2 * n), rosserErrAtDepth m true 6 D_q 1 L) =
          rosserErrAtDepth 0 true 6 D_q 1 L +
            ∑ r ∈ Finset.range (n - 1), rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ihn =>
          intro _
          cases n with
          | zero =>
              simp [Finset.sum_range_succ, (hparity_zero 0 D_q L 1).2]
          | succ n' =>
              have h1 := ihn (by omega)
              rw [show 2 * (n' + 1 + 1) = 2 * (n' + 1) + 1 + 1 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ, h1,
                (hparity_zero (n' + 1) D_q L 1).2, add_zero,
                show n' + 1 + 1 - 1 = (n' + 1 - 1) + 1 by omega,
                Finset.sum_range_succ, show n' + 1 - 1 + 1 = n' + 1 by omega]
              ring
    have h2K1 : 1 ≤ 2 * K := by
      change 1 ≤ K at hK1
      omega
    rw [show 4 * K = 2 * (2 * K) by omega, hpair (2 * K) h2K1]
  rw [hpref_up_eq]
  -- Top-cap list `L' = L.filter (fun p => decide (p ^ 6 ≤ D_q))`
  let L' : List ℕ := L.filter (fun p => decide (p ^ 6 ≤ D_q))
  rcases htopCap 6 D_q L hpw_L with ⟨hm0_eq, hmm_eq⟩
  change rosserPrimeDensity L + rosserErrAtDepth 0 true 6 D_q 1 L = rosserPrimeDensity L' at hm0_eq
  have hpw_L' : L'.Pairwise (· > ·) := hpw_L.filter _
  have hge3_L' : ∀ p ∈ L', 3 ≤ p := fun p hp => hge3_L p (List.mem_of_mem_filter hp)
  have hnd_L' : L'.Nodup := hnd_L.filter _
  have hsub_L' : ∀ p ∈ L', p ∈ L := fun p hp => List.mem_of_mem_filter hp
  let Z_q : ℝ := ((D_q : ℝ) ^ (1 / (6 : ℝ)))
  have hZq_pos : 0 < Z_q := Real.rpow_pos_of_pos (by positivity) _
  have hle_Zq : ∀ p ∈ L', (p : ℝ) ≤ Z_q := by
    intro p hp
    have hp6 : ((p : ℝ) ^ (6 : ℕ)) ≤ (D_q : ℝ) := by
      exact_mod_cast of_decide_eq_true (List.mem_filter.mp hp).2
    have h1 := Real.rpow_le_rpow (by positivity) hp6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (p : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg p),
      show ((6 : ℕ) : ℝ) * (1 / (6 : ℝ)) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  -- `m = 0` bound: `rosserPrimeDensity L' ≤ (if z^6 ≤ D_q then 1 else (1002/1000)*(6 ln z / (L_eff - ln q))) * V(L)`
  have hm0_bound :
      rosserPrimeDensity L' ≤
        (if (z : ℝ) ^ (6 : ℕ) ≤ (D_q : ℝ) then (1 : ℝ)
         else (1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
          rosserPrimeDensity L := by
    split_ifs with hz6
    · have hL'_eq : L' = L :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (by
          have hpz : (p : ℝ) ≤ (z : ℝ) := hle_z_L p hp
          have hp6 : (p : ℝ) ^ (6 : ℕ) ≤ (D_q : ℝ) :=
            le_trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hpz 6) hz6
          exact_mod_cast hp6)
      rw [hL'_eq, one_mul]
    · have hZq_lt_z : Z_q < (z : ℝ) := by
        by_contra hge; push_neg at hge
        have h6 := pow_le_pow_left₀ (Nat.cast_nonneg z) hge 6
        have hZq6 : Z_q ^ (6 : ℕ) = (D_q : ℝ) := by
          dsimp [Z_q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D_q),
            show (1 / (6 : ℝ)) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        rw [hZq6] at h6
        exact hz6 h6
      have hlogZq : (1 / 6 : ℝ) * (L_eff - Real.log (q : ℝ)) ≤ Real.log Z_q := by
        dsimp [Z_q]
        rw [Real.log_rpow (by positivity)]
        exact mul_le_mul_of_nonneg_left hlogDq_lo (by norm_num)
      have hlogZq_10k : 10000 ≤ Real.log Z_q := by
        have h1 : (29 / 180 : ℝ) * Real.log (z : ℝ) ≤ Real.log Z_q := by
          linarith only [hlogZq, hLdq_ge_z]
        have h2 : 100000 ≤ Real.log (z : ℝ) := by
          have : (4 / 9 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith only [hRegA_K, this, hlogz_pos]
        linarith only [h1, h2]
      have hZq_gt1 : 1 < Z_q := by
        have h := Real.add_one_le_exp (Real.log Z_q)
        rw [Real.exp_log hZq_pos] at h; linarith only [h, hlogZq_10k]
      rcases hfloor_log_props hZq_gt1 hlogZq_10k with ⟨hu0_5, h101_0, _, hexp_0⟩
      -- Note: actually for `m = 0` we have `L' = L.filter (fun p => decide (p ≤ Nat.floor Z_q))`!
      have hL'_eq_fl : L' = L.filter (fun p => decide (p ≤ Nat.floor Z_q)) := by
        dsimp [L']
        congr 1; ext p
        simp only [decide_eq_decide]
        constructor
        · intro hp6
          have hp_r : ((p : ℝ) ^ (6 : ℕ)) ≤ (D_q : ℝ) := by exact_mod_cast hp6
          have h1 := Real.rpow_le_rpow (by positivity) hp_r (by norm_num : (0 : ℝ) ≤ 1 / 6)
          rw [← Real.rpow_natCast (p : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg p),
            show ((6 : ℕ) : ℝ) * (1 / (6 : ℝ)) = 1 by norm_num, Real.rpow_one] at h1
          exact Nat.le_floor h1
        · intro hfl
          have hp_Zq : (p : ℝ) ≤ Z_q :=
            le_trans (by exact_mod_cast hfl) (Nat.floor_le (le_of_lt hZq_pos))
          have h6 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_Zq 6
          have hZq6 : Z_q ^ (6 : ℕ) = (D_q : ℝ) := by
            dsimp [Z_q]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D_q),
              show (1 / (6 : ℝ)) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
          rw [hZq6] at h6
          exact_mod_cast h6
      -- Even tighter: `Nat.floor Z_q ≥ Z_q - 1`, and for `m = 0` let's check `(1002 / 1000)` vs `(100 / 101)`!
      -- Wait: `h101_0` gives `(100 / 101) * ln Z_q ≤ ln ⌊Z_q⌋`, which would add a `101 / 100` factor unless `ln Z_q ≥ 20000` gives `(2000 / 2001) * ln Z_q ≤ ln ⌊Z_q⌋`!
      have hlogZq_20k : 20000 ≤ Real.log Z_q := by
        have h1 : (29 / 180 : ℝ) * Real.log (z : ℝ) ≤ Real.log Z_q := by
          linarith only [hlogZq, hLdq_ge_z]
        have h2 : 150000 ≤ Real.log (z : ℝ) := by
          -- From `hRegB`: `3000^3 * 1 * 1 ≤ ln z` since `exp > 1` and `ln 5 > 1`!
          have he1 : (1 : ℝ) ≤ (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) :=
            one_le_pow₀ (Real.one_le_exp (by positivity))
          have hl5_1 : (1 : ℝ) ≤ Real.log 5 := by
            have h := Real.log_two_gt_d9
            have h5 : Real.log (4 : ℝ) ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h5
            push_cast at h5; linarith only [h, h5]
          have hm1 : (3000 : ℝ) ^ (3 : ℕ) * 1 * 1 ≤
              (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 := by
            gcongr
          linarith only [hRegB, hm1, show (150000 : ℝ) ≤ (3000 : ℝ) ^ (3 : ℕ) * 1 * 1 by norm_num]
        linarith only [h1, h2]
      have hZq_gt20k : 20000 < Z_q := by
        have h := Real.add_one_le_exp (Real.log Z_q)
        rw [Real.exp_log hZq_pos] at h; linarith only [h, hlogZq_20k]
      have hlog_fl_ge : Real.log Z_q - 1 ≤ Real.log ((Nat.floor Z_q : ℕ) : ℝ) := by
        have hhalf : (1 / 2 : ℝ) * Z_q ≤ ((Nat.floor Z_q : ℕ) : ℝ) := by
          have hfl := Nat.lt_floor_add_one Z_q; linarith only [hfl, hZq_gt20k]
        have h1 := Real.log_le_log (by positivity) hhalf
        rw [Real.log_mul (by norm_num) (by positivity),
          show Real.log (1 / 2 : ℝ) = - Real.log 2 by rw [one_div, Real.log_inv]] at h1
        linarith only [h1, Real.log_two_lt_d9]
      have h2000 : (19999 / 20000 : ℝ) * Real.log Z_q ≤ Real.log ((Nat.floor Z_q : ℕ) : ℝ) := by
        linarith only [hlogZq_20k, hlog_fl_ge]
      have h16_20k : 16 / Real.log ((Nat.floor Z_q : ℕ) : ℝ) ≤ 1 / 1200 := by
        rw [div_le_iff₀ (by linarith only [hlogZq_20k, hlog_fl_ge])]
        linarith only [hlogZq_20k, hlog_fl_ge]
      have hexp_1100 : Real.exp (16 / Real.log ((Nat.floor Z_q : ℕ) : ℝ)) ≤ 1101 / 1100 := by
        calc Real.exp (16 / Real.log ((Nat.floor Z_q : ℕ) : ℝ))
            ≤ Real.exp (1 / 1200 : ℝ) := Real.exp_le_exp.mpr h16_20k
          _ ≤ 1200 / 1199 := by
              have hm := Real.add_one_le_exp (-(1 / 1200 : ℝ))
              rw [Real.exp_neg] at hm
              have hmul := mul_le_mul_of_nonneg_left hm
                (by positivity : (0 : ℝ) ≤ (1200 / 1199 : ℝ) * Real.exp (1 / 1200 : ℝ))
              have h1 : ((1200 / 1199 : ℝ) * Real.exp (1 / 1200 : ℝ)) * (-(1 / 1200 : ℝ) + 1) =
                  Real.exp (1 / 1200 : ℝ) := by ring
              have h2 : ((1200 / 1199 : ℝ) * Real.exp (1 / 1200 : ℝ)) * (Real.exp (1 / 1200 : ℝ))⁻¹ =
                  1200 / 1199 := by
                rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one]
              rw [h1, h2] at hmul
              exact hmul
          _ ≤ 1101 / 1100 := by norm_num
      have hfl_le_z : Nat.floor Z_q ≤ z := Nat.floor_le_of_le (le_of_lt hZq_lt_z)
      have hrat0 :
          Real.log (z : ℝ) / Real.log ((Nat.floor Z_q : ℕ) : ℝ) ≤
            (20000 / 19999 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))) := by
        rw [div_le_iff₀ (by linarith only [hlogZq_20k, hlog_fl_ge])]
        have h1 : (19999 / 20000 : ℝ) * ((1 / 6 : ℝ) * (L_eff - Real.log (q : ℝ))) ≤
            Real.log ((Nat.floor Z_q : ℕ) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlogZq (by norm_num)) h2000
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ (20000 / 19999 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))))
        have hc :
            ((20000 / 19999 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
              ((19999 / 20000 : ℝ) * ((1 / 6 : ℝ) * (L_eff - Real.log (q : ℝ)))) =
            Real.log (z : ℝ) := by
          have : L_eff - Real.log (q : ℝ) ≠ 0 := ne_of_gt hLdq_pos
          field_simp
        rwa [hc] at hm
      rw [hL'_eq_fl]
      calc rosserPrimeDensity (L.filter (fun p => decide (p ≤ Nat.floor Z_q)))
          ≤ Real.exp (16 / Real.log ((Nat.floor Z_q : ℕ) : ℝ)) *
              (Real.log (z : ℝ) / Real.log ((Nat.floor Z_q : ℕ) : ℝ)) * rosserPrimeDensity L :=
            hV_ratio (Nat.floor Z_q) hu0_5 hfl_le_z
        _ ≤ ((1101 / 1100 : ℝ) * ((20000 / 19999 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))))) *
              rosserPrimeDensity L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hexp_1100 hrat0 (by positivity) (by norm_num)) (le_of_lt hVL_pos)
        _ ≤ ((1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
              rosserPrimeDensity L := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hVL_pos)
            rw [← mul_assoc]
            have : (1101 / 1100 : ℝ) * (20000 / 19999 : ℝ) ≤ 1002 / 1000 := by norm_num
            exact mul_le_mul_of_nonneg_right this
              (div_nonneg (by positivity) (le_of_lt hLdq_pos))
  -- `m = 2 * (r + 1)` (`r < 2 * K - 1`) universal `K_univ ≤ 220 / 1000` bound
  let S_ratio : ℝ := 6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))
  have hS_pos : 0 < S_ratio := by dsimp [S_ratio]; positivity
  have hr_up_bound : ∀ r : ℕ, r < 2 * K - 1 →
      (r = 0 → rosserErrAtDepth 2 true 6 D_q 1 L ≤ (134 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L) ∧
      (r = 1 → rosserErrAtDepth 4 true 6 D_q 1 L ≤ (44 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L) ∧
      (r = 2 → rosserErrAtDepth 6 true 6 D_q 1 L ≤ (17 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L) ∧
      (r = 3 → rosserErrAtDepth 8 true 6 D_q 1 L ≤ (7 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L) ∧
      (4 ≤ r →
        rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L ≤
          ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (5 : ℕ) *
            S_ratio * rosserPrimeDensity L) *
            (3 / 2 : ℝ) ^ (r - 4) *
              ((((9 / 40 : ℝ) * ((10 + 2 * (r - 4) : ℕ) : ℝ)) ^ (10 + 2 * (r - 4))) /
                (((10 + 2 * (r - 4)).factorial : ℝ)))) := by
    intro r hr_lt
    rw [hmm_eq (2 * (r + 1)) (by omega)]
    have hb := (hbin_even_Dq (r + 1) L' hpw_L' hge3_L' 1 (D_q : ℝ) le_rfl
      (by exact_mod_cast hDq1) (by rw [Nat.cast_one, one_mul])).2
    push_cast at hb
    have h6_rew : (((6 : ℝ) - 2) / (6 : ℝ)) = 2 / 3 := by norm_num
    simp only [h6_rew] at hb
    let P_r : ℝ := ((D_q : ℝ) ^ ((2 / 3 : ℝ) ^ (r + 1))) ^ (1 / (6 : ℝ))
    let u_r : ℕ := Nat.floor P_r
    change rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L' ≤
      rosserPrimeDensity (L'.filter (fun p => decide (p ≤ u_r))) *
        ((((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r + 1)) /
          ((2 * (r + 1)).factorial : ℝ)) at hb
    have hPr_pos : 0 < P_r :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _
    have hlogPr_Dq : Real.log P_r = (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (r + 1) * Real.log (D_q : ℝ) := by
      dsimp [P_r]
      rw [Real.log_rpow (Real.rpow_pos_of_pos (by positivity) _), Real.log_rpow (by positivity)]
      ring
    have hlogZq_eq : Real.log Z_q = (1 / 6 : ℝ) * Real.log (D_q : ℝ) := by
      dsimp [Z_q]; rw [Real.log_rpow (by positivity)]
    have hlogPr_lo :
        (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (r + 1) * (L_eff - Real.log (q : ℝ)) ≤ Real.log P_r := by
      rw [hlogPr_Dq]
      exact mul_le_mul_of_nonneg_left hlogDq_lo (by positivity)
    have h23_ge : (4 / 9 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ (r + 1) := by
      have h1 : (2 / 3 : ℝ) ^ (2 * K) ≤ (2 / 3 : ℝ) ^ (r + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (2 / 3 : ℝ) ^ (2 * K) = (4 / 9 : ℝ) ^ K := by rw [pow_mul]; norm_num
      linarith only [h1, h2]
    have hlogPr_10k : 10000 ≤ Real.log P_r := by
      have h1 : (29 / 180 : ℝ) * ((2 / 3 : ℝ) ^ (r + 1) * Real.log (z : ℝ)) ≤ Real.log P_r := by
        have hm := mul_le_mul_of_nonneg_left hLdq_ge_z
          (by positivity : (0 : ℝ) ≤ (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (r + 1))
        linarith only [hm, hlogPr_lo]
      have h2 : 100000 ≤ (2 / 3 : ℝ) ^ (r + 1) * Real.log (z : ℝ) :=
        le_trans hRegA_K (mul_le_mul_of_nonneg_right h23_ge (le_of_lt hlogz_pos))
      linarith only [h1, h2]
    have hPr_gt1 : 1 < P_r := by
      have h := Real.add_one_le_exp (Real.log P_r)
      rw [Real.exp_log hPr_pos] at h; linarith only [h, hlogPr_10k]
    rcases hfloor_log_props hPr_gt1 hlogPr_10k with ⟨hur5, h101_ur, h16_ur, hexp_ur⟩
    change 5 ≤ u_r at hur5
    -- Note `P_r ≤ Z_q` since `(2 / 3)^(r + 1) ≤ 1` and `D_q ≥ 1`
    have hPr_le_Zq : P_r ≤ Z_q := by
      dsimp [P_r, Z_q]
      apply Real.rpow_le_rpow (by positivity)
      · calc (D_q : ℝ) ^ ((2 / 3 : ℝ) ^ (r + 1))
            ≤ (D_q : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hDq1)
                (pow_le_one₀ (by norm_num) (by norm_num))
          _ = (D_q : ℝ) := Real.rpow_one _
      · norm_num
    have hur_le_Zq : (u_r : ℝ) ≤ Z_q := le_trans (Nat.floor_le (le_of_lt hPr_pos)) hPr_le_Zq
    -- Also `L'.filter (· ≤ u_r) = L.filter (· ≤ u_r)` because `p ≤ u_r ≤ Z_q ⟹ p^6 ≤ D_q`!
    have hL'_filt_eq :
        L'.filter (fun p => decide (p ≤ u_r)) = L.filter (fun p => decide (p ≤ u_r)) := by
      dsimp [L']
      rw [List.filter_filter]
      congr 1; ext p
      by_cases hpu : p ≤ u_r
      · have hp_Zq : (p : ℝ) ≤ Z_q := le_trans (by exact_mod_cast hpu) hur_le_Zq
        have h6 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_Zq 6
        have hZq6 : Z_q ^ (6 : ℕ) = (D_q : ℝ) := by
          dsimp [Z_q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D_q),
            show (1 / (6 : ℝ)) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        rw [hZq6] at h6
        have hp6 : p ^ 6 ≤ D_q := by exact_mod_cast h6
        simp [hpu, hp6]
      · simp [hpu]
    have hSV_nn' : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * S_ratio * rosserPrimeDensity L := fun c hc =>
      mul_nonneg (mul_nonneg hc (le_of_lt hS_pos)) (le_of_lt hVL_pos)
    by_cases hur_ge_z : z ≤ u_r
    · have hemp_gt : L'.filter (fun p => decide (u_r < p)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          have hpz : p ≤ z := by exact_mod_cast hle_z_L p (hsub_L' p hp)
          simp; omega
      have herr0 : rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L' = 0 := by
        rw [hemp_gt] at hb
        simp only [List.map_nil, List.sum_nil, zero_pow (by omega : 2 * (r + 1) ≠ 0),
          zero_div, mul_zero] at hb
        exact le_antisymm hb (herr_nn (2 * (r + 1)) true D_q L' 1 hge3_L')
      refine ⟨fun hr0 => by subst hr0; rw [hmm_eq 2 (by omega), herr0]; exact hSV_nn' _ (by norm_num),
        fun hr1 => by subst hr1; rw [hmm_eq 4 (by omega), herr0]; exact hSV_nn' _ (by norm_num),
        fun hr2 => by subst hr2; rw [hmm_eq 6 (by omega), herr0]; exact hSV_nn' _ (by norm_num),
        fun hr3 => by subst hr3; rw [hmm_eq 8 (by omega), herr0]; exact hSV_nn' _ (by norm_num),
        fun _ => by
          rw [herr0]
          exact mul_nonneg
            (mul_nonneg (hSV_nn' _ (by norm_num)) (by positivity)) (by positivity)⟩
    · have hur_le_z : u_r ≤ z := le_of_lt (not_le.mp hur_ge_z)
      have hlog_ur_pos : 0 < Real.log (u_r : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < u_r))
      have hrat_Zq_ur :
          Real.log Z_q / Real.log (u_r : ℝ) ≤ (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) := by
        rw [div_le_iff₀ hlog_ur_pos]
        have h1 : (100 / 101 : ℝ) * ((2 / 3 : ℝ) ^ (r + 1) * Real.log Z_q) ≤ Real.log (u_r : ℝ) := by
          have heq : (2 / 3 : ℝ) ^ (r + 1) * Real.log Z_q = Real.log P_r := by
            rw [hlogPr_Dq, hlogZq_eq]; ring
          rwa [heq]
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1))
        have hc :
            ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) *
              ((100 / 101 : ℝ) * ((2 / 3 : ℝ) ^ (r + 1) * Real.log Z_q)) =
            Real.log Z_q := by
          have hp : (3 / 2 : ℝ) ^ (r + 1) * (2 / 3 : ℝ) ^ (r + 1) = 1 := by rw [← mul_pow]; norm_num
          calc ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) *
                ((100 / 101 : ℝ) * ((2 / 3 : ℝ) ^ (r + 1) * Real.log Z_q))
              = ((3 / 2 : ℝ) ^ (r + 1) * (2 / 3 : ℝ) ^ (r + 1)) * Real.log Z_q := by ring
            _ = Real.log Z_q := by rw [hp, one_mul]
        rw [hc] at hm
        linarith only [hm]
      have hrat_z_ur :
          Real.log (z : ℝ) / Real.log (u_r : ℝ) ≤
            (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio := by
        rw [div_le_iff₀ hlog_ur_pos]
        have h1 : (100 / 101 : ℝ) * ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (r + 1) * (L_eff - Real.log (q : ℝ))) ≤
            Real.log (u_r : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlogPr_lo (by norm_num)) h101_ur
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio)
        have hc :
            ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio) *
              ((100 / 101 : ℝ) * ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (r + 1) * (L_eff - Real.log (q : ℝ)))) =
            Real.log (z : ℝ) := by
          dsimp [S_ratio]
          rw [div_pow (3 : ℝ) (2 : ℝ) (r + 1), div_pow (2 : ℝ) (3 : ℝ) (r + 1)]
          have hne : L_eff - Real.log (q : ℝ) ≠ 0 := ne_of_gt hLdq_pos
          have h2ne : ((2 : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
          have h3ne : ((3 : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp
        rw [hc] at hm
        linarith only [hm]
      have hV_ur :
          rosserPrimeDensity (L'.filter (fun p => decide (p ≤ u_r))) ≤
            (1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio) *
              rosserPrimeDensity L := by
        rw [hL'_filt_eq]
        exact le_trans (hV_ratio u_r hur5 hur_le_z)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_ur hrat_z_ur (by positivity) (by norm_num)) (le_of_lt hVL_pos))
      have hH_ur :
          (((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ≤
            Real.log ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) + 1 / 500 := by
        have hlogZq_pos : 0 < Real.log Z_q :=
          lt_of_lt_of_le (by linarith only [hlogPr_10k] : 0 < Real.log P_r)
            (Real.log_le_log hPr_pos hPr_le_Zq)
        calc (((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum)
            ≤ Real.log (Real.log Z_q / Real.log (u_r : ℝ)) + 16 / Real.log (u_r : ℝ) :=
              hH_sub_le L' u_r Z_q hnd_L' hsub_L' hur5 hur_le_Zq hle_Zq
          _ ≤ Real.log ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) + 1 / 500 :=
              add_le_add (Real.log_le_log (div_pos hlogZq_pos hlog_ur_pos) hrat_Zq_ur) h16_ur
      have hH_nn :
          0 ≤ (((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) := by
        apply List.sum_nonneg; intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3_L' p (List.mem_of_mem_filter hp)
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp3]
        positivity
      have hcomb : ∀ {H_max C_out : ℝ},
          Real.log ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) + 1 / 500 ≤ H_max →
          (1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) *
            (H_max ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ)) ≤ C_out →
          rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L' ≤
            C_out * S_ratio * rosserPrimeDensity L := by
        intro H_max C_out hHm hCo
        have hdiv_le :
            (((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r + 1)) /
              ((2 * (r + 1)).factorial : ℝ) ≤
            H_max ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hH_nn (le_trans hH_ur hHm) (2 * (r + 1)))
            (Nat.cast_nonneg _)
        have h1 := mul_le_mul hV_ur hdiv_le (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (le_of_lt hS_pos))) (le_of_lt hVL_pos))
        have h2 := le_trans hb h1
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCo (le_of_lt hS_pos)) (le_of_lt hVL_pos)
        have halg :
            ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio) *
                rosserPrimeDensity L) * (H_max ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ)) =
              ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) *
                (H_max ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ))) *
                S_ratio * rosserPrimeDensity L := by
          ring
        rw [halg] at h2
        exact le_trans h2 h3
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hr0; subst hr0; rw [hmm_eq 2 (by omega)]
        apply hcomb (H_max := 419 / 1000)
        · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (3 / 2) ^ (0 + 1))
            0 51 19 (by norm_num)
          push_cast at hc; linarith only [hc]
        · norm_num [Nat.factorial]
      · intro hr1; subst hr1; rw [hmm_eq 4 (by omega)]
        apply hcomb (H_max := 825 / 1000)
        · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (3 / 2) ^ (1 + 1))
            1 14 20 (by norm_num)
          push_cast at hc; linarith only [hc]
        · norm_num [Nat.factorial]
      · intro hr2; subst hr2; rw [hmm_eq 6 (by omega)]
        apply hcomb (H_max := 1232 / 1000)
        · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (3 / 2) ^ (2 + 1))
            1 66 21 (by norm_num)
          push_cast at hc; linarith only [hc]
        · norm_num [Nat.factorial]
      · intro hr3; subst hr3; rw [hmm_eq 8 (by omega)]
        apply hcomb (H_max := 1638 / 1000)
        · have hc := log_le_2_128_1024 (by norm_num : (0 : ℝ) < (101 / 100) * (3 / 2) ^ (3 + 1))
            2 29 21 (by norm_num)
          push_cast at hc; linarith only [hc]
        · norm_num [Nat.factorial]
      · intro hr4
        have hH_940 :
            Real.log ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1)) + 1 / 500 ≤
              (9 / 40 : ℝ) * ((2 * (r + 1) : ℕ) : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have hl101 : Real.log (101 / 100 : ℝ) ≤ 1 / 100 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
            linarith only [h]
          have hl2 := mul_le_mul_of_nonneg_left hlog32_cert (Nat.cast_nonneg (r + 1))
          have hr4_r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
          push_cast at hl2 ⊢
          linarith only [hl101, hl2, hr4_r]
        have hidx : 2 * (r + 1) = 10 + 2 * (r - 4) := by omega
        have hpow_r : (3 / 2 : ℝ) ^ (r + 1) = (3 / 2 : ℝ) ^ (5 : ℕ) * (3 / 2 : ℝ) ^ (r - 4) := by
          rw [← pow_add, show 5 + (r - 4) = r + 1 by omega]
        have hdiv_le :
            (((L'.filter (fun p => decide (u_r < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) ^ (2 * (r + 1)) /
              ((2 * (r + 1)).factorial : ℝ) ≤
            ((9 / 40 : ℝ) * ((2 * (r + 1) : ℕ) : ℝ)) ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hH_nn (le_trans hH_ur hH_940) (2 * (r + 1)))
            (Nat.cast_nonneg _)
        have h1 := mul_le_mul hV_ur hdiv_le (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (le_of_lt hS_pos))) (le_of_lt hVL_pos))
        calc rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L'
            ≤ ((1002 / 1000 : ℝ) * ((101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (r + 1) * S_ratio) *
                rosserPrimeDensity L) *
                  (((9 / 40 : ℝ) * ((2 * (r + 1) : ℕ) : ℝ)) ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ)) :=
              le_trans hb h1
          _ = ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (5 : ℕ) *
                S_ratio * rosserPrimeDensity L) *
                (3 / 2 : ℝ) ^ (r - 4) *
                  ((((9 / 40 : ℝ) * ((10 + 2 * (r - 4) : ℕ) : ℝ)) ^ (10 + 2 * (r - 4))) /
                    (((10 + 2 * (r - 4)).factorial : ℝ))) := by
              rw [hpow_r, hidx]; ring
  -- Sum `r ∈ range (2 * K - 1)` into `≤ (221 / 1000) * S_ratio * V(L)`
  have hpref_up_bound :
      (∑ r ∈ Finset.range (2 * K - 1), rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L) ≤
        (221 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
    let f_up : ℕ → ℝ := fun r => rosserErrAtDepth (2 * (r + 1)) true 6 D_q 1 L
    let N_up : ℕ := 2 * K - 1
    have hf_ext :
        (∑ r ∈ Finset.range N_up, f_up r) ≤
          (∑ r ∈ Finset.range 4, if r < N_up then f_up r else 0) +
            (∑ j ∈ Finset.range (N_up - 4), f_up (4 + j)) := by
      by_cases h4 : 4 ≤ N_up
      · rw [← Finset.sum_range_add_sum_Ico _ h4]
        have h1 : (∑ r ∈ Finset.range 4, f_up r) =
            ∑ r ∈ Finset.range 4, if r < N_up then f_up r else 0 :=
          Finset.sum_congr rfl fun r hr =>
            (if_pos (lt_of_lt_of_le (Finset.mem_range.mp hr) h4)).symm
        have h2 : (∑ r ∈ Finset.Ico 4 N_up, f_up r) =
            ∑ j ∈ Finset.range (N_up - 4), f_up (4 + j) := by
          simpa [add_comm] using (Finset.sum_Ico_eq_sum_range f_up 4 N_up)
        rw [h1, h2]
      · have hsub0 : N_up - 4 = 0 := by omega
        rw [hsub0, Finset.range_zero, Finset.sum_empty, add_zero]
        conv_rhs => rw [← Finset.sum_filter]
        have hfilt_eq : (Finset.range 4).filter (fun r => r < N_up) = Finset.range N_up := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt_eq]
    have hSV_nn : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * S_ratio * rosserPrimeDensity L := fun c hc =>
      mul_nonneg (mul_nonneg hc (le_of_lt hS_pos)) (le_of_lt hVL_pos)
    have hfirst4 :
        (∑ r ∈ Finset.range 4, if r < N_up then f_up r else 0) ≤
          (202 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h0 : (if 0 < N_up then f_up 0 else 0) ≤ (134 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
        split_ifs with h
        · exact (hr_up_bound 0 h).1 rfl
        · exact hSV_nn _ (by norm_num)
      have h1 : (if 1 < N_up then f_up 1 else 0) ≤ (44 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
        split_ifs with h
        · exact (hr_up_bound 1 h).2.1 rfl
        · exact hSV_nn _ (by norm_num)
      have h2 : (if 2 < N_up then f_up 2 else 0) ≤ (17 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
        split_ifs with h
        · exact (hr_up_bound 2 h).2.2.1 rfl
        · exact hSV_nn _ (by norm_num)
      have h3 : (if 3 < N_up then f_up 3 else 0) ≤ (7 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
        split_ifs with h
        · exact (hr_up_bound 3 h).2.2.2.1 rfl
        · exact hSV_nn _ (by norm_num)
      linarith only [h0, h1, h2, h3]
    have hgeom_up :
        (∑ j ∈ Finset.range (N_up - 4), f_up (4 + j)) ≤
          (19 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
      let C₀_up : ℝ :=
        (1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (5 : ℕ) *
          S_ratio * rosserPrimeDensity L
      have hg := hgeomTail 10 (N_up - 4) C₀_up (fun j => f_up (4 + j)) (by omega)
        (by dsimp [C₀_up]; exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hS_pos)) (le_of_lt hVL_pos))
        (fun j hj => by
          have hlt : 4 + j < N_up := by omega
          have hb4 := (hr_up_bound (4 + j) hlt).2.2.2.2 (by omega)
          have hsub4 : 4 + j - 4 = j := by omega
          dsimp [f_up, C₀_up] at hb4 ⊢
          rwa [hsub4] at hb4)
      have hnum :
          (8 / 3 : ℝ) *
            ((1002 / 1000 : ℝ) * (101 / 100 : ℝ) * (3 / 2 : ℝ) ^ (5 : ℕ)) *
              ((((9 / 40 : ℝ) * (10 : ℝ)) ^ (10 : ℕ)) / ((10 : ℕ).factorial : ℝ)) ≤
            19 / 1000 := by
        norm_num [Nat.factorial]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnum (le_of_lt hS_pos)) (le_of_lt hVL_pos)
      dsimp [C₀_up] at hg
      linarith only [hg, hm]
    dsimp [f_up, N_up] at hf_ext hfirst4 hgeom_up
    linarith only [hf_ext, hfirst4, hgeom_up]
  -- Combine `m = 0` (`hm0_eq` + `hm0_bound`), `m ∈ [2, 4*K)` (`hpref_up_bound`), and `htail_up_B`
  -- Note `S_ratio ≥ 6 * (3/50 L_X - 1) / (498/1000 L_X) ≥ 1 / 2`, so `(1 / 2000) ≤ (1 / 1000) * S_ratio`!
  have hS_ge_half : (1 / 2 : ℝ) ≤ S_ratio := by
    dsimp [S_ratio]
    rw [le_div_iff₀ hLdq_pos]
    dsimp [L_eff]
    linarith only [hlogz_lo, hlogq_pos, hLX_lo]
  have htail_S : (1 / 2000 : ℝ) * rosserPrimeDensity L ≤ (1 / 1000 : ℝ) * S_ratio * rosserPrimeDensity L := by
    have h1 : (1 / 2000 : ℝ) ≤ (1 / 1000 : ℝ) * S_ratio := by linarith only [hS_ge_half]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hVL_pos)
  dsimp [S_ratio] at hpref_up_bound htail_S
  linarith only [hm0_eq, hm0_bound, hpref_up_bound, htail_up_B, htail_S]

/-- Richert's capped piecewise linear prime weight for squarefree `P_3` switching at distribution level
`θ = 1 / 2`: `w(q) = max(0, min(1 / 2, (33 / 25) * (11 / 25 - ln q / ln X)))`. -/
def richertCappedP3Weight (X q : ℕ) : ℝ :=
  max 0 (min (1 / 2 : ℝ) ((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / Real.log (X : ℝ))))

/-- **Richert Capped `P_3` Combinatorial Cover (`primeOmega n ≥ 4 ⟹ ∑ w(q) ≥ 1`)**:
For `X ≥ 100` (`10000 ≤ ln X`), `z, y : ℕ` with `(598 / 10000) ln X ≤ ln z` and `y = ⌊X^(11 / 25)⌋`,
every `z`-rough squarefree integer `n ≥ 2` with `ln n ≤ (1001 / 1000) ln X` and `4 ≤ primeOmega n`
satisfies `1 ≤ ∑_{q ∈ (Ioc z y).filter Prime, q ∣ n} richertCappedP3Weight X q`. -/
private lemma richertCappedP3Weight_combinatorial_cover
    {X z y n : ℕ}
    (hX100 : 100 ≤ X)
    (hLX_lo : 10000 ≤ Real.log (X : ℝ))
    (hlogz_lo : (598 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hy_eq : y = Nat.floor ((X : ℝ) ^ (11 / 25 : ℝ)))
    (hn2 : 2 ≤ n) (hsf : Squarefree n)
    (hrough : z < n.minFac)
    (hlogn_hi : Real.log (n : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (X : ℝ))
    (homega4 : 4 ≤ primeOmega n) :
    (∀ q : ℕ, 0 ≤ richertCappedP3Weight X q ∧ richertCappedP3Weight X q ≤ 1 / 2) ∧
    (1 : ℝ) ≤
      ∑ q ∈ ((Finset.Ioc z y).filter Nat.Prime).filter (fun q => q ∣ n),
        richertCappedP3Weight X q := by
  have hbounds : ∀ q : ℕ, 0 ≤ richertCappedP3Weight X q ∧ richertCappedP3Weight X q ≤ 1 / 2 := by
    intro q
    unfold richertCappedP3Weight
    exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hbounds, ?_⟩
  let L_X : ℝ := Real.log (X : ℝ)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_lo]
  have hz1 : 1 ≤ z := by
    by_contra h0
    have hz0 : z = 0 := by omega
    subst hz0; simp at hlogz_lo; linarith only [hlogz_lo, hLX_lo]
  -- Peel four strictly ordered prime factors `z < q₁ < q₂ < q₃ < q₄` of `n` as free variables
  have hpeel : ∀ {m : ℕ}, 2 ≤ m → Squarefree m → 2 ≤ primeOmega m →
      ∃ p k : ℕ, Nat.Prime p ∧ p = m.minFac ∧ p * k = m ∧
        p < k.minFac ∧ 2 ≤ k ∧ Squarefree k ∧ primeOmega k = primeOmega m - 1 := by
    intro m hm2 hsf_m hom2
    let p := m.minFac
    let k := m / p
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpk : p * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) hp.pos
    have hk_ne1 : k ≠ 1 := by
      intro h1; rw [h1, mul_one] at hpk
      rw [← hpk, primeOmega_prime hp] at hom2; omega
    have hk2 : 2 ≤ k := by omega
    have hsf_k : Squarefree k := hsf_m.squarefree_of_dvd ⟨p, by rw [mul_comm, hpk]⟩
    have hom_eq : primeOmega m = 1 + primeOmega k := by
      rw [← hpk, primeOmega_mul hp.ne_zero (by omega), primeOmega_prime hp]
    have hkp : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
    have hp_le : p ≤ k.minFac :=
      Nat.minFac_le_of_dvd hkp.two_le (dvd_trans (Nat.minFac_dvd k) ⟨p, by rw [mul_comm, hpk]⟩)
    have hp_ne : p ≠ k.minFac := by
      intro heq
      rcases Nat.minFac_dvd k with ⟨t, ht⟩
      rw [← heq] at ht
      have hsq : p * p ∣ m := ⟨t, by rw [← hpk, ht]; ring⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf_m p hsq))
    exact ⟨p, k, hp, rfl, hpk, lt_of_le_of_ne hp_le hp_ne, hk2, hsf_k, by omega⟩
  obtain ⟨q₁, n₁, hq₁_pr, hq₁_eq, hq₁n₁, hlt12_raw, hn₁2, hsf₁, hom₁⟩ := hpeel hn2 hsf (by omega)
  obtain ⟨q₂, n₂, hq₂_pr, hq₂_eq, hq₂n₂, hlt23_raw, hn₂2, hsf₂, hom₂⟩ := hpeel hn₁2 hsf₁ (by omega)
  obtain ⟨q₃, n₃, hq₃_pr, hq₃_eq, hq₃n₃, hlt34_raw, hn₃2, _, _⟩ := hpeel hn₂2 hsf₂ (by omega)
  obtain ⟨q₄, hq₄_eq⟩ : ∃ q₄ : ℕ, q₄ = n₃.minFac := ⟨_, rfl⟩
  have hq₄_pr : Nat.Prime q₄ := hq₄_eq ▸ Nat.minFac_prime (by omega)
  have hz_lt₁ : z < q₁ := hq₁_eq ▸ hrough
  have hlt12 : q₁ < q₂ := hq₂_eq ▸ hlt12_raw
  have hlt23 : q₂ < q₃ := hq₃_eq ▸ hlt23_raw
  have hlt34 : q₃ < q₄ := hq₄_eq ▸ hlt34_raw
  have hdvd_prod : q₁ * q₂ * q₃ * q₄ ∣ n := by
    have h4 : q₄ ∣ n₃ := hq₄_eq ▸ Nat.minFac_dvd n₃
    rcases h4 with ⟨t, ht⟩
    exact ⟨t, by rw [← hq₁n₁, ← hq₂n₂, ← hq₃n₃, ht]; ring⟩
  have hdvd₁ : q₁ ∣ n := dvd_trans ⟨q₂ * q₃ * q₄, by ring⟩ hdvd_prod
  have hdvd₂ : q₂ ∣ n := dvd_trans ⟨q₁ * q₃ * q₄, by ring⟩ hdvd_prod
  have hdvd₃ : q₃ ∣ n := dvd_trans ⟨q₁ * q₂ * q₄, by ring⟩ hdvd_prod
  have hdvd₄ : q₄ ∣ n := dvd_trans ⟨q₁ * q₂ * q₃, by ring⟩ hdvd_prod
  -- Any prime `q > y` has `richertCappedP3Weight X q = 0` because `q ≥ y + 1 > X^(11 / 25)`!
  have hw_zero_of_gt_y : ∀ q : ℕ, y < q → richertCappedP3Weight X q = 0 := by
    intro q hqy
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt_rpow : (X : ℝ) ^ (11 / 25 : ℝ) < (q : ℝ) := by
      have h1 : (X : ℝ) ^ (11 / 25 : ℝ) < ((y + 1 : ℕ) : ℝ) := by
        rw [hy_eq]; push_cast; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h1 (by exact_mod_cast (by omega : y + 1 ≤ q))
    have hlog_gt : (11 / 25 : ℝ) * L_X < Real.log (q : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) hgt_rpow
      rwa [Real.log_rpow hX_pos] at h1
    have hdiv_gt : (11 / 25 : ℝ) < Real.log (q : ℝ) / L_X :=
      (lt_div_iff₀ hLX_pos).mpr hlog_gt
    unfold richertCappedP3Weight
    change max 0 (min (1 / 2 : ℝ) ((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X))) = 0
    have hneg : (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) ≤ 0 := by
      linarith only [hdiv_gt]
    rw [min_eq_right (le_trans hneg (by norm_num)), max_eq_left hneg]
  -- Thus `{q₁, q₂, q₃, q₄}` contributes at most the full filtered sum over `(Ioc z y).filter Prime`
  let F4 : Finset ℕ := {q₁, q₂, q₃, q₄}
  have hsum_F4_eq :
      ∑ q ∈ F4, richertCappedP3Weight X q =
        richertCappedP3Weight X q₁ + richertCappedP3Weight X q₂ +
          richertCappedP3Weight X q₃ + richertCappedP3Weight X q₄ := by
    dsimp [F4]
    have h1 : q₁ ∉ ({q₂, q₃, q₄} : Finset ℕ) := by simp; omega
    have h2 : q₂ ∉ ({q₃, q₄} : Finset ℕ) := by simp; omega
    have h3 : q₃ ∉ ({q₄} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    ring
  have hF4_le_sum :
      ∑ q ∈ F4, richertCappedP3Weight X q ≤
        ∑ q ∈ ((Finset.Ioc z y).filter Nat.Prime).filter (fun q => q ∣ n),
          richertCappedP3Weight X q := by
    have hsplit :
        ∑ q ∈ F4, richertCappedP3Weight X q =
          ∑ q ∈ F4.filter (fun q => q ≤ y), richertCappedP3Weight X q := by
      rw [← Finset.sum_filter_add_sum_filter_not F4 (fun q => q ≤ y)]
      have hz0 : ∑ q ∈ F4.filter (fun q => ¬ q ≤ y), richertCappedP3Weight X q = 0 :=
        Finset.sum_eq_zero fun q hq => hw_zero_of_gt_y q (not_le.mp (Finset.mem_filter.mp hq).2)
      rw [hz0, add_zero]
    rw [hsplit]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => (hbounds q).1)
    rcases Finset.mem_filter.mp hq with ⟨hqF, hqy⟩
    dsimp [F4] at hqF
    rcases Finset.mem_insert.mp hqF with rfl | hqF
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz_lt₁, hqy⟩, hq₁_pr⟩, hdvd₁⟩
    · rcases Finset.mem_insert.mp hqF with rfl | hqF
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqy⟩, hq₂_pr⟩, hdvd₂⟩
      · rcases Finset.mem_insert.mp hqF with rfl | hqF
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqy⟩, hq₃_pr⟩, hdvd₃⟩
        · rcases Finset.mem_singleton.mp hqF with rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqy⟩, hq₄_pr⟩, hdvd₄⟩
  -- Normalized log coordinates `uᵢ = ln qᵢ / L_X`
  let u₁ : ℝ := Real.log (q₁ : ℝ) / L_X
  let u₂ : ℝ := Real.log (q₂ : ℝ) / L_X
  let u₃ : ℝ := Real.log (q₃ : ℝ) / L_X
  let u₄ : ℝ := Real.log (q₄ : ℝ) / L_X
  have hu₁_lo : 598 / 10000 ≤ u₁ := by
    dsimp [u₁]
    rw [le_div_iff₀ hLX_pos]
    have h1 : Real.log (z : ℝ) ≤ Real.log (q₁ : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hz1) (by exact_mod_cast (le_of_lt hz_lt₁))
    linarith only [hlogz_lo, h1]
  have hu12 : u₁ ≤ u₂ :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hq₁_pr.pos) (by exact_mod_cast (le_of_lt hlt12)))
      (le_of_lt hLX_pos)
  have hu23 : u₂ ≤ u₃ :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hq₂_pr.pos) (by exact_mod_cast (le_of_lt hlt23)))
      (le_of_lt hLX_pos)
  have hu34 : u₃ ≤ u₄ :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hq₃_pr.pos) (by exact_mod_cast (le_of_lt hlt34)))
      (le_of_lt hLX_pos)
  have husum : u₁ + u₂ + u₃ + u₄ ≤ 1001 / 1000 := by
    dsimp [u₁, u₂, u₃, u₄]
    rw [← add_div, ← add_div, ← add_div, div_le_iff₀ hLX_pos]
    have hprod_le : ((q₁ * q₂ * q₃ * q₄ : ℕ) : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd (by omega) hdvd_prod
    have hlog_prod :
        Real.log (q₁ : ℝ) + Real.log (q₂ : ℝ) + Real.log (q₃ : ℝ) + Real.log (q₄ : ℝ) ≤
          Real.log (n : ℝ) := by
      have h1 := Real.log_le_log
        (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos) hq₃_pr.pos) hq₄_pr.pos))
        hprod_le
      have hne1 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁_pr.ne_zero
      have hne2 : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂_pr.ne_zero
      have hne3 : (q₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₃_pr.ne_zero
      have hne4 : (q₄ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₄_pr.ne_zero
      push_cast at h1
      rwa [Real.log_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4,
        Real.log_mul (mul_ne_zero hne1 hne2) hne3,
        Real.log_mul hne1 hne2] at h1
    dsimp [L_X]
    linarith only [hlog_prod, hlogn_hi]
  have hw_ge_cap : ∀ (q : ℕ), Real.log (q : ℝ) / L_X ≤ 101 / 1650 →
      (1 / 2 : ℝ) ≤ richertCappedP3Weight X q := by
    intro q hu
    unfold richertCappedP3Weight
    change (1 / 2 : ℝ) ≤ max 0 (min (1 / 2 : ℝ) ((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X)))
    have h1 : (1 / 2 : ℝ) ≤ (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) := by
      linarith only [hu]
    exact le_trans (le_min le_rfl h1) (le_max_right 0 _)
  have hw_ge_lin : ∀ (q : ℕ), 101 / 1650 < Real.log (q : ℝ) / L_X →
      (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) ≤ richertCappedP3Weight X q := by
    intro q hu
    unfold richertCappedP3Weight
    change (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) ≤
      max 0 (min (1 / 2 : ℝ) ((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X)))
    have hlt : (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) ≤ 1 / 2 := by
      linarith only [hu]
    rw [min_eq_right hlt]
    exact le_max_right 0 _
  suffices h1 : (1 : ℝ) ≤
      richertCappedP3Weight X q₁ + richertCappedP3Weight X q₂ +
        richertCappedP3Weight X q₃ + richertCappedP3Weight X q₄ by
    exact le_trans h1 (hsum_F4_eq ▸ hF4_le_sum)
  have hw3_nn := (hbounds q₃).1
  have hw4_nn := (hbounds q₄).1
  by_cases hc2 : u₂ ≤ 101 / 1650
  · have hw1 := hw_ge_cap q₁ (le_trans hu12 hc2)
    have hw2 := hw_ge_cap q₂ hc2
    linarith only [hw1, hw2, hw3_nn, hw4_nn]
  · have hc2' : 101 / 1650 < u₂ := not_le.mp hc2
    have hw2 := hw_ge_lin q₂ hc2'
    have hw3 := hw_ge_lin q₃ (lt_of_lt_of_le hc2' hu23)
    by_cases hc1 : u₁ ≤ 101 / 1650
    · have hw1 := hw_ge_cap q₁ hc1
      by_cases hb4 : (11 / 25 : ℝ) ≤ u₄
      · linarith only [hw1, hw2, hw3, hw4_nn, hu₁_lo, hb4, husum]
      · have hw4 := hw_ge_lin q₄ (lt_of_lt_of_le hc2' (le_trans hu23 hu34))
        linarith only [hw1, hw2, hw3, hw4, hu₁_lo, husum]
    · have hc1' : 101 / 1650 < u₁ := not_le.mp hc1
      have hw1 := hw_ge_lin q₁ hc1'
      by_cases hb4 : (11 / 25 : ℝ) ≤ u₄
      · linarith only [hw1, hw2, hw3, hw4_nn, hb4, husum]
      · have hw4 := hw_ge_lin q₄ (lt_of_lt_of_le hc2' (le_trans hu23 hu34))
        linarith only [hw1, hw2, hw3, hw4, husum]

/-- **Unified Discrete Mertens–Abel Flat, Linear, & Partial-Fraction Summation Lemma on `Finset.Ioc a b`**:
Using `abel_decreasing_comparison_Ioc` against `mertens_first_theorem_twoSided` (`A k ≤ ln k - ln a + 11`),
for any `100 ≤ a < b`, `0 < L_X`, `L_eff = (498 / 1000) * L_X`, and `ln b ≤ (11 / 25) * L_X`:
1. Flat: `∑_{a < q ≤ b, Prime q} 1 / (q - 1) ≤ (1 + 1 / a) * (ln(ln b / ln a) + 12 / ln a)`;
2. Linear: `∑_{a < q ≤ b, Prime q} (11 / 25 - ln q / L_X) / (q - 1) ≤
   (1 + 1 / a) * ((11 / 25) ln(ln b / ln a) - (ln b - ln(a + 1)) / L_X + 12 / ln a)`;
3. Partial-fraction: `∑_{a < q ≤ b, Prime q} ((11 / 25 - ln q / L_X) / (L_eff - ln q)) / (q - 1) ≤
   (1 + 1 / a) * ((1 / L_eff) * ((11 / 25) ln(ln b / ln a) + (58 / 1000) ln((L_eff - ln b) / (L_eff - ln(a + 1)))) +
     12 / (ln a * (L_eff - ln(a + 1))))`. -/
private lemma abel_mertens_Ioc_flat_linear_and_pf
    {a b : ℕ} {L_X : ℝ}
    (ha100 : 100 ≤ a) (hab : a < b) (hLX_pos : 0 < L_X)
    (hlogb_hi : Real.log (b : ℝ) ≤ (11 / 25 : ℝ) * L_X) :
    let L_eff : ℝ := (498 / 1000 : ℝ) * L_X
    (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) ≤
      (1 + 1 / (a : ℝ)) *
        (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 12 / Real.log (a : ℝ)) ∧
    (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1))) ≤
      (1 + 1 / (a : ℝ)) *
        ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
          (Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) / L_X + 12 / Real.log (a : ℝ)) ∧
    (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) ≤
      (1 + 1 / (a : ℝ)) *
        ((1 / L_eff) *
          ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
            (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (b : ℝ)) / (L_eff - Real.log ((a + 1 : ℕ) : ℝ)))) +
          12 / (Real.log (a : ℝ) * (L_eff - Real.log ((a + 1 : ℕ) : ℝ)))) := by
  intro L_eff
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hloga1_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga_le_a1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_le_log ha_pos (by exact_mod_cast Nat.le_succ a)
  have hLeff_b_pos : 0 < L_eff - Real.log (b : ℝ) := by
    dsimp [L_eff]; linarith only [hlogb_hi, hLX_pos]
  have hLeff_a1_pos : 0 < L_eff - Real.log ((a + 1 : ℕ) : ℝ) := by
    have ha1_le_b : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : a + 1 ≤ b))
    linarith only [hLeff_b_pos, ha1_le_b]
  -- Cumulative Mertens function `A` and linear-log majorant `B`
  let A : ℕ → ℝ := fun k =>
    ∑ q ∈ (Finset.Ioc a k).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)
  let B : ℕ → ℝ := fun k =>
    if k ≤ a then 0 else Real.log (k : ℝ) - Real.log (a : ℝ) + 11
  have hAa : A a = 0 := by
    dsimp [A]; rw [Finset.Ioc_eq_empty (by omega)]; simp
  have hBa : B a = 0 := by dsimp [B]; rw [if_pos le_rfl]
  have hAB : ∀ k ∈ Finset.Ioc a b, A k ≤ B k := by
    intro k hk
    have hak : a < k := (Finset.mem_Ioc.mp hk).1
    dsimp [A, B]
    rw [if_neg (not_le.mpr hak)]
    have hsplit_M :
        ((Finset.Icc 2 a).filter Nat.Prime) ∪ ((Finset.Ioc a k).filter Nat.Prime) =
          (Finset.Icc 2 k).filter Nat.Prime := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ a then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
    have hdisj_M :
        Disjoint ((Finset.Icc 2 a).filter Nat.Prime) ((Finset.Ioc a k).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqa := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hqa' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hsum_u := Finset.sum_union hdisj_M (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ))
    rw [hsplit_M] at hsum_u
    have hMa := (mertens_first_theorem_twoSided (N := a) (by omega)).1
    have hMk := (mertens_first_theorem_twoSided (N := k) (by omega)).2
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [Real.log_two_lt_d9]
    linarith only [hsum_u, hMa, hMk, hlog4]
  -- Generic reduction for any non-negative non-increasing `H : ℕ → ℝ` on `Ioc a b`
  have hgeneric_abel : ∀ (H : ℕ → ℝ),
      (∀ k ∈ Finset.Ioc a b, 0 ≤ H k) →
      (∀ k, a + 1 ≤ k → k < b → H (k + 1) / Real.log ((k + 1 : ℕ) : ℝ) ≤ H k / Real.log (k : ℝ)) →
      (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, H q * ((1 : ℝ) / ((q : ℝ) - 1))) ≤
        (1 + 1 / (a : ℝ)) *
          (H (a + 1) * (12 / Real.log (a : ℝ)) +
            ∑ k ∈ Finset.Icc (a + 2) b,
              (H k / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) := by
    intro H hH_nn hG_anti
    let G : ℕ → ℝ := fun k => H k / Real.log (k : ℝ)
    have h1_q : ∀ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        H q * ((1 : ℝ) / ((q : ℝ) - 1)) ≤
          (1 + 1 / (a : ℝ)) * (G q * (Real.log (q : ℝ) / (q : ℝ))) := by
      intro q hq
      have hqa : a < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
        linarith only [this]
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hinv_le : (1 : ℝ) / ((q : ℝ) - 1) ≤ (1 + 1 / (a : ℝ)) * (1 / (q : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hqm1_pos hq_pos, one_add_div (ne_of_gt ha_pos),
          div_mul_eq_mul_div, le_div_iff₀ ha_pos]
        have haq : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ q)
        nlinarith only [haq]
      have hHq_nn : 0 ≤ H q := hH_nn q (Finset.mem_filter.mp hq).1
      calc H q * ((1 : ℝ) / ((q : ℝ) - 1))
          ≤ H q * ((1 + 1 / (a : ℝ)) * (1 / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_le hHq_nn
        _ = (1 + 1 / (a : ℝ)) * (G q * (Real.log (q : ℝ) / (q : ℝ))) := by
            dsimp [G]
            have : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlogq_pos
            field_simp
    have hAdiff :
        (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, G q * (Real.log (q : ℝ) / (q : ℝ))) =
          ∑ k ∈ Finset.Ioc a b, G k * (A k - A (k - 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hak : a + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
      have hioc : Finset.Ioc a k = insert k (Finset.Ioc a (k - 1)) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Ioc a (k - 1) := by simp only [Finset.mem_Ioc]; omega
      have hdk : A k - A (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
        dsimp [A]
        rw [hioc, Finset.filter_insert]
        by_cases hpr : Nat.Prime k
        · rw [if_pos hpr, if_pos hpr,
            Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1),
            add_sub_cancel_right]
        · rw [if_neg hpr, if_neg hpr, sub_self]
      rw [hdk]; split_ifs <;> ring
    have hGb_nn : 0 ≤ G b :=
      div_nonneg (hH_nn b (Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩)) (le_of_lt hlogb_pos)
    have habel := abel_decreasing_comparison_Ioc hab G A B hGb_nn hG_anti hAa hBa hAB
    have hsplit_ioc : Finset.Ioc a b = insert (a + 1) (Finset.Icc (a + 2) b) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
    have ha1_not : (a + 1) ∉ Finset.Icc (a + 2) b := by simp only [Finset.mem_Icc]; omega
    have hBa1 : G (a + 1) * (B (a + 1) - B a) ≤ H (a + 1) * (12 / Real.log (a : ℝ)) := by
      rw [hBa, sub_zero]
      dsimp [G, B]
      rw [if_neg (by omega)]
      have hdiff1 : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ 1 := by
        have hle2 : ((a + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
          push_cast; linarith only [ha_pos, show (100 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha100]
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle2
        rw [Real.log_mul (by norm_num) (ne_of_gt ha_pos)] at h1
        linarith only [h1, Real.log_two_lt_d9]
      have hHa1_nn : 0 ≤ H (a + 1) := hH_nn (a + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      calc (H (a + 1) / Real.log ((a + 1 : ℕ) : ℝ)) *
              (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) + 11)
          ≤ (H (a + 1) / Real.log (a : ℝ)) * 12 :=
            mul_le_mul
              (div_le_div_of_nonneg_left hHa1_nn hloga_pos hloga_le_a1)
              (by linarith only [hdiff1]) (by linarith only [hloga_le_a1])
              (div_nonneg hHa1_nn (le_of_lt hloga_pos))
        _ = H (a + 1) * (12 / Real.log (a : ℝ)) := by ring
    have hBtail : ∀ k ∈ Finset.Icc (a + 2) b,
        B k - B (k - 1) = Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
      intro k hk
      have hlo := (Finset.mem_Icc.mp hk).1
      dsimp [B]
      rw [if_neg (by omega), if_neg (by omega)]
      ring
    calc (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, H q * ((1 : ℝ) / ((q : ℝ) - 1)))
        ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            (1 + 1 / (a : ℝ)) * (G q * (Real.log (q : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum h1_q
      _ = (1 + 1 / (a : ℝ)) * ∑ k ∈ Finset.Ioc a b, G k * (A k - A (k - 1)) := by
          rw [← Finset.mul_sum, hAdiff]
      _ ≤ (1 + 1 / (a : ℝ)) * ∑ k ∈ Finset.Ioc a b, G k * (B k - B (k - 1)) :=
          mul_le_mul_of_nonneg_left habel (by positivity)
      _ ≤ (1 + 1 / (a : ℝ)) *
            (H (a + 1) * (12 / Real.log (a : ℝ)) +
              ∑ k ∈ Finset.Icc (a + 2) b,
                G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsplit_ioc, Finset.sum_insert ha1_not,
            Finset.sum_congr rfl fun k hk => by rw [hBtail k hk]]
          rw [Nat.add_sub_cancel]
          linarith only [hBa1]
  -- Telescoping helper on `Finset.Icc (a + 2) b`
  have htele_Icc : ∀ (f : ℕ → ℝ),
      (∑ k ∈ Finset.Icc (a + 2) b, (f k - f (k - 1))) =
        if a + 2 ≤ b then f b - f (a + 1) else 0 := by
    intro f
    by_cases hle : a + 2 ≤ b
    · rw [if_pos hle]
      have hrec : ∀ N : ℕ,
          (∑ k ∈ Finset.Icc (a + 2) (a + 2 + N), (f k - f (k - 1))) =
            f (a + 2 + N) - f (a + 1) := by
        intro N; induction N with
        | zero =>
            simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton,
              show a + 2 - 1 = a + 1 by omega]
        | succ N ih =>
            have hicc : Finset.Icc (a + 2) (a + 2 + (N + 1)) =
                insert (a + 2 + (N + 1)) (Finset.Icc (a + 2) (a + 2 + N)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : (a + 2 + (N + 1)) ∉ Finset.Icc (a + 2) (a + 2 + N) := by
              simp only [Finset.mem_Icc]; omega
            rw [hicc, Finset.sum_insert hnot, ih, show a + 2 + (N + 1) - 1 = a + 2 + N by omega]
            ring
      have hN := hrec (b - (a + 2))
      rwa [show a + 2 + (b - (a + 2)) = b by omega] at hN
    · rw [if_neg hle, Finset.Icc_eq_empty hle, Finset.sum_empty]
  have hlog_step : ∀ k ∈ Finset.Icc (a + 2) b,
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) ≤
        Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    have hlo := (Finset.mem_Icc.mp hk).1
    have hu_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k - 1))
    have hv_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    rw [Real.log_div (ne_of_gt hu_pos) (ne_of_gt hv_pos)] at hle
    have h1 : (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) =
        1 - Real.log ((k - 1 : ℕ) : ℝ) / Real.log (k : ℝ) := by
      have : Real.log (k : ℝ) ≠ 0 := ne_of_gt hv_pos
      field_simp
    linarith only [hle, h1]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Flat weight `H k = 1`
    have hg := hgeneric_abel (fun _ => 1) (fun _ _ => zero_le_one) (fun k hlo _ => by
      have hk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hm : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
      exact one_div_le_one_div_of_le hk_pos hm)
    simp only [one_mul] at hg
    refine le_trans hg (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsum_le :
        (∑ k ∈ Finset.Icc (a + 2) b,
          ((1 : ℝ) / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
          Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
      calc (∑ k ∈ Finset.Icc (a + 2) b,
              ((1 : ℝ) / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
          ≤ ∑ k ∈ Finset.Icc (a + 2) b,
              (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [one_div_mul_eq_div]; exact hlog_step k hk
        _ = if a + 2 ≤ b then Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) else 0 :=
            htele_Icc (fun m => Real.log (Real.log (m : ℝ)))
        _ ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
            split_ifs with h2
            · rw [← Real.log_div (ne_of_gt hlogb_pos) (ne_of_gt hloga1_pos)]
              exact Real.log_le_log (div_pos hlogb_pos hloga1_pos)
                (div_le_div_of_nonneg_left (le_of_lt hlogb_pos) hloga_pos hloga_le_a1)
            · exact Real.log_nonneg ((one_le_div hloga_pos).mpr
                (Real.log_le_log ha_pos (by exact_mod_cast (le_of_lt hab))))
    linarith only [hsum_le]
  · -- 2. Linear weight `H k = 11 / 25 - ln k / L_X`
    let H_lin : ℕ → ℝ := fun k => (11 / 25 : ℝ) - Real.log (k : ℝ) / L_X
    have hHlin_nn : ∀ k ∈ Finset.Ioc a b, 0 ≤ H_lin k := by
      intro k hk
      have hkb : Real.log (k : ℝ) ≤ Real.log (b : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hk).1; omega))
          (by exact_mod_cast (Finset.mem_Ioc.mp hk).2)
      dsimp [H_lin]
      have hd : Real.log (k : ℝ) / L_X ≤ 11 / 25 :=
        (div_le_iff₀ hLX_pos).mpr (le_trans hkb hlogb_hi)
      linarith only [hd]
    have hHlin_anti : ∀ k, a + 1 ≤ k → k < b →
        H_lin (k + 1) / Real.log ((k + 1 : ℕ) : ℝ) ≤ H_lin k / Real.log (k : ℝ) := by
      intro k hlo hhi
      have hk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hm : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
      have hH_dec : H_lin (k + 1) ≤ H_lin k := by
        dsimp [H_lin]
        exact sub_le_sub_left (div_le_div_of_nonneg_right hm (le_of_lt hLX_pos)) _
      have hHk1_nn : 0 ≤ H_lin (k + 1) := hHlin_nn (k + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact le_trans
        (div_le_div_of_nonneg_left hHk1_nn hk_pos hm)
        (div_le_div_of_nonneg_right hH_dec (le_of_lt hk_pos))
    have hg := hgeneric_abel H_lin hHlin_nn hHlin_anti
    refine le_trans hg (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hHa1_le1 : H_lin (a + 1) ≤ 1 := by
      dsimp [H_lin]
      have : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) / L_X := div_nonneg (le_of_lt hloga1_pos) (le_of_lt hLX_pos)
      linarith only [this]
    have hsum_le :
        (∑ k ∈ Finset.Icc (a + 2) b,
          (H_lin k / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
          (11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
            (Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) / L_X := by
      let F_lin : ℕ → ℝ := fun m => (11 / 25 : ℝ) * Real.log (Real.log (m : ℝ)) - Real.log (m : ℝ) / L_X
      calc (∑ k ∈ Finset.Icc (a + 2) b,
              (H_lin k / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
          ≤ ∑ k ∈ Finset.Icc (a + 2) b, (F_lin k - F_lin (k - 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hst := hlog_step k hk
            have hv_pos : 0 < Real.log (k : ℝ) :=
              Real.log_pos (by have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 1 < k))
            have halg :
                (((11 / 25 : ℝ) - Real.log (k : ℝ) / L_X) / Real.log (k : ℝ)) *
                  (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
                (11 / 25 : ℝ) * ((Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ)) -
                  (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / L_X := by
              have : Real.log (k : ℝ) ≠ 0 := ne_of_gt hv_pos
              have : L_X ≠ 0 := ne_of_gt hLX_pos
              field_simp
            have hF_diff :
                F_lin k - F_lin (k - 1) =
                  (11 / 25 : ℝ) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) -
                    (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / L_X := by
              dsimp [F_lin]; ring
            change (((11 / 25 : ℝ) - Real.log (k : ℝ) / L_X) / Real.log (k : ℝ)) *
              (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤ F_lin k - F_lin (k - 1)
            rw [halg, hF_diff]
            linarith only [hst]
        _ = if a + 2 ≤ b then F_lin b - F_lin (a + 1) else 0 := htele_Icc F_lin
        _ ≤ (11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
              (Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) / L_X := by
            split_ifs with h2
            · dsimp [F_lin]
              have h1 : Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) ≤
                  Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
                rw [← Real.log_div (ne_of_gt hlogb_pos) (ne_of_gt hloga1_pos)]
                exact Real.log_le_log (div_pos hlogb_pos hloga1_pos)
                  (div_le_div_of_nonneg_left (le_of_lt hlogb_pos) hloga_pos hloga_le_a1)
              have h2_alg :
                  ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ)) - Real.log (b : ℝ) / L_X) -
                    ((11 / 25 : ℝ) * Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log ((a + 1 : ℕ) : ℝ) / L_X) =
                  (11 / 25 : ℝ) * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) -
                    (Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) / L_X := by ring
              rw [h2_alg]; linarith only [h1]
            · have hb_eq : b = a + 1 := by omega
              rw [hb_eq, sub_self, zero_div, sub_zero]
              exact mul_nonneg (by norm_num)
                (Real.log_nonneg ((one_le_div hloga_pos).mpr hloga_le_a1))
    have hbd : H_lin (a + 1) * (12 / Real.log (a : ℝ)) ≤ 12 / Real.log (a : ℝ) := by
      have := mul_le_mul_of_nonneg_right hHa1_le1 (by positivity : 0 ≤ 12 / Real.log (a : ℝ))
      linarith only [this]
    linarith only [hsum_le, hbd]
  · -- 3. Partial-fraction weight `H k = (11 / 25 - ln k / L_X) / (L_eff - ln k)`
    let H_pf : ℕ → ℝ := fun k => ((11 / 25 : ℝ) - Real.log (k : ℝ) / L_X) / (L_eff - Real.log (k : ℝ))
    have hLeff_k_pos : ∀ k ≤ b, 0 < L_eff - Real.log (k : ℝ) := by
      intro k hkb
      by_cases hk0 : k = 0
      · subst hk0; simp [L_eff]; linarith only [hLX_pos]
      · have h1 : Real.log (k : ℝ) ≤ Real.log (b : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hkb)
        linarith only [hLeff_b_pos, h1]
    have hHpf_nn : ∀ k ∈ Finset.Ioc a b, 0 ≤ H_pf k := by
      intro k hk
      have hkb : k ≤ b := (Finset.mem_Ioc.mp hk).2
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (b : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hk).1; omega))
          (by exact_mod_cast hkb)
      have hd : Real.log (k : ℝ) / L_X ≤ 11 / 25 :=
        (div_le_iff₀ hLX_pos).mpr (le_trans hlog_le hlogb_hi)
      exact div_nonneg (by linarith only [hd]) (le_of_lt (hLeff_k_pos k hkb))
    -- Key monotonicity: `H_pf k = (1 / L_X) * (1 - (58 / 1000) * L_X / (L_eff - ln k))` is DECREASING!
    have hHpf_id : ∀ k ≤ b,
        H_pf k = (1 / L_X) * (1 - ((58 / 1000 : ℝ) * L_X) / (L_eff - Real.log (k : ℝ))) := by
      intro k hkb
      have h1 : L_eff - Real.log (k : ℝ) ≠ 0 := ne_of_gt (hLeff_k_pos k hkb)
      have h2 : L_X ≠ 0 := ne_of_gt hLX_pos
      change ((11 / 25 : ℝ) - Real.log (k : ℝ) / L_X) / (L_eff - Real.log (k : ℝ)) = _
      rw [div_eq_iff h1]
      have h3 :
          (1 - ((58 / 1000 : ℝ) * L_X) / (L_eff - Real.log (k : ℝ))) * (L_eff - Real.log (k : ℝ)) =
            (L_eff - Real.log (k : ℝ)) - (58 / 1000 : ℝ) * L_X := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ h1]
      rw [mul_assoc, h3]
      dsimp [L_eff]
      field_simp; ring
    have hHpf_anti : ∀ k, a + 1 ≤ k → k < b →
        H_pf (k + 1) / Real.log ((k + 1 : ℕ) : ℝ) ≤ H_pf k / Real.log (k : ℝ) := by
      intro k hlo hhi
      have hk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hm : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
      have hH_dec : H_pf (k + 1) ≤ H_pf k := by
        rw [hHpf_id (k + 1) (by omega), hHpf_id k (by omega)]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (le_of_lt (one_div_pos.mpr hLX_pos))
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (le_of_lt hLX_pos))
          (hLeff_k_pos (k + 1) (by omega)) (by linarith only [hm])
      have hHk1_nn : 0 ≤ H_pf (k + 1) := hHpf_nn (k + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact le_trans
        (div_le_div_of_nonneg_left hHk1_nn hk_pos hm)
        (div_le_div_of_nonneg_right hH_dec (le_of_lt hk_pos))
    have hg := hgeneric_abel H_pf hHpf_nn hHpf_anti
    refine le_trans hg (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hHa1_bd :
        H_pf (a + 1) * (12 / Real.log (a : ℝ)) ≤
          12 / (Real.log (a : ℝ) * (L_eff - Real.log ((a + 1 : ℕ) : ℝ))) := by
      have hnum_le1 : (11 / 25 : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) / L_X ≤ 1 := by
        have : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) / L_X := div_nonneg (le_of_lt hloga1_pos) (le_of_lt hLX_pos)
        linarith only [this]
      have hH_le : H_pf (a + 1) ≤ 1 / (L_eff - Real.log ((a + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le1 (le_of_lt hLeff_a1_pos)
      calc H_pf (a + 1) * (12 / Real.log (a : ℝ))
          ≤ (1 / (L_eff - Real.log ((a + 1 : ℕ) : ℝ))) * (12 / Real.log (a : ℝ)) :=
            mul_le_mul_of_nonneg_right hH_le (by positivity)
        _ = 12 / (Real.log (a : ℝ) * (L_eff - Real.log ((a + 1 : ℕ) : ℝ))) := by
            rw [one_div_mul_eq_div, div_div]
    let F_pf : ℕ → ℝ := fun m =>
      (1 / L_eff) *
        ((11 / 25 : ℝ) * Real.log (Real.log (m : ℝ)) +
          (58 / 1000 : ℝ) * Real.log (L_eff - Real.log (m : ℝ)))
    have hLeff_pos : 0 < L_eff := by dsimp [L_eff]; linarith only [hLX_pos]
    have hsum_pf :
        (∑ k ∈ Finset.Icc (a + 2) b,
          (H_pf k / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
          (1 / L_eff) *
            ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
              (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (b : ℝ)) / (L_eff - Real.log ((a + 1 : ℕ) : ℝ)))) := by
      calc (∑ k ∈ Finset.Icc (a + 2) b,
              (H_pf k / Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
          ≤ ∑ k ∈ Finset.Icc (a + 2) b, (F_pf k - F_pf (k - 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
            have hst := hlog_step k hk
            let u := Real.log ((k - 1 : ℕ) : ℝ)
            let v := Real.log (k : ℝ)
            have hv_pos : 0 < v := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            have hLv_pos : 0 < L_eff - v := hLeff_k_pos k hhi
            have hLu_pos : 0 < L_eff - u := hLeff_k_pos (k - 1) (by omega)
            have hst2 :
                -(v - u) / (L_eff - v) ≤ Real.log (L_eff - v) - Real.log (L_eff - u) := by
              have hle := Real.log_le_sub_one_of_pos (div_pos hLu_pos hLv_pos)
              rw [Real.log_div (ne_of_gt hLu_pos) (ne_of_gt hLv_pos)] at hle
              have h1 : (L_eff - u) / (L_eff - v) - 1 = (v - u) / (L_eff - v) := by
                have : L_eff - v ≠ 0 := ne_of_gt hLv_pos
                field_simp; ring
              rw [h1] at hle
              have h2 : -(v - u) / (L_eff - v) = -((v - u) / (L_eff - v)) := neg_div _ _
              linarith only [hle, h2]
            have hpf_id :
                (H_pf k / v) * (v - u) =
                  (1 / L_eff) *
                    ((11 / 25 : ℝ) * ((v - u) / v) +
                      (58 / 1000 : ℝ) * (-(v - u) / (L_eff - v))) := by
              have hv_ne : v ≠ 0 := ne_of_gt hv_pos
              have hLv_ne : L_eff - v ≠ 0 := ne_of_gt hLv_pos
              have hLeff_ne : L_eff ≠ 0 := ne_of_gt hLeff_pos
              have hLX_ne : L_X ≠ 0 := ne_of_gt hLX_pos
              suffices hmul :
                  ((H_pf k / v) * (v - u)) * (v * (L_eff - v) * L_eff * L_X) =
                    ((1 / L_eff) * ((11 / 25 : ℝ) * ((v - u) / v) +
                      (58 / 1000 : ℝ) * (-(v - u) / (L_eff - v)))) *
                      (v * (L_eff - v) * L_eff * L_X) by
                exact mul_right_cancel₀
                  (mul_ne_zero (mul_ne_zero (mul_ne_zero hv_ne hLv_ne) hLeff_ne) hLX_ne) hmul
              have hlhs :
                  ((H_pf k / v) * (v - u)) * (v * (L_eff - v) * L_eff * L_X) =
                    (((11 / 25 : ℝ) * L_X - v) * (v - u)) * L_eff := by
                change ((((11 / 25 : ℝ) - v / L_X) / (L_eff - v) / v) * (v - u)) *
                  (v * (L_eff - v) * L_eff * L_X) = _
                have e1 :
                    ((((11 / 25 : ℝ) - v / L_X) / (L_eff - v) / v) * (v - u)) *
                        (v * (L_eff - v) * L_eff * L_X) =
                      ((((11 / 25 : ℝ) - v / L_X) / (L_eff - v) / v) * v * (L_eff - v)) *
                        ((v - u) * L_eff) * L_X := by ring
                rw [e1, div_mul_cancel₀ _ hv_ne, div_mul_cancel₀ _ hLv_ne]
                have e2 :
                    ((11 / 25 : ℝ) - v / L_X) * ((v - u) * L_eff) * L_X =
                      (((11 / 25 : ℝ) - v / L_X) * L_X) * (v - u) * L_eff := by ring
                rw [e2, sub_mul, div_mul_cancel₀ _ hLX_ne]
              have hrhs :
                  ((1 / L_eff) * ((11 / 25 : ℝ) * ((v - u) / v) +
                      (58 / 1000 : ℝ) * (-(v - u) / (L_eff - v)))) *
                      (v * (L_eff - v) * L_eff * L_X) =
                    ((11 / 25 : ℝ) * ((v - u) * (L_eff - v)) +
                      (58 / 1000 : ℝ) * (-(v - u) * v)) * L_X := by
                have e1 :
                    ((1 / L_eff) * ((11 / 25 : ℝ) * ((v - u) / v) +
                        (58 / 1000 : ℝ) * (-(v - u) / (L_eff - v)))) *
                        (v * (L_eff - v) * L_eff * L_X) =
                      ((1 / L_eff) * L_eff) *
                        ((11 / 25 : ℝ) * (((v - u) / v) * v) * (L_eff - v) +
                          (58 / 1000 : ℝ) * ((-(v - u) / (L_eff - v)) * (L_eff - v)) * v) * L_X := by
                  ring
                rw [e1, one_div_mul_cancel hLeff_ne, div_mul_cancel₀ _ hv_ne,
                  div_mul_cancel₀ _ hLv_ne, one_mul]
                ring
              rw [hlhs, hrhs]; dsimp [L_eff]; ring
            change (H_pf k / v) * (v - u) ≤ F_pf k - F_pf (k - 1)
            rw [hpf_id]
            dsimp [F_pf]
            change (1 / L_eff) *
                ((11 / 25 : ℝ) * ((v - u) / v) + (58 / 1000 : ℝ) * (-(v - u) / (L_eff - v))) ≤
              (1 / L_eff) * ((11 / 25 : ℝ) * Real.log v + (58 / 1000 : ℝ) * Real.log (L_eff - v)) -
                (1 / L_eff) * ((11 / 25 : ℝ) * Real.log u + (58 / 1000 : ℝ) * Real.log (L_eff - u))
            have hrw :
                (1 / L_eff) * ((11 / 25 : ℝ) * Real.log v + (58 / 1000 : ℝ) * Real.log (L_eff - v)) -
                  (1 / L_eff) * ((11 / 25 : ℝ) * Real.log u + (58 / 1000 : ℝ) * Real.log (L_eff - u)) =
                (1 / L_eff) *
                  ((11 / 25 : ℝ) * (Real.log v - Real.log u) +
                    (58 / 1000 : ℝ) * (Real.log (L_eff - v) - Real.log (L_eff - u))) := by ring
            rw [hrw]
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (one_div_pos.mpr hLeff_pos))
            change (v - u) / v ≤ Real.log v - Real.log u at hst
            linarith only [hst, hst2]
        _ = if a + 2 ≤ b then F_pf b - F_pf (a + 1) else 0 := htele_Icc F_pf
        _ ≤ (1 / L_eff) *
              ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
                (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (b : ℝ)) / (L_eff - Real.log ((a + 1 : ℕ) : ℝ)))) := by
            split_ifs with h2
            · dsimp [F_pf]
              have h1 : Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) ≤
                  Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
                rw [← Real.log_div (ne_of_gt hlogb_pos) (ne_of_gt hloga1_pos)]
                exact Real.log_le_log (div_pos hlogb_pos hloga1_pos)
                  (div_le_div_of_nonneg_left (le_of_lt hlogb_pos) hloga_pos hloga_le_a1)
              have h2_div :
                  Real.log (L_eff - Real.log (b : ℝ)) - Real.log (L_eff - Real.log ((a + 1 : ℕ) : ℝ)) =
                    Real.log ((L_eff - Real.log (b : ℝ)) / (L_eff - Real.log ((a + 1 : ℕ) : ℝ))) :=
                (Real.log_div (ne_of_gt hLeff_b_pos) (ne_of_gt hLeff_a1_pos)).symm
              have halg :
                  (1 / L_eff) * ((11 / 25 : ℝ) * Real.log (Real.log (b : ℝ)) +
                      (58 / 1000 : ℝ) * Real.log (L_eff - Real.log (b : ℝ))) -
                    (1 / L_eff) * ((11 / 25 : ℝ) * Real.log (Real.log ((a + 1 : ℕ) : ℝ)) +
                      (58 / 1000 : ℝ) * Real.log (L_eff - Real.log ((a + 1 : ℕ) : ℝ))) =
                  (1 / L_eff) *
                    ((11 / 25 : ℝ) * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
                      (58 / 1000 : ℝ) *
                        (Real.log (L_eff - Real.log (b : ℝ)) - Real.log (L_eff - Real.log ((a + 1 : ℕ) : ℝ)))) := by
                ring
              rw [halg, h2_div]
              exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (le_of_lt (one_div_pos.mpr hLeff_pos))
            · have hb_eq : b = a + 1 := by omega
              rw [hb_eq, div_self (ne_of_gt hLeff_a1_pos), Real.log_one, mul_zero, add_zero]
              exact mul_nonneg (le_of_lt (one_div_pos.mpr hLeff_pos))
                (mul_nonneg (by norm_num)
                  (Real.log_nonneg ((one_le_div hloga_pos).mpr hloga_le_a1)))
    linarith only [hHa1_bd, hsum_pf]

/-- Pointwise 3-regime (`P_1 = (z, z_cap]`, `P_2 = (z_cap, z_2]`, `P_3 = (z_2, y]`) decomposition of the
Richert-weighted upper Rosser main-term sum into 4 pure Abel sums (`s1a`, `s1b`, `s3`, `s4`). -/
private lemma richertCappedP3Weight_rosser_B6_upper_partition_le
    {X D z y : ℕ}
    (hX100 : 100 ≤ X)
    (hLX_lo : 1000000 ≤ Real.log (X : ℝ))
    (hD_eq : D = Nat.floor ((X : ℝ) ^ (499 / 1000 : ℝ)))
    (hz_eq : z = Nat.floor ((X : ℝ) ^ (3 / 50 : ℝ)))
    (hy_eq : y = Nat.floor ((X : ℝ) ^ (11 / 25 : ℝ)))
    (hz10k : 10000 ≤ z)
    (hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ))
    (hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ)) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    let L_X : ℝ := Real.log (X : ℝ)
    let L_eff : ℝ := (498 / 1000 : ℝ) * L_X
    let z_cap : ℕ := Nat.floor ((X : ℝ) ^ (101 / 1650 : ℝ))
    let z_2 : ℕ := Nat.floor ((X : ℝ) ^ (7 / 50 : ℝ))
    10000 ≤ z_cap ∧ 10000 ≤ z_2 ∧
    z < z_cap ∧ z_cap < z_2 ∧ z_2 < y ∧ y ≤ D ∧
    (3 / 50 : ℝ) * L_X - 1 ≤ Real.log (z : ℝ) ∧ Real.log (z : ℝ) ≤ (3 / 50 : ℝ) * L_X ∧
    (101 / 1650 : ℝ) * L_X - 1 ≤ Real.log (z_cap : ℝ) ∧ Real.log (z_cap : ℝ) ≤ (101 / 1650 : ℝ) * L_X ∧
    Real.log ((z_cap + 1 : ℕ) : ℝ) ≤ (101 / 1650 : ℝ) * L_X + 1 ∧
    (7 / 50 : ℝ) * L_X - 1 ≤ Real.log (z_2 : ℝ) ∧ Real.log (z_2 : ℝ) ≤ (7 / 50 : ℝ) * L_X ∧
    Real.log ((z_2 + 1 : ℕ) : ℝ) ≤ (7 / 50 : ℝ) * L_X + 1 ∧
    (11 / 25 : ℝ) * L_X - 1 ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ (11 / 25 : ℝ) * L_X ∧
    (4985 / 10000 : ℝ) * L_X ≤ Real.log (D : ℝ) ∧
    (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
        rosserListMainTerm true 6 (D / q) 1 L) ≤
      ((1192 / 1000 : ℝ) * (1 / 2 : ℝ) *
          (∑ q ∈ (Finset.Ioc z z_cap).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) +
        (1008 / 1000 : ℝ) * (33 / 25 : ℝ) *
          (∑ q ∈ (Finset.Ioc z_cap z_2).filter Nat.Prime,
            ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1))) +
        (222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
          (∑ q ∈ (Finset.Ioc z_cap y).filter Nat.Prime,
            (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
              ((1 : ℝ) / ((q : ℝ) - 1))) +
        (1002 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
          (∑ q ∈ (Finset.Ioc z_2 y).filter Nat.Prime,
            (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
              ((1 : ℝ) / ((q : ℝ) - 1)))) *
        rosserPrimeDensity L := by
  intro L L_X L_eff z_cap z_2
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_lo]
  have hfloor_rpow_log : ∀ {c : ℝ}, (3 / 50 : ℝ) ≤ c →
      10000 ≤ Nat.floor ((X : ℝ) ^ c) ∧
      c * L_X - 1 ≤ Real.log ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) ∧
      Real.log ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) ≤ c * L_X ∧
      Real.log ((Nat.floor ((X : ℝ) ^ c) + 1 : ℕ) : ℝ) ≤ c * L_X + 1 := by
    intro c hc
    have hpow_ge : (X : ℝ) ^ (3 / 50 : ℝ) ≤ (X : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hc
    have hfl_ge : z ≤ Nat.floor ((X : ℝ) ^ c) := by
      rw [hz_eq]; exact Nat.floor_mono hpow_ge
    have hm10k : 10000 ≤ Nat.floor ((X : ℝ) ^ c) := le_trans hz10k hfl_ge
    have hm_pos : (0 : ℝ) < ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhi : Real.log ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) ≤ c * L_X := by
      have h1 := Real.log_le_log hm_pos (Nat.floor_le (Real.rpow_nonneg (le_of_lt hX_pos) c))
      rwa [Real.log_rpow hX_pos] at h1
    have hgt2 : (2000 : ℝ) < (X : ℝ) ^ c :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 2000 < Nat.floor ((X : ℝ) ^ c)))
        (Nat.floor_le (Real.rpow_nonneg (le_of_lt hX_pos) c))
    have hhalf : (1 / 2 : ℝ) * (X : ℝ) ^ c ≤ ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ c)
      linarith only [hfl, hgt2]
    have hlo : c * L_X - 1 ≤ Real.log ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c)) hhalf
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c)),
        Real.log_rpow hX_pos, show Real.log (1 / 2 : ℝ) = - Real.log 2 by rw [one_div, Real.log_inv]] at h1
      linarith only [h1, Real.log_two_lt_d9]
    have hhi1 : Real.log ((Nat.floor ((X : ℝ) ^ c) + 1 : ℕ) : ℝ) ≤ c * L_X + 1 := by
      have hle2 : ((Nat.floor ((X : ℝ) ^ c) + 1 : ℕ) : ℝ) ≤ 2 * ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) := by
        push_cast; linarith only [show (10000 : ℝ) ≤ ((Nat.floor ((X : ℝ) ^ c) : ℕ) : ℝ) by exact_mod_cast hm10k]
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle2
      rw [Real.log_mul (by norm_num) (ne_of_gt hm_pos)] at h1
      linarith only [h1, hhi, Real.log_two_lt_d9]
    exact ⟨hm10k, hlo, hhi, hhi1⟩
  rcases hfloor_rpow_log (c := 3 / 50) le_rfl with ⟨_, hlogz_lo, hlogz_hi, _⟩
  rw [← hz_eq] at hlogz_lo hlogz_hi
  rcases hfloor_rpow_log (c := 499 / 1000) (by norm_num) with ⟨hD10k, hlogD_lo_raw, hlogD_hi, _⟩
  rw [← hD_eq] at hD10k hlogD_lo_raw hlogD_hi
  rcases hfloor_rpow_log (c := 11 / 25) (by norm_num) with ⟨hy10k, hlogy_lo, hlogy_hi, _⟩
  rw [← hy_eq] at hy10k hlogy_lo hlogy_hi
  rcases hfloor_rpow_log (c := 101 / 1650) (by norm_num) with ⟨hzcap10k, hlogzc_lo, hlogzc_hi, hlogzc1_hi⟩
  rcases hfloor_rpow_log (c := 7 / 50) (by norm_num) with ⟨hz2_10k, hlogz2_lo, hlogz2_hi, hlogz21_hi⟩
  change 10000 ≤ z_cap at hzcap10k
  change 10000 ≤ z_2 at hz2_10k
  have hlt_of_log_lt : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → Real.log (u : ℝ) < Real.log (v : ℝ) → u < v := by
    intro u v _ hv1 hlt
    by_contra hge; push_neg at hge
    exact not_le_of_gt hlt (Real.log_le_log (Nat.cast_pos.mpr hv1) (by exact_mod_cast hge))
  have hz_lt_zc : z < z_cap :=
    hlt_of_log_lt (by omega) (by omega) (by dsimp [z_cap] at *; linarith only [hlogz_hi, hlogzc_lo, hLX_lo])
  have hzc_lt_z2 : z_cap < z_2 :=
    hlt_of_log_lt (by omega) (by omega) (by dsimp [z_cap, z_2] at *; linarith only [hlogzc_hi, hlogz2_lo, hLX_lo])
  have hz2_lt_y : z_2 < y :=
    hlt_of_log_lt (by omega) (by omega) (by dsimp [z_2] at *; linarith only [hlogz2_hi, hlogy_lo, hLX_lo])
  have hy_le_D : y ≤ D := le_of_lt
    (hlt_of_log_lt (by omega) (by omega) (by linarith only [hlogy_hi, hlogD_lo_raw, hLX_lo]))
  have hz_le_D : z ≤ D := le_trans (le_of_lt (lt_trans (lt_trans hz_lt_zc hzc_lt_z2) hz2_lt_y)) hy_le_D
  have hlogD_lo : (4985 / 10000 : ℝ) * L_X ≤ Real.log (D : ℝ) := by
    linarith only [hlogD_lo_raw, hLX_lo]
  have hpt_up := rosser_B6_pointwise_upper_mainTerm (D := D) (z := z) (L_X := L_X)
    (by omega) hz_le_D (by linarith only [hLX_lo]) hlogz_lo hlogz_hi hlogD_lo hRegA hRegB
  change ∀ q : ℕ, z < q → Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X →
      rosserListMainTerm true 6 (D / q) 1 L ≤
        ((if (z : ℝ) ^ (6 : ℕ) ≤ ((D / q : ℕ) : ℝ) then (1 : ℝ)
          else (1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) +
         (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
          rosserPrimeDensity L at hpt_up
  have hVL_pos : 0 < rosserPrimeDensity L :=
    (rosserPrimeDensity_filter_le_ratio_and_pos (w := 5) (z := z) (by omega) (by omega)).2.2
  have hif_le_z2 : ∀ q : ℕ, 1 ≤ q → q ≤ z_2 →
      (if (z : ℝ) ^ (6 : ℕ) ≤ ((D / q : ℕ) : ℝ) then (1 : ℝ)
       else (1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) ≤ 1008 / 1000 := by
    intro q hq1 hqz2
    split_ifs
    · norm_num
    · have hlogq_z2 : Real.log (q : ℝ) ≤ (7 / 50 : ℝ) * L_X :=
        le_trans (Real.log_le_log (Nat.cast_pos.mpr hq1) (by exact_mod_cast hqz2)) hlogz2_hi
      have hden : (358 / 1000 : ℝ) * L_X ≤ L_eff - Real.log (q : ℝ) := by
        dsimp [L_eff]; linarith only [hlogq_z2]
      have hden_pos : 0 < L_eff - Real.log (q : ℝ) := by linarith only [hden, hLX_lo]
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      linarith only [hlogz_hi, hden, hLX_lo]
  have hnot_z6_gt_z2 : ∀ q : ℕ, z_2 < q → ¬ ((z : ℝ) ^ (6 : ℕ) ≤ ((D / q : ℕ) : ℝ)) := by
    intro q hqz2 hge
    have hlogq_gt : (7 / 50 : ℝ) * L_X < Real.log (q : ℝ) := by
      have h1 : (X : ℝ) ^ (7 / 50 : ℝ) < ((z_2 + 1 : ℕ) : ℝ) := by
        dsimp [z_2]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (X : ℝ) ^ (7 / 50 : ℝ) < (q : ℝ) :=
        lt_of_lt_of_le h1 (by exact_mod_cast (by omega : z_2 + 1 ≤ q))
      have h3 := Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) h2
      rwa [Real.log_rpow hX_pos] at h3
    have hDq_le : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast Nat.div_mul_le_self D q
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge := Real.log_le_log (pow_pos hz_pos 6) (le_trans hge hDq_le)
    rw [Real.log_pow, Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at hlog_ge
    push_cast at hlog_ge
    linarith only [hlog_ge, hlogz_lo, hlogD_hi, hlogq_gt, hLX_lo]
  have hw_le_half : ∀ q : ℕ, 0 ≤ richertCappedP3Weight X q ∧ richertCappedP3Weight X q ≤ 1 / 2 := by
    intro q; unfold richertCappedP3Weight
    exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
  have hw_le_lin : ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      richertCappedP3Weight X q ≤ (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) := by
    intro q hq
    have hqy : q ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hq).2.pos
    have hlogq_le : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X :=
      le_trans (Real.log_le_log hq_pos (by exact_mod_cast hqy)) hlogy_hi
    have hlin_nn : 0 ≤ (33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) := by
      have hd : Real.log (q : ℝ) / L_X ≤ 11 / 25 := (div_le_iff₀ hLX_pos).mpr hlogq_le
      linarith only [hd]
    unfold richertCappedP3Weight
    exact max_le hlin_nn (min_le_right _ _)
  let P_zy := (Finset.Ioc z y).filter Nat.Prime
  let P_1 := (Finset.Ioc z z_cap).filter Nat.Prime
  let P_2 := (Finset.Ioc z_cap z_2).filter Nat.Prime
  let P_3 := (Finset.Ioc z_2 y).filter Nat.Prime
  let P_23 := (Finset.Ioc z_cap y).filter Nat.Prime
  have hP23_eq : P_2 ∪ P_3 = P_23 := by
    ext q
    simp only [P_2, P_3, P_23, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ z_2 then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
  have hP23_disj : Disjoint P_2 P_3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hPzy_eq : P_1 ∪ P_23 = P_zy := by
    ext q
    simp only [P_1, P_23, P_zy, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ z_cap then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
  have hPzy_disj : Disjoint P_1 P_23 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hM_nn : ∀ q : ℕ, 0 ≤ rosserListMainTerm true 6 (D / q) 1 L := by
    intro q
    have hid := (rosserListMainTerm_deficit_and_excess_identities 6 (D / q) L (fun p hp => by
      have hm := (Finset.mem_sort (· ≥ ·)).mp hp
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega))
    rw [hid.2.2.2 1]; exact add_nonneg hid.1 (hid.2.1 true 1)
  have hpt_P1 : ∀ q ∈ P_1,
      richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L ≤
        (((1192 / 1000 : ℝ) * (1 / 2 : ℝ)) * ((1 : ℝ) / ((q : ℝ) - 1))) * rosserPrimeDensity L := by
    intro q hq
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hqz, hqzc⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogq_zc : Real.log (q : ℝ) ≤ (101 / 1650 : ℝ) * L_X :=
      le_trans (Real.log_le_log hq_pos (by exact_mod_cast hqzc)) hlogzc_hi
    have hup := hpt_up q hqz (by linarith only [hlogq_zc, hLX_lo])
    have hif1 := hif_le_z2 q (by omega) (le_trans hqzc (le_of_lt hzc_lt_z2))
    have h222 : (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))) ≤ 184 / 1000 := by
      have hden : (498 / 1000 - 101 / 1650 : ℝ) * L_X ≤ L_eff - Real.log (q : ℝ) := by
        dsimp [L_eff]; linarith only [hlogq_zc]
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hden, hLX_lo])]
      linarith only [hlogz_hi, hden, hLX_lo]
    have hM_le : rosserListMainTerm true 6 (D / q) 1 L ≤ (1192 / 1000 : ℝ) * rosserPrimeDensity L :=
      le_trans hup (mul_le_mul_of_nonneg_right (by linarith only [hif1, h222]) (le_of_lt hVL_pos))
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      linarith only [this]
    calc richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L
        ≤ ((1 / 2 : ℝ) * ((1 : ℝ) / ((q : ℝ) - 1))) * ((1192 / 1000 : ℝ) * rosserPrimeDensity L) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (hw_le_half q).2 (le_of_lt (one_div_pos.mpr hqm1_pos)))
            hM_le (hM_nn q) (mul_nonneg (by norm_num) (le_of_lt (one_div_pos.mpr hqm1_pos)))
      _ = (((1192 / 1000 : ℝ) * (1 / 2 : ℝ)) * ((1 : ℝ) / ((q : ℝ) - 1))) * rosserPrimeDensity L := by ring
  have hpt_P2 : ∀ q ∈ P_2,
      richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L ≤
        ((((1008 / 1000 : ℝ) * (33 / 25 : ℝ)) *
            (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1)))) +
         (((222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
           ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
             ((1 : ℝ) / ((q : ℝ) - 1))))) *
          rosserPrimeDensity L := by
    intro q hq
    have hq_zy : q ∈ P_zy := by
      rw [← hPzy_eq]; exact Finset.mem_union_right _ (hP23_eq ▸ Finset.mem_union_left _ hq)
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hqzc, hqz2⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogq_y : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X :=
      le_trans (Real.log_le_log hq_pos (by exact_mod_cast (le_trans hqz2 (le_of_lt hz2_lt_y)))) hlogy_hi
    have hup := hpt_up q (lt_trans hz_lt_zc hqzc) hlogq_y
    have hif1 := hif_le_z2 q (by omega) hqz2
    have hM_le :
        rosserListMainTerm true 6 (D / q) 1 L ≤
          (1008 / 1000 + (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
            rosserPrimeDensity L :=
      le_trans hup (mul_le_mul_of_nonneg_right (by linarith only [hif1]) (le_of_lt hVL_pos))
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      linarith only [this]
    have hw_lin := hw_le_lin q hq_zy
    calc richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L
        ≤ (((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X)) * ((1 : ℝ) / ((q : ℝ) - 1))) *
            ((1008 / 1000 + (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
              rosserPrimeDensity L) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hw_lin (le_of_lt (one_div_pos.mpr hqm1_pos)))
            hM_le (hM_nn q)
            (mul_nonneg (le_trans (hw_le_half q).1 hw_lin) (le_of_lt (one_div_pos.mpr hqm1_pos)))
      _ = ((((1008 / 1000 : ℝ) * (33 / 25 : ℝ)) *
              (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1)))) +
           (((222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
             ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
               ((1 : ℝ) / ((q : ℝ) - 1))))) *
            rosserPrimeDensity L := by ring
  have hpt_P3 : ∀ q ∈ P_3,
      richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L ≤
        ((((1002 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
            ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
              ((1 : ℝ) / ((q : ℝ) - 1)))) +
         (((222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
           ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
             ((1 : ℝ) / ((q : ℝ) - 1))))) *
          rosserPrimeDensity L := by
    intro q hq
    have hq_zy : q ∈ P_zy := by
      rw [← hPzy_eq]; exact Finset.mem_union_right _ (hP23_eq ▸ Finset.mem_union_right _ hq)
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hqz2, hqy⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogq_y : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X :=
      le_trans (Real.log_le_log hq_pos (by exact_mod_cast hqy)) hlogy_hi
    have hup := hpt_up q (lt_trans (lt_trans hz_lt_zc hzc_lt_z2) hqz2) hlogq_y
    rw [if_neg (hnot_z6_gt_z2 q hqz2)] at hup
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      linarith only [this]
    have hw_lin := hw_le_lin q hq_zy
    calc richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L
        ≤ (((33 / 25 : ℝ) * ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X)) * ((1 : ℝ) / ((q : ℝ) - 1))) *
            (((1002 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ))) +
              (222 / 1000 : ℝ) * (6 * Real.log (z : ℝ) / (L_eff - Real.log (q : ℝ)))) *
              rosserPrimeDensity L) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hw_lin (le_of_lt (one_div_pos.mpr hqm1_pos)))
            hup (hM_nn q)
            (mul_nonneg (le_trans (hw_le_half q).1 hw_lin) (le_of_lt (one_div_pos.mpr hqm1_pos)))
      _ = ((((1002 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
              ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
                ((1 : ℝ) / ((q : ℝ) - 1)))) +
           (((222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ))) *
             ((((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
               ((1 : ℝ) / ((q : ℝ) - 1))))) *
            rosserPrimeDensity L := by ring
  have hS1 := Finset.sum_le_sum hpt_P1
  have hS2 := Finset.sum_le_sum hpt_P2
  have hS3 := Finset.sum_le_sum hpt_P3
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hS1
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS2 hS3
  have hP23_pf :
      (∑ q ∈ P_2, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) +
        (∑ q ∈ P_3, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) =
      ∑ q ∈ P_23, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1)) := by
    rw [← Finset.sum_union hP23_disj, hP23_eq]
  have hsum_tot :
      (∑ q ∈ P_zy, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
          rosserListMainTerm true 6 (D / q) 1 L) ≤
        ((1192 / 1000 : ℝ) * (1 / 2 : ℝ) * (∑ q ∈ P_1, (1 : ℝ) / ((q : ℝ) - 1)) +
          (1008 / 1000 : ℝ) * (33 / 25 : ℝ) *
            (∑ q ∈ P_2, ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1))) +
          (222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
            (∑ q ∈ P_23, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
              ((1 : ℝ) / ((q : ℝ) - 1))) +
          (1002 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
            (∑ q ∈ P_3, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
              ((1 : ℝ) / ((q : ℝ) - 1)))) * rosserPrimeDensity L := by
    have hLHS :
        (∑ q ∈ P_zy, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
            rosserListMainTerm true 6 (D / q) 1 L) =
          (∑ q ∈ P_1, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L) +
          ((∑ q ∈ P_2, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L) +
           (∑ q ∈ P_3, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L)) := by
      rw [← hPzy_eq, Finset.sum_union hPzy_disj, ← hP23_eq, Finset.sum_union hP23_disj]
    rw [hLHS, ← hP23_pf]
    linarith only [hS1, hS2, hS3]
  exact ⟨hzcap10k, hz2_10k, hz_lt_zc, hzc_lt_z2, hz2_lt_y, hy_le_D,
    hlogz_lo, hlogz_hi, hlogzc_lo, hlogzc_hi, hlogzc1_hi,
    hlogz2_lo, hlogz2_hi, hlogz21_hi, hlogy_lo, hlogy_hi, hlogD_lo, hsum_tot⟩

/-- **Richert Capped `P_3` Shifted Upper Rosser Main-Term Sum (`≤ (971 / 1000) * V(L) < (39 / 40) * V(L)`)**:
At `D = ⌊X^(499 / 1000)⌋`, `z = ⌊X^(3 / 50)⌋`, and `y = ⌊X^(11 / 25)⌋` for sufficiently large `X`,
combining `richertCappedP3Weight_rosser_B6_upper_partition_le` with `abel_mertens_Ioc_flat_linear_and_pf`
yields `∑_{z < q ≤ y, Prime q} richertCappedP3Weight X q * (1 / (q - 1)) * rosserListMainTerm true 6 (D / q) 1 L ≤
  (971 / 1000) * rosserPrimeDensity L` (leaving an unconditional `(4 / 1000) * V(L)` positive main-term gap
below `(39 / 40) * V(L) = (975 / 1000) * V(L)`!). -/
private lemma richertCappedP3Weight_rosser_B6_upper_sum_le
    {X D z y : ℕ}
    (hX100 : 100 ≤ X)
    (hLX_lo : 1000000 ≤ Real.log (X : ℝ))
    (hD_eq : D = Nat.floor ((X : ℝ) ^ (499 / 1000 : ℝ)))
    (hz_eq : z = Nat.floor ((X : ℝ) ^ (3 / 50 : ℝ)))
    (hy_eq : y = Nat.floor ((X : ℝ) ^ (11 / 25 : ℝ)))
    (hz10k : 10000 ≤ z)
    (hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ))
    (hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ)) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
        rosserListMainTerm true 6 (D / q) 1 L) ≤
      (971 / 1000 : ℝ) * rosserPrimeDensity L := by
  intro L
  let L_X : ℝ := Real.log (X : ℝ)
  let L_eff : ℝ := (498 / 1000 : ℝ) * L_X
  let z_cap : ℕ := Nat.floor ((X : ℝ) ^ (101 / 1650 : ℝ))
  let z_2 : ℕ := Nat.floor ((X : ℝ) ^ (7 / 50 : ℝ))
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_lo]
  have hVL_pos : 0 < rosserPrimeDensity L :=
    (rosserPrimeDensity_filter_le_ratio_and_pos (w := 5) (z := z) (by omega) (by omega)).2.2
  rcases richertCappedP3Weight_rosser_B6_upper_partition_le
      hX100 hLX_lo hD_eq hz_eq hy_eq hz10k hRegA hRegB with
    ⟨hzcap10k, hz2_10k, hz_lt_zc, hzc_lt_z2, hz2_lt_y, _,
     hlogz_lo, hlogz_hi, hlogzc_lo, hlogzc_hi, hlogzc1_hi,
     hlogz2_lo, hlogz2_hi, hlogz21_hi, hlogy_lo, hlogy_hi, _, hpart_le⟩
  change 10000 ≤ z_cap at hzcap10k
  change 10000 ≤ z_2 at hz2_10k
  let P_1 := (Finset.Ioc z z_cap).filter Nat.Prime
  let P_2 := (Finset.Ioc z_cap z_2).filter Nat.Prime
  let P_3 := (Finset.Ioc z_2 y).filter Nat.Prime
  let P_23 := (Finset.Ioc z_cap y).filter Nat.Prime
  have h1z : 1 + 1 / (z : ℝ) ≤ 10001 / 10000 := by
    have : (10000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10k
    rw [one_add_div (by positivity), div_le_iff₀ (by positivity)]; linarith only [this]
  have h1zc : 1 + 1 / (z_cap : ℝ) ≤ 10001 / 10000 := by
    have : (10000 : ℝ) ≤ (z_cap : ℝ) := by exact_mod_cast hzcap10k
    rw [one_add_div (by positivity), div_le_iff₀ (by positivity)]; linarith only [this]
  have h1z2 : 1 + 1 / (z_2 : ℝ) ≤ 10001 / 10000 := by
    have : (10000 : ℝ) ≤ (z_2 : ℝ) := by exact_mod_cast hz2_10k
    rw [one_add_div (by positivity), div_le_iff₀ (by positivity)]; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_lo, hLX_lo]
  have hlogzc_pos : 0 < Real.log (z_cap : ℝ) := by linarith only [hlogzc_lo, hLX_lo]
  have hlogz2_pos : 0 < Real.log (z_2 : ℝ) := by linarith only [hlogz2_lo, hLX_lo]
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith only [hlogy_lo, hLX_lo]
  have hLeff_pos : 0 < L_eff := by dsimp [L_eff]; linarith only [hLX_lo]
  have hnn_of_pos_mul : ∀ {c x : ℝ}, 0 < c → 0 ≤ c * x → 0 ≤ x := by
    intro c x hc hcx
    by_contra hneg; push_neg at hneg
    linarith only [hcx, mul_neg_of_pos_of_neg hc hneg]
  -- `s1a`: Flat sum on `P_1`
  have hs1a :
      (1192 / 1000 : ℝ) * (1 / 2 : ℝ) * (∑ q ∈ P_1, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 14 / 1000 := by
    have hab1 := (abel_mertens_Ioc_flat_linear_and_pf (a := z) (b := z_cap) (L_X := L_X)
      (by omega) hz_lt_zc hLX_pos (by linarith only [hlogzc_hi, hLX_lo])).1
    have hrat : Real.log (z_cap : ℝ) / Real.log (z : ℝ) ≤ ((101 / 1650 : ℝ) / (3 / 50 : ℝ)) * (1001 / 1000 : ℝ) := by
      rw [div_le_iff₀ hlogz_pos]
      linarith only [hlogzc_hi, hlogz_lo, hLX_lo]
    have hcb := le_trans (Real.log_le_log (div_pos hlogzc_pos hlogz_pos) hrat)
      (log_le_2_128_1024 (by norm_num) 0 0 22 (by norm_num))
    push_cast at hcb
    have h12 : 12 / Real.log (z : ℝ) ≤ 1 / 4000 := by
      rw [div_le_iff₀ hlogz_pos]; linarith only [hlogz_lo, hLX_lo]
    have hnn_rhs : 0 ≤ Real.log (Real.log (z_cap : ℝ) / Real.log (z : ℝ)) + 12 / Real.log (z : ℝ) :=
      add_nonneg
        (Real.log_nonneg ((one_le_div hlogz_pos).mpr
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hz_lt_zc)))))
        (div_nonneg (by norm_num) (le_of_lt hlogz_pos))
    have hsum : (∑ q ∈ P_1, (1 : ℝ) / ((q : ℝ) - 1)) ≤
        (10001 / 10000 : ℝ) * ((22 / 1024 : ℝ) + 1 / 4000) :=
      le_trans hab1 (mul_le_mul h1z (by linarith only [hcb, h12]) hnn_rhs (by norm_num))
    linarith only [hsum]
  -- `s1b`: Linear sum on `P_2`
  have hs1b :
      (1008 / 1000 : ℝ) * (33 / 25 : ℝ) *
        (∑ q ∈ P_2, ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1))) ≤
        382 / 1000 := by
    have hab2 := (abel_mertens_Ioc_flat_linear_and_pf (a := z_cap) (b := z_2) (L_X := L_X)
      (by omega) hzc_lt_z2 hLX_pos (by linarith only [hlogz2_hi, hLX_lo])).2.1
    have hrat : Real.log (z_2 : ℝ) / Real.log (z_cap : ℝ) ≤ ((7 / 50 : ℝ) / (101 / 1650 : ℝ)) * (1001 / 1000 : ℝ) := by
      rw [div_le_iff₀ hlogzc_pos]
      linarith only [hlogz2_hi, hlogzc_lo, hLX_lo]
    have hcb := le_trans (Real.log_le_log (div_pos hlogz2_pos hlogzc_pos) hrat)
      (log_le_2_128_1024 (by norm_num) 1 15 19 (by norm_num))
    push_cast at hcb
    have hdiff_lo : (7 / 50 - 101 / 1650 - 1 / 200000 : ℝ) ≤
        (Real.log (z_2 : ℝ) - Real.log ((z_cap + 1 : ℕ) : ℝ)) / L_X := by
      rw [le_div_iff₀ hLX_pos]
      linarith only [hlogz2_lo, hlogzc1_hi, hLX_lo]
    have h12 : 12 / Real.log (z_cap : ℝ) ≤ 1 / 4000 := by
      rw [div_le_iff₀ hlogzc_pos]; linarith only [hlogzc_lo, hLX_lo]
    have hlhs_nn : 0 ≤ ∑ q ∈ P_2, ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hqz2 : q ≤ z_2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
      have hlogq : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X := by
        have h1 := le_trans (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hqz2)) hlogz2_hi
        linarith only [h1, hLX_lo]
      have hd : Real.log (q : ℝ) / L_X ≤ 11 / 25 := (div_le_iff₀ hLX_pos).mpr hlogq
      have hqm1 : 0 < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
        linarith only [this]
      exact mul_nonneg (by linarith only [hd]) (le_of_lt (one_div_pos.mpr hqm1))
    have hnn_rhs :
        0 ≤ (11 / 25 : ℝ) * Real.log (Real.log (z_2 : ℝ) / Real.log (z_cap : ℝ)) -
          (Real.log (z_2 : ℝ) - Real.log ((z_cap + 1 : ℕ) : ℝ)) / L_X + 12 / Real.log (z_cap : ℝ) :=
      hnn_of_pos_mul (by positivity : 0 < 1 + 1 / (z_cap : ℝ)) (le_trans hlhs_nn hab2)
    have hsum : (∑ q ∈ P_2, ((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) * ((1 : ℝ) / ((q : ℝ) - 1))) ≤
        (10001 / 10000 : ℝ) *
          ((11 / 25 : ℝ) * (1 * 0.6931471808 + 15 / 128 + 19 / 1024) -
            (7 / 50 - 101 / 1650 - 1 / 200000 : ℝ) + 1 / 4000) :=
      le_trans hab2 (mul_le_mul h1zc (by linarith only [hcb, hdiff_lo, h12]) hnn_rhs (by norm_num))
    linarith only [hsum]
  -- `s3`: Partial-fraction sum on `P_23` (`Ioc z_cap y`)
  have hs3 :
      (222 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
        (∑ q ∈ P_23, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) ≤
        168 / 1000 := by
    have hab3 := (abel_mertens_Ioc_flat_linear_and_pf (a := z_cap) (b := y) (L_X := L_X)
      (by omega) (lt_trans hzc_lt_z2 hz2_lt_y) hLX_pos hlogy_hi).2.2
    change (∑ q ∈ P_23, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) ≤ _ at hab3
    have hrat : Real.log (y : ℝ) / Real.log (z_cap : ℝ) ≤ ((11 / 25 : ℝ) / (101 / 1650 : ℝ)) * (1001 / 1000 : ℝ) := by
      rw [div_le_iff₀ hlogzc_pos]; linarith only [hlogy_hi, hlogzc_lo, hLX_lo]
    have hcb := le_trans (Real.log_le_log (div_pos hlogy_pos hlogzc_pos) hrat)
      (log_le_2_128_1024 (by norm_num) 2 73 20 (by norm_num))
    push_cast at hcb
    have hneg_rat : (L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      have hden_pos : 0 < L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogzc1_hi, hLX_lo]
      rw [div_le_iff₀ hden_pos]
      dsimp [L_eff]; linarith only [hlogy_lo, hlogzc1_hi, hLX_lo]
    have hneg_log :
        Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ))) ≤
          -(2 * 0.6931471803) := by
      have hnum_pos : 0 < L_eff - Real.log (y : ℝ) := by dsimp [L_eff]; linarith only [hlogy_hi, hLX_lo]
      have hden_pos : 0 < L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogzc1_hi, hLX_lo]
      have h1 := Real.log_le_log (div_pos hnum_pos hden_pos) hneg_rat
      have h14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [h14] at h1
      linarith only [h1, Real.log_two_gt_d9]
    have h6z_Leff : (6 * Real.log (z : ℝ)) * (1 / L_eff) ≤ 360 / 498 := by
      rw [mul_one_div, div_le_iff₀ hLeff_pos]
      dsimp [L_eff]; linarith only [hlogz_hi, hLX_lo]
    have h6z_bd :
        (6 * Real.log (z : ℝ)) *
          (12 / (Real.log (z_cap : ℝ) * (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)))) ≤ 1 / 5000 := by
      have hd1 : (60 / 1000 : ℝ) * L_X ≤ Real.log (z_cap : ℝ) := by linarith only [hlogzc_lo, hLX_lo]
      have hd2 : (430 / 1000 : ℝ) * L_X ≤ L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogzc1_hi, hLX_lo]
      rw [mul_div_assoc', div_le_iff₀ (mul_pos (by linarith only [hd1, hLX_lo]) (by linarith only [hd2, hLX_lo]))]
      have hprod : ((60 / 1000 : ℝ) * L_X) * ((430 / 1000 : ℝ) * L_X) ≤
          Real.log (z_cap : ℝ) * (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)) :=
        mul_le_mul hd1 hd2 (by linarith only [hLX_lo]) (by linarith only [hd1, hLX_lo])
      nlinarith only [hprod, hlogz_hi, hLX_lo]
    have hinner_pos :
        0 ≤ (11 / 25 : ℝ) * (2 * 0.6931471808 + 73 / 128 + 20 / 1024) +
          (58 / 1000 : ℝ) * (-(2 * 0.6931471803)) := by norm_num
    have hmul_6z := mul_le_mul_of_nonneg_left hab3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (le_of_lt hlogz_pos))
    have hstep :
        (6 * Real.log (z : ℝ)) *
          ((1 + 1 / (z_cap : ℝ)) *
            ((1 / L_eff) *
              ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_cap : ℝ)) +
                (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)))) +
              12 / (Real.log (z_cap : ℝ) * (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ))))) ≤
          (10001 / 10000 : ℝ) *
            ((360 / 498 : ℝ) *
              ((11 / 25 : ℝ) * (2 * 0.6931471808 + 73 / 128 + 20 / 1024) +
                (58 / 1000 : ℝ) * (-(2 * 0.6931471803))) + 1 / 5000) := by
      have hrw :
          (6 * Real.log (z : ℝ)) *
            ((1 + 1 / (z_cap : ℝ)) *
              ((1 / L_eff) *
                ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_cap : ℝ)) +
                  (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)))) +
                12 / (Real.log (z_cap : ℝ) * (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ))))) =
            (1 + 1 / (z_cap : ℝ)) *
              (((6 * Real.log (z : ℝ)) * (1 / L_eff)) *
                ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_cap : ℝ)) +
                  (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)))) +
                (6 * Real.log (z : ℝ)) *
                  (12 / (Real.log (z_cap : ℝ) * (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ))))) := by ring
      rw [hrw]
      have hmid :
          ((6 * Real.log (z : ℝ)) * (1 / L_eff)) *
            ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_cap : ℝ)) +
              (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ)))) ≤
            (360 / 498 : ℝ) *
              ((11 / 25 : ℝ) * (2 * 0.6931471808 + 73 / 128 + 20 / 1024) +
                (58 / 1000 : ℝ) * (-(2 * 0.6931471803))) := by
        have h1 := mul_le_mul_of_nonneg_left
          (by linarith only [hcb, hneg_log] :
            (11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_cap : ℝ)) +
              (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_cap + 1 : ℕ) : ℝ))) ≤
            (11 / 25 : ℝ) * (2 * 0.6931471808 + 73 / 128 + 20 / 1024) +
              (58 / 1000 : ℝ) * (-(2 * 0.6931471803)))
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (le_of_lt hlogz_pos)) (le_of_lt (one_div_pos.mpr hLeff_pos)))
        exact le_trans h1 (mul_le_mul_of_nonneg_right h6z_Leff hinner_pos)
      refine mul_le_mul h1zc (add_le_add hmid h6z_bd) ?_ (by norm_num)
      have hsum_nn : 0 ≤ ∑ q ∈ P_23,
          (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
            ((1 : ℝ) / ((q : ℝ) - 1)) := by
        refine Finset.sum_nonneg fun q hq => ?_
        have hqy : q ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
        have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
        have hlogq_le : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X :=
          le_trans (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hqy)) hlogy_hi
        have hd : Real.log (q : ℝ) / L_X ≤ 11 / 25 := (div_le_iff₀ hLX_pos).mpr hlogq_le
        have hden : 0 < L_eff - Real.log (q : ℝ) := by dsimp [L_eff]; linarith only [hlogq_le, hLX_lo]
        have hqm1 : 0 < (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
          linarith only [this]
        exact mul_nonneg (div_nonneg (by linarith only [hd]) (le_of_lt hden)) (le_of_lt (one_div_pos.mpr hqm1))
      have h0 : 0 ≤ (6 * Real.log (z : ℝ)) *
          ∑ q ∈ P_23, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
            ((1 : ℝ) / ((q : ℝ) - 1)) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hlogz_pos)) hsum_nn
      have h1 := le_trans h0 hmul_6z
      rw [hrw] at h1
      exact hnn_of_pos_mul (by positivity : 0 < 1 + 1 / (z_cap : ℝ)) h1
    have htot3 := le_trans hmul_6z hstep
    have hmul222 := mul_le_mul_of_nonneg_left htot3 (by norm_num : (0 : ℝ) ≤ (222 / 1000) * (33 / 25))
    linarith only [hmul222]
  -- `s4`: Partial-fraction sum on `P_3` (`Ioc z_2 y`)
  have hs4 :
      (1002 / 1000 : ℝ) * (33 / 25 : ℝ) * (6 * Real.log (z : ℝ)) *
        (∑ q ∈ P_3, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) ≤
        407 / 1000 := by
    have hab4 := (abel_mertens_Ioc_flat_linear_and_pf (a := z_2) (b := y) (L_X := L_X)
      (by omega) hz2_lt_y hLX_pos hlogy_hi).2.2
    change (∑ q ∈ P_3, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
          ((1 : ℝ) / ((q : ℝ) - 1))) ≤ _ at hab4
    have hrat : Real.log (y : ℝ) / Real.log (z_2 : ℝ) ≤ ((11 / 25 : ℝ) / (7 / 50 : ℝ)) * (1001 / 1000 : ℝ) := by
      rw [div_le_iff₀ hlogz2_pos]; linarith only [hlogy_hi, hlogz2_lo, hLX_lo]
    have hcb := le_trans (Real.log_le_log (div_pos hlogy_pos hlogz2_pos) hrat)
      (log_le_2_128_1024 (by norm_num) 1 56 18 (by norm_num))
    push_cast at hcb
    have hneg_rat : (L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      have hden_pos : 0 < L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogz21_hi, hLX_lo]
      rw [div_le_iff₀ hden_pos]
      dsimp [L_eff]; linarith only [hlogy_lo, hlogz21_hi, hLX_lo]
    have hneg_log :
        Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ))) ≤
          -(2 * 0.6931471803) := by
      have hnum_pos : 0 < L_eff - Real.log (y : ℝ) := by dsimp [L_eff]; linarith only [hlogy_hi, hLX_lo]
      have hden_pos : 0 < L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogz21_hi, hLX_lo]
      have h1 := Real.log_le_log (div_pos hnum_pos hden_pos) hneg_rat
      have h14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [h14] at h1
      linarith only [h1, Real.log_two_gt_d9]
    have h6z_Leff : (6 * Real.log (z : ℝ)) * (1 / L_eff) ≤ 360 / 498 := by
      rw [mul_one_div, div_le_iff₀ hLeff_pos]
      dsimp [L_eff]; linarith only [hlogz_hi, hLX_lo]
    have h6z_bd :
        (6 * Real.log (z : ℝ)) *
          (12 / (Real.log (z_2 : ℝ) * (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)))) ≤ 1 / 5000 := by
      have hd1 : (139 / 1000 : ℝ) * L_X ≤ Real.log (z_2 : ℝ) := by linarith only [hlogz2_lo, hLX_lo]
      have hd2 : (357 / 1000 : ℝ) * L_X ≤ L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ) := by
        dsimp [L_eff]; linarith only [hlogz21_hi, hLX_lo]
      rw [mul_div_assoc', div_le_iff₀ (mul_pos (by linarith only [hd1, hLX_lo]) (by linarith only [hd2, hLX_lo]))]
      have hprod : ((139 / 1000 : ℝ) * L_X) * ((357 / 1000 : ℝ) * L_X) ≤
          Real.log (z_2 : ℝ) * (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)) :=
        mul_le_mul hd1 hd2 (by linarith only [hLX_lo]) (by linarith only [hd1, hLX_lo])
      nlinarith only [hprod, hlogz_hi, hLX_lo]
    have hinner_pos :
        0 ≤ (11 / 25 : ℝ) * (1 * 0.6931471808 + 56 / 128 + 18 / 1024) +
          (58 / 1000 : ℝ) * (-(2 * 0.6931471803)) := by norm_num
    have hmul_6z := mul_le_mul_of_nonneg_left hab4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (le_of_lt hlogz_pos))
    have hstep :
        (6 * Real.log (z : ℝ)) *
          ((1 + 1 / (z_2 : ℝ)) *
            ((1 / L_eff) *
              ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_2 : ℝ)) +
                (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)))) +
              12 / (Real.log (z_2 : ℝ) * (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ))))) ≤
          (10001 / 10000 : ℝ) *
            ((360 / 498 : ℝ) *
              ((11 / 25 : ℝ) * (1 * 0.6931471808 + 56 / 128 + 18 / 1024) +
                (58 / 1000 : ℝ) * (-(2 * 0.6931471803))) + 1 / 5000) := by
      have hrw :
          (6 * Real.log (z : ℝ)) *
            ((1 + 1 / (z_2 : ℝ)) *
              ((1 / L_eff) *
                ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_2 : ℝ)) +
                  (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)))) +
                12 / (Real.log (z_2 : ℝ) * (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ))))) =
            (1 + 1 / (z_2 : ℝ)) *
              (((6 * Real.log (z : ℝ)) * (1 / L_eff)) *
                ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_2 : ℝ)) +
                  (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)))) +
                (6 * Real.log (z : ℝ)) *
                  (12 / (Real.log (z_2 : ℝ) * (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ))))) := by ring
      rw [hrw]
      have hmid :
          ((6 * Real.log (z : ℝ)) * (1 / L_eff)) *
            ((11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_2 : ℝ)) +
              (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ)))) ≤
            (360 / 498 : ℝ) *
              ((11 / 25 : ℝ) * (1 * 0.6931471808 + 56 / 128 + 18 / 1024) +
                (58 / 1000 : ℝ) * (-(2 * 0.6931471803))) := by
        have h1 := mul_le_mul_of_nonneg_left
          (by linarith only [hcb, hneg_log] :
            (11 / 25 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (z_2 : ℝ)) +
              (58 / 1000 : ℝ) * Real.log ((L_eff - Real.log (y : ℝ)) / (L_eff - Real.log ((z_2 + 1 : ℕ) : ℝ))) ≤
            (11 / 25 : ℝ) * (1 * 0.6931471808 + 56 / 128 + 18 / 1024) +
              (58 / 1000 : ℝ) * (-(2 * 0.6931471803)))
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (le_of_lt hlogz_pos)) (le_of_lt (one_div_pos.mpr hLeff_pos)))
        exact le_trans h1 (mul_le_mul_of_nonneg_right h6z_Leff hinner_pos)
      refine mul_le_mul h1z2 (add_le_add hmid h6z_bd) ?_ (by norm_num)
      have hsum_nn : 0 ≤ ∑ q ∈ P_3,
          (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
            ((1 : ℝ) / ((q : ℝ) - 1)) := by
        refine Finset.sum_nonneg fun q hq => ?_
        have hqy : q ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
        have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
        have hlogq_le : Real.log (q : ℝ) ≤ (11 / 25 : ℝ) * L_X :=
          le_trans (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hqy)) hlogy_hi
        have hd : Real.log (q : ℝ) / L_X ≤ 11 / 25 := (div_le_iff₀ hLX_pos).mpr hlogq_le
        have hden : 0 < L_eff - Real.log (q : ℝ) := by dsimp [L_eff]; linarith only [hlogq_le, hLX_lo]
        have hqm1 : 0 < (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
          linarith only [this]
        exact mul_nonneg (div_nonneg (by linarith only [hd]) (le_of_lt hden)) (le_of_lt (one_div_pos.mpr hqm1))
      have h0 : 0 ≤ (6 * Real.log (z : ℝ)) *
          ∑ q ∈ P_3, (((11 / 25 : ℝ) - Real.log (q : ℝ) / L_X) / (L_eff - Real.log (q : ℝ))) *
            ((1 : ℝ) / ((q : ℝ) - 1)) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hlogz_pos)) hsum_nn
      have h1 := le_trans h0 hmul_6z
      rw [hrw] at h1
      exact hnn_of_pos_mul (by positivity : 0 < 1 + 1 / (z_2 : ℝ)) h1
    have htot4 := le_trans hmul_6z hstep
    have hmul1002 := mul_le_mul_of_nonneg_left htot4 (by norm_num : (0 : ℝ) ≤ (1002 / 1000) * (33 / 25))
    linarith only [hmul1002]
  dsimp only [P_1, P_2, P_3, P_23, z_cap, z_2, L_X, L_eff] at hs1a hs1b hs3 hs4
  exact le_trans hpart_le
    (mul_le_mul_of_nonneg_right (by linarith only [hs1a, hs1b, hs3, hs4]) (le_of_lt hVL_pos))

/-- **Injective `W = 30` Bombieri–Vinogradov Transfer for Rosser Lower + Richert Shifted Upper Sieves**:
With `W = 30` (`b₀ = 29`), `5 ≤ z < y ≤ D`, and `L = ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)`:
1. Every non-`z`-rough shifted neighbor `(30 * m + 29 + 2).minFac ≤ z` satisfies `wt m ≤ 0`;
2. Every `z`-rough shifted neighbor `z < (30 * m + 29 + 2).minFac` satisfies
   `wt m ≤ (1 - ∑_{q ∈ P_zy, q ∣ (30 * m + 29 + 2)} richertCappedP3Weight X q) * mPrimeLog m` and `wt m ≤ mPrimeLog m`;
3. Across `m ∈ Finset.Icc X (2 * X)`, the maps `T ↦ 30 * T.prod` and `(q, T) ↦ 30 * (q * T.prod)` inject
   into `Finset.Icc 1 (30 * D)`, giving the Cauchy–Schwarz-free progression lower bound
   `∑ m ∈ Finset.Icc X (2 * X), wt m ≥ ((30 * X + 1) / 8) * (MainLower - MainUpper) -
     (3 / 2) * ∑ M ∈ Finset.Icc 1 (30 * D), (maxChebyshevThetaAPError Y₂ M + maxChebyshevThetaAPError Y₁ M)`. -/
private lemma rosser_richert_injective_bv_transfer
    {X D z y : ℕ}
    (hX1 : 1 ≤ X) (hz5 : 5 ≤ z) (hzy : z < y) (hyD : y ≤ D) :
    let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
    let P_zy : Finset ℕ := (Finset.Ioc z y).filter Nat.Prime
    let mPrimeLog : ℕ → ℝ := fun m =>
      if Nat.Prime (30 * m + (30 - 1)) then Real.log ((30 * m + (30 - 1) : ℕ) : ℝ) else 0
    let wt : ℕ → ℝ := fun m =>
      (rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) -
        ∑ q ∈ P_zy,
          richertCappedP3Weight X q *
            (if q ∣ (30 * m + (30 - 1) + 2) then
              rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
            else 0)) * mPrimeLog m
    let Y₂ : ℝ := ((2 * 30 * X + (30 - 1) : ℕ) : ℝ)
    let Y₁ : ℝ := ((30 * X + (30 - 1) - 1 : ℕ) : ℝ)
    (∀ m : ℕ, (30 * m + (30 - 1) + 2).minFac ≤ z → wt m ≤ 0) ∧
    (∀ m : ℕ, z < (30 * m + (30 - 1) + 2).minFac →
      wt m ≤ (1 - ∑ q ∈ P_zy.filter (fun q => q ∣ (30 * m + (30 - 1) + 2)),
        richertCappedP3Weight X q) * mPrimeLog m ∧
      wt m ≤ mPrimeLog m) ∧
    (((30 * X + 1 : ℕ) : ℝ) / 8) *
        (rosserListMainTerm false 6 D 1 L -
          ∑ q ∈ P_zy,
            richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L) -
      (3 / 2 : ℝ) *
        (∑ M_mod ∈ Finset.Icc 1 (30 * D),
          (maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod)) ≤
      ∑ m ∈ Finset.Icc X (2 * X), wt m := by
  intro L P_zy mPrimeLog wt Y₂ Y₁
  have hD1 : 1 ≤ D := by omega
  have h2_30 : 2 ∣ (30 : ℕ) := by decide
  have h1_30 : 1 ≤ (30 : ℕ) := by decide
  have htot30 : Nat.totient 30 = 8 := by decide
  have hw_bounds : ∀ q : ℕ, 0 ≤ richertCappedP3Weight X q ∧ richertCappedP3Weight X q ≤ 1 / 2 := by
    intro q; unfold richertCappedP3Weight
    exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
  have hmPL_nn : ∀ m : ℕ, 0 ≤ mPrimeLog m := by
    intro m; dsimp [mPrimeLog]; split_ifs with hpr
    · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
    · exact le_rfl
  have hnd_L : L.Nodup := ((Finset.Ioc 5 z).filter Nat.Prime).sort_nodup (· ≥ ·)
  have hpw_L : L.Pairwise (· > ·) := by
    have hstrict : ∀ M : List ℕ, M.Nodup → M.Pairwise (· ≥ ·) → M.Pairwise (· > ·) := by
      intro M; induction M with
      | nil => intros; exact List.Pairwise.nil
      | cons x xs ih =>
          intro hnd hge
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
          rcases List.pairwise_cons.mp hge with ⟨hx_ge, hge_xs⟩
          refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hnd_xs hge_xs⟩
          have hne : x ≠ y := fun h => hx_not (h ▸ hy)
          exact lt_of_le_of_ne (hx_ge y hy) (Ne.symm hne)
    exact hstrict L hnd_L (((Finset.Ioc 5 z).filter Nat.Prime).pairwise_sort (· ≥ ·))
  have hmem_L : ∀ {p : ℕ}, p ∈ L ↔ 5 < p ∧ p ≤ z ∧ Nat.Prime p := by
    intro p; dsimp [L]
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  -- 1. Pointwise non-rough sign (`wt m ≤ 0`)
  have hpt_not_rough : ∀ m : ℕ, (30 * m + (30 - 1) + 2).minFac ≤ z → wt m ≤ 0 := by
    intro m hle_z
    let n := 30 * m + (30 - 1) + 2
    let p₀ := n.minFac
    have hp₀_pr : Nat.Prime p₀ := Nat.minFac_prime (by dsimp [n]; omega)
    have hp₀_dvd : p₀ ∣ n := Nat.minFac_dvd n
    have hp₀_gt5 : 5 < p₀ := by
      by_contra hle5
      have hn_mod : n = 30 * (m + 1) + 1 := by dsimp [n]; omega
      have hp₀_30 : p₀ ∣ 30 := by
        have h2 : 2 ≤ p₀ := hp₀_pr.two_le
        have hnot4 : ¬ Nat.Prime 4 := by decide
        rcases (by omega : p₀ = 2 ∨ p₀ = 3 ∨ p₀ = 4 ∨ p₀ = 5) with h | h | h | h
        · rw [h]; decide
        · rw [h]; decide
        · exact absurd (h ▸ hp₀_pr) hnot4
        · rw [h]; decide
      rw [hn_mod] at hp₀_dvd
      have h1 : p₀ ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp₀_30 (m + 1))).mpr hp₀_dvd
      exact not_lt_of_ge (Nat.le_of_dvd one_pos h1) hp₀_pr.one_lt
    have hp₀_L : p₀ ∈ L := hmem_L.mpr ⟨hp₀_gt5, hle_z, hp₀_pr⟩
    have hnot_all : ¬ (∀ p ∈ L, ¬ (p ∣ n)) := fun hall => hall p₀ hp₀_L hp₀_dvd
    have hlo : rosserListSieveSum false 6 D 1 L n ≤ 0 := by
      have h := (rosserListSieveSum_lower_and_upper_bounds 6 D L 1 n).1
      rwa [if_neg hnot_all] at h
    have hhi_nn : 0 ≤ ∑ q ∈ P_zy,
        richertCappedP3Weight X q *
          (if q ∣ n then rosserListSieveSum true 6 (D / q) 1 L n else 0) := by
      refine Finset.sum_nonneg fun q _ => mul_nonneg (hw_bounds q).1 ?_
      split_ifs
      · have h := (rosserListSieveSum_lower_and_upper_bounds 6 (D / q) L 1 n).2
        rwa [if_neg hnot_all] at h
      · exact le_rfl
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlo, hhi_nn]) (hmPL_nn m)
  -- 2. Pointwise `z`-rough upper bounds
  have hpt_rough : ∀ m : ℕ, z < (30 * m + (30 - 1) + 2).minFac →
      wt m ≤ (1 - ∑ q ∈ P_zy.filter (fun q => q ∣ (30 * m + (30 - 1) + 2)),
        richertCappedP3Weight X q) * mPrimeLog m ∧
      wt m ≤ mPrimeLog m := by
    intro m hrough
    let n := 30 * m + (30 - 1) + 2
    have hall : ∀ p ∈ L, ¬ (p ∣ n) := by
      intro p hp hdvd
      rcases hmem_L.mp hp with ⟨_, hp_z, hp_pr⟩
      exact not_lt_of_ge (le_trans (Nat.minFac_le_of_dvd hp_pr.two_le hdvd) hp_z) hrough
    have hlo1 : rosserListSieveSum false 6 D 1 L n ≤ 1 := by
      have h := (rosserListSieveSum_lower_and_upper_bounds 6 D L 1 n).1
      rwa [if_pos hall] at h
    have hhi1 :
        ∑ q ∈ P_zy.filter (fun q => q ∣ n), richertCappedP3Weight X q ≤
          ∑ q ∈ P_zy,
            richertCappedP3Weight X q *
              (if q ∣ n then rosserListSieveSum true 6 (D / q) 1 L n else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with hqn
      · have h := (rosserListSieveSum_lower_and_upper_bounds 6 (D / q) L 1 n).2
        rw [if_pos hall] at h
        calc richertCappedP3Weight X q = richertCappedP3Weight X q * 1 := (mul_one _).symm
          _ ≤ richertCappedP3Weight X q * rosserListSieveSum true 6 (D / q) 1 L n :=
              mul_le_mul_of_nonneg_left h (hw_bounds q).1
      · simp only [mul_zero, le_rfl]
    have hsum_nn : 0 ≤ ∑ q ∈ P_zy.filter (fun q => q ∣ n), richertCappedP3Weight X q :=
      Finset.sum_nonneg fun q _ => (hw_bounds q).1
    have hdiff_le :
        rosserListSieveSum false 6 D 1 L n -
          ∑ q ∈ P_zy,
            richertCappedP3Weight X q *
              (if q ∣ n then rosserListSieveSum true 6 (D / q) 1 L n else 0) ≤
        1 - ∑ q ∈ P_zy.filter (fun q => q ∣ n), richertCappedP3Weight X q := by
      linarith only [hlo1, hhi1]
    have h1 : wt m ≤ (1 - ∑ q ∈ P_zy.filter (fun q => q ∣ n), richertCappedP3Weight X q) * mPrimeLog m :=
      mul_le_mul_of_nonneg_right hdiff_le (hmPL_nn m)
    refine ⟨h1, le_trans h1 ?_⟩
    calc (1 - ∑ q ∈ P_zy.filter (fun q => q ∣ n), richertCappedP3Weight X q) * mPrimeLog m
        ≤ 1 * mPrimeLog m := mul_le_mul_of_nonneg_right (by linarith only [hsum_nn]) (hmPL_nn m)
      _ = mPrimeLog m := one_mul _
  -- 3. Injective Bombieri–Vinogradov summation on `Finset.Icc X (2 * X)`
  have hcop_p30 : ∀ {p : ℕ}, Nat.Prime p → 5 < p → Nat.Coprime p 30 := by
    intro p hp hp5
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    have h235 : p ∣ 2 * (3 * 5) := hd
    rcases hp.dvd_mul.mp h235 with h2 | h35
    · have := Nat.le_of_dvd (by omega) h2; omega
    · rcases hp.dvd_mul.mp h35 with h3 | h5
      · have := Nat.le_of_dvd (by omega) h3; omega
      · have := Nat.le_of_dvd (by omega) h5; omega
  -- Tuple product properties for any `T ⊆ L`
  have hsub_pairwise : ∀ {M₁ M₂ : List ℕ}, M₁.Sublist M₂ → M₂.Pairwise (· > ·) → M₁.Pairwise (· > ·) := by
    intro M₁ M₂ hsub
    induction hsub with
    | slnil => intro _; exact List.Pairwise.nil
    | @cons a l₁ l₂ _ ih =>
        intro hpw
        exact ih (List.pairwise_cons.mp hpw).2
    | @cons₂ a l₁ l₂ hsub ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨ha, hpw₂⟩
        exact List.pairwise_cons.mpr ⟨fun x hx => ha x (hsub.subset hx), ih hpw₂⟩
  have hnot_dvd_lt : ∀ (p : ℕ), Nat.Prime p → ∀ (M : List ℕ),
      (∀ r ∈ M, r < p ∧ Nat.Prime r) → ¬ (p ∣ M.prod) := by
    intro p hp M
    induction M with
    | nil =>
        intro _ hd; simp only [List.prod_nil] at hd
        exact not_lt_of_ge (Nat.le_of_dvd one_pos hd) hp.one_lt
    | cons r rs ihr =>
        intro hall hd
        rcases hall r List.mem_cons_self with ⟨hr_lt, hr_pr⟩
        simp only [List.prod_cons] at hd
        rcases hp.dvd_mul.mp hd with hpr | hprs
        · exact not_lt_of_ge (Nat.le_of_dvd hr_pr.pos hpr) hr_lt
        · exact ihr (fun x hx => hall x (List.mem_cons_of_mem r hx)) hprs
  have htuple_props : ∀ {T : List ℕ}, T.Sublist L →
      1 ≤ T.prod ∧
      Nat.Coprime T.prod 30 ∧
      (∀ q : ℕ, Nat.Prime q → z < q → ¬ (q ∣ T.prod)) ∧
      (∀ n : ℕ, (∀ p ∈ T, p ∣ n) ↔ T.prod ∣ n) ∧
      (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod =
        (-1 : ℝ) ^ T.length * (1 / (T.prod.totient : ℝ)) := by
    intro T hsub
    have hpw_T : T.Pairwise (· > ·) := hsub_pairwise hsub hpw_L
    have hmem_T : ∀ p ∈ T, p ∈ L := fun p hp => hsub.subset hp
    clear hsub
    induction T with
    | nil =>
        refine ⟨by simp, by simp, fun q hq _ hd => not_lt_of_ge (Nat.le_of_dvd one_pos hd) hq.one_lt,
          fun _ => by simp, by simp⟩
    | cons p ps ih =>
        rcases List.pairwise_cons.mp hpw_T with ⟨hp_gt, hpw_ps⟩
        rcases hmem_L.mp (hmem_T p List.mem_cons_self) with ⟨hp5, hp_z, hp_pr⟩
        rcases ih hpw_ps (fun r hr => hmem_T r (List.mem_cons_of_mem p hr)) with
          ⟨hps1, hps_cp30, hnot_q_ps, hdvd_ps, htot_ps⟩
        have hnot_p_ps : ¬ (p ∣ ps.prod) :=
          hnot_dvd_lt p hp_pr ps (fun r hr =>
            ⟨hp_gt r hr, (hmem_L.mp (hmem_T r (List.mem_cons_of_mem p hr))).2.2⟩)
        have hcop_p_ps : Nat.Coprime p ps.prod := hp_pr.coprime_iff_not_dvd.mpr hnot_p_ps
        refine ⟨Nat.mul_pos hp_pr.pos hps1,
          (hcop_p30 hp_pr hp5).mul_left hps_cp30,
          fun q hq hqz hd => ?_,
          fun n => ?_, ?_⟩
        · simp only [List.prod_cons] at hd
          rcases hq.dvd_mul.mp hd with hqp | hqps
          · exact not_lt_of_ge (le_trans (Nat.le_of_dvd hp_pr.pos hqp) hp_z) hqz
          · exact hnot_q_ps q hq hqz hqps
        · simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons, hdvd_ps n]
          exact ⟨fun ⟨h1, h2⟩ => hcop_p_ps.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans ⟨ps.prod, rfl⟩ h, dvd_trans ⟨p, mul_comm _ _⟩ h⟩⟩
        · have hmc :
              ((p :: ps).map (fun q => -(1 / ((q : ℝ) - 1)))).prod =
                -(1 / ((p : ℝ) - 1)) * (ps.map (fun q => -(1 / ((q : ℝ) - 1)))).prod := by simp
          rw [hmc, htot_ps, List.prod_cons, List.length_cons,
            Nat.totient_mul hcop_p_ps, Nat.totient_prime hp_pr, Nat.cast_mul,
            Nat.cast_sub hp_pr.one_le, Nat.cast_one, pow_succ]
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            linarith only [this]
          have htot_ne : (ps.prod.totient : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hps1))
          field_simp
  -- Elementary list sum helpers (zero `List.toFinset` fragility!)
  have hsum_list_comm : ∀ (F : Finset ℕ) (l : List (List ℕ)) (f : List ℕ → ℕ → ℝ),
      (∑ m ∈ F, (l.map (fun t => f t m)).sum) = (l.map (fun t => ∑ m ∈ F, f t m)).sum := by
    intro F l f; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hlist_mul : ∀ (c : ℝ) (l : List (List ℕ)) (g : List ℕ → ℝ),
      (l.map (fun t => c * g t)).sum = c * (l.map g).sum := by
    intro c l g; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_abs_sub : ∀ (l : List (List ℕ)) (a b : List ℕ → ℝ),
      |(l.map a).sum - (l.map b).sum| ≤ (l.map (fun t => |a t - b t|)).sum := by
    intro l a b; induction l with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        calc |(a t + (ts.map a).sum) - (b t + (ts.map b).sum)|
            = |(a t - b t) + ((ts.map a).sum - (ts.map b).sum)| := by ring_nf
          _ ≤ |a t - b t| + |(ts.map a).sum - (ts.map b).sum| := abs_add_le _ _
          _ ≤ |a t - b t| + (ts.map (fun u => |a u - b u|)).sum := add_le_add le_rfl ih
  have hlist_inj_sum : ∀ (l : List (List ℕ)) (g : List ℕ → ℕ) (v : List ℕ → ℝ)
      (e : ℕ → ℝ) (S : Finset ℕ),
      (l.map g).Nodup →
      (∀ T ∈ l, g T ∈ S) →
      (∀ M ∈ S, 0 ≤ e M) →
      (∀ T ∈ l, v T ≤ e (g T)) →
      (l.map v).sum ≤ ∑ M ∈ S, e M := by
    intro l g v e S
    induction l generalizing S with
    | nil =>
        intro _ _ he_nn _
        simp only [List.map_nil, List.sum_nil]
        exact Finset.sum_nonneg he_nn
    | cons T Ts ih =>
        intro hnd hmem he_nn hv_le
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hnot_in, hnd_Ts⟩
        have hT_S : g T ∈ S := hmem T List.mem_cons_self
        rw [← Finset.add_sum_erase S e hT_S, List.map_cons, List.sum_cons]
        refine add_le_add (hv_le T List.mem_cons_self) (ih (S.erase (g T)) hnd_Ts ?_ ?_ ?_)
        · intro U hU
          refine Finset.mem_erase.mpr ⟨?_, hmem U (List.mem_cons_of_mem T hU)⟩
          intro heq
          exact hnot_in (heq ▸ List.mem_map_of_mem hU)
        · exact fun M hM => he_nn M (Finset.mem_of_mem_erase hM)
        · exact fun U hU => hv_le U (List.mem_cons_of_mem T hU)
  let errMod : ℕ → ℝ := fun M_mod =>
    maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod
  have herr_nn : ∀ M_mod : ℕ, 0 ≤ errMod M_mod := fun M_mod =>
    add_nonneg (maxChebyshevThetaAPError_nonneg Y₂ M_mod) (maxChebyshevThetaAPError_nonneg Y₁ M_mod)
  have hpr_L : ∀ p ∈ L, Nat.Prime p := fun p hp => (hmem_L.mp hp).2.2
  have hpos_L : ∀ p ∈ L, 1 ≤ p := fun p hp => (hpr_L p hp).one_le
  -- Part 3a: Lower sieve progression bound
  have hS_lower :
      (((30 * X + 1 : ℕ) : ℝ) / 8) * rosserListMainTerm false 6 D 1 L -
          ∑ M_mod ∈ Finset.Icc 1 (30 * D), errMod M_mod ≤
        ∑ m ∈ Finset.Icc X (2 * X),
          rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) * mPrimeLog m := by
    let Ts := rosserSublists false 6 D 1 L
    have hrew_lhs :
        (∑ m ∈ Finset.Icc X (2 * X),
          rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) * mPrimeLog m) =
        (Ts.map (fun T =>
          (-1 : ℝ) ^ T.length *
            ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => T.prod ∣ (30 * m + (30 - 1) + 2)),
              mPrimeLog m)).sum := by
      unfold rosserListSieveSum
      change (∑ m ∈ Finset.Icc X (2 * X), (Ts.map _).sum * mPrimeLog m) = _
      have hmul_in : ∀ m : ℕ,
          (Ts.map (fun T : List ℕ =>
              if ∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2) then (-1 : ℝ) ^ T.length else 0)).sum *
            mPrimeLog m =
          (Ts.map (fun T : List ℕ =>
              if ∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2) then
                (-1 : ℝ) ^ T.length * mPrimeLog m else 0)).sum := by
        intro m
        rw [mul_comm, ← hlist_mul]
        apply congrArg List.sum
        apply List.map_congr_left; intro T _; dsimp; split_ifs <;> ring
      simp_rw [hmul_in]
      rw [hsum_list_comm]
      apply congrArg List.sum
      refine List.map_congr_left fun T hT => ?_
      have hdvd_iff := (htuple_props (rosserSublists_sublist false 6 D 1 L hT)).2.2.2.1
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hdvd_iff]
    have hrew_mt :
        (((30 * X + 1 : ℕ) : ℝ) / 8) * rosserListMainTerm false 6 D 1 L =
          (Ts.map (fun T =>
            (-1 : ℝ) ^ T.length *
              ((((30 * X + 1 : ℕ) : ℝ) / (Nat.totient 30 : ℝ)) * (1 / (T.prod.totient : ℝ))))).sum := by
      rw [htot30, Nat.cast_ofNat]
      unfold rosserListMainTerm
      change (((30 * X + 1 : ℕ) : ℝ) / 8) * (Ts.map _).sum = _
      rw [← hlist_mul]
      apply congrArg List.sum
      refine List.map_congr_left fun T hT => ?_
      rw [(htuple_props (rosserSublists_sublist false 6 D 1 L hT)).2.2.2.2]; ring
    have hnd_30 : (Ts.map (fun T => 30 * T.prod)).Nodup := by
      have hcomp : (fun T : List ℕ => 30 * T.prod) = (fun d => 30 * d) ∘ List.prod := rfl
      rw [hcomp, ← List.map_map]
      exact (rosserSublists_map_prod_nodup 6 D L hpw_L hpr_L false 1).map
        fun d₁ d₂ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    have hsupp_false : ∀ {T : List ℕ}, T ∈ Ts → 1 * T.prod ≤ D :=
      (rosserSublists_support_le (B := 6) (D := D) (by omega) L hpw_L hpos_L).2
        hD1 (fun p hp => by rw [one_mul]; exact le_trans (hmem_L.mp hp).2.1 (le_trans (le_of_lt hzy) hyD))
    have habs :
        |(∑ m ∈ Finset.Icc X (2 * X),
            rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) * mPrimeLog m) -
          (((30 * X + 1 : ℕ) : ℝ) / 8) * rosserListMainTerm false 6 D 1 L| ≤
        ∑ M_mod ∈ Finset.Icc 1 (30 * D), errMod M_mod := by
      rw [hrew_lhs, hrew_mt]
      refine le_trans (hlist_abs_sub Ts _ _) ?_
      refine hlist_inj_sum Ts (fun T => 30 * T.prod) _ errMod (Finset.Icc 1 (30 * D)) hnd_30
        (fun T hT => ?_) (fun M _ => herr_nn M) (fun T hT => ?_)
      · have h1 := (htuple_props (rosserSublists_sublist false 6 D 1 L hT)).1
        have h2 : T.prod ≤ D := by simpa only [one_mul] using hsupp_false hT
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) h1, Nat.mul_le_mul_left 30 h2⟩
      · rcases htuple_props (rosserSublists_sublist false 6 D 1 L hT) with ⟨hT1, hTcp30, _⟩
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact wTrick_shifted_div_prime_log_approx h2_30 h1_30 hX1 hT1 hTcp30
    linarith only [(abs_le.mp habs).1]
  -- Part 3b: Shifted upper sieve progression bound via pairwise-disjoint fibers `S_q` (`q ∈ P_zy`)
  let S_fiber : ℕ → Finset ℕ := fun q =>
    (Finset.Icc 1 (30 * D)).filter (fun M_mod => q ∣ M_mod ∧ ∀ r ∈ P_zy, r ∣ M_mod → r = q)
  have hS_upper :
      (∑ m ∈ Finset.Icc X (2 * X),
        (∑ q ∈ P_zy,
          richertCappedP3Weight X q *
            (if q ∣ (30 * m + (30 - 1) + 2) then
              rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
            else 0)) * mPrimeLog m) ≤
      (((30 * X + 1 : ℕ) : ℝ) / 8) *
          (∑ q ∈ P_zy,
            richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L) +
        (1 / 2 : ℝ) * ∑ M_mod ∈ Finset.Icc 1 (30 * D), errMod M_mod := by
    have hswap_q :
        (∑ m ∈ Finset.Icc X (2 * X),
          (∑ q ∈ P_zy,
            richertCappedP3Weight X q *
              (if q ∣ (30 * m + (30 - 1) + 2) then
                rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
              else 0)) * mPrimeLog m) =
        ∑ q ∈ P_zy,
          richertCappedP3Weight X q *
            (∑ m ∈ Finset.Icc X (2 * X),
              (if q ∣ (30 * m + (30 - 1) + 2) then
                rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
              else 0) * mPrimeLog m) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hswap_q]
    have hper_q : ∀ q ∈ P_zy,
        richertCappedP3Weight X q *
            (∑ m ∈ Finset.Icc X (2 * X),
              (if q ∣ (30 * m + (30 - 1) + 2) then
                rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
              else 0) * mPrimeLog m) ≤
          (((30 * X + 1 : ℕ) : ℝ) / 8) *
              (richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
                rosserListMainTerm true 6 (D / q) 1 L) +
            (1 / 2 : ℝ) * ∑ M_mod ∈ S_fiber q, errMod M_mod := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
      rcases Finset.mem_Ioc.mp hq_ioc with ⟨hqz, hqy⟩
      have hDq1 : 1 ≤ D / q := Nat.div_pos (le_trans hqy hyD) hq_pr.pos
      let Ts_q := rosserSublists true 6 (D / q) 1 L
      have hrew_q_lhs :
          (∑ m ∈ Finset.Icc X (2 * X),
            (if q ∣ (30 * m + (30 - 1) + 2) then
              rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
            else 0) * mPrimeLog m) =
          (Ts_q.map (fun T =>
            (-1 : ℝ) ^ T.length *
              ∑ m ∈ (Finset.Icc X (2 * X)).filter
                  (fun m => (q * T.prod) ∣ (30 * m + (30 - 1) + 2)),
                mPrimeLog m)).sum := by
        unfold rosserListSieveSum
        change (∑ m ∈ Finset.Icc X (2 * X),
          (if q ∣ (30 * m + (30 - 1) + 2) then (Ts_q.map _).sum else 0) * mPrimeLog m) = _
        have hmul_in : ∀ m : ℕ,
            (if q ∣ (30 * m + (30 - 1) + 2) then
              (Ts_q.map (fun T : List ℕ =>
                if ∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2) then (-1 : ℝ) ^ T.length else 0)).sum
            else 0) * mPrimeLog m =
            (Ts_q.map (fun T : List ℕ =>
              if q ∣ (30 * m + (30 - 1) + 2) ∧ (∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2)) then
                (-1 : ℝ) ^ T.length * mPrimeLog m
              else 0)).sum := by
          intro m
          by_cases hqn : q ∣ (30 * m + (30 - 1) + 2)
          · rw [if_pos hqn, mul_comm, ← hlist_mul]
            apply congrArg List.sum
            refine List.map_congr_left fun T _ => ?_
            dsimp; simp only [hqn, true_and]; split_ifs <;> ring
          · rw [if_neg hqn, zero_mul]
            have hz0 : (Ts_q.map (fun T : List ℕ =>
                if q ∣ (30 * m + (30 - 1) + 2) ∧ (∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2)) then
                  (-1 : ℝ) ^ T.length * mPrimeLog m else 0)) = List.replicate Ts_q.length 0 := by
              rw [← List.map_const']
              refine List.map_congr_left fun T _ => ?_
              simp only [hqn, false_and, ↓reduceIte]
            rw [hz0, List.sum_replicate, nsmul_zero]
        simp_rw [hmul_in]
        rw [hsum_list_comm]
        apply congrArg List.sum
        refine List.map_congr_left fun T hT => ?_
        rcases htuple_props (rosserSublists_sublist true 6 (D / q) 1 L hT) with
          ⟨_, _, hnot_q_T, hdvd_T, _⟩
        have hcop_qT : Nat.Coprime q T.prod := hq_pr.coprime_iff_not_dvd.mpr (hnot_q_T q hq_pr hqz)
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hiff : (q ∣ (30 * m + (30 - 1) + 2) ∧ (∀ p ∈ T, p ∣ (30 * m + (30 - 1) + 2))) ↔
            q * T.prod ∣ (30 * m + (30 - 1) + 2) := by
          rw [hdvd_T]
          exact ⟨fun ⟨h1, h2⟩ => hcop_qT.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans ⟨T.prod, rfl⟩ h, dvd_trans ⟨q, mul_comm _ _⟩ h⟩⟩
        simp only [hiff]
      have hrew_q_mt :
          (((30 * X + 1 : ℕ) : ℝ) / 8) *
              (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L) =
            (Ts_q.map (fun T =>
              (-1 : ℝ) ^ T.length *
                ((((30 * X + 1 : ℕ) : ℝ) / (Nat.totient 30 : ℝ)) *
                  (1 / ((q * T.prod).totient : ℝ))))).sum := by
        rw [htot30, Nat.cast_ofNat]
        unfold rosserListMainTerm
        change (((30 * X + 1 : ℕ) : ℝ) / 8) * (((1 : ℝ) / ((q : ℝ) - 1)) * (Ts_q.map _).sum) = _
        rw [← mul_assoc, ← hlist_mul]
        apply congrArg List.sum
        refine List.map_congr_left fun T hT => ?_
        rcases htuple_props (rosserSublists_sublist true 6 (D / q) 1 L hT) with
          ⟨hT1, _, hnot_q_T, _, htot_T⟩
        have hcop_qT : Nat.Coprime q T.prod := hq_pr.coprime_iff_not_dvd.mpr (hnot_q_T q hq_pr hqz)
        rw [htot_T, Nat.totient_mul hcop_qT, Nat.totient_prime hq_pr, Nat.cast_mul,
          Nat.cast_sub hq_pr.one_le, Nat.cast_one]
        have hqm1 : (q : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
          linarith only [this]
        have htot_ne : (T.prod.totient : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hT1))
        field_simp
      have hnd_30q : (Ts_q.map (fun T => 30 * (q * T.prod))).Nodup := by
        have hcomp : (fun T : List ℕ => 30 * (q * T.prod)) = (fun d => (30 * q) * d) ∘ List.prod := by
          funext T; simp [Function.comp, mul_assoc]
        rw [hcomp, ← List.map_map]
        exact (rosserSublists_map_prod_nodup 6 (D / q) L hpw_L hpr_L true 1).map
          fun d₁ d₂ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) hq_pr.pos) h
      have hsupp_true : ∀ {T : List ℕ}, T ∈ Ts_q → 1 * T.prod ≤ D / q :=
        (rosserSublists_support_le (B := 6) (D := D / q) (by omega) L hpw_L hpos_L).1 hDq1
      have habs_q :
          |(∑ m ∈ Finset.Icc X (2 * X),
              (if q ∣ (30 * m + (30 - 1) + 2) then
                rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
              else 0) * mPrimeLog m) -
            (((30 * X + 1 : ℕ) : ℝ) / 8) *
              (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L)| ≤
          ∑ M_mod ∈ S_fiber q, errMod M_mod := by
        rw [hrew_q_lhs, hrew_q_mt]
        refine le_trans (hlist_abs_sub Ts_q _ _) ?_
        refine hlist_inj_sum Ts_q (fun T => 30 * (q * T.prod)) _ errMod (S_fiber q) hnd_30q
          (fun T hT => ?_) (fun M _ => herr_nn M) (fun T hT => ?_)
        · rcases htuple_props (rosserSublists_sublist true 6 (D / q) 1 L hT) with
            ⟨hT1, _, hnot_q_T, _⟩
          have hTq : T.prod ≤ D / q := by simpa only [one_mul] using hsupp_true hT
          have hqTq : q * T.prod ≤ D := le_trans (Nat.mul_le_mul_left q hTq) (Nat.mul_div_le D q)
          have hpos_M : 1 ≤ 30 * (q * T.prod) := Nat.mul_pos (by omega) (Nat.mul_pos hq_pr.pos hT1)
          dsimp only
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpos_M, Nat.mul_le_mul_left 30 hqTq⟩,
             ⟨30 * T.prod, by ring⟩, fun r hr hr_dvd => ?_⟩
          rcases Finset.mem_filter.mp hr with ⟨hr_ioc, hr_pr⟩
          have hrz : z < r := (Finset.mem_Ioc.mp hr_ioc).1
          have hr_not30 : ¬ (r ∣ 30) := fun hd =>
            Nat.not_coprime_of_dvd_of_dvd hr_pr.one_lt dvd_rfl hd (hcop_p30 hr_pr (by omega))
          rcases hr_pr.dvd_mul.mp hr_dvd with hr30 | hrqT
          · exact absurd hr30 hr_not30
          · rcases hr_pr.dvd_mul.mp hrqT with hrq | hrT
            · exact (hq_pr.eq_one_or_self_of_dvd r hrq).resolve_left hr_pr.ne_one
            · exact absurd hrT (hnot_q_T r hr_pr hrz)
        · rcases htuple_props (rosserSublists_sublist true 6 (D / q) 1 L hT) with ⟨hT1, hTcp30, _⟩
          have hqT1 : 1 ≤ q * T.prod := Nat.mul_pos hq_pr.pos hT1
          have hqT_cp30 : Nat.Coprime (q * T.prod) 30 :=
            (hcop_p30 hq_pr (by omega)).mul_left hTcp30
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact wTrick_shifted_div_prime_log_approx h2_30 h1_30 hX1 hqT1 hqT_cp30
      have hhi_q := (abs_le.mp habs_q).2
      have hmul_w := mul_le_mul_of_nonneg_left
        (by linarith only [hhi_q] :
          (∑ m ∈ Finset.Icc X (2 * X),
            (if q ∣ (30 * m + (30 - 1) + 2) then
              rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
            else 0) * mPrimeLog m) ≤
          (((30 * X + 1 : ℕ) : ℝ) / 8) *
            (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L) +
          ∑ M_mod ∈ S_fiber q, errMod M_mod)
        (hw_bounds q).1
      have herr_q_nn : 0 ≤ ∑ M_mod ∈ S_fiber q, errMod M_mod :=
        Finset.sum_nonneg fun M _ => herr_nn M
      have hw_err := mul_le_mul_of_nonneg_right (hw_bounds q).2 herr_q_nn
      linarith only [hmul_w, hw_err,
        show richertCappedP3Weight X q *
            ((((30 * X + 1 : ℕ) : ℝ) / 8) *
              (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 6 (D / q) 1 L) +
            ∑ M_mod ∈ S_fiber q, errMod M_mod) =
          (((30 * X + 1 : ℕ) : ℝ) / 8) *
            (richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
              rosserListMainTerm true 6 (D / q) 1 L) +
          richertCappedP3Weight X q * ∑ M_mod ∈ S_fiber q, errMod M_mod by ring]
    have hdisj_fibers : (P_zy : Set ℕ).PairwiseDisjoint S_fiber := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (S_fiber q₁) (S_fiber q₂)
      rw [Finset.disjoint_left]
      intro M_mod h1 h2
      have hq₁_dvd : q₁ ∣ M_mod := (Finset.mem_filter.mp h1).2.1
      have huniq₂ := (Finset.mem_filter.mp h2).2.2
      exact hne (huniq₂ q₁ hq₁ hq₁_dvd)
    have hfibers_sum :
        (∑ q ∈ P_zy, ∑ M_mod ∈ S_fiber q, errMod M_mod) ≤
          ∑ M_mod ∈ Finset.Icc 1 (30 * D), errMod M_mod := by
      rw [← Finset.sum_biUnion hdisj_fibers]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun M_mod hM => ?_) (fun M _ _ => herr_nn M)
      rcases Finset.mem_biUnion.mp hM with ⟨q, _, hMq⟩
      exact (Finset.mem_filter.mp hMq).1
    have hsum_q := Finset.sum_le_sum hper_q
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_q
    have hmul_half := mul_le_mul_of_nonneg_left hfibers_sum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [hsum_q, hmul_half]
  -- Combine `hS_lower` and `hS_upper`
  have hwt_split :
      (∑ m ∈ Finset.Icc X (2 * X), wt m) =
        (∑ m ∈ Finset.Icc X (2 * X),
          rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) * mPrimeLog m) -
        (∑ m ∈ Finset.Icc X (2 * X),
          (∑ q ∈ P_zy,
            richertCappedP3Weight X q *
              (if q ∣ (30 * m + (30 - 1) + 2) then
                rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
              else 0)) * mPrimeLog m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp [wt]; ring
  refine ⟨hpt_not_rough, hpt_rough, ?_⟩
  rw [hwt_split]
  linarith only [hS_lower, hS_upper]

private def p3AbsSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => |x| + p3AbsSum xs

private lemma p3AbsSum_nonneg : ∀ bs : List ℝ, 0 ≤ p3AbsSum bs
  | [] => le_rfl
  | x :: xs => add_nonneg (abs_nonneg x) (p3AbsSum_nonneg xs)

private lemma le_p3AbsSum_of_mem : ∀ {b : ℝ} {bs : List ℝ}, b ∈ bs → b ≤ p3AbsSum bs
  | b, x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_trans (le_abs_self b) (le_add_of_nonneg_right (p3AbsSum_nonneg xs))
    · exact le_trans (le_p3AbsSum_of_mem hmem) (le_add_of_nonneg_left (abs_nonneg x))

private lemma exists_nat_ge100_and_forall_le_log (N : ℕ) (bs : List ℝ) :
    ∃ X : ℕ, 100 ≤ X ∧ N ≤ X ∧ ∀ b ∈ bs, b ≤ Real.log (X : ℝ) := by
  let L : ℝ := p3AbsSum bs
  obtain ⟨X_raw, hX_raw⟩ := exists_nat_gt (Real.exp L)
  refine ⟨max X_raw (max 100 N), le_trans (le_max_left 100 N) (le_max_right _ _),
    le_trans (le_max_right 100 N) (le_max_right _ _), fun b hb => ?_⟩
  have hexp : Real.exp L < ((max X_raw (max 100 N) : ℕ) : ℝ) :=
    lt_of_lt_of_le hX_raw (by exact_mod_cast le_max_left X_raw (max 100 N))
  have hlt : L < Real.log ((max X_raw (max 100 N) : ℕ) : ℝ) := by
    rw [← Real.log_exp L]
    exact Real.log_lt_log (Real.exp_pos L) hexp
  exact le_of_lt (lt_of_le_of_lt (le_p3AbsSum_of_mem hb) hlt)

/-- Non-squarefree `z`-rough pruning bound for `W = 30`, `z = ⌊X^(3 / 50)⌋`:
bounds `∑_{m ∈ BadSq} wt m < (c₀ / 2) * X / ln X` cleanly outside the main proof context. -/
private lemma rosser_richert_badSq_sum_lt
    {X z : ℕ} {C_sq c₀ K_bad_const : ℝ} {wt : ℕ → ℝ}
    (hX100 : 100 ≤ X)
    (hLX_1M : 1000000 ≤ Real.log (X : ℝ))
    (hz_eq : z = Nat.floor ((X : ℝ) ^ (3 / 50 : ℝ)))
    (hz10k : 10000 ≤ z)
    (hX350_ge : (20002 : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ))
    (hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ) ≤ (z : ℝ))
    (hCsq_pos : 0 < C_sq)
    (hCsq_bound : ∀ y : ℝ, 1 ≤ y → (1 + Real.log y) ^ (2 : ℝ) ≤ C_sq * y ^ (1 / 50 : ℝ))
    (hc₀_pos : 0 < c₀)
    (hKbad_eq : K_bad_const = (4 : ℝ) ^ (19 : ℕ) * (56 * C_sq))
    (hX_bad : 2 * K_bad_const / c₀ + 1 ≤ (X : ℝ) ^ (1 / 25 : ℝ))
    (hpt_rough_hi : ∀ m : ℕ, z < (30 * m + (30 - 1) + 2).minFac →
      wt m ≤ (if Nat.Prime (30 * m + (30 - 1)) then Real.log ((30 * m + (30 - 1) : ℕ) : ℝ) else 0)) :
    (∑ m ∈ (Finset.Icc X (2 * X)).filter
        (fun m => z < (30 * m + (30 - 1) + 2).minFac ∧ ¬ Squarefree (30 * m + (30 - 1) + 2)),
      wt m) < (c₀ / 2) * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hLX_pos : 0 < Real.log (X : ℝ) := by linarith only [hLX_1M]
  have hW30_eq : (30 : ℕ) = ∏ p ∈ (Finset.Icc 2 5).filter Nat.Prime, p := by decide
  have hMom19 : 4 * 30 * X < (z + 1) ^ (19 + 1) := by
    have hz1_gt : (X : ℝ) ^ (3 / 50 : ℝ) < ((z + 1 : ℕ) : ℝ) := by
      rw [hz_eq]; push_cast; exact Nat.lt_floor_add_one _
    have hpow20 : (X : ℝ) ^ (6 / 5 : ℝ) < (((z + 1) ^ 20 : ℕ) : ℝ) := by
      have hexp : (6 / 5 : ℝ) = (3 / 50 : ℝ) * ((20 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_mul (le_of_lt hX_pos), Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_left₀ hz1_gt (Real.rpow_nonneg (le_of_lt hX_pos) _) (by omega)
    have h120_le : (120 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) :=
      le_trans (by norm_num : (120 : ℝ) ≤ 20002)
        (le_trans hX350_ge (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hr : ((4 * 30 * X : ℕ) : ℝ) < (((z + 1) ^ 20 : ℕ) : ℝ) := by
      calc ((4 * 30 * X : ℕ) : ℝ) = 120 * (X : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h120_le (le_of_lt hX_pos)
        _ = (X : ℝ) ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ < (((z + 1) ^ 20 : ℕ) : ℝ) := hpow20
    exact_mod_cast hr
  have hw1_eq : ∀ n : ℕ, shiftedSelberg1DWeight 1 30 (fun _ => 1) n = 1 := by
    intro n
    have hS1 : sqfreeCoprimeFinset 1 30 = {1} := by
      ext d; simp only [sqfreeCoprimeFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, Nat.coprime_one_left 30⟩⟩
    unfold shiftedSelberg1DWeight
    rw [hS1, Finset.sum_singleton, if_pos (one_dvd n), one_pow]
  let BadSq := (Finset.Icc X (2 * X)).filter
    (fun m => z < (30 * m + (30 - 1) + 2).minFac ∧ ¬ Squarefree (30 * m + (30 - 1) + 2))
  have hpt_bad : ∀ m ∈ BadSq,
      wt m ≤ shiftedSelberg1DWeight 1 30 (fun _ => 1) (30 * m + (30 - 1) + 2) *
        (if Nat.Prime (30 * m + (30 - 1)) then Real.log ((30 * m + (30 - 1) : ℕ) : ℝ) else 0) := by
    intro m hm
    rw [hw1_eq, one_mul]
    exact hpt_rough_hi m (Finset.mem_filter.mp hm).2.1
  have hprune := shifted_rough_nonSquarefree_sum_le (w := 5) (z₀ := z) (R := 1) (W := 30)
    (X := X) (M_om := 19) (Λ_max := 1) (lam := fun _ => 1)
    le_rfl (by omega) le_rfl (by omega) hW30_eq hMom19 zero_le_one (fun _ => by norm_num)
  have hBad_raw := le_trans (Finset.sum_le_sum hpt_bad) hprune
  have hlog90 : Real.log ((3 * 30 * X : ℕ) : ℝ) * Real.log (X : ℝ) ≤ 4 * C_sq * (X : ℝ) ^ (1 / 50 : ℝ) := by
    have hl90 : Real.log ((3 * 30 * X : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
      have h1 : ((3 * 30 * X : ℕ) : ℝ) = (90 : ℝ) * (X : ℝ) := by push_cast; ring
      rw [h1, Real.log_mul (by norm_num) (ne_of_gt hX_pos)]
      have h90 : Real.log (90 : ℝ) ≤ 100 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 90)
        linarith only [this]
      linarith only [h90, hLX_1M]
    have h1_LX : Real.log (X : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by linarith only [hLX_1M]
    have hsq2 : (1 + Real.log (X : ℝ)) ^ (2 : ℕ) ≤ C_sq * (X : ℝ) ^ (1 / 50 : ℝ) := by
      have h := hCsq_bound (X : ℝ) hX_ge1
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc Real.log ((3 * 30 * X : ℕ) : ℝ) * Real.log (X : ℝ)
        ≤ (2 * (1 + Real.log (X : ℝ))) * (2 * (1 + Real.log (X : ℝ))) :=
          mul_le_mul hl90 h1_LX (le_of_lt hLX_pos) (by linarith only [hLX_1M])
      _ = 4 * (1 + Real.log (X : ℝ)) ^ (2 : ℕ) := by ring
      _ ≤ 4 * (C_sq * (X : ℝ) ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left hsq2 (by norm_num)
      _ = 4 * C_sq * (X : ℝ) ^ (1 / 50 : ℝ) := by ring
  have hXz : (X : ℝ) / (z : ℝ) + Real.sqrt ((4 * 30 * X : ℕ) : ℝ) ≤ 14 * (X : ℝ) ^ (47 / 50 : ℝ) := by
    have h1 : (X : ℝ) / (z : ℝ) ≤ 2 * (X : ℝ) ^ (47 / 50 : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      calc (X : ℝ) = (X : ℝ) ^ ((47 / 50 : ℝ) + (3 / 50 : ℝ)) := by norm_num [Real.rpow_one]
        _ = (X : ℝ) ^ (47 / 50 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ) := Real.rpow_add hX_pos _ _
        _ = 2 * (X : ℝ) ^ (47 / 50 : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ)) := by ring
        _ ≤ 2 * (X : ℝ) ^ (47 / 50 : ℝ) * (z : ℝ) :=
            mul_le_mul_of_nonneg_left hz_half (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hX_pos) _))
    have h2 : Real.sqrt ((4 * 30 * X : ℕ) : ℝ) ≤ 12 * (X : ℝ) ^ (47 / 50 : ℝ) := by
      have hs1 : Real.sqrt ((4 * 30 * X : ℕ) : ℝ) ≤ 12 * Real.sqrt (X : ℝ) := by
        rw [show ((4 * 30 * X : ℕ) : ℝ) = 120 * (X : ℝ) by push_cast; ring,
          Real.sqrt_mul (by norm_num)]
        have hs120 : Real.sqrt (120 : ℝ) ≤ 12 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right hs120 (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_rpow (X : ℝ)] at hs1
      exact le_trans hs1 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 47 / 50)) (by norm_num))
    linarith only [h1, h2]
  have hprod_bad :
      (∑ m ∈ BadSq, wt m) * Real.log (X : ℝ) ≤ K_bad_const * (X : ℝ) ^ (24 / 25 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hBad_raw (le_of_lt hLX_pos)
    have h4_19_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (19 : ℕ) := pow_nonneg (by norm_num) 19
    have h4C_nn : 0 ≤ (4 : ℝ) ^ (19 : ℕ) * (4 * C_sq * (X : ℝ) ^ (1 / 50 : ℝ)) :=
      mul_nonneg h4_19_nn (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCsq_pos))
        (Real.rpow_nonneg (le_of_lt hX_pos) _))
    have hXz_nn : 0 ≤ (X : ℝ) / (z : ℝ) + Real.sqrt ((4 * 30 * X : ℕ) : ℝ) :=
      add_nonneg (div_nonneg (le_of_lt hX_pos) (Nat.cast_nonneg z)) (Real.sqrt_nonneg _)
    calc (∑ m ∈ BadSq, wt m) * Real.log (X : ℝ)
        ≤ ((4 : ℝ) ^ (19 : ℕ) * 1 ^ 2 * Real.log ((3 * 30 * X : ℕ) : ℝ) *
            ((X : ℝ) / (z : ℝ) + Real.sqrt ((4 * 30 * X : ℕ) : ℝ))) * Real.log (X : ℝ) := hm
      _ = (4 : ℝ) ^ (19 : ℕ) * (Real.log ((3 * 30 * X : ℕ) : ℝ) * Real.log (X : ℝ)) *
            ((X : ℝ) / (z : ℝ) + Real.sqrt ((4 * 30 * X : ℕ) : ℝ)) := by ring
      _ ≤ (4 : ℝ) ^ (19 : ℕ) * (4 * C_sq * (X : ℝ) ^ (1 / 50 : ℝ)) *
            (14 * (X : ℝ) ^ (47 / 50 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog90 h4_19_nn) hXz hXz_nn h4C_nn
      _ = K_bad_const * ((X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (47 / 50 : ℝ)) := by
          rw [hKbad_eq]; ring
      _ = K_bad_const * (X : ℝ) ^ (24 / 25 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
  have hKbad_lt : K_bad_const * (X : ℝ) ^ (24 / 25 : ℝ) < (c₀ / 2) * (X : ℝ) := by
    have hstrict : 2 * K_bad_const / c₀ < (X : ℝ) ^ (1 / 25 : ℝ) := by linarith only [hX_bad]
    have hm := (div_lt_iff₀ hc₀_pos).mp hstrict
    have hm2 := mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hX_pos (24 / 25 : ℝ))
    have hpow1 : (X : ℝ) ^ (1 / 25 : ℝ) * (X : ℝ) ^ (24 / 25 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, show (1 / 25 : ℝ) + 24 / 25 = 1 by norm_num, Real.rpow_one]
    have halg : ((X : ℝ) ^ (1 / 25 : ℝ) * c₀) * (X : ℝ) ^ (24 / 25 : ℝ) =
        c₀ * ((X : ℝ) ^ (1 / 25 : ℝ) * (X : ℝ) ^ (24 / 25 : ℝ)) := by ring
    rw [halg, hpow1] at hm2
    linarith only [hm2]
  exact (lt_div_iff₀ hLX_pos).mpr (lt_of_le_of_lt hprod_bad hKbad_lt)

/-- **Breaking `θ = 1 / 2` to Squarefree `(p, P_3)` Under `BombieriVinogradovTheorem` Alone**:
Replacing the `R^2 ≤ D` 1D Selberg lower sieve (which capped `BombieriVinogradovTheorem` at `(p, P_4)`)
by our degree-`6` combinatorial Rosser linear lower/upper sieves (`d ≤ D = ⌊X^(499 / 1000)⌋`) and
Richert's capped piecewise linear `P_3` weight `w(q) = max(0, min(1 / 2, (33 / 25)(11 / 25 - ln q / ln X)))`
on `z = ⌊X^(3 / 50)⌋ < q ≤ y = ⌊X^(11 / 25)⌋` proves that `BombieriVinogradovTheorem` (`θ = 1 / 2`)
alone yields infinitely many primes `p` such that:
- `Squarefree (p + 2)`,
- `(p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ)`, and
- `primeOmega (p + 2) ≤ 3` (`(p, P_3)`). -/
theorem almostPrimeTwins_squarefree_P3_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 3 := by
  intro N
  obtain ⟨B_BV, hB_nn, C_BV, hC_pos, hBV_all⟩ := hBV 3 (by norm_num : (0 : ℝ) < 3)
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by norm_num : (0 : ℝ) < 1 / 2000)
  obtain ⟨C_sq, hCsq_pos, hCsq_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := (2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 50)
  have hlog5_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ, c₀ = (3 / 200 : ℝ) * Real.exp (-16 / Real.log 5) * Real.log 5 := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  obtain ⟨K_bad_const, hKbad_eq⟩ : ∃ K : ℝ, K = (4 : ℝ) ^ (19 : ℕ) * (56 * C_sq) := ⟨_, rfl⟩
  have hKbad_pos : 0 < K_bad_const := by
    rw [hKbad_eq]; exact mul_pos (pow_pos (by norm_num) 19) (mul_pos (by norm_num) hCsq_pos)
  obtain ⟨X, hX100, hXN, hX_bounds⟩ := exists_nat_ge100_and_forall_le_log N
    [1000000,
     ((100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) / (Real.log 5) ^ (5 : ℕ) + 1) / (3 / 50 : ℝ),
     ((3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 + 1) / (3 / 50 : ℝ),
     Real.log (30 * C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) + 1) / (1 / 2000 : ℝ),
     Real.sqrt (720 * C_BV / c₀) + 1,
     Real.log (2 * K_bad_const / c₀ + 1) / (1 / 25 : ℝ),
     Real.log (2 * (90 : ℝ) ^ (1 / 20 : ℝ) + 1) / (1 / 100 : ℝ),
     Real.log (20002 : ℝ) / (3 / 50 : ℝ)]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  let L_X : ℝ := Real.log (X : ℝ)
  have hLX_1M : 1000000 ≤ L_X := hX_bounds _ (by simp)
  have hL_RegA :
      ((100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) / (Real.log 5) ^ (5 : ℕ) + 1) / (3 / 50 : ℝ) ≤
        L_X := hX_bounds _ (by simp)
  have hL_RegB :
      ((3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 + 1) / (3 / 50 : ℝ) ≤
        L_X := hX_bounds _ (by simp)
  have hL_mod :
      Real.log (30 * C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) + 1) / (1 / 2000 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_BV : Real.sqrt (720 * C_BV / c₀) + 1 ≤ L_X := hX_bounds _ (by simp)
  have hL_bad : Real.log (2 * K_bad_const / c₀ + 1) / (1 / 25 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_rough : Real.log (2 * (90 : ℝ) ^ (1 / 20 : ℝ) + 1) / (1 / 100 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_20k : Real.log (20002 : ℝ) / (3 / 50 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  clear hX_bounds
  have hexp_bound : ∀ {K δ : ℝ}, 0 < K → 0 < δ → Real.log K / δ ≤ L_X → K ≤ (X : ℝ) ^ δ := by
    intro K δ hK hδ hle
    have h1 : Real.log K ≤ Real.log (X : ℝ) * δ := (div_le_iff₀ hδ).mp hle
    conv_lhs => rw [← Real.exp_log hK]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h1
  -- Parameters `D = ⌊X^(499 / 1000)⌋`, `z = ⌊X^(3 / 50)⌋`, `y = ⌊X^(11 / 25)⌋`
  let D : ℕ := Nat.floor ((X : ℝ) ^ (499 / 1000 : ℝ))
  let z : ℕ := Nat.floor ((X : ℝ) ^ (3 / 50 : ℝ))
  let y : ℕ := Nat.floor ((X : ℝ) ^ (11 / 25 : ℝ))
  let L : List ℕ := ((Finset.Ioc 5 z).filter Nat.Prime).sort (· ≥ ·)
  let P_zy : Finset ℕ := (Finset.Ioc z y).filter Nat.Prime
  have hX350_ge : (20002 : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) :=
    hexp_bound (by norm_num) (by norm_num) hL_20k
  have hz10k : 10000 ≤ z := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 50 : ℝ))
    have h1 : (10000 : ℝ) < (z : ℝ) := by dsimp [z]; linarith only [hfl, hX350_ge]
    exact le_of_lt (by exact_mod_cast h1)
  have hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ) ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 50 : ℝ))
    dsimp [z]; linarith only [hfl, hX350_ge]
  have hlogz_lo : (3 / 50 : ℝ) * L_X - 1 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _)) hz_half
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)),
      Real.log_rpow hX_pos, show Real.log (1 / 2 : ℝ) = - Real.log 2 by rw [one_div, Real.log_inv]] at h1
    dsimp [L_X] at *; linarith only [h1, Real.log_two_lt_d9]
  have hRegA :
      (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) ≤
        Real.log (z : ℝ) * (Real.log 5) ^ (5 : ℕ) := by
    have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 50)).mp hL_RegA
    have h2 : (100000 : ℝ) ^ (6 : ℕ) * Real.exp (5 * (16 / Real.log 5 + 1)) / (Real.log 5) ^ (5 : ℕ) ≤
        Real.log (z : ℝ) := by linarith only [hm, hlogz_lo]
    exact (div_le_iff₀ (pow_pos hlog5_pos 5)).mp h2
  have hRegB :
      (3000 : ℝ) ^ (3 : ℕ) * (Real.exp (16 / Real.log 5)) ^ (3 : ℕ) * Real.log 5 ≤
        Real.log (z : ℝ) := by
    have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 50)).mp hL_RegB
    linarith only [hm, hlogz_lo]
  clear hL_RegA hL_RegB
  rcases richertCappedP3Weight_rosser_B6_upper_partition_le
      hX100 hLX_1M rfl rfl rfl hz10k hRegA hRegB with
    ⟨_, _, hz_lt_zc, hzc_lt_z2, hz2_lt_y, hy_le_D, _, hlogz_hi, _, _, _, _, _, _, _, _, hlogD_lo, _⟩
  have hzy : z < y := lt_trans (lt_trans hz_lt_zc hzc_lt_z2) hz2_lt_y
  have hUpper_mt := richertCappedP3Weight_rosser_B6_upper_sum_le
    hX100 hLX_1M rfl rfl rfl hz10k hRegA hRegB
  have hLower_mt := rosser_B6_lower_mainTerm (D := D) (z := z) (L_X := L_X)
    (by omega) (le_trans (le_of_lt hzy) hy_le_D) (by linarith only [hLX_1M])
    hlogz_lo hlogz_hi hlogD_lo hRegA hRegB
  clear hRegA hRegB
  change (∑ q ∈ P_zy, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
      rosserListMainTerm true 6 (D / q) 1 L) ≤ (971 / 1000 : ℝ) * rosserPrimeDensity L at hUpper_mt
  change (39 / 40 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 6 D 1 L at hLower_mt
  -- Main-term gap `≥ c₀ * X / ln X`!
  have hVL_lo := (rosserPrimeDensity_filter_le_ratio_and_pos (w := 5) (z := z) (by omega) (by omega)).2.1
  change Real.exp (-16 / Real.log 5) * (Real.log 5 / Real.log (z : ℝ)) ≤ rosserPrimeDensity L at hVL_lo
  have hLX_pos : 0 < L_X := by linarith only [hLX_1M]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_lo, hLX_1M]
  have hmain_gap :
      c₀ * (X : ℝ) / L_X ≤
        (((30 * X + 1 : ℕ) : ℝ) / 8) *
          (rosserListMainTerm false 6 D 1 L -
            ∑ q ∈ P_zy,
              richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
                rosserListMainTerm true 6 (D / q) 1 L) := by
    have hdiff_mt : (4 / 1000 : ℝ) * rosserPrimeDensity L ≤
        rosserListMainTerm false 6 D 1 L -
          ∑ q ∈ P_zy, richertCappedP3Weight X q * ((1 : ℝ) / ((q : ℝ) - 1)) *
            rosserListMainTerm true 6 (D / q) 1 L := by
      linarith only [hLower_mt, hUpper_mt]
    have hVL_LX : Real.exp (-16 / Real.log 5) * (Real.log 5 / L_X) ≤ rosserPrimeDensity L :=
      le_trans
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (le_of_lt hlog5_pos) hlogz_pos (by linarith only [hlogz_hi, hLX_1M]))
          (le_of_lt (Real.exp_pos _)))
        hVL_lo
    have h30X : (30 / 8 : ℝ) * (X : ℝ) ≤ ((30 * X + 1 : ℕ) : ℝ) / 8 := by
      have : (30 : ℝ) * (X : ℝ) ≤ ((30 * X + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith only [this]
    calc c₀ * (X : ℝ) / L_X
        = ((30 / 8 : ℝ) * (X : ℝ)) *
            ((4 / 1000 : ℝ) * (Real.exp (-16 / Real.log 5) * (Real.log 5 / L_X))) := by
          rw [hc₀_eq]; ring
      _ ≤ (((30 * X + 1 : ℕ) : ℝ) / 8) * ((4 / 1000 : ℝ) * rosserPrimeDensity L) :=
          mul_le_mul h30X (mul_le_mul_of_nonneg_left hVL_LX (by norm_num))
            (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff_mt (by positivity)
  -- Bombieri–Vinogradov error bound `≤ (c₀ / 2) * X / L_X`
  let Y₂ : ℝ := ((2 * 30 * X + (30 - 1) : ℕ) : ℝ)
  let Y₁ : ℝ := ((30 * X + (30 - 1) - 1 : ℕ) : ℝ)
  have hBV_at_Y : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 120 * (X : ℝ) →
      (∑ M_mod ∈ Finset.Icc 1 (30 * D), maxChebyshevThetaAPError Y M_mod) ≤
        (120 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by
    intro Y hXY hY_hi
    have hY2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
    have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY2
    have hKmod_X : 30 * C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) + 1 ≤ (X : ℝ) ^ (1 / 2000 : ℝ) :=
      hexp_bound (by positivity) (by norm_num) hL_mod
    have hD_le : (D : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (le_of_lt hX_pos) _)
    have hlogB_pos : 0 < (1 + Real.log Y) ^ B_BV :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hY1)) _
    have hlogB_Y : (1 + Real.log Y) ^ B_BV ≤ C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ) := by
      calc (1 + Real.log Y) ^ B_BV ≤ C_B * Y ^ (1 / 2000 : ℝ) := hCB_bound Y hY1
        _ ≤ C_B * (120 * (X : ℝ)) ^ (1 / 2000 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith only [hY1]) hY_hi (by norm_num)) (le_of_lt hCB_pos)
        _ = C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hX_pos)]; ring
    have h30D_prod : ((30 * D : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV ≤ Y ^ (1 / 2 : ℝ) := by
      have h30_CB : 30 * C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := by
        linarith only [hKmod_X]
      calc ((30 * D : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV
          ≤ (30 * (X : ℝ) ^ (499 / 1000 : ℝ)) *
              (C_B * (120 : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hD_le (by norm_num)) hlogB_Y
              (le_of_lt hlogB_pos) (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hX_pos) _))
        _ = (30 * C_B * (120 : ℝ) ^ (1 / 2000 : ℝ)) *
              ((X : ℝ) ^ (499 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (1 / 2000 : ℝ) * ((X : ℝ) ^ (499 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) :=
            mul_le_mul_of_nonneg_right h30_CB (by positivity)
        _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 2; norm_num
        _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (le_of_lt hX_pos) hXY (by norm_num)
    have hfl : 30 * D ≤ Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV) :=
      Nat.le_floor ((le_div_iff₀ hlogB_pos).mpr h30D_prod)
    have hsub : Finset.Icc 1 (30 * D) ⊆
        Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)) :=
      fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hfl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
    have h2 := hBV_all Y hY2
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    have hLX_le_Y : L_X ≤ 1 + Real.log Y := by
      have : L_X ≤ Real.log Y := Real.log_le_log hX_pos hXY
      linarith only [this]
    calc (∑ M_mod ∈ Finset.Icc 1 (30 * D), maxChebyshevThetaAPError Y M_mod)
        ≤ C_BV * Y / (1 + Real.log Y) ^ (3 : ℕ) := le_trans h1 h2
      _ ≤ C_BV * (120 * (X : ℝ)) / L_X ^ (3 : ℕ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hY_hi (le_of_lt hC_pos))
            (pow_pos hLX_pos 3) (pow_le_pow_left₀ (le_of_lt hLX_pos) hLX_le_Y 3)
      _ = (120 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by ring
  have hBV_err_le :
      (3 / 2 : ℝ) *
          (∑ M_mod ∈ Finset.Icc 1 (30 * D),
            (maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod)) ≤
        (c₀ / 2) * (X : ℝ) / L_X := by
    have hY₁_lo : (X : ℝ) ≤ Y₁ := by dsimp [Y₁]; exact_mod_cast (by omega : X ≤ 30 * X + (30 - 1) - 1)
    have hY₁_hi : Y₁ ≤ 120 * (X : ℝ) := by
      dsimp [Y₁]
      calc ((30 * X + (30 - 1) - 1 : ℕ) : ℝ) ≤ ((120 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 30 * X + (30 - 1) - 1 ≤ 120 * X)
        _ = 120 * (X : ℝ) := by push_cast; ring
    have hY₂_lo : (X : ℝ) ≤ Y₂ := by dsimp [Y₂]; exact_mod_cast (by omega : X ≤ 2 * 30 * X + (30 - 1))
    have hY₂_hi : Y₂ ≤ 120 * (X : ℝ) := by
      dsimp [Y₂]
      calc ((2 * 30 * X + (30 - 1) : ℕ) : ℝ) ≤ ((120 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * 30 * X + (30 - 1) ≤ 120 * X)
        _ = 120 * (X : ℝ) := by push_cast; ring
    have he₂ := hBV_at_Y Y₂ hY₂_lo hY₂_hi
    have he₁ := hBV_at_Y Y₁ hY₁_lo hY₁_hi
    rw [Finset.sum_add_distrib]
    have htot360 :
        (3 / 2 : ℝ) *
            ((∑ M_mod ∈ Finset.Icc 1 (30 * D), maxChebyshevThetaAPError Y₂ M_mod) +
             (∑ M_mod ∈ Finset.Icc 1 (30 * D), maxChebyshevThetaAPError Y₁ M_mod)) ≤
          (360 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by
      have h1 := add_le_add he₂ he₁
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith only [h2,
        show (3 / 2 : ℝ) * ((120 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) +
            (120 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ)) =
          (360 * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) by ring]
    have hsq_ge : 720 * C_BV / c₀ ≤ L_X ^ (2 : ℕ) := by
      have h1 : Real.sqrt (720 * C_BV / c₀) ≤ L_X := by linarith only [hL_BV]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hc₀_pos))] at h2
    have h720 : 360 * C_BV ≤ (c₀ / 2) * L_X ^ (2 : ℕ) := by
      have hm := (div_le_iff₀ hc₀_pos).mp hsq_ge
      linarith only [hm]
    refine le_trans htot360 ?_
    rw [div_le_div_iff₀ (pow_pos hLX_pos 3) hLX_pos]
    have hm := mul_le_mul_of_nonneg_right h720 (mul_nonneg (le_of_lt hX_pos) (le_of_lt hLX_pos))
    linarith only [hm, show ((c₀ / 2) * L_X ^ (2 : ℕ)) * ((X : ℝ) * L_X) =
      (c₀ / 2) * (X : ℝ) * L_X ^ (3 : ℕ) by ring]
  -- Invoke `rosser_richert_injective_bv_transfer` and prune `BadSq`
  rcases rosser_richert_injective_bv_transfer (X := X) (D := D) (z := z) (y := y)
      (by omega) (by omega) hzy hy_le_D with
    ⟨hpt_not_rough, hpt_rough, htransfer_lo⟩
  let mPrimeLog : ℕ → ℝ := fun m =>
    if Nat.Prime (30 * m + (30 - 1)) then Real.log ((30 * m + (30 - 1) : ℕ) : ℝ) else 0
  let wt : ℕ → ℝ := fun m =>
    (rosserListSieveSum false 6 D 1 L (30 * m + (30 - 1) + 2) -
      ∑ q ∈ P_zy,
        richertCappedP3Weight X q *
          (if q ∣ (30 * m + (30 - 1) + 2) then
            rosserListSieveSum true 6 (D / q) 1 L (30 * m + (30 - 1) + 2)
          else 0)) * mPrimeLog m
  have hsum_all_lo : (c₀ / 2) * (X : ℝ) / L_X ≤ ∑ m ∈ Finset.Icc X (2 * X), wt m := by
    have h1 : (c₀ / 2) * (X : ℝ) / L_X = c₀ * (X : ℝ) / L_X - (c₀ / 2) * (X : ℝ) / L_X := by ring
    linarith only [htransfer_lo, hmain_gap, hBV_err_le, h1]
  let BadSq := (Finset.Icc X (2 * X)).filter
    (fun m => z < (30 * m + (30 - 1) + 2).minFac ∧ ¬ Squarefree (30 * m + (30 - 1) + 2))
  have hX_bad : 2 * K_bad_const / c₀ + 1 ≤ (X : ℝ) ^ (1 / 25 : ℝ) :=
    hexp_bound (add_pos (div_pos (mul_pos (by norm_num) hKbad_pos) hc₀_pos) zero_lt_one) (by norm_num) hL_bad
  have hBadSq_lt : (∑ m ∈ BadSq, wt m) < (c₀ / 2) * (X : ℝ) / L_X :=
    rosser_richert_badSq_sum_lt hX100 hLX_1M rfl hz10k hX350_ge hz_half
      hCsq_pos hCsq_bound hc₀_pos hKbad_eq hX_bad (fun m hm => (hpt_rough m hm).2)
  -- Extract `m ∈ Good` with `0 < wt m`!
  let Good := (Finset.Icc X (2 * X)).filter (fun m => m ∉ BadSq)
  have hGood_pos : 0 < ∑ m ∈ Good, wt m := by
    have hBad_eq : BadSq = (Finset.Icc X (2 * X)).filter (fun m => m ∈ BadSq) := by
      ext m; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
    have hsplit : (∑ m ∈ Finset.Icc X (2 * X), wt m) = (∑ m ∈ BadSq, wt m) + (∑ m ∈ Good, wt m) := by
      conv_rhs => enter [1]; rw [hBad_eq]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc X (2 * X)) (fun m => m ∈ BadSq) wt).symm
    linarith only [hsum_all_lo, hsplit, hBadSq_lt]
  obtain ⟨m, hm_good, hm_wt_pos⟩ : ∃ m ∈ Good, 0 < wt m := by
    by_contra hall; push_neg at hall
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hGood_pos (Finset.sum_nonpos hall))
  rcases Finset.mem_filter.mp hm_good with ⟨hm_icc, hm_not_bad⟩
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
  let p : ℕ := 30 * m + (30 - 1)
  have hp_ge_N : N ≤ p := by dsimp [p]; omega
  have hp_pr : Nat.Prime p := by
    by_contra hnot
    have h0 : mPrimeLog m = 0 := if_neg hnot
    dsimp [wt] at hm_wt_pos
    rw [h0, mul_zero] at hm_wt_pos
    exact lt_irrefl _ hm_wt_pos
  have hz_lt_minFac : z < (p + 2).minFac := by
    by_contra hle; push_neg at hle
    exact not_lt_of_ge (hpt_not_rough m hle) hm_wt_pos
  have hp2_sf : Squarefree (p + 2) := by
    by_contra hnot_sf
    exact hm_not_bad (Finset.mem_filter.mpr ⟨hm_icc, hz_lt_minFac, hnot_sf⟩)
  -- Upgrade `z < (p + 2).minFac` to `(p : ℝ) ^ (1 / 20) < ((p + 2).minFac : ℝ)`
  have hp_rough : (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) := by
    have hp_le_90X : (p : ℝ) ≤ 90 * (X : ℝ) := by
      have hn : p ≤ 90 * X := by dsimp [p]; omega
      calc (p : ℝ) ≤ ((90 * X : ℕ) : ℝ) := by exact_mod_cast hn
        _ = 90 * (X : ℝ) := by push_cast; ring
    have hKr_X : 2 * (90 : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
      hexp_bound (by positivity) (by norm_num) hL_rough
    have h90_lt : (90 : ℝ) ^ (1 / 20 : ℝ) < (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
      linarith only [hKr_X]
    calc (p : ℝ) ^ (1 / 20 : ℝ)
        ≤ (90 * (X : ℝ)) ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_90X (by norm_num)
      _ = (90 : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) :=
          Real.mul_rpow (by norm_num) (le_of_lt hX_pos)
      _ < ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) * (X : ℝ) ^ (1 / 20 : ℝ) :=
          mul_lt_mul_of_pos_right h90_lt (Real.rpow_pos_of_pos hX_pos _)
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (z : ℝ) := hz_half
      _ < ((p + 2).minFac : ℝ) := by exact_mod_cast hz_lt_minFac
  -- Deduce `primeOmega (p + 2) ≤ 3` via `richertCappedP3Weight_combinatorial_cover`
  have hp2_omega3 : primeOmega (p + 2) ≤ 3 := by
    by_contra hgt3
    have hom4 : 4 ≤ primeOmega (p + 2) := by omega
    have hlogp2_hi : Real.log ((p + 2 : ℕ) : ℝ) ≤ (1001 / 1000 : ℝ) * L_X := by
      have hp2_le : ((p + 2 : ℕ) : ℝ) ≤ 90 * (X : ℝ) := by
        have hn : p + 2 ≤ 90 * X := by dsimp [p]; omega
        calc ((p + 2 : ℕ) : ℝ) ≤ ((90 * X : ℕ) : ℝ) := by exact_mod_cast hn
          _ = 90 * (X : ℝ) := by push_cast; ring
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hp2_le
      rw [Real.log_mul (by norm_num) (ne_of_gt hX_pos)] at h1
      have h90 : Real.log (90 : ℝ) ≤ 100 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 90)
        linarith only [this]
      dsimp [L_X] at *; linarith only [h1, h90, hLX_1M]
    have hcover := (richertCappedP3Weight_combinatorial_cover (X := X) (z := z) (y := y) (n := p + 2)
      hX100 (by dsimp [L_X] at hLX_1M; linarith only [hLX_1M])
      (by dsimp [L_X] at hlogz_lo hLX_1M; linarith only [hlogz_lo, hLX_1M])
      rfl (by omega) hp2_sf hz_lt_minFac hlogp2_hi hom4).2
    have hwt_hi := (hpt_rough m hz_lt_minFac).1
    have hmPL_nn : 0 ≤ mPrimeLog m := by
      dsimp [mPrimeLog]; rw [if_pos hp_pr]; exact Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    have hnonpos : wt m ≤ 0 :=
      le_trans hwt_hi (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcover]) hmPL_nn)
    linarith only [hm_wt_pos, hnonpos]
  exact ⟨p, hp_ge_N, hp_pr, hp2_sf, hp_rough, hp2_omega3⟩

/-- **Squarefree `(p, P_3)` Twins Directly from `MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov`)**:
With zero `θ > 1 / 2` hypotheses, `MellendijkBombieriVinogradov` alone yields infinitely many primes `p`
with `Squarefree (p + 2)`, `(p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ)`, and `primeOmega (p + 2) ≤ 3`. -/
theorem almostPrimeTwins_squarefree_P3_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 3 :=
  almostPrimeTwins_squarefree_P3_of_bombieriVinogradov
    (bombieriVinogradov_of_mellendijk_chebyPsi hMBV)

/-- **Squarefree `(p, P_3)` Twins Directly from `SiegelWalfiszTheorem` Alone**:
Chaining `siegelWalfisz_implies_mellendijk_and_bombieriVinogradov` with
`almostPrimeTwins_squarefree_P3_of_bombieriVinogradov` upgrades `SiegelWalfiszTheorem` from squarefree
`(p, P_4)` all the way to **squarefree `(p, P_3)`** (previously requiring `θ = 5 / 8`) with zero
`θ > 1 / 2` hypotheses! -/
theorem almostPrimeTwins_squarefree_P3_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 3 :=
  almostPrimeTwins_squarefree_P3_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

/-- **Three-Branch `(n - 1) f(n)` Shtuka Graph Squarefree `(p, P_3)` Collapse Under `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem` alone (level `θ = 1 / 2`), every prime-square and every `Ω(p + 2) ≥ 4` curve
disappears: there exist infinitely many primes `p` (`(p - 1) f(p) = ln p`) with `Squarefree (p + 2)` and
`(p + 2).minFac > p ^ (1 / 20)` such that `p + 2` lies on **exclusively one of three curves**:
1. **Bottom Twin-Prime Curve (`Ω(p + 2) = 1`)**: `TwinPrimePair p` and `(p + 1) f(p + 2) = ln(p + 2)`;
2. **First Semiprime Parity Curve (`Ω(p + 2) = 2`)**: `p + 2 = q₁ * q₂` (`p^(1 / 20) < q₁ < q₂` primes)
   pinched strictly between `(q₁ + 1) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)`; **or**
3. **Squarefree `P_3` Curve (`Ω(p + 2) = 3`)**: `primeOmega (p + 2) = 3` jumping strictly above the
   twin-prime rail by `(p + 1) f(p + 2) > p ^ (1 / 20) ln(p + 2)`. -/
theorem twoCurve_shtukaGraph_squarefree_P3_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((TwinPrimePair p ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 2 ∧
          ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧
            (p : ℝ) ^ (1 / 20 : ℝ) < (q₁ : ℝ) ∧ q₁ < q₂ ∧
            q₁ = (p + 2).minFac ∧ p + 2 = q₁ * q₂ ∧
            ((q₁ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
              ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ∧
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) <
              ((q₂ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 3 ∧
          (p : ℝ) ^ (1 / 20 : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2))) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_omega3⟩ :=
    almostPrimeTwins_squarefree_P3_of_siegelWalfisz hSW N
  have hp_rail : ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) := by
    rw [shtukaOrdinalf_prime hp_pr]
    unfold primeWeight
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith only [h2p]
    field_simp
  refine ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_rail, ?_⟩
  by_cases hp2_pr : Nat.Prime (p + 2)
  · left
    refine ⟨⟨hp_pr, hp2_pr⟩, primeOmega_prime hp2_pr, ?_⟩
    rw [shtukaOrdinalf_prime hp2_pr]
    unfold primeWeight
    have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · right
    by_cases hom2 : primeOmega (p + 2) ≤ 2
    · left
      obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hq₁_min, hp2_eq⟩ :=
        squarefree_semiprime_factorization (by omega : 2 ≤ p + 2) hp2_sf hp2_pr hom2
      have homega_eq2 : primeOmega (p + 2) = 2 := by
        rw [hp2_eq, primeOmega_mul hq₁.ne_zero hq₂.ne_zero, primeOmega_prime hq₁, primeOmega_prime hq₂]
      rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨hpinch_lo, hpinch_hi⟩
      rw [← hp2_eq, show ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring] at hpinch_lo hpinch_hi
      exact ⟨hp2_pr, homega_eq2, q₁, q₂, hq₁, hq₂, hq₁_min.symm ▸ hp_rough, hlt, hq₁_min, hp2_eq,
        hpinch_lo, hpinch_hi⟩
    · right
      have hom3 : primeOmega (p + 2) = 3 := by omega
      have hgap := composite_pred_mul_shtukaOrdinalf_gt_minFac_mul_log (by omega : 2 ≤ p + 2) hp2_pr
      rw [show p + 2 - 1 = p + 1 by omega] at hgap
      have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
      exact ⟨hp2_pr, hom3, lt_trans (mul_lt_mul_of_pos_right hp_rough hlog_pos) hgap⟩

/-!
## 4. Discrete Circle-Method / Fourier Shift-Correlation & Parseval `L^2` Variance, Almost-All Even Shifts (`2 k ≤ X`), Ternary vs. Binary Minor-Arc Scaling, & Master Endgame
-/

/-- Discrete circle-method exponential sum on `ZMod M`:
`zmodFourierSum A ξ = ∑ x : ZMod M, A x * ZMod.stdAddChar (x * ξ)`. -/
def zmodFourierSum {M : ℕ} [NeZero M] (A : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ x : ZMod M, A x * ZMod.stdAddChar (x * ξ)

/-- Discrete cyclic binary shift-correlation on `ZMod M`:
`zmodShiftCorr A B h = ∑ x : ZMod M, A x * conj (B (x + h))`. -/
def zmodShiftCorr {M : ℕ} [NeZero M] (A B : ZMod M → ℂ) (h : ZMod M) : ℂ :=
  ∑ x : ZMod M, A x * starRingEnd ℂ (B (x + h))

/-- Zero-padded embedding of a `[0, X]` sequence `a : ℕ → ℂ` into `ZMod M → ℂ`
(eliminating cyclic wraparound whenever `2 * X < M`). -/
def natToZModSeq (M X : ℕ) [NeZero M] (a : ℕ → ℂ) (x : ZMod M) : ℂ :=
  if x.val ≤ X then a x.val else 0

/-- Unit-modulus, complex-conjugation, and exact character-orthogonality laws for
`ZMod.stdAddChar` on `ZMod M`. -/
theorem zmodStdAddChar_conj_and_orthogonality {M : ℕ} [NeZero M] :
    (∀ z : ZMod M, ‖ZMod.stdAddChar z‖ = 1) ∧
    (∀ z : ZMod M, Complex.normSq (ZMod.stdAddChar z) = 1) ∧
    (∀ z : ZMod M, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z)) ∧
    (∀ z : ZMod M,
      (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * z)) = if z = 0 then (M : ℂ) else 0) := by
  have hnorm : ∀ z : ZMod M, ‖ZMod.stdAddChar z‖ = 1 := by
    intro z; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have hnormSq : ∀ z : ZMod M, Complex.normSq (ZMod.stdAddChar z) = 1 := by
    intro z; rw [Complex.normSq_eq_norm_sq, hnorm z, one_pow]
  have hconj : ∀ z : ZMod M, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    intro z
    have hmul1 : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hconj_mul : ZMod.stdAddChar z * starRingEnd ℂ (ZMod.stdAddChar z) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hnormSq z, Complex.ofReal_one]
    have hne : ZMod.stdAddChar z ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne (hconj_mul.trans hmul1.symm)
  have horth : ∀ z : ZMod M,
      (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * z)) = if z = 0 then (M : ℂ) else 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [mul_zero, AddChar.map_zero_eq_one, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
    · rw [if_neg hz, AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar M), if_neg hz,
        Nat.cast_zero]
  exact ⟨hnorm, hnormSq, hconj, horth⟩

/-- **Exact Discrete Circle-Method Binary Shift-Correlation, `L^2` Energy Conservation, &
Centered Minor-Arc Parseval Shift-Variance Identity**:
For every modulus `M ≥ 1` (`[NeZero M]`) and sequences `A, B : ZMod M → ℂ`:
1. **No-Wraparound `[0, X]` Embedding (`2 * X < M`, `h ≤ X`)**: for any `[0, X]`-supported
   `b : ℕ → ℂ` (`∀ m > X, b m = 0`), `∑_{n ≤ X} a(n) conj(b(n + h)) =
   zmodShiftCorr (natToZModSeq M X a) (natToZModSeq M X b) h`;
2. **Fourier Shift-Correlation Identity**:
   `zmodShiftCorr A B h = (1 / M) ∑_{ξ : ZMod M} Â(ξ) conj(B̂(ξ)) e_M(h ξ)`;
3. **`L^2` Energy Conservation**:
   `∑_{ξ : ZMod M} |Â(ξ)|^2 = M ∑_{x : ZMod M} |A(x)|^2`;
4. **Centered Minor-Arc Parseval Shift-Variance Identity**: subtracting the `ξ = 0` major-arc DC
   main term `Â(0) conj(B̂(0)) / M` leaves exact minor-arc variance across all shifts `h : ZMod M`:
   `∑_{h : ZMod M} |zmodShiftCorr A B h - Â(0) conj(B̂(0)) / M|^2 =
   (1 / M) ∑_{ξ ≠ 0} |Â(ξ)|^2 |B̂(ξ)|^2`. -/
theorem circleMethod_binary_shift_correlation_and_parseval {M : ℕ} [NeZero M] :
    (∀ {X h : ℕ} (a b : ℕ → ℂ), 2 * X < M → h ≤ X → (∀ m : ℕ, X < m → b m = 0) →
      (∑ n ∈ Finset.range (X + 1), a n * starRingEnd ℂ (b (n + h))) =
        zmodShiftCorr (natToZModSeq M X a) (natToZModSeq M X b) (h : ZMod M)) ∧
    (∀ (A B : ZMod M → ℂ) (h : ZMod M),
      zmodShiftCorr A B h =
        (1 / (M : ℂ)) *
          ∑ ξ : ZMod M,
            zmodFourierSum A ξ * starRingEnd ℂ (zmodFourierSum B ξ) *
              ZMod.stdAddChar (h * ξ)) ∧
    (∀ A : ZMod M → ℂ,
      (∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) =
        (M : ℝ) * ∑ x : ZMod M, Complex.normSq (A x)) ∧
    (∀ A B : ZMod M → ℂ,
      (∑ h : ZMod M,
        Complex.normSq
          (zmodShiftCorr A B h -
            (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ))) =
        (1 / (M : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ)) := by
  rcases zmodStdAddChar_conj_and_orthogonality (M := M) with ⟨_, _, hconj, horth⟩
  have hM_pos : 0 < M := NeZero.pos M
  have hM_R_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_C_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  -- 1. No-wraparound `[0, X]` unwrapping
  have hunwrap : ∀ {X h : ℕ} (a b : ℕ → ℂ), 2 * X < M → h ≤ X → (∀ m : ℕ, X < m → b m = 0) →
      (∑ n ∈ Finset.range (X + 1), a n * starRingEnd ℂ (b (n + h))) =
        zmodShiftCorr (natToZModSeq M X a) (natToZModSeq M X b) (h : ZMod M) := by
    intro X h a b h2X hh hb_supp
    unfold zmodShiftCorr natToZModSeq
    let S_X : Finset (ZMod M) := (Finset.univ : Finset (ZMod M)).filter (fun x => x.val ≤ X)
    have hrhs :
        (∑ x : ZMod M,
          (if x.val ≤ X then a x.val else 0) *
            starRingEnd ℂ (if (x + (h : ZMod M)).val ≤ X then b (x + (h : ZMod M)).val else 0)) =
        ∑ x ∈ S_X, a x.val * starRingEnd ℂ (b (x.val + h)) := by
      have hite : ∀ x : ZMod M,
          (if x.val ≤ X then a x.val else 0) *
            starRingEnd ℂ (if (x + (h : ZMod M)).val ≤ X then b (x + (h : ZMod M)).val else 0) =
          if x.val ≤ X then
            a x.val * starRingEnd ℂ (if (x + (h : ZMod M)).val ≤ X then b (x + (h : ZMod M)).val else 0)
          else 0 := by
        intro x; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_le : x.val ≤ X := (Finset.mem_filter.mp hx).2
      have hval_add : (x + (h : ZMod M)).val = x.val + h := by
        have hsum_eq : x + (h : ZMod M) = ((x.val + h : ℕ) : ZMod M) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hsum_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hval_add]
      congr 2
      split_ifs with hle
      · rfl
      · exact (hb_supp _ (by omega)).symm
    rw [hrhs]
    symm
    refine Finset.sum_bij (fun (x : ZMod M) (_ : x ∈ S_X) => x.val)
      (fun x hx => by dsimp only; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
      (fun x₁ _ x₂ _ hv => ZMod.val_injective M hv)
      (fun n hn => ?_)
      (fun _ _ => rfl)
    have hn_le : n ≤ X := by have := Finset.mem_range.mp hn; omega
    have hval_n : ((n : ZMod M)).val = n := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(n : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_n.symm ▸ hn_le⟩, hval_n⟩
  -- 2. Exact Fourier shift-correlation formula
  have hcorr : ∀ (A B : ZMod M → ℂ) (h : ZMod M),
      zmodShiftCorr A B h =
        (1 / (M : ℂ)) *
          ∑ ξ : ZMod M,
            zmodFourierSum A ξ * starRingEnd ℂ (zmodFourierSum B ξ) *
              ZMod.stdAddChar (h * ξ) := by
    intro A B h
    have hexp_ξ : ∀ ξ : ZMod M,
        zmodFourierSum A ξ * starRingEnd ℂ (zmodFourierSum B ξ) * ZMod.stdAddChar (h * ξ) =
          ∑ x : ZMod M, ∑ y : ZMod M,
            (A x * starRingEnd ℂ (B y)) * ZMod.stdAddChar (ξ * (x + h - y)) := by
      intro ξ
      unfold zmodFourierSum
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(starRingEnd ℂ).map_mul, hconj (y * ξ)]
      have hchar :
          ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (-(y * ξ)) * ZMod.stdAddChar (h * ξ) =
            ZMod.stdAddChar (ξ * (x + h - y)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
      calc ((A x * ZMod.stdAddChar (x * ξ)) * (starRingEnd ℂ (B y) * ZMod.stdAddChar (-(y * ξ)))) *
              ZMod.stdAddChar (h * ξ)
          = (A x * starRingEnd ℂ (B y)) *
              (ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (-(y * ξ)) * ZMod.stdAddChar (h * ξ)) := by ring
        _ = (A x * starRingEnd ℂ (B y)) * ZMod.stdAddChar (ξ * (x + h - y)) := by rw [hchar]
    simp_rw [hexp_ξ]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ x : ZMod M, ∑ ξ : ZMod M, ∑ y : ZMod M,
          (A x * starRingEnd ℂ (B y)) * ZMod.stdAddChar (ξ * (x + h - y))) =
        ∑ x : ZMod M, ∑ y : ZMod M,
          (A x * starRingEnd ℂ (B y)) * (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * (x + h - y))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    have hinner : ∀ x : ZMod M,
        (∑ y : ZMod M,
          (A x * starRingEnd ℂ (B y)) * (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * (x + h - y)))) =
        (A x * starRingEnd ℂ (B (x + h))) * (M : ℂ) := by
      intro x
      rw [Finset.sum_eq_single (x + h)]
      · rw [horth, sub_self, if_pos rfl]
      · intro y _ hy
        rw [horth, if_neg (sub_ne_zero.mpr hy.symm), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner, ← Finset.sum_mul]
    unfold zmodShiftCorr
    field_simp
  -- 3. `L^2` energy conservation (from `hcorr A A 0`)
  have hplanch : ∀ A : ZMod M → ℂ,
      (∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) =
        (M : ℝ) * ∑ x : ZMod M, Complex.normSq (A x) := by
    intro A
    have h0 := hcorr A A 0
    unfold zmodShiftCorr at h0
    have hlhs :
        (∑ x : ZMod M, A x * starRingEnd ℂ (A (x + 0))) =
          (((∑ x : ZMod M, Complex.normSq (A x)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_zero, mul_comm, Complex.normSq_eq_conj_mul_self]
    have hrhs :
        (∑ ξ : ZMod M,
          zmodFourierSum A ξ * starRingEnd ℂ (zmodFourierSum A ξ) * ZMod.stdAddChar (0 * ξ)) =
        (((∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [zero_mul, AddChar.map_zero_eq_one, mul_one, mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [hlhs, hrhs] at h0
    have hmulC :
        (((∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) : ℝ) : ℂ) =
          (((M : ℝ) * ∑ x : ZMod M, Complex.normSq (A x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      calc (((∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) : ℝ) : ℂ)
          = (M : ℂ) * ((1 / (M : ℂ)) * (((∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) : ℝ) : ℂ)) := by
            field_simp
        _ = (M : ℂ) * (((∑ x : ZMod M, Complex.normSq (A x)) : ℝ) : ℂ) := by rw [← h0]
    exact_mod_cast hmulC
  -- 4. Centered minor-arc Parseval shift-variance (via `hplanch` applied to `C`)
  have hcentered : ∀ A B : ZMod M → ℂ,
      (∑ h : ZMod M,
        Complex.normSq
          (zmodShiftCorr A B h -
            (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ))) =
        (1 / (M : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ) := by
    intro A B
    let C : ZMod M → ℂ := fun ξ =>
      if ξ = 0 then 0
      else (1 / (M : ℂ)) * (zmodFourierSum A ξ * starRingEnd ℂ (zmodFourierSum B ξ))
    have hdiff_eq : ∀ h : ZMod M,
        zmodShiftCorr A B h -
          (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ) =
        zmodFourierSum C h := by
      intro h
      rw [hcorr A B h,
        ← Finset.add_sum_erase (Finset.univ : Finset (ZMod M)) _ (Finset.mem_univ (0 : ZMod M))]
      change _ = ∑ ξ : ZMod M, C ξ * ZMod.stdAddChar (ξ * h)
      rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod M))
        (fun ξ => C ξ * ZMod.stdAddChar (ξ * h)) (Finset.mem_univ (0 : ZMod M))]
      have hC0 : C 0 * ZMod.stdAddChar (0 * h) = 0 := by simp [C]
      rw [hC0, zero_add, mul_zero, AddChar.map_zero_eq_one, mul_one, mul_add]
      have hsub_cancel :
          (1 / (M : ℂ)) * (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) +
              (1 / (M : ℂ)) *
                (∑ x ∈ (Finset.univ : Finset (ZMod M)).erase 0,
                  zmodFourierSum A x * starRingEnd ℂ (zmodFourierSum B x) *
                    ZMod.stdAddChar (h * x)) -
            (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ) =
          (1 / (M : ℂ)) *
            (∑ x ∈ (Finset.univ : Finset (ZMod M)).erase 0,
              zmodFourierSum A x * starRingEnd ℂ (zmodFourierSum B x) *
                ZMod.stdAddChar (h * x)) := by ring
      rw [hsub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      have hne : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
      dsimp only [C]
      rw [if_neg hne, mul_comm h ξ]
      ring
    simp_rw [hdiff_eq]
    rw [hplanch C,
      ← Finset.add_sum_erase (Finset.univ : Finset (ZMod M)) (fun ξ => Complex.normSq (C ξ))
        (Finset.mem_univ (0 : ZMod M))]
    have hC0_sq : Complex.normSq (C 0) = 0 := by simp [C]
    rw [hC0_sq, zero_add]
    have hpt_C : ∀ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        Complex.normSq (C ξ) =
          ((1 / (M : ℝ)) * (1 / (M : ℝ))) *
            (Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ)) := by
      intro ξ hξ
      dsimp only [C]
      rw [if_neg (Finset.ne_of_mem_erase hξ)]
      have hcast_inv : (1 / (M : ℂ)) = (((1 / (M : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_inv, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_conj]
    rw [Finset.sum_congr rfl hpt_C, ← Finset.mul_sum]
    field_simp
  exact ⟨hunwrap, hcorr, hplanch, hcentered⟩

/-- **Circle-Method Almost-All Even Shifts (`2 k ≤ X`) Exceptional-Set Bound & Twin-Prime
Shift-Two Specialization**:
1. **Almost-All Even Shifts (`2 k ≤ X`) Chebyshev–Parseval Bound**: for `2 * X < M` (`[NeZero M]`),
   `0 ≤ B_sup`, `0 ≤ Δ`, and any minor-arc uniform bound
   `∀ ξ ≠ 0, Complex.normSq (zmodFourierSum B ξ) ≤ B_sup ^ 2`, the exceptional set of even shifts
   `k ∈ [1, X / 2]` whose correlation `zmodShiftCorr A B (2 k)` deviates from the DC main term
   `Â(0) conj(B̂(0)) / M` by at least `Δ` in norm satisfies
   `Exc.card · Δ^2 ≤ B_sup^2 · ∑_{x : ZMod M} |A(x)|^2`;
2. **Shift-Two (`k = 1`, `2 k = 2`) Exclusion ⟹ `TwinPrimeConjecture`**: if at arbitrarily large
   scales `N` there exist a nonnegatively weighted rough squarefree `P_2` prime-survivor set `S`
   (`0 < ∑_{p ∈ S} W_p`) and an exceptional shift set `Exc` excluding `1` (`1 ∉ Exc`) such that
   every non-exceptional shift `k ∉ Exc` satisfies the one-sided Chen–Möbius correlation
   `∑_{p ∈ S} W_p μ(p + 2 k) < ∑_{p ∈ S} W_p`, then `TwinPrimeConjecture` holds. -/
theorem circleMethod_almostAll_evenShifts_exceptional_bound :
    (∀ {M X : ℕ} [NeZero M] (A B : ZMod M → ℂ) {B_sup Δ : ℝ},
      2 * X < M →
      (∀ ξ : ZMod M, ξ ≠ 0 → Complex.normSq (zmodFourierSum B ξ) ≤ B_sup ^ (2 : ℕ)) →
      ((((Finset.Icc 1 (X / 2)).filter (fun k =>
          Δ ^ (2 : ℕ) ≤
            Complex.normSq
              (zmodShiftCorr A B ((2 * k : ℕ) : ZMod M) -
                (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ)))).card : ℕ) : ℝ) *
        Δ ^ (2 : ℕ) ≤
      B_sup ^ (2 : ℕ) * ∑ x : ZMod M, Complex.normSq (A x)) ∧
    ((∀ N : ℕ, ∃ (S Exc : Finset ℕ) (W_wt : ℕ → ℝ),
        (∀ p ∈ S, max 1 N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
          (p : ℝ) ^ (0 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 2) ∧
        (∀ p ∈ S, 0 ≤ W_wt p) ∧
        0 < (∑ p ∈ S, W_wt p) ∧
        1 ∉ Exc ∧
        (∀ k : ℕ, k ∉ Exc →
          (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2 * k) : ℤ) : ℝ)) <
            ∑ p ∈ S, W_wt p)) →
      TwinPrimeConjecture) := by
  refine ⟨?_, ?_⟩
  · intro M X _ A B B_sup Δ h2X hminor
    haveI : NeZero M := ‹NeZero M›
    rcases circleMethod_binary_shift_correlation_and_parseval (M := M) with
      ⟨_, _, hplanch, hcentered⟩
    let errSq : ZMod M → ℝ := fun h =>
      Complex.normSq
        (zmodShiftCorr A B h -
          (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ))
    let Exc : Finset ℕ := (Finset.Icc 1 (X / 2)).filter (fun k => Δ ^ (2 : ℕ) ≤ errSq ((2 * k : ℕ) : ZMod M))
    have hinj : Set.InjOn (fun k : ℕ => ((2 * k : ℕ) : ZMod M)) (Exc : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ ≤ X / 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
      have h2 : k₂ ≤ X / 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hcheb : ((Exc.card : ℕ) : ℝ) * Δ ^ (2 : ℕ) ≤ ∑ h : ZMod M, errSq h := by
      calc ((Exc.card : ℕ) : ℝ) * Δ ^ (2 : ℕ)
          = ∑ _k ∈ Exc, Δ ^ (2 : ℕ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Exc, errSq ((2 * k : ℕ) : ZMod M) :=
            Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
        _ = ∑ h ∈ Exc.image (fun k : ℕ => ((2 * k : ℕ) : ZMod M)), errSq h :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ h : ZMod M, errSq h :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun h _ _ => Complex.normSq_nonneg _)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hminor_sum :
        (1 / (M : ℝ)) *
          (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ)) ≤
        B_sup ^ (2 : ℕ) * ∑ x : ZMod M, Complex.normSq (A x) := by
      have h1 :
          (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ)) ≤
          (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * B_sup ^ (2 : ℕ)) :=
        Finset.sum_le_sum fun ξ hξ =>
          mul_le_mul_of_nonneg_left (hminor ξ (Finset.ne_of_mem_erase hξ))
            (Complex.normSq_nonneg _)
      have h2 :
          (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            Complex.normSq (zmodFourierSum A ξ) * B_sup ^ (2 : ℕ)) ≤
          (∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) * B_sup ^ (2 : ℕ) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Finset.univ)
            (fun _ _ _ => Complex.normSq_nonneg _))
          (sq_nonneg B_sup)
      calc (1 / (M : ℝ)) *
              (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
                Complex.normSq (zmodFourierSum A ξ) * Complex.normSq (zmodFourierSum B ξ))
          ≤ (1 / (M : ℝ)) * ((∑ ξ : ZMod M, Complex.normSq (zmodFourierSum A ξ)) * B_sup ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (one_div_pos.mpr hM_pos))
        _ = (1 / (M : ℝ)) * (((M : ℝ) * ∑ x : ZMod M, Complex.normSq (A x)) * B_sup ^ (2 : ℕ)) := by
            rw [hplanch A]
        _ = B_sup ^ (2 : ℕ) * ∑ x : ZMod M, Complex.normSq (A x) := by field_simp
    exact le_trans hcheb (by dsimp [errSq]; rw [hcentered A B]; exact hminor_sum)
  · intro hhyp N
    obtain ⟨S, Exc, W_wt, hS, hW_nn, hW_pos, h1_not, hcm⟩ := hhyp N
    have hlt := hcm 1 h1_not
    simp only [mul_one] at hlt
    obtain ⟨p, hpS, _, htp⟩ :=
      (weighted_chenMobius_iff_twinPrime_and_shtukaSeparator_bridge
        (X := max 1 N) (η₀ := 0) (le_max_left 1 N) le_rfl hS hW_nn hW_pos).1.mp hlt
    exact ⟨p, le_trans (le_max_right 1 N) (hS p hpS).1, htp⟩

/-- **Circle-Method Pointwise Ternary Representation Lower Bound (`L^∞ × L^2` Minor-Arc Closure)**:
For **every** modulus `M ≥ 1` (`[NeZero M]`), real weight `A : ZMod M → ℝ`, target `N : ZMod M`,
and minor-arc `L^∞` bound `∀ ξ ≠ 0, ‖zmodFourierSum (fun x => (A x : ℂ)) ξ‖ ≤ B_minor` (`0 ≤ B_minor`):
1. `|(∑_{x, y} A(x) A(y) A(N - x - y)) - (∑_x A(x))^3 / M| ≤ B_minor · ∑_x A(x)^2`;
2. `(∑_x A(x))^3 / M - B_minor · ∑_x A(x)^2 ≤ ∑_{x, y} A(x) A(y) A(N - x - y)` (showing why three
   Fourier factors `(Â ξ)^3` close pointwise at a single target `N` via `L^∞ × L^2`, whereas binary
   shift-correlation has only two factors and thus gives `L^2` control over almost all shifts!). -/
theorem circleMethod_ternary_goldbach_positivity_of_minorArc_sup
    {M : ℕ} [NeZero M] (A : ZMod M → ℝ) (N : ZMod M) {B_minor : ℝ}
    (_hB_nn : 0 ≤ B_minor)
    (hminor : ∀ ξ : ZMod M, ξ ≠ 0 → ‖zmodFourierSum (fun x => (A x : ℂ)) ξ‖ ≤ B_minor) :
    |(∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
        (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)| ≤
      B_minor * (∑ x : ZMod M, (A x) ^ (2 : ℕ)) ∧
    (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ) -
        B_minor * (∑ x : ZMod M, (A x) ^ (2 : ℕ)) ≤
      ∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y) := by
  rcases zmodStdAddChar_conj_and_orthogonality (M := M) with ⟨hstd_norm, _, _, horth⟩
  rcases circleMethod_binary_shift_correlation_and_parseval (M := M) with ⟨_, _, hplanch, _⟩
  let AC : ZMod M → ℂ := fun x => (A x : ℂ)
  have hM_R_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_R_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_R_pos
  -- Exact Fourier expansion of `(M : ℂ) * R₃(N)`
  have hfourier_R3 :
      (((M : ℝ) * (∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) : ℝ) : ℂ) =
        ∑ ξ : ZMod M, (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ)) := by
    have hexp_ξ : ∀ ξ : ZMod M,
        (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ)) =
          ∑ x : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
            (AC x * AC y * AC z) * ZMod.stdAddChar (ξ * (x + y + z - N)) := by
      intro ξ
      have hcube : (zmodFourierSum AC ξ) ^ (3 : ℕ) =
          (zmodFourierSum AC ξ * zmodFourierSum AC ξ) * zmodFourierSum AC ξ := by ring
      rw [hcube]
      unfold zmodFourierSum
      rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hchar :
          ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (y * ξ) * ZMod.stdAddChar (z * ξ) *
              ZMod.stdAddChar (-(N * ξ)) =
            ZMod.stdAddChar (ξ * (x + y + z - N)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; ring
      calc (((AC x * ZMod.stdAddChar (x * ξ)) * (AC y * ZMod.stdAddChar (y * ξ))) *
              (AC z * ZMod.stdAddChar (z * ξ))) * ZMod.stdAddChar (-(N * ξ))
          = (AC x * AC y * AC z) *
              (ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (y * ξ) * ZMod.stdAddChar (z * ξ) *
                ZMod.stdAddChar (-(N * ξ))) := by ring
        _ = (AC x * AC y * AC z) * ZMod.stdAddChar (ξ * (x + y + z - N)) := by rw [hchar]
    simp_rw [hexp_ξ]
    conv_rhs => rw [Finset.sum_comm]
    have hswap_yz :
        (∑ x : ZMod M, ∑ ξ : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
          (AC x * AC y * AC z) * ZMod.stdAddChar (ξ * (x + y + z - N))) =
        ∑ x : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
          (AC x * AC y * AC z) * (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * (x + y + z - N))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hswap_yz]
    have hinner_z : ∀ x y : ZMod M,
        (∑ z : ZMod M,
          (AC x * AC y * AC z) * (∑ ξ : ZMod M, ZMod.stdAddChar (ξ * (x + y + z - N)))) =
        (M : ℂ) * (AC x * AC y * AC (N - x - y)) := by
      intro x y
      rw [Finset.sum_eq_single (N - x - y)]
      · have h0 : x + y + (N - x - y) - N = 0 := by ring
        rw [horth, h0, if_pos rfl, mul_comm]
      · intro z _ hz
        have hne0 : x + y + z - N ≠ 0 := by
          intro h0
          apply hz
          calc z = (x + y + z - N) + (N - x - y) := by ring
            _ = 0 + (N - x - y) := by rw [h0]
            _ = N - x - y := zero_add _
        rw [horth, if_neg hne0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner_z, ← Finset.mul_sum]
    dsimp [AC]; push_cast; rfl
  -- Split `ξ = 0` DC major arc from `ξ ≠ 0` minor arcs
  have hDC0 :
      (zmodFourierSum AC 0) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * 0)) =
        (((∑ x : ZMod M, A x) ^ (3 : ℕ) : ℝ) : ℂ) := by
    unfold zmodFourierSum
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
    dsimp [AC]; push_cast; rfl
  have hdiff_C :
      (((M : ℝ) *
          ((∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
            (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)) : ℝ) : ℂ) =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ)) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod M))
      (fun ξ => (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ)))
      (Finset.mem_univ (0 : ZMod M))
    dsimp only at hsplit
    rw [hDC0] at hsplit
    have halg_R :
        (M : ℝ) *
          ((∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
            (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)) =
        (M : ℝ) * (∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
          (∑ x : ZMod M, A x) ^ (3 : ℕ) := by
      rw [mul_sub, mul_div_cancel₀ _ hM_R_ne]
    rw [halg_R, Complex.ofReal_sub, hfourier_R3, ← hsplit, add_sub_cancel_left]
  -- Bound the minor-arc sum via `L^∞ × L^2` Plancherel
  have hnorm_lhs :
      ‖(((M : ℝ) *
          ((∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
            (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)) : ℝ) : ℂ)‖ =
      (M : ℝ) *
        |(∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
          (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hM_R_pos]
  have hnorm_rhs :
      ‖∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ))‖ ≤
        (M : ℝ) * (B_minor * ∑ x : ZMod M, (A x) ^ (2 : ℕ)) := by
    calc ‖∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            (zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ))‖
        ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖(zmodFourierSum AC ξ) ^ (3 : ℕ) * ZMod.stdAddChar (-(N * ξ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            B_minor * Complex.normSq (zmodFourierSum AC ξ) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [norm_mul, norm_pow, hstd_norm, mul_one,
            show ‖zmodFourierSum AC ξ‖ ^ (3 : ℕ) =
              ‖zmodFourierSum AC ξ‖ * ‖zmodFourierSum AC ξ‖ ^ (2 : ℕ) by ring,
            ← Complex.normSq_eq_norm_sq]
          exact mul_le_mul_of_nonneg_right (hminor ξ (Finset.ne_of_mem_erase hξ))
            (Complex.normSq_nonneg _)
      _ = B_minor *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
              Complex.normSq (zmodFourierSum AC ξ) := (Finset.mul_sum _ _ _).symm
      _ ≤ B_minor * ∑ ξ : ZMod M, Complex.normSq (zmodFourierSum AC ξ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Finset.univ)
              (fun _ _ _ => Complex.normSq_nonneg _))
            _hB_nn
      _ = B_minor * ((M : ℝ) * ∑ x : ZMod M, Complex.normSq (AC x)) := by rw [hplanch AC]
      _ = (M : ℝ) * (B_minor * ∑ x : ZMod M, (A x) ^ (2 : ℕ)) := by
          have hsq : ∀ x : ZMod M, Complex.normSq (AC x) = (A x) ^ (2 : ℕ) := by
            intro x; dsimp [AC]; rw [Complex.normSq_ofReal]; ring
          simp_rw [hsq]; ring
  have habs_le :
      |(∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
          (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)| ≤
        B_minor * ∑ x : ZMod M, (A x) ^ (2 : ℕ) := by
    have h1 : (M : ℝ) *
        |(∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y)) -
            (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ)| ≤
        (M : ℝ) * (B_minor * ∑ x : ZMod M, (A x) ^ (2 : ℕ)) := by
      rw [← hnorm_lhs, hdiff_C]; exact hnorm_rhs
    exact le_of_mul_le_mul_left h1 hM_R_pos
  exact ⟨habs_le, by linarith only [(abs_le.mp habs_le).1]⟩

/-- **Unified Master Endgame Synthesis (`chen_mobius_rosser_fourier_twoCurve_endgame`)**:
Assembles all three parity-breaking, switching-sieve, and additive Fourier endgame pillars on the
two-curve `(n - 1) f(n)` shtuka framework:
1. **Direction 1 (Chen–Möbius Binary Switch, Two-Curve Shtuka Separator Equivalence, & Ternary
   Goldbach Semiprime-Impostor Obstruction)**:
   - Exact Möbius dichotomy on squarefree `P_2` and logical equivalence between
     `∑_{p ∈ S} W_p μ(p + 2) < ∑_{p ∈ S} W_p` and `∃ p ∈ S, 0 < W_p ∧ TwinPrimePair p`;
   - `TwinPrimeConjecture` from `ElliottHalberstamConjecture` + eventual `μ(p + 2) < 1` on rough
     squarefree `P_2`;
   - Unconditional ternary Goldbach pure-semiprime (`Ω = 2, μ = +1`, `4 ln s < (s - 1) f(s)`)
     parity-impostor covering of every odd integer `N ∈ [81, 141]`;
2. **Direction 2 (Chen's Buchstab–Möbius `P_2` Switching Inequality & Level-Half `θ = 1 / 2`
   Squarefree `(p, P_3)` Two-Curve Collapse)**:
   - Chen's exact pointwise `P_2` lower bound on `z`-rough squarefree `n < y^3`;
   - `BombieriVinogradovTheorem`, `MellendijkBombieriVinogradov`, and `SiegelWalfiszTheorem` alone
     (`θ = 1 / 2`) yield infinitely many primes `p` with `Squarefree (p + 2)`,
     `(p : ℝ) ^ (1 / 20) < ((p + 2).minFac : ℝ)`, and `primeOmega (p + 2) ≤ 3` (collapsing the
     `(n - 1) f(n)` shtuka graph to the twin-prime, semiprime, and `P_3` branches);
3. **Direction 3 (Discrete Circle-Method Shift-Variance, Almost-All Even Shifts `2 k ≤ X`, &
   Ternary vs. Binary Minor-Arc Closure)**:
   - Centered Parseval shift-variance identity, Chebyshev–Parseval almost-all even-shift
     exceptional-set bound + `1 ∉ Exc ⟹ TwinPrimeConjecture`, and ternary `L^∞ × L^2` minor-arc
     pointwise positivity bound. -/
theorem chen_mobius_rosser_fourier_twoCurve_endgame :
    ((∀ {n : ℕ}, 2 ≤ n → Squarefree n → primeOmega n ≤ 2 →
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) = (if Nat.Prime n then -1 else 1)) ∧
      (ElliottHalberstamConjecture →
        (∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p → Squarefree (p + 2) →
          (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) → primeOmega (p + 2) ≤ 2 →
          ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ) < 1) →
        TwinPrimeConjecture) ∧
      ((∀ s ∈ semiprimeImpostorSet,
          s % 2 = 1 ∧ Squarefree s ∧ ¬ Nat.Prime s ∧ primeOmega s = 2 ∧
          ArithmeticFunction.moebius s = 1 ∧
          4 * Real.log (s : ℝ) < ((s - 1 : ℕ) : ℝ) * shtukaOrdinalf s) ∧
        (∀ N ∈ (Finset.Icc 81 141).filter (fun n => n % 2 = 1),
          ∃ s₁ ∈ semiprimeImpostorSet, ∃ s₂ ∈ semiprimeImpostorSet, ∃ s₃ ∈ semiprimeImpostorSet,
            N = s₁ + s₂ + s₃))) ∧
    ((∀ {n z y : ℕ}, 2 ≤ n → Squarefree n → z < n.minFac → n < y ^ 3 →
        1 - (1 / 2 : ℝ) *
            ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) -
          (1 / 2 : ℝ) *
            (if ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
                z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ n = q₁ * q₂ * q₃
              then (1 : ℝ) else 0) ≤
        (if primeOmega n ≤ 2 then (1 : ℝ) else 0)) ∧
      (BombieriVinogradovTheorem →
        ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
          (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 3) ∧
      (SiegelWalfiszTheorem →
        ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
          (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 3)) ∧
    ((∀ {M X : ℕ} [NeZero M] (A B : ZMod M → ℂ) {B_sup Δ : ℝ},
        2 * X < M →
        (∀ ξ : ZMod M, ξ ≠ 0 → Complex.normSq (zmodFourierSum B ξ) ≤ B_sup ^ (2 : ℕ)) →
        ((((Finset.Icc 1 (X / 2)).filter (fun k =>
            Δ ^ (2 : ℕ) ≤
              Complex.normSq
                (zmodShiftCorr A B ((2 * k : ℕ) : ZMod M) -
                  (zmodFourierSum A 0 * starRingEnd ℂ (zmodFourierSum B 0)) / (M : ℂ)))).card : ℕ) : ℝ) *
          Δ ^ (2 : ℕ) ≤
        B_sup ^ (2 : ℕ) * ∑ x : ZMod M, Complex.normSq (A x)) ∧
      (∀ {M : ℕ} [NeZero M] (A : ZMod M → ℝ) (N : ZMod M) {B_minor : ℝ},
        0 ≤ B_minor →
        (∀ ξ : ZMod M, ξ ≠ 0 → ‖zmodFourierSum (fun x => (A x : ℂ)) ξ‖ ≤ B_minor) →
        (∑ x : ZMod M, A x) ^ (3 : ℕ) / (M : ℝ) -
            B_minor * (∑ x : ZMod M, (A x) ^ (2 : ℕ)) ≤
          ∑ x : ZMod M, ∑ y : ZMod M, A x * A y * A (N - x - y))) :=
  ⟨⟨fun hn2 hsf hom2 => (mobius_dichotomy_on_squarefree_P2 hn2 hsf hom2).1,
    twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint,
    ⟨fun s hs =>
      let ⟨h1, h2, h3, _, h5, h6, h7⟩ := ternaryGoldbach_semiprimeImpostor_certificate.1 s hs
      ⟨h1, h2, h3, h5, h6, h7⟩,
     ternaryGoldbach_semiprimeImpostor_certificate.2⟩⟩,
   ⟨fun hn2 hsf hr hcube => chen_buchstab_mobius_P2_lower_bound hn2 hsf hr hcube,
    almostPrimeTwins_squarefree_P3_of_bombieriVinogradov,
    almostPrimeTwins_squarefree_P3_of_siegelWalfisz⟩,
   ⟨circleMethod_almostAll_evenShifts_exceptional_bound.1,
    fun {_} _ A N {_} hB hmin =>
      (circleMethod_ternary_goldbach_positivity_of_minorArc_sup A N hB hmin).2⟩⟩

end

end F1.ThetaLinkModel
