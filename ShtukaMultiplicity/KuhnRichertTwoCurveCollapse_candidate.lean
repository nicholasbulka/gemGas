import ShtukaMultiplicity.AlmostPrimeTwinsBombieriVinogradov_candidate
import ShtukaMultiplicity.VaughanSiegelWalfiszBombieriVinogradov_candidate
import ShtukaMultiplicity.ShtukaDispersionBilinearReduction_candidate

/-!
# Kuhn–Richert Logarithmic Weighted Shifted-Prime Sieve, Squarefree `(p, P_4)` / `(p, P_3)` / `(p, P_2)` Twins, & Exact Two-Curve `(n - 1) f(n)` Shtuka Graph Collapse

> **STATUS: ACTIVE FRONTIER (Module #58 — Zero Placeholders, Zero Postulates, Zero Tensor Vocabulary)**

In `AlmostPrimeTwinsBombieriVinogradov_candidate`, unweighted Richert indicator subtraction
`1 - ∑_{w < q ≤ z, q ∣ (p + 2)} 1` required `z ≤ R` and `z R^2 ≤ X^θ`, limiting the multiplicity
threshold to `3 < (r + 1) θ` (`(p, P_6)` under `BombieriVinogradovTheorem`, `(p, P_3)` under
`ElliottHalberstamConjecture`).

This module breaks through the `q ≤ R` unweighted barrier by combining **four pure-Mathlib upgrades**:

1. **Exact `q > R` Coprime Factorization & Unified All-Prime Selberg Upper Bound**
   (`shiftedSelberg1DQuadraticForm_upper_le`, `shiftedSelberg1DPrimeDivForm_eq_div_pred_of_gt`,
   `shiftedSelberg1DPrimeDivForm_le_div_pred_mul_quadraticForm`):
   For every prime `q > R`, `q` cannot divide any `d ∈ S_W(R)`, so `lcm(q, lcm(d₁, d₂)) = q · lcm(d₁, d₂)`
   and `shiftedSelberg1DPrimeDivForm R W q lam = (1 / (q - 1)) · shiftedSelberg1DQuadraticForm R W lam`
   with **exact equality** (and `≤` across **all** `q > w`), allowing the logarithmic prime cutoff `y`
   to exceed the Selberg sieve level `R` (`R < y` with `y R^2 ≤ X^(θ - ε)`).

2. **Integral-Free Discrete Kuhn–Abel Telescoping Comparison**
   (`abel_decreasing_comparison_Ioc`, `kuhnRichert_abel_telescoping_bound`):
   Replaces continuous Stieltjes integration with an exact discrete Abel summation-by-parts comparison
   against `sum_prime_log_div_pred_Ioc_le` (`A(w) = 0`) on the unified decreasing two-regime profile
   `G(k) = min(1, ln R₁ / ln k) · (1 - ln k / ln y)`, telescoping algebraically via
   `(v^2 - u^2) / 2 ≤ v (v - u)` on `(w, R₁]` and `(v - u) / v ≤ ln v - ln u` on `(R₁, y]` onto
   `ln R₁ · (ln(ln y / ln R₁) + ln R₁ / (2 ln y))`.

3. **Power-Saving `z₀`-Rough Squarefree Pruning & Parametric Kuhn–Richert `(p, P_r)` Engine**
   (`shifted_rough_nonSquarefree_sum_le`, `shiftedSelberg1D_weighted_primeDiv_approx`,
   `kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel`):
   Prunes all non-squarefree `z₀`-rough shifted neighbors (`∃ q > z₀, q^2 ∣ (p + 2)`) with polynomial
   power saving `O(X^(1 - η₀) ln X + √X ln X)`, upgrading every output pair `(p, p + 2)` to
   `Squarefree (p + 2)` (`primeOmega (p + 2) = (p + 2).primeFactors.card ≤ r`).

4. **Squarefree `(p, P_4)` from `BombieriVinogradovTheorem` / `SiegelWalfiszTheorem`, `(p, P_3)` at
   `θ = 5 / 8`, & Exact Two-Curve `(p, P_2)` Collapse under `ElliottHalberstamConjecture`**
   (`almostPrimeTwins_squarefree_P4_of_bombieriVinogradov`,
   `almostPrimeTwins_squarefree_P4_of_siegelWalfisz`,
   `almostPrimeTwins_squarefree_P3_of_theta_five_eighths`,
   `almostPrimeTwins_squarefree_P2_of_elliottHalberstam`,
   `strict_twoCurve_shtukaGraph_P2_collapse_of_elliottHalberstam`,
   `twoCurve_shtukaOrdinalf_cutoff_forces_twinPrime`):
   - Under `BombieriVinogradovTheorem` (and hence under `SiegelWalfiszTheorem` alone), proves infinitely
     many primes `p` with `Squarefree (p + 2)`, `(p + 2).minFac > p^(1 / 100)`, and `primeOmega (p + 2) ≤ 4`;
   - Under `PrimeThetaDistributionLevel (5 / 8)`, proves squarefree `(p, P_3)`;
   - Under `ElliottHalberstamConjecture` (at `θ = 99 / 100`), proves **squarefree `(p, P_2)`**,
     collapsing `p + 2` onto **exclusively two curves** on the `(n - 1) f(n)` shtuka graph:
     1. **Bottom Twin-Prime Curve (`Ω(p + 2) = 1`)**: `Nat.Prime (p + 2)` with
        `(p + 1) f(p + 2) = ln(p + 2)`; **or**
     2. **First Semiprime Parity Curve (`Ω(p + 2) = 2`)**: `p + 2 = q₁ * q₂` (`p^(1 / 100) < q₁ < q₂`
        distinct primes) pinched strictly between `(q₁ + 1) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)`;
   - Formalizes the geometric separator-line principle: on any `(p, P_2)` witness with
     `(p + 2).minFac > p^η₀`, any upper separator `(p + 1) f(p + 2) ≤ (p^η₀ + 1) ln(p + 2)` drawn
     between the bottom rail `ln(p + 2)` and the semiprime floor `(q₁ + 1) ln(p + 2)` forces
     `Nat.Prime (p + 2)` (`TwinPrimePair p`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Squarefree Semiprime Anatomy, `q > R` Selberg Factorization, & Discrete Kuhn–Abel Telescoping
-/

/-- For every positive squarefree integer `n`, total prime multiplicity `primeOmega n` equals the
number of distinct prime factors `n.primeFactors.card`. -/
theorem primeOmega_eq_card_primeFactors_of_squarefree :
    ∀ {n : ℕ}, 1 ≤ n → Squarefree n → primeOmega n = n.primeFactors.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hsf
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      rw [primeOmega_one, Nat.primeFactors_one, Finset.card_empty]
    · have hn2 : 2 ≤ n := by omega
      let p := n.minFac
      let k := n / p
      have hp : Nat.Prime p := Nat.minFac_prime hn_eq1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpk : p * k = n := Nat.mul_div_cancel' hp_dvd
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp.pos
      have hk_lt : k < n := Nat.div_lt_self hn1 hp.one_lt
      have hsf_k : Squarefree k := hsf.squarefree_of_dvd ⟨p, by rw [mul_comm, hpk]⟩
      have hnot_dvd : ¬ (p ∣ k) := by
        intro hpk_dvd
        rcases hpk_dvd with ⟨m, hm⟩
        have hsq_dvd : p * p ∣ n := ⟨m, by rw [← hpk, hm]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq_dvd))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot_dvd
      have hp_not_mem : p ∉ k.primeFactors := fun hmem =>
        hnot_dvd (Nat.dvd_of_mem_primeFactors hmem)
      rw [← hpk, primeOmega_mul hp.ne_zero (Nat.ne_of_gt hk1), primeOmega_prime hp,
        ih k hk_lt hk1 hsf_k, hcop.primeFactors_mul, hp.primeFactors]
      have hunion : ({p} : Finset ℕ) ∪ k.primeFactors = insert p k.primeFactors := by
        ext x; simp
      rw [hunion, Finset.card_insert_of_notMem hp_not_mem, add_comm]

/-- Every composite squarefree integer `n ≥ 2` with `primeOmega n ≤ 2` factors uniquely as `n = q₁ * q₂`
with two strictly ordered primes `q₁ < q₂` and `q₁ = n.minFac`. -/
theorem squarefree_semiprime_factorization {n : ℕ}
    (hn2 : 2 ≤ n) (hsf : Squarefree n) (hcomp : ¬ Nat.Prime n) (homega2 : primeOmega n ≤ 2) :
    ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ q₁ < q₂ ∧ q₁ = n.minFac ∧ n = q₁ * q₂ := by
  let q₁ := n.minFac
  let q₂ := n / q₁
  have hq₁ : Nat.Prime q₁ := Nat.minFac_prime (by omega)
  have hq₁_dvd : q₁ ∣ n := Nat.minFac_dvd n
  have hprod : q₁ * q₂ = n := Nat.mul_div_cancel' hq₁_dvd
  have hq₂_ge2 : 2 ≤ q₂ := by
    have hq₂_ge1 : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁.pos
    by_contra hlt2
    have h1 : q₂ = 1 := by omega
    rw [← hprod, h1, mul_one] at hcomp
    exact hcomp hq₁
  have homega_q₂ : primeOmega q₂ ≤ 1 := by
    have hmul : primeOmega n = 1 + primeOmega q₂ := by
      rw [← hprod, primeOmega_mul hq₁.ne_zero (by omega), primeOmega_prime hq₁]
    omega
  have hq₂ : Nat.Prime q₂ := by
    let r := q₂.minFac
    have hr : Nat.Prime r := Nat.minFac_prime (by omega)
    have hr_dvd : r ∣ q₂ := Nat.minFac_dvd q₂
    have hr_prod : r * (q₂ / r) = q₂ := Nat.mul_div_cancel' hr_dvd
    have hdiv_ge1 : 1 ≤ q₂ / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr.pos
    by_cases hdiv1 : q₂ / r = 1
    · rw [hdiv1, mul_one] at hr_prod
      rwa [← hr_prod]
    · have hdiv2 : 2 ≤ q₂ / r := by omega
      let s := (q₂ / r).minFac
      have hs : Nat.Prime s := Nat.minFac_prime (by omega)
      have hs_prod : s * ((q₂ / r) / s) = q₂ / r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have hs_ge1 : 1 ≤ (q₂ / r) / s :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)) hs.pos
      have homega_ge2 : 2 ≤ primeOmega q₂ := by
        rw [← hr_prod, primeOmega_mul hr.ne_zero (by omega), primeOmega_prime hr,
          ← hs_prod, primeOmega_mul hs.ne_zero (by omega), primeOmega_prime hs]
        omega
      omega
  have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂.two_le ⟨q₁, by rw [mul_comm, hprod]⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    have hsq_dvd : q₁ * q₁ ∣ n := ⟨1, by rw [← hprod, ← heq, mul_one]⟩
    exact hq₁.ne_one (Nat.isUnit_iff.mp (hsf q₁ hsq_dvd))
  exact ⟨q₁, q₂, hq₁, hq₂, lt_of_le_of_ne hq₁_le_q₂ hne, rfl, hprod.symm⟩

/-- Upper bound on the 1D Selberg diagonalized quadratic form:
for `5 ≤ w`, `1 ≤ R`, and `W = ∏_{2 ≤ p ≤ w, Prime p} p`,
`shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) ≤
  (1 + 2 / √w) * ((φ(W) / W) * ln R + totientAsymptoticConst W)`. -/
theorem shiftedSelberg1DQuadraticForm_upper_le {w R W : ℕ}
    (hw : 5 ≤ w) (hR : 1 ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) :
    shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) ≤
      (1 + 2 / Real.sqrt (w : ℝ)) *
        (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) + totientAsymptoticConst W) := by
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  rw [(shiftedSelberg1DQuadraticForm_diagonalization h2W).1]
  let S_W := sqfreeCoprimeFinset R W
  -- Pointwise `1 / (φ(e) φ_2(e)) ≤ 1 / (e √e)` and `e ≠ 1 → w + 1 ≤ e` on `S_W`
  have he_decay : ∀ e ∈ S_W,
      1 / ((e.totient : ℝ) * totientMinusTwo e) ≤ 1 / ((e : ℝ) * Real.sqrt (e : ℝ)) ∧
      (e ≠ 1 → w + 1 ≤ e) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_icc, hsf_e, hcp_e⟩
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_icc).1
    have hgt_w : e ≠ 1 → w + 1 ≤ e := by
      intro hne1
      let p := e.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne1
      have hp_le_e : p ≤ e := Nat.le_of_dvd he1 (Nat.minFac_dvd e)
      have hp_gt_w : w < p := by
        by_contra hle
        push_neg at hle
        have hp_mem : p ∈ (Finset.Icc 2 w).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩, hp⟩
        have hp_W : p ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) hp_mem
        have hp_1 : p ∣ 1 :=
          hcp_e.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd e) hp_W
        exact not_lt_of_ge (Nat.le_of_dvd one_pos hp_1) hp.one_lt
      omega
    have hprod_eq :
        (e.totient : ℝ) * totientMinusTwo e =
          ∏ p ∈ e.primeFactors, (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
      have htot_prod : (e.totient : ℝ) = ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
        have hnat := Nat.totient_eq_div_primeFactors_mul e
        have hdvd_e : (∏ p ∈ e.primeFactors, p) ∣ e := Nat.prod_primeFactors_dvd e
        have hsf_eq : (∏ p ∈ e.primeFactors, p) = e := by
          apply Nat.eq_of_dvd_of_div_eq_one hdvd_e
          by_contra hne
          let q := (e / ∏ p ∈ e.primeFactors, p).minFac
          have hq : Nat.Prime q := Nat.minFac_prime hne
          have hq_div : q ∣ (e / ∏ p ∈ e.primeFactors, p) := Nat.minFac_dvd _
          have hq_e : q ∣ e := dvd_trans hq_div (Nat.div_dvd_of_dvd hdvd_e)
          have hq_mem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_e, by omega⟩
          have hq_prod : q ∣ ∏ p ∈ e.primeFactors, p := Finset.dvd_prod_of_mem (fun x => x) hq_mem
          rcases hq_div with ⟨k₁, hk₁⟩
          rcases hq_prod with ⟨k₂, hk₂⟩
          have he_mul := Nat.div_mul_cancel hdvd_e
          rw [hk₁, hk₂] at he_mul
          have hsq : q * q ∣ e := ⟨k₁ * k₂, by linarith⟩
          exact hq.ne_one (Nat.isUnit_iff.mp (hsf_e q hsq))
        rw [hsf_eq, Nat.div_self he1, one_mul] at hnat
        rw [hnat, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
      rw [htot_prod]
      unfold totientMinusTwo
      rw [← Finset.prod_mul_distrib]
    have he_prod_eq : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      have hdvd_e : (∏ p ∈ e.primeFactors, p) ∣ e := Nat.prod_primeFactors_dvd e
      have hsf_eq : (∏ p ∈ e.primeFactors, p) = e := by
        apply Nat.eq_of_dvd_of_div_eq_one hdvd_e
        by_contra hne
        let q := (e / ∏ p ∈ e.primeFactors, p).minFac
        have hq : Nat.Prime q := Nat.minFac_prime hne
        have hq_div : q ∣ (e / ∏ p ∈ e.primeFactors, p) := Nat.minFac_dvd _
        have hq_e : q ∣ e := dvd_trans hq_div (Nat.div_dvd_of_dvd hdvd_e)
        have hq_mem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_e, by omega⟩
        have hq_prod : q ∣ ∏ p ∈ e.primeFactors, p := Finset.dvd_prod_of_mem (fun x => x) hq_mem
        rcases hq_div with ⟨k₁, hk₁⟩
        rcases hq_prod with ⟨k₂, hk₂⟩
        have he_mul := Nat.div_mul_cancel hdvd_e
        rw [hk₁, hk₂] at he_mul
        exact hq.ne_one (Nat.isUnit_iff.mp (hsf_e q ⟨k₁ * k₂, by linarith⟩))
      rw [← Nat.cast_prod, hsf_eq]
    have hsq_ge : (e : ℝ) ^ 3 ≤ ((e.totient : ℝ) * totientMinusTwo e) ^ 2 := by
      rw [he_prod_eq, hprod_eq, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod (fun p hp => by positivity) fun p hp => ?_
      have hp_pr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hp_gt_w : w < p := by
        by_contra hle
        push_neg at hle
        have hp_mem : p ∈ (Finset.Icc 2 w).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hle⟩, hp_pr⟩
        have hp_W : p ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) hp_mem
        have hp_1 : p ∣ 1 :=
          hcp_e.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hp_W
        exact not_lt_of_ge (Nat.le_of_dvd one_pos hp_1) hp_pr.one_lt
      have hp6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ p)
      let u : ℝ := (p : ℝ) - 6
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have hdiff :
          (((p : ℝ) - 1) * ((p : ℝ) - 2)) ^ 2 - (p : ℝ) ^ 3 =
            u ^ 4 + 17 * u ^ 3 + 103 * u ^ 2 + 252 * u + 184 := by
        dsimp [u]; ring
      have hpos : 0 ≤ u ^ 4 + 17 * u ^ 3 + 103 * u ^ 2 + 252 * u + 184 := by positivity
      linarith
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have hprod_pos : 0 < (e.totient : ℝ) * totientMinusTwo e :=
      mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr he1))
        (lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W he))
    have hsqrt_le : (e : ℝ) * Real.sqrt (e : ℝ) ≤ (e.totient : ℝ) * totientMinusTwo e := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (e : ℝ) * Real.sqrt (e : ℝ)),
          ← Real.sqrt_sq (le_of_lt hprod_pos)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (le_of_lt he_pos)]
      linarith [show (e : ℝ) ^ 2 * (e : ℝ) = (e : ℝ) ^ 3 by ring, hsq_ge]
    exact ⟨one_div_le_one_div_of_le (mul_pos he_pos (Real.sqrt_pos.mpr he_pos)) hsqrt_le, hgt_w⟩
  -- Factor `∑_{u ∈ S_W} 1 / φ_2(u) ≤ (∑_{e ∈ S_W} 1 / (φ(e) φ_2(e))) * (∑_{v ∈ S_W} 1 / φ(v))`
  have hconv_prod :
      (∑ u ∈ S_W, (1 / totientMinusTwo u)) ≤
        (∑ e ∈ S_W, (1 / ((e.totient : ℝ) * totientMinusTwo e))) *
          (∑ v ∈ S_W, (1 / (v.totient : ℝ))) := by
    have hpt_u : ∀ u ∈ S_W,
        1 / totientMinusTwo u =
          ∑ e ∈ u.divisors,
            ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((u / e).totient : ℝ))) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_icc, hsf_u, hcp_u⟩
      exact inv_totientMinusTwo_conv_identity (Finset.mem_Icc.mp hu_icc).1 hsf_u
        (hcp_u.coprime_dvd_right h2W)
    rw [Finset.sum_congr rfl hpt_u, Finset.sum_mul_sum, ← Finset.sum_product']
    let Sig := S_W.sigma (fun u => u.divisors)
    let φ_uv : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hsig :
        (∑ u ∈ S_W, ∑ e ∈ u.divisors,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((u / e).totient : ℝ)))) =
        ∑ x ∈ Sig,
          ((1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ))) := by
      dsimp only [Sig]; rw [Finset.sum_sigma]
    rw [hsig]
    have hmaps : ∀ x ∈ Sig, φ_uv x ∈ S_W ×ˢ S_W := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨huS, he_div⟩
      rcases Finset.mem_filter.mp huS with ⟨hu_icc, hsf_u, hcp_u⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huR⟩
      have he_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors he_div
      have he1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors he_div
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨he1, le_trans (Nat.le_of_dvd hu1 he_dvd) huR⟩,
           hsf_u.squarefree_of_dvd he_dvd, hcp_u.coprime_dvd_left he_dvd⟩,
         Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 he_dvd) he1,
            le_trans (Nat.div_le_self _ _) huR⟩,
           hsf_u.squarefree_of_dvd (Nat.div_dvd_of_dvd he_dvd),
           hcp_u.coprime_dvd_left (Nat.div_dvd_of_dvd he_dvd)⟩⟩
    have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, φ_uv x₁ = φ_uv x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have h2 : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
      have hd1 : x₁.2 ∣ x₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
      have hd2 : x₂.2 ∣ x₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
      have h0 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
      cases x₁; cases x₂; dsimp at h0 h1; subst h0 h1; rfl
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnn_p : 0 ≤ (1 / ((p.1.totient : ℝ) * totientMinusTwo p.1)) * (1 / (p.2.totient : ℝ)) :=
      mul_nonneg
        (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
          (le_trans zero_le_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W (Finset.mem_product.mp hp).1))))
        (by positivity)
    have hcongr :
        (∑ x ∈ Sig.filter (fun x => φ_uv x = p),
          ((1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ)))) =
        ((Sig.filter (fun x => φ_uv x = p)).card : ℝ) *
          ((1 / ((p.1.totient : ℝ) * totientMinusTwo p.1)) * (1 / (p.2.totient : ℝ))) := by
      have h1 : ∀ x ∈ Sig.filter (fun x => φ_uv x = p),
          (1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ)) =
            (1 / ((p.1.totient : ℝ) * totientMinusTwo p.1)) * (1 / (p.2.totient : ℝ)) := by
        intro x hx
        have heq := (Finset.mem_filter.mp hx).2
        rw [show x.1 / x.2 = p.2 from congrArg Prod.snd heq,
            show x.2 = p.1 from congrArg Prod.fst heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hle1 : (Sig.filter (fun x => φ_uv x = p)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
        hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
    rw [hcongr]
    calc ((Sig.filter (fun x => φ_uv x = p)).card : ℝ) * _
        ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hnn_p
      _ = _ := one_mul _
  -- Bound `∑_{e ∈ S_W} 1 / (φ(e) φ_2(e)) ≤ 1 + 2 / √w`
  have hsum_e :
      (∑ e ∈ S_W, (1 / ((e.totient : ℝ) * totientMinusTwo e))) ≤ 1 + 2 / Real.sqrt (w : ℝ) := by
    have h1_mem : 1 ∈ S_W :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
    rw [← Finset.add_sum_erase S_W _ h1_mem]
    have h1_val : 1 / (((1 : ℕ).totient : ℝ) * totientMinusTwo 1) = 1 := by
      unfold totientMinusTwo; simp
    rw [h1_val]
    have hsub_erase : S_W.erase 1 ⊆ Finset.Icc (w + 1) R := by
      intro e he
      rcases Finset.mem_erase.mp he with ⟨hne1, heS⟩
      exact Finset.mem_Icc.mpr ⟨(he_decay e heS).2 hne1, (Finset.mem_Icc.mp (Finset.mem_filter.mp heS).1).2⟩
    have herase_le :
        (∑ e ∈ S_W.erase 1, (1 / ((e.totient : ℝ) * totientMinusTwo e))) ≤
          2 / Real.sqrt (w : ℝ) := by
      calc (∑ e ∈ S_W.erase 1, (1 / ((e.totient : ℝ) * totientMinusTwo e)))
          ≤ ∑ e ∈ S_W.erase 1, (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
            Finset.sum_le_sum fun e he => (he_decay e (Finset.mem_erase.mp he).2).1
        _ ≤ ∑ e ∈ Finset.Icc (w + 1) R, (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_erase (fun _ _ _ => by positivity)
        _ ≤ 2 / Real.sqrt (w : ℝ) := sum_inv_mul_sqrt_Icc_le (by omega)
    linarith [herase_le]
  -- Bound `∑_{v ∈ S_W} 1 / φ(v) = sqfreeCoprimeTotientSum W R ≤ (φ(W)/W) ln R + C_W`
  have hsum_v_eq : (∑ v ∈ S_W, (1 / (v.totient : ℝ))) = sqfreeCoprimeTotientSum W (R : ℝ) := by
    dsimp only [S_W]; unfold sqfreeCoprimeTotientSum sqfreeCoprimeFinset
    rw [Nat.floor_natCast]
  have hsum_v_le :
      sqfreeCoprimeTotientSum W (R : ℝ) ≤
        ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) + totientAsymptoticConst W := by
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hap := (abs_le.mp (sqfree_coprime_inv_totient_log_approx hW_pos hR_ge1)).2
    linarith
  have hsum_v_nn : 0 ≤ ∑ v ∈ S_W, (1 / (v.totient : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ u ∈ S_W, (1 / totientMinusTwo u))
      ≤ (∑ e ∈ S_W, (1 / ((e.totient : ℝ) * totientMinusTwo e))) *
          (∑ v ∈ S_W, (1 / (v.totient : ℝ))) := hconv_prod
    _ ≤ (1 + 2 / Real.sqrt (w : ℝ)) *
          (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) + totientAsymptoticConst W) := by
        rw [hsum_v_eq] at hsum_v_nn ⊢
        exact mul_le_mul hsum_e hsum_v_le hsum_v_nn (by positivity)

/-- **Exact `q > R` Coprime Factorization of `shiftedSelberg1DPrimeDivForm`**:
Whenever `q` is a prime with `R < q`, `q` is coprime to every `d₁, d₂ ∈ sqfreeCoprimeFinset R W`,
so `lcm(q, lcm(d₁, d₂)) = q * lcm(d₁, d₂)` and
`shiftedSelberg1DPrimeDivForm R W q lam = (1 / (q - 1)) * shiftedSelberg1DQuadraticForm R W lam`. -/
theorem shiftedSelberg1DPrimeDivForm_eq_div_pred_of_gt {R W q : ℕ}
    (hq_pr : Nat.Prime q) (hq_gt : R < q) (lam : ℕ → ℝ) :
    shiftedSelberg1DPrimeDivForm R W q lam =
      (1 / ((q : ℝ) - 1)) * shiftedSelberg1DQuadraticForm R W lam := by
  unfold shiftedSelberg1DPrimeDivForm shiftedSelberg1DQuadraticForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd₁_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  have hd₁_R : d₁ ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
  have hd₂_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
  have hd₂_R : d₂ ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).2
  have hcop₁ : Nat.Coprime q d₁ :=
    hq_pr.coprime_iff_not_dvd.mpr fun hdvd => not_lt_of_ge (le_trans (Nat.le_of_dvd hd₁_pos hdvd) hd₁_R) hq_gt
  have hcop₂ : Nat.Coprime q d₂ :=
    hq_pr.coprime_iff_not_dvd.mpr fun hdvd => not_lt_of_ge (le_trans (Nat.le_of_dvd hd₂_pos hdvd) hd₂_R) hq_gt
  have hcop_lcm : Nat.Coprime q (Nat.lcm d₁ d₂) :=
    (hcop₁.mul_right hcop₂).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)
  have hlcm_eq : Nat.lcm q (Nat.lcm d₁ d₂) = q * Nat.lcm d₁ d₂ := hcop_lcm.lcm_eq_mul
  rw [hlcm_eq, Nat.totient_mul hcop_lcm, Nat.totient_prime hq_pr, Nat.cast_mul,
    Nat.cast_sub hq_pr.one_le, Nat.cast_one]
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
    linarith
  have hl_ne : (Nat.totient (Nat.lcm d₁ d₂) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.lcm_pos hd₁_pos hd₂_pos)))
  field_simp

/-- **Unified All-Prime Selberg Divisor-Form Upper Bound (`∀ q > w`)**:
For `2 ∣ W` and **every** prime `q` coprime to `W` (both `q ≤ R` and `R < q`),
`shiftedSelberg1DPrimeDivForm R W q (shiftedSelberg1DLambda R W) ≤
  (1 / (q - 1)) * shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W)`. -/
theorem shiftedSelberg1DPrimeDivForm_le_div_pred_mul_quadraticForm {R W q : ℕ}
    (h2W : 2 ∣ W) (hq_pr : Nat.Prime q) (hq_cpW : Nat.Coprime q W) :
    shiftedSelberg1DPrimeDivForm R W q (shiftedSelberg1DLambda R W) ≤
      (1 / ((q : ℝ) - 1)) *
        shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) := by
  by_cases hq_le : q ≤ R
  · have hq_mem : q ∈ sqfreeCoprimeFinset R W :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le⟩, hq_pr.squarefree, hq_cpW⟩
    rw [shiftedSelberg1DPrimeDivForm_diagonalization h2W hq_pr hq_mem,
      (shiftedSelberg1DQuadraticForm_diagonalization h2W).1]
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith only [h2q]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (one_div_pos.mpr hq1_pos))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u hu _ => ?_)
    · intro u hu
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨hicc, hsf, hcp⟩
      exact Finset.mem_filter.mpr ⟨hicc, hsf, (Nat.coprime_mul_iff_right.mp hcp).2⟩
    · exact one_div_nonneg.mpr
        (le_trans zero_le_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hu))
  · rw [shiftedSelberg1DPrimeDivForm_eq_div_pred_of_gt hq_pr (not_le.mp hq_le)]

/-- **Discrete Abel Summation-by-Parts Comparison Lemma on `Finset.Ioc w M`**:
For any non-negative non-increasing weight `g : ℕ → ℝ` on `(w, M]` (`g(k + 1) ≤ g(k)`, `0 ≤ g(M)`)
and any two cumulative sequences `A, B : ℕ → ℝ` with `A(w) = B(w) = 0` and `A(k) ≤ B(k)` on `(w, M]`,
`∑_{k ∈ Ioc w M} g(k) (A(k) - A(k - 1)) ≤ ∑_{k ∈ Ioc w M} g(k) (B(k) - B(k - 1))`. -/
theorem abel_decreasing_comparison_Ioc {w M : ℕ}
    (hwM : w < M) (g A B : ℕ → ℝ)
    (hgM_nn : 0 ≤ g M)
    (hg_anti : ∀ k, w + 1 ≤ k → k < M → g (k + 1) ≤ g k)
    (hAw : A w = 0) (hBw : B w = 0)
    (hAB : ∀ k ∈ Finset.Ioc w M, A k ≤ B k) :
    (∑ k ∈ Finset.Ioc w M, g k * (A k - A (k - 1))) ≤
      ∑ k ∈ Finset.Ioc w M, g k * (B k - B (k - 1)) := by
  have hsbp : ∀ (h : ℕ → ℝ), h w = 0 → ∀ N : ℕ,
      (∑ k ∈ Finset.Ioc w (w + 1 + N), g k * (h k - h (k - 1))) =
        g (w + 1 + N) * h (w + 1 + N) +
          ∑ k ∈ Finset.Icc (w + 1) (w + N), (g k - g (k + 1)) * h k := by
    intro h hhw N
    induction N with
    | zero =>
      have hioc : Finset.Ioc w (w + 1 + 0) = {w + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have hicc : Finset.Icc (w + 1) (w + 0) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hioc, hicc, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel, hhw]
      simp
    | succ N ih =>
      have hioc :
          Finset.Ioc w (w + 1 + (N + 1)) =
            insert (w + 1 + (N + 1)) (Finset.Ioc w (w + 1 + N)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot_ioc : (w + 1 + (N + 1)) ∉ Finset.Ioc w (w + 1 + N) := by
        simp only [Finset.mem_Ioc]; omega
      have hicc :
          Finset.Icc (w + 1) (w + (N + 1)) =
            insert (w + 1 + N) (Finset.Icc (w + 1) (w + N)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_icc : (w + 1 + N) ∉ Finset.Icc (w + 1) (w + N) := by
        simp only [Finset.mem_Icc]; omega
      rw [hioc, Finset.sum_insert hnot_ioc, ih, hicc, Finset.sum_insert hnot_icc]
      have hsub_idx : w + 1 + (N + 1) - 1 = w + 1 + N := by omega
      have hadd_idx : w + 1 + N + 1 = w + 1 + (N + 1) := by omega
      rw [hsub_idx, hadd_idx]
      ring
  let N := M - (w + 1)
  have hMN : w + 1 + N = M := by omega
  have hwN : w + N = M - 1 := by omega
  have hA_eq := hsbp A hAw N
  have hB_eq := hsbp B hBw N
  rw [hMN, hwN] at hA_eq hB_eq
  rw [hA_eq, hB_eq]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (hAB M (Finset.mem_Ioc.mpr ⟨hwM, le_rfl⟩)) hgM_nn)
    (Finset.sum_le_sum fun k hk => ?_)
  rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
  have hk_lt_M : k < M := by omega
  exact mul_le_mul_of_nonneg_left
    (hAB k (Finset.mem_Ioc.mpr ⟨by omega, le_of_lt hk_lt_M⟩))
    (sub_nonneg.mpr (hg_anti k hlo hk_lt_M))

/-- **Integral-Free Discrete Kuhn–Abel Two-Regime Telescoping Bound**:
For `5 ≤ w`, `w + 1 ≤ R₁`, and `R₁ ≤ y`, setting `L₁ = ln R₁`, `L_y = ln y`, and
`G(k) = min(1, L₁ / ln k) * (1 - ln k / L_y)`, one has
`∑_{w < q ≤ y, Prime q} G(q) * (ln q / (q - 1)) ≤
  (1 + 1 / w) * (L₁ * (ln(L_y / L₁) + L₁ / (2 * L_y)) + ln(w + 1) + ln 4)`. -/
theorem kuhnRichert_abel_telescoping_bound {w R₁ y : ℕ}
    (hw : 5 ≤ w) (hR₁ : w + 1 ≤ R₁) (hRy : R₁ ≤ y) :
    let L₁ : ℝ := Real.log (R₁ : ℝ)
    let L_y : ℝ := Real.log (y : ℝ)
    let G : ℕ → ℝ := fun k =>
      min (1 : ℝ) (L₁ / Real.log (k : ℝ)) * (1 - Real.log (k : ℝ) / L_y)
    (∑ q ∈ (Finset.Ioc w y).filter Nat.Prime,
        G q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) ≤
      (1 + 1 / (w : ℝ)) *
        (L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y)) +
          Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by
  intro L₁ L_y G
  have hw_lt_y : w < y := by omega
  have hlog_w1_pos : 0 < Real.log ((w + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < w + 1))
  have hL₁_ge_w1 : Real.log ((w + 1 : ℕ) : ℝ) ≤ L₁ :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hR₁)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hlog_w1_pos hL₁_ge_w1
  have hL₁_le_Ly : L₁ ≤ L_y :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hRy)
  have hLy_pos : 0 < L_y := lt_of_lt_of_le hL₁_pos hL₁_le_Ly
  -- Monotonicity & bounds of `G` on `Finset.Ioc w y`
  have hG_bounds : ∀ k ∈ Finset.Ioc w y, 0 ≤ G k ∧ G k ≤ 1 := by
    intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨hkw, hky⟩
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk_le_Ly : Real.log (k : ℝ) ≤ L_y :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hky)
    have hm_nn : 0 ≤ min (1 : ℝ) (L₁ / Real.log (k : ℝ)) :=
      le_min zero_le_one (div_nonneg (le_of_lt hL₁_pos) (le_of_lt hlogk_pos))
    have hm_le1 : min (1 : ℝ) (L₁ / Real.log (k : ℝ)) ≤ 1 := min_le_left _ _
    have hf2_nn : 0 ≤ 1 - Real.log (k : ℝ) / L_y :=
      sub_nonneg.mpr ((div_le_one hLy_pos).mpr hlogk_le_Ly)
    have hf2_le1 : 1 - Real.log (k : ℝ) / L_y ≤ 1 :=
      sub_le_self 1 (div_nonneg (le_of_lt hlogk_pos) (le_of_lt hLy_pos))
    exact ⟨mul_nonneg hm_nn hf2_nn,
      le_trans (mul_le_mul hm_le1 hf2_le1 hf2_nn zero_le_one) (one_mul 1).le⟩
  have hG_anti : ∀ k, w + 1 ≤ k → k < y → G (k + 1) ≤ G k := by
    intro k hlo hhi
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
    have hlogk1_le_Ly : Real.log ((k + 1 : ℕ) : ℝ) ≤ L_y :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k + 1 ≤ y))
    have hm_anti :
        min (1 : ℝ) (L₁ / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          min (1 : ℝ) (L₁ / Real.log (k : ℝ)) :=
      min_le_min_left 1
        (div_le_div_of_nonneg_left (le_of_lt hL₁_pos) hlogk_pos hlog_mono)
    have hf2_anti :
        1 - Real.log ((k + 1 : ℕ) : ℝ) / L_y ≤ 1 - Real.log (k : ℝ) / L_y :=
      sub_le_sub_left (div_le_div_of_nonneg_right hlog_mono (le_of_lt hLy_pos)) 1
    exact mul_le_mul hm_anti hf2_anti
      (sub_nonneg.mpr ((div_le_one hLy_pos).mpr hlogk1_le_Ly))
      (le_min zero_le_one (div_nonneg (le_of_lt hL₁_pos) (le_of_lt hlogk_pos)))
  -- Set up cumulative prime sum `A` and Chebyshev envelope `B`
  let A : ℕ → ℝ := fun k =>
    ∑ q ∈ (Finset.Ioc w k).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1)
  let B : ℕ → ℝ := fun k =>
    if k ≤ w then 0 else (1 + 1 / (w : ℝ)) * (Real.log (k : ℝ) + Real.log 4)
  have hAw : A w = 0 := by
    dsimp [A]
    have hemp : Finset.Ioc w w = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp]; simp
  have hBw : B w = 0 := by dsimp [B]; rw [if_pos le_rfl]
  have hAB : ∀ k ∈ Finset.Ioc w y, A k ≤ B k := by
    intro k hk
    have hkw : w < k := (Finset.mem_Ioc.mp hk).1
    dsimp [A, B]
    rw [if_neg (not_le.mpr hkw)]
    exact sum_prime_log_div_pred_Ioc_le (by omega) (by omega)
  have hA_diff :
      (∑ q ∈ (Finset.Ioc w y).filter Nat.Prime,
          G q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) =
        ∑ k ∈ Finset.Ioc w y, G k * (A k - A (k - 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkw : w + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hioc_step : Finset.Ioc w k = insert k (Finset.Ioc w (k - 1)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_mem : k ∉ Finset.Ioc w (k - 1) := by
      simp only [Finset.mem_Ioc]; omega
    have hdiff_k :
        A k - A (k - 1) =
          if Nat.Prime k then Real.log (k : ℝ) / ((k : ℝ) - 1) else 0 := by
      dsimp [A]
      rw [hioc_step, Finset.filter_insert]
      by_cases hpr : Nat.Prime k
      · rw [if_pos hpr, if_pos hpr,
          Finset.sum_insert (fun h => hnot_mem (Finset.mem_filter.mp h).1),
          add_sub_cancel_right]
      · rw [if_neg hpr, if_neg hpr, sub_self]
    rw [hdiff_k]
    split_ifs <;> ring
  rw [hA_diff]
  refine le_trans
    (abel_decreasing_comparison_Ioc hw_lt_y G A B
      (hG_bounds y (Finset.mem_Ioc.mpr ⟨hw_lt_y, le_rfl⟩)).1 hG_anti hAw hBw hAB) ?_
  -- Split `Finset.Ioc w y` into `{w + 1}` and `Finset.Icc (w + 2) y`
  have hioc_split :
      Finset.Ioc w y = insert (w + 1) (Finset.Icc (w + 2) y) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
  have hw1_not : (w + 1) ∉ Finset.Icc (w + 2) y := by
    simp only [Finset.mem_Icc]; omega
  rw [hioc_split, Finset.sum_insert hw1_not]
  have hBw1 :
      G (w + 1) * (B (w + 1) - B w) ≤
        (1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by
    rw [hBw, sub_zero]
    have hB_val : B (w + 1) = (1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by
      dsimp [B]; rw [if_neg (by omega)]
    rw [hB_val]
    have hB_nn : 0 ≤ (1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) :=
      mul_nonneg (by positivity)
        (add_nonneg (le_of_lt hlog_w1_pos) (Real.log_nonneg (by norm_num)))
    calc G (w + 1) * ((1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4))
        ≤ 1 * ((1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4)) :=
          mul_le_mul_of_nonneg_right
            (hG_bounds (w + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).2 hB_nn
      _ = _ := one_mul _
  have hB_tail_eq :
      (∑ k ∈ Finset.Icc (w + 2) y, G k * (B k - B (k - 1))) =
        (1 + 1 / (w : ℝ)) *
          ∑ k ∈ Finset.Icc (w + 2) y,
            G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lo : w + 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hBk : B k = (1 + 1 / (w : ℝ)) * (Real.log (k : ℝ) + Real.log 4) := by
      dsimp [B]; rw [if_neg (by omega)]
    have hBkm1 : B (k - 1) = (1 + 1 / (w : ℝ)) * (Real.log ((k - 1 : ℕ) : ℝ) + Real.log 4) := by
      dsimp [B]; rw [if_neg (by omega)]
    rw [hBk, hBkm1]; ring
  -- Split `Finset.Icc (w + 2) y` into `Finset.Icc (w + 2) R₁` and `Finset.Icc (R₁ + 1) y`
  have hicc_union :
      Finset.Icc (w + 2) y = Finset.Icc (w + 2) R₁ ∪ Finset.Icc (R₁ + 1) y := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hicc_disj : Disjoint (Finset.Icc (w + 2) R₁) (Finset.Icc (R₁ + 1) y) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  -- Helper for finite telescoping `∑_{k ∈ Icc (A + 1) B} (f k - f (k - 1)) = f B - f A` (`A ≤ B`)
  have htele_Icc : ∀ (f : ℕ → ℝ) {A₀ B₀ : ℕ}, A₀ ≤ B₀ →
      (∑ k ∈ Finset.Icc (A₀ + 1) B₀, (f k - f (k - 1))) = f B₀ - f A₀ := by
    intro f A₀ B₀ hAB₀
    have hbij :
        (∑ k ∈ Finset.Icc (A₀ + 1) B₀, (f k - f (k - 1))) =
          ∑ j ∈ Finset.range (B₀ - A₀), (f (A₀ + (j + 1)) - f (A₀ + j)) := by
      symm
      refine Finset.sum_bij (fun j _ => A₀ + (j + 1)) ?_ ?_ ?_ ?_
      · intro j hj; dsimp only
        have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; dsimp only at h; omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact ⟨k - (A₀ + 1), Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _; dsimp only
        have hsub : A₀ + (j + 1) - 1 = A₀ + j := by omega
        rw [hsub]
    rw [hbij, Finset.sum_range_sub (fun j => f (A₀ + j)) (B₀ - A₀),
      show A₀ + (B₀ - A₀) = B₀ by omega, Nat.add_zero]
  -- Regime 1 (`w + 2 ≤ k ≤ R₁`): `G k = 1 - ln k / L_y`
  have hreg1 :
      (∑ k ∈ Finset.Icc (w + 2) R₁,
          G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
        (L₁ - Real.log ((w + 1 : ℕ) : ℝ)) -
          (L₁ ^ 2 - (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2) / (2 * L_y) := by
    have hpt1 : ∀ k ∈ Finset.Icc (w + 2) R₁,
        G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
          ((Real.log (k : ℝ) - (Real.log (k : ℝ)) ^ 2 / (2 * L_y)) -
            (Real.log ((k - 1 : ℕ) : ℝ) - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / (2 * L_y))) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
      have hlogk_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlogk_le_L₁ : Real.log (k : ℝ) ≤ L₁ :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hk_hi)
      have hmin1 : min (1 : ℝ) (L₁ / Real.log (k : ℝ)) = 1 :=
        min_eq_left ((one_le_div hlogk_pos).mpr hlogk_le_L₁)
      dsimp [G]
      rw [hmin1, one_mul]
      let u := Real.log ((k - 1 : ℕ) : ℝ)
      let v := Real.log (k : ℝ)
      have hdiff :
          ((v - v ^ 2 / (2 * L_y)) - (u - u ^ 2 / (2 * L_y))) -
            (1 - v / L_y) * (v - u) =
          (v - u) ^ 2 / (2 * L_y) := by
        have : L_y ≠ 0 := ne_of_gt hLy_pos
        field_simp; ring
      have hsq_nn : 0 ≤ (v - u) ^ 2 / (2 * L_y) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    calc (∑ k ∈ Finset.Icc (w + 2) R₁,
            G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.Icc ((w + 1) + 1) R₁,
            ((Real.log (k : ℝ) - (Real.log (k : ℝ)) ^ 2 / (2 * L_y)) -
              (Real.log ((k - 1 : ℕ) : ℝ) - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / (2 * L_y))) :=
          Finset.sum_le_sum hpt1
      _ = (L₁ - L₁ ^ 2 / (2 * L_y)) -
            (Real.log ((w + 1 : ℕ) : ℝ) - (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2 / (2 * L_y)) :=
          htele_Icc (fun m => Real.log (m : ℝ) - (Real.log (m : ℝ)) ^ 2 / (2 * L_y)) hR₁
      _ = (L₁ - Real.log ((w + 1 : ℕ) : ℝ)) -
            (L₁ ^ 2 - (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2) / (2 * L_y) := by ring
  -- Regime 2 (`R₁ + 1 ≤ k ≤ y`): `G k = (L₁ / ln k) * (1 - ln k / L_y)`
  have hreg2 :
      (∑ k ∈ Finset.Icc (R₁ + 1) y,
          G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
        L₁ * ((Real.log L_y - Real.log L₁) - (L_y - L₁) / L_y) := by
    have hpt2 : ∀ k ∈ Finset.Icc (R₁ + 1) y,
        G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
          L₁ *
            ((Real.log (Real.log (k : ℝ)) - Real.log (k : ℝ) / L_y) -
              (Real.log (Real.log ((k - 1 : ℕ) : ℝ)) - Real.log ((k - 1 : ℕ) : ℝ) / L_y)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, _⟩
      have hkm1_ge_R₁ : R₁ ≤ k - 1 := by omega
      have hlog_km1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hL₁_pos
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hkm1_ge_R₁))
      have hlogk_ge_L₁ : L₁ ≤ Real.log (k : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : R₁ ≤ k))
      have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hL₁_pos hlogk_ge_L₁
      have hmin2 : min (1 : ℝ) (L₁ / Real.log (k : ℝ)) = L₁ / Real.log (k : ℝ) :=
        min_eq_right ((div_le_one hlogk_pos).mpr hlogk_ge_L₁)
      dsimp [G]
      rw [hmin2]
      let u := Real.log ((k - 1 : ℕ) : ℝ)
      let v := Real.log (k : ℝ)
      have hlog_uv : (v - u) / v ≤ Real.log v - Real.log u := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hlog_km1_pos hlogk_pos)
        rw [Real.log_div (ne_of_gt hlog_km1_pos) (ne_of_gt hlogk_pos)] at hle
        have h1 : (v - u) / v = 1 - u / v := by
          have : v ≠ 0 := ne_of_gt hlogk_pos
          field_simp
        linarith
      have halg :
          (L₁ / v) * (1 - v / L_y) * (v - u) =
            L₁ * ((v - u) / v - (v - u) / L_y) := by
        have hv_ne : v ≠ 0 := ne_of_gt hlogk_pos
        have hLy_ne : L_y ≠ 0 := ne_of_gt hLy_pos
        field_simp
      rw [halg]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hL₁_pos)
      have hrhs_alg :
          (Real.log v - v / L_y) - (Real.log u - u / L_y) =
            (Real.log v - Real.log u) - (v - u) / L_y := by ring
      rw [hrhs_alg]
      linarith [hlog_uv]
    calc (∑ k ∈ Finset.Icc (R₁ + 1) y,
            G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.Icc (R₁ + 1) y,
            L₁ *
              ((Real.log (Real.log (k : ℝ)) - Real.log (k : ℝ) / L_y) -
                (Real.log (Real.log ((k - 1 : ℕ) : ℝ)) - Real.log ((k - 1 : ℕ) : ℝ) / L_y)) :=
          Finset.sum_le_sum hpt2
      _ = L₁ *
            ∑ k ∈ Finset.Icc (R₁ + 1) y,
              ((Real.log (Real.log (k : ℝ)) - Real.log (k : ℝ) / L_y) -
                (Real.log (Real.log ((k - 1 : ℕ) : ℝ)) - Real.log ((k - 1 : ℕ) : ℝ) / L_y)) :=
          (Finset.mul_sum _ _ _).symm
      _ = L₁ * ((Real.log L_y - L_y / L_y) - (Real.log L₁ - L₁ / L_y)) := by
          rw [htele_Icc (fun m => Real.log (Real.log (m : ℝ)) - Real.log (m : ℝ) / L_y) hRy]
      _ = L₁ * ((Real.log L_y - Real.log L₁) - (L_y - L₁) / L_y) := by ring
  -- Combine `hBw1`, `hreg1`, and `hreg2`
  rw [hB_tail_eq, hicc_union, Finset.sum_union hicc_disj]
  have hlog_div_eq : Real.log (L_y / L₁) = Real.log L_y - Real.log L₁ :=
    Real.log_div (ne_of_gt hLy_pos) (ne_of_gt hL₁_pos)
  have hw1_sq_le : (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2 / (2 * L_y) ≤ Real.log ((w + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.log ((w + 1 : ℕ) : ℝ) ≤ 2 * L_y := by
      linarith [le_trans hL₁_ge_w1 hL₁_le_Ly, hLy_pos]
    nlinarith [hlog_w1_pos, h1]
  have hcomb_inner :
      ((L₁ - Real.log ((w + 1 : ℕ) : ℝ)) -
          (L₁ ^ 2 - (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2) / (2 * L_y)) +
        L₁ * ((Real.log L_y - Real.log L₁) - (L_y - L₁) / L_y) =
      L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y)) -
        Real.log ((w + 1 : ℕ) : ℝ) +
        (Real.log ((w + 1 : ℕ) : ℝ)) ^ 2 / (2 * L_y) := by
    rw [hlog_div_eq]
    have hLy_ne : L_y ≠ 0 := ne_of_gt hLy_pos
    field_simp; ring
  have htail_le :
      (1 + 1 / (w : ℝ)) *
        ((∑ k ∈ Finset.Icc (w + 2) R₁,
            G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) +
          (∑ k ∈ Finset.Icc (R₁ + 1) y,
            G k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))) ≤
      (1 + 1 / (w : ℝ)) *
        (L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hreg1, hreg2, hcomb_inner, hw1_sq_le]
  rw [Nat.add_sub_cancel]
  have hrhs_dist :
      (1 + 1 / (w : ℝ)) *
        (L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y)) +
          Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) =
      (1 + 1 / (w : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) +
        (1 + 1 / (w : ℝ)) * (L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y))) := by ring
  linarith [hBw1, htail_le, hrhs_dist]

/-!
## 2. Power-Saving `z₀`-Rough Squarefree Pruning, Weighted Progression Transfer, & Kuhn–Richert `(p, P_r)` Engine
-/

/-- For every positive integer `n`, the number of divisors `n.divisors.card` is at most
`2 ^ primeOmega n`. -/
theorem divisors_card_le_two_pow_primeOmega :
    ∀ {n : ℕ}, 1 ≤ n → n.divisors.card ≤ 2 ^ primeOmega n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      rw [Nat.divisors_one, Finset.card_singleton, primeOmega_one, pow_zero]
    · let p := n.minFac
      let k := n / p
      have hp : Nat.Prime p := Nat.minFac_prime hn_eq1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpk : p * k = n := Nat.mul_div_cancel' hp_dvd
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp.pos
      have hk_lt : k < n := Nat.div_lt_self hn1 hp.one_lt
      have hsub : n.divisors ⊆ k.divisors ∪ k.divisors.image (fun d => p * d) := by
        intro d hd
        have hd_dvd : d ∣ p * k := hpk.symm ▸ Nat.dvd_of_mem_divisors hd
        rw [Finset.mem_union]
        by_cases hpd : p ∣ d
        · right
          rcases hpd with ⟨e, rfl⟩
          have he_k : e ∣ k := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd_dvd
          exact Finset.mem_image.mpr
            ⟨e, Nat.mem_divisors.mpr ⟨he_k, Nat.ne_of_gt hk1⟩, rfl⟩
        · left
          have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          have hd_k : d ∣ k := hcop.dvd_of_dvd_mul_right (mul_comm p k ▸ hd_dvd)
          exact Nat.mem_divisors.mpr ⟨hd_k, Nat.ne_of_gt hk1⟩
      have hcard_u :
          n.divisors.card ≤ k.divisors.card + (k.divisors.image (fun d => p * d)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcard_img : (k.divisors.image (fun d => p * d)).card ≤ k.divisors.card :=
        Finset.card_image_le
      have homega_eq : primeOmega n = 1 + primeOmega k := by
        rw [← hpk, primeOmega_mul hp.ne_zero (Nat.ne_of_gt hk1), primeOmega_prime hp]
      rw [homega_eq, pow_add, pow_one]
      have hih := ih k hk_lt hk1
      omega

/-- **Power-Saving `z₀`-Rough Non-Squarefree Shifted-Neighbor Pruning Bound**:
Whenever `5 ≤ w ≤ z₀`, `1 ≤ R`, `1 ≤ X`, `W = ∏_{2 ≤ p ≤ w, Prime p} p`, `b₀ = W - 1`,
`4 * W * X < (z₀ + 1) ^ (M_om + 1)`, and `∀ d, |lam d| ≤ Λ_max` (`0 ≤ Λ_max`),
the total 1D Selberg weight of all non-squarefree `z₀`-rough shifted neighbors
`m ∈ Icc X (2 * X)` (`z₀ < (W * m + b₀ + 2).minFac ∧ ¬ Squarefree (W * m + b₀ + 2)`) satisfies
`∑_{m ∈ BadSq} w_R(W * m + b₀ + 2) * mPrimeLog m ≤
  4 ^ M_om * Λ_max ^ 2 * ln(3 * W * X) * (X / z₀ + √(4 * W * X))`. -/
theorem shifted_rough_nonSquarefree_sum_le
    {w z₀ R W X M_om : ℕ} {Λ_max : ℝ} {lam : ℕ → ℝ}
    (hw : 5 ≤ w) (hwz : w ≤ z₀) (_hR : 1 ≤ R) (hX1 : 1 ≤ X)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hMom : 4 * W * X < (z₀ + 1) ^ (M_om + 1))
    (hΛ_nn : 0 ≤ Λ_max) (hlam_le : ∀ d : ℕ, |lam d| ≤ Λ_max) :
    let b₀ : ℕ := W - 1
    let mPrimeLog : ℕ → ℝ := fun m =>
      if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0
    let BadSq := (Finset.Icc X (2 * X)).filter
      (fun m => z₀ < (W * m + b₀ + 2).minFac ∧ ¬ Squarefree (W * m + b₀ + 2))
    (∑ m ∈ BadSq, shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) ≤
      (4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) *
        ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) := by
  intro b₀ mPrimeLog BadSq
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
  have hW_le_WX : W ≤ W * X := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * X := Nat.mul_le_mul_left W hX1
  -- Pointwise bound on `shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m` for `m ∈ BadSq`
  have hpt_bad : ∀ m ∈ BadSq,
      shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m ≤
        (4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hrough, _⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨_, hm_hi⟩
    let n := W * m + b₀ + 2
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hn_le_4WX : n ≤ 4 * W * X := by
      dsimp [n, b₀]
      calc W * m + (W - 1) + 2
          ≤ (W * (2 * X) + W) + W * X :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1))
              (le_trans hW_ge2 hW_le_WX)
        _ ≤ (W * (2 * X) + W * X) + W * X :=
            Nat.add_le_add_right (Nat.add_le_add_left hW_le_WX _) _
        _ = 4 * W * X := by ring
    have homega_le : primeOmega n ≤ M_om :=
      primeOmega_le_of_minFac_gt_of_lt_pow hn1 hrough (lt_of_le_of_lt hn_le_4WX hMom)
    have hdiv_le : n.divisors.card ≤ 2 ^ M_om :=
      le_trans (divisors_card_le_two_pow_primeOmega hn1) (Nat.pow_le_pow_right (by omega) homega_le)
    have hw_le : shiftedSelberg1DWeight R W lam n ≤ (4 : ℝ) ^ M_om * Λ_max ^ 2 := by
      unfold shiftedSelberg1DWeight
      rw [← Finset.sum_filter]
      have hsub_div : (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n) ⊆ n.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, Nat.ne_of_gt hn1⟩
      have habs_sum :
          |∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), lam d| ≤
            ((2 : ℝ) ^ M_om) * Λ_max := by
        calc |∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), lam d|
            ≤ ∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), |lam d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), Λ_max :=
              Finset.sum_le_sum fun d _ => hlam_le d
          _ = (((sqfreeCoprimeFinset R W).filter (fun d => d ∣ n)).card : ℝ) * Λ_max := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ M_om) * Λ_max := by
              have hc : ((sqfreeCoprimeFinset R W).filter (fun d => d ∣ n)).card ≤ 2 ^ M_om :=
                le_trans (Finset.card_le_card hsub_div) hdiv_le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hΛ_nn
      calc (∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), lam d) ^ 2
          = |∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => d ∣ n), lam d| ^ 2 := (sq_abs _).symm
        _ ≤ (((2 : ℝ) ^ M_om) * Λ_max) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
        _ = (4 : ℝ) ^ M_om * Λ_max ^ 2 := by
            rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ (M_om * 2) = ((2 : ℝ) ^ 2) ^ M_om by
              rw [← pow_mul, mul_comm]]
            norm_num
    have hmPL_nn : 0 ≤ mPrimeLog m := by
      dsimp [mPrimeLog]
      split_ifs with hpr
      · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
      · exact le_rfl
    have hmPL_le : mPrimeLog m ≤ Real.log ((3 * W * X : ℕ) : ℝ) := by
      dsimp [mPrimeLog]
      split_ifs with hpr
      · have hp_le : W * m + b₀ ≤ 3 * W * X := by
          dsimp [b₀]
          calc W * m + (W - 1) ≤ W * (2 * X) + W :=
                Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1)
            _ ≤ W * (2 * X) + W * X := Nat.add_le_add_left hW_le_WX _
            _ = 3 * W * X := by ring
        exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast hp_le)
      · exact Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 3 * W * X))
    exact mul_le_mul hw_le hmPL_le hmPL_nn (by positivity)
  -- Cover `BadSq` by `q ∈ Icc (z₀ + 1) (Nat.sqrt (4 * W * X))` with `Prime q ∧ q * q ∣ (W * m + b₀ + 2)`
  let Q_hi : ℕ := Nat.sqrt (4 * W * X)
  let SqBox : ℕ → Finset ℕ := fun q =>
    if Nat.Prime q then
      (Finset.Icc X (2 * X)).filter (fun m => q * q ∣ (W * m + b₀ + 2))
    else ∅
  have hBad_sub : BadSq ⊆ (Finset.Icc (z₀ + 1) Q_hi).biUnion SqBox := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hrough, hnot_sf⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨_, hm_hi⟩
    let n := W * m + b₀ + 2
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hn_le_4WX : n ≤ 4 * W * X := by
      dsimp [n, b₀]
      calc W * m + (W - 1) + 2
          ≤ (W * (2 * X) + W) + W * X :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1))
              (le_trans hW_ge2 hW_le_WX)
        _ ≤ (W * (2 * X) + W * X) + W * X :=
            Nat.add_le_add_right (Nat.add_le_add_left hW_le_WX _) _
        _ = 4 * W * X := by ring
    rw [Nat.squarefree_iff_prime_squarefree] at hnot_sf
    push_neg at hnot_sf
    rcases hnot_sf with ⟨q, hq_pr, hqq_dvd⟩
    have hq_dvd_n : q ∣ n := dvd_trans ⟨q, rfl⟩ hqq_dvd
    have hq_ge_min : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_n
    have hq_lo : z₀ + 1 ≤ q := by dsimp [n] at hq_ge_min; omega
    have hqq_le : q * q ≤ 4 * W * X := le_trans (Nat.le_of_dvd hn1 hqq_dvd) hn_le_4WX
    have hq_hi : q ≤ Q_hi := Nat.le_sqrt.mpr hqq_le
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩, ?_⟩
    dsimp [SqBox]
    rw [if_pos hq_pr]
    exact Finset.mem_filter.mpr ⟨hm_icc, hqq_dvd⟩
  -- Bound `(SqBox q).card ≤ X / (q * q) + 1` for every `q ∈ Icc (z₀ + 1) Q_hi`
  have hSqBox_card : ∀ q ∈ Finset.Icc (z₀ + 1) Q_hi,
      ((SqBox q).card : ℝ) ≤ (X : ℝ) / ((q : ℝ) ^ 2) + 1 := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq_lo, _⟩
    dsimp [SqBox]
    split_ifs with hq_pr
    · have hq_gt_w : w < q := by omega
      have hcop_qW : Nat.Coprime q W := by
        rw [hW_eq]
        refine Nat.Coprime.prod_right fun p hp_mem => ?_
        have hp_le_w : p ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
        exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
          have heq := (hp_pr.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one
          omega
      have hcop_qqW : Nat.Coprime (q * q) W := hcop_qW.mul_left hcop_qW
      let S_q := (Finset.Icc X (2 * X)).filter (fun m => q * q ∣ (W * m + b₀ + 2))
      have hqq_pos : 0 < q * q := Nat.mul_pos hq_pr.pos hq_pr.pos
      have hinj_le : ∀ {a b : ℕ}, a ∈ S_q → b ∈ S_q → a ≤ b →
          (a - X) / (q * q) = (b - X) / (q * q) → a = b := by
        intro a b ha hb hab hdiv_eq
        have ha_lo : X ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have ha_dvd : q * q ∣ W * a + b₀ + 2 := (Finset.mem_filter.mp ha).2
        have hb_dvd : q * q ∣ W * b + b₀ + 2 := (Finset.mem_filter.mp hb).2
        have hdiff_W : (W * b + b₀ + 2) - (W * a + b₀ + 2) = W * (b - a) := by
          have h1 : W * a ≤ W * b := Nat.mul_le_mul_left W hab
          have h2 : W * b - W * a = W * (b - a) := (Nat.mul_sub_left_distrib W b a).symm
          omega
        have hdvd_Wba : q * q ∣ W * (b - a) := hdiff_W ▸ Nat.dvd_sub hb_dvd ha_dvd
        have hdvd_ba : q * q ∣ (b - a) := hcop_qqW.dvd_of_dvd_mul_left hdvd_Wba
        rcases hdvd_ba with ⟨t, ht⟩
        have hbX : b - X = (a - X) + (q * q) * t := by omega
        have hdiv_b : (b - X) / (q * q) = (a - X) / (q * q) + t := by
          rw [hbX, Nat.add_mul_div_left (a - X) t hqq_pos]
        have ht0 : t = 0 := by omega
        rw [ht0, mul_zero, add_zero] at hbX
        have hb_lo : X ≤ b := le_trans ha_lo hab
        omega
      have hcard_nat : S_q.card ≤ (Finset.Icc 0 (X / (q * q))).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m - X) / (q * q)) ?_ ?_
        · intro m hm
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1 with ⟨_, hm_hi⟩
          have hmX : m - X ≤ X := by omega
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hmX⟩)
        · intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          rcases Nat.le_total m₁ m₂ with hle | hge
          · exact hinj_le (Finset.mem_coe.mp hm₁) (Finset.mem_coe.mp hm₂) hle heq
          · exact (hinj_le (Finset.mem_coe.mp hm₂) (Finset.mem_coe.mp hm₁) hge heq.symm).symm
      rw [Nat.card_Icc, Nat.sub_zero] at hcard_nat
      have hdiv_le_r : ((X / (q * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((q : ℝ) ^ 2) := by
        have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hq_pr.pos)
        rw [le_div_iff₀ hq2_pos]
        have hnat : (X / (q * q)) * (q * q) ≤ X := Nat.div_mul_le_self X (q * q)
        have hcast : (((X / (q * q)) * (q * q) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith [show (q : ℝ) * (q : ℝ) = (q : ℝ) ^ 2 by ring, hcast]
      have h1 : (S_q.card : ℝ) ≤ ((X / (q * q) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith
    · rw [Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum `(X / q^2 + 1)` over `q ∈ Finset.Icc (z₀ + 1) Q_hi`
  have hBad_card :
      (BadSq.card : ℝ) ≤ (X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ) := by
    have hc_bi : BadSq.card ≤ ∑ q ∈ Finset.Icc (z₀ + 1) Q_hi, (SqBox q).card :=
      le_trans (Finset.card_le_card hBad_sub) Finset.card_biUnion_le
    have hc_r : (BadSq.card : ℝ) ≤ ∑ q ∈ Finset.Icc (z₀ + 1) Q_hi, ((SqBox q).card : ℝ) := by
      exact_mod_cast hc_bi
    refine le_trans hc_r ?_
    refine le_trans (Finset.sum_le_sum hSqBox_card) ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · by_cases hle_hi : z₀ + 1 ≤ Q_hi
      · have hpt_inv : ∀ q ∈ Finset.Icc (z₀ + 1) Q_hi,
            (X : ℝ) / ((q : ℝ) ^ 2) ≤
              (X : ℝ) * (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
          intro q hq
          have hq_lo : z₀ + 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by omega : 0 < q - 1)
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          have hinv_le : 1 / ((q : ℝ) ^ 2) ≤ 1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hqm1_pos hq_pos)
              (by rw [hsub_cast]; nlinarith)
          have hfrac_eq :
              1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) = 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
            have h1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hqm1_pos
            have h2 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
            field_simp
            rw [hsub_cast]; ring
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (hfrac_eq ▸ hinv_le) (Nat.cast_nonneg X)
        calc (∑ q ∈ Finset.Icc (z₀ + 1) Q_hi, (X : ℝ) / ((q : ℝ) ^ 2))
            ≤ ∑ q ∈ Finset.Icc (z₀ + 1) Q_hi,
                (X : ℝ) * (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) :=
              Finset.sum_le_sum hpt_inv
          _ = (X : ℝ) *
                ∑ q ∈ Finset.Icc (z₀ + 1) Q_hi, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (X : ℝ) * (1 / (z₀ : ℝ) - 1 / (Q_hi : ℝ)) := by
              congr 1
              have hbij :
                  (∑ q ∈ Finset.Icc (z₀ + 1) Q_hi, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) =
                    ∑ j ∈ Finset.range (Q_hi - z₀),
                      (1 / ((z₀ + j : ℕ) : ℝ) - 1 / ((z₀ + (j + 1) : ℕ) : ℝ)) := by
                symm
                refine Finset.sum_bij (fun j _ => z₀ + (j + 1)) ?_ ?_ ?_ ?_
                · intro j hj; dsimp only
                  have := Finset.mem_range.mp hj
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                · intro j₁ _ j₂ _ h; dsimp only at h; omega
                · intro q hq
                  rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
                  exact ⟨q - (z₀ + 1), Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
                · intro j _; dsimp only
                  have hs : z₀ + (j + 1) - 1 = z₀ + j := by omega
                  rw [hs]
              rw [hbij, Finset.sum_range_sub' (fun j => 1 / ((z₀ + j : ℕ) : ℝ)) (Q_hi - z₀),
                Nat.add_zero, show z₀ + (Q_hi - z₀) = Q_hi by omega]
          _ ≤ (X : ℝ) * (1 / (z₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (sub_le_self _ (by positivity)) (Nat.cast_nonneg X)
          _ = (X : ℝ) / (z₀ : ℝ) := mul_one_div _ _
      · have hemp : Finset.Icc (z₀ + 1) Q_hi = ∅ := Finset.Icc_eq_empty hle_hi
        rw [hemp, Finset.sum_empty]
        positivity
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hle_Q : Q_hi + 1 - (z₀ + 1) ≤ Q_hi := by omega
      have hQ_sq : (Q_hi : ℝ) ^ 2 ≤ ((4 * W * X : ℕ) : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le (4 * W * X)
      have hQ_le_sqrt : (Q_hi : ℝ) ≤ Real.sqrt ((4 * W * X : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg Q_hi)]
        exact Real.sqrt_le_sqrt hQ_sq
      exact le_trans (by exact_mod_cast hle_Q) hQ_le_sqrt
  calc (∑ m ∈ BadSq, shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m)
      ≤ ∑ _m ∈ BadSq, ((4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ)) :=
        Finset.sum_le_sum hpt_bad
    _ = (BadSq.card : ℝ) * ((4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) *
          ((4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ)) := by
        have hlog3_nn : 0 ≤ Real.log ((3 * W * X : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 3 * W * X))
        exact mul_le_mul_of_nonneg_right hBad_card (by positivity)
    _ = _ := by ring

/-- **Weighted 1D Shifted-Prime Selberg Divisor-Sum Progression Approximation**:
For `5 ≤ w ≤ y`, `W = ∏_{2 ≤ p ≤ w, Prime p} p`, `b₀ = W - 1`, `1 ≤ R`, `1 ≤ X`, any profile
`lam : ℕ → ℝ` with `∀ d, |lam d| ≤ Λ_max` (`0 ≤ Λ_max`), and **any** bounded prime weight
`ν : ℕ → ℝ` satisfying `∀ q ∈ (Ioc w y).filter Prime, |ν q| ≤ 1`:
`|(∑_{q ∈ Q_primes} ν(q) * ∑_{m ∈ Icc X (2 * X), q ∣ (W * m + b₀ + 2)} w_R(W * m + b₀ + 2) * mPrimeLog m) -
  ((W * X + 1) / φ(W)) * (∑_{q ∈ Q_primes} ν(q) * shiftedSelberg1DPrimeDivForm R W q lam)| ≤
    Λ_max ^ 2 * (Err Y₂ + Err Y₁)`
where `Err Y = ∑_{D ∈ sqfreeCoprimeFinset (y * R^2) W} d(D)^3 * maxChebyshevThetaAPError Y (W * D)`. -/
theorem shiftedSelberg1D_weighted_primeDiv_approx
    {w y R W X : ℕ} {Λ_max : ℝ} {lam ν : ℕ → ℝ}
    (hw : 5 ≤ w) (hwy : w ≤ y) (_hR : 1 ≤ R) (hX1 : 1 ≤ X)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hΛ_nn : 0 ≤ Λ_max) (hlam_le : ∀ d : ℕ, |lam d| ≤ Λ_max)
    (hν_le1 : ∀ q ∈ (Finset.Ioc w y).filter Nat.Prime, |ν q| ≤ 1) :
    let b₀ : ℕ := W - 1
    let Q_primes := (Finset.Ioc w y).filter Nat.Prime
    let Y₂ : ℝ := ((2 * W * X + b₀ : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + b₀ - 1 : ℕ) : ℝ)
    let mPrimeLog : ℕ → ℝ := fun m =>
      if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0
    let Err : ℝ → ℝ := fun Y =>
      ∑ D ∈ sqfreeCoprimeFinset (y * R ^ 2) W,
        ((D.divisors.card : ℝ) ^ 3) * maxChebyshevThetaAPError Y (W * D)
    |(∑ q ∈ Q_primes,
        ν q *
          ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
            shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
        (∑ q ∈ Q_primes, ν q * shiftedSelberg1DPrimeDivForm R W q lam)| ≤
      Λ_max ^ 2 * (Err Y₂ + Err Y₁) := by
  intro b₀ Q_primes Y₂ Y₁ mPrimeLog Err
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  let S_W := sqfreeCoprimeFinset R W
  let S_M := sqfreeCoprimeFinset (y * R ^ 2) W
  have hy1 : 1 ≤ y := by omega
  have herr_pt : ∀ D ∈ S_M,
      |(∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => D ∣ (W * m + b₀ + 2)), mPrimeLog m) -
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / (D.totient : ℝ))| ≤
      maxChebyshevThetaAPError Y₂ (W * D) + maxChebyshevThetaAPError Y₁ (W * D) := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hD_icc, _, hcp_DW⟩
    exact wTrick_shifted_div_prime_log_approx h2W hW_pos hX1 (Finset.mem_Icc.mp hD_icc).1 hcp_DW
  have hlam_prod : ∀ d₁ d₂ : ℕ, |lam d₁ * lam d₂| ≤ Λ_max ^ 2 := fun d₁ d₂ => by
    rw [abs_mul, sq]
    exact mul_le_mul (hlam_le d₁) (hlam_le d₂) (abs_nonneg _) hΛ_nn
  have hw_exp : ∀ (F : Finset ℕ),
      (∑ m ∈ F, shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) =
        ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          (lam d₁ * lam d₂) *
            (∑ m ∈ F.filter (fun m => Nat.lcm d₁ d₂ ∣ (W * m + b₀ + 2)), mPrimeLog m) := by
    intro F
    have hpt_m : ∀ m ∈ F,
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m =
          ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
            if Nat.lcm d₁ d₂ ∣ (W * m + b₀ + 2) then
              (lam d₁ * lam d₂) * mPrimeLog m
            else 0 := by
      intro m _
      unfold shiftedSelberg1DWeight
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ (W * m + b₀ + 2) <;> by_cases h2 : d₂ ∣ (W * m + b₀ + 2)
      · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
      · rw [if_pos h1, if_neg h2,
          if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right _ _) hl)), mul_zero, zero_mul]
      · rw [if_neg h1,
          if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left _ _) hl)), zero_mul, zero_mul]
      · rw [if_neg h1,
          if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left _ _) hl)), zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hpt_m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hlcm_pair_mem : ∀ d₁ ∈ S_W, ∀ d₂ ∈ S_W, Nat.lcm d₁ d₂ ∈ sqfreeCoprimeFinset (R ^ 2) W := by
    intro d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hd₁ with ⟨hicc1, hsf1, hcp1⟩
    rcases Finset.mem_filter.mp hd₂ with ⟨hicc2, hsf2, hcp2⟩
    rcases Finset.mem_Icc.mp hicc1 with ⟨h1_1, h1_R⟩
    rcases Finset.mem_Icc.mp hicc2 with ⟨h2_1, h2_R⟩
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.lcm_pos h1_1 h2_1
    have hlcm_le : Nat.lcm d₁ d₂ ≤ R ^ 2 := by
      rw [sq]
      exact le_trans (Nat.le_of_dvd (Nat.mul_pos h1_1 h2_1) (Nat.lcm_dvd_mul d₁ d₂))
        (Nat.mul_le_mul h1_R h2_R)
    have hsf_lcm : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp_dvd
      have hpp_mul : p * p ∣ d₁ * d₂ := dvd_trans hpp_dvd (Nat.lcm_dvd_mul d₁ d₂)
      have hp_mul : p ∣ d₁ * d₂ := dvd_trans ⟨p, rfl⟩ hpp_mul
      rcases hp.dvd_mul.mp hp_mul with hp1 | hp2
      · by_cases hp2' : p ∣ d₂
        · rcases hp1 with ⟨a, rfl⟩
          rcases hp2' with ⟨b, rfl⟩
          have hlcm_pab : Nat.lcm (p * a) (p * b) = p * Nat.lcm a b := Nat.lcm_mul_left p a b
          rw [hlcm_pab] at hpp_dvd
          have hp_lcm : p ∣ Nat.lcm a b := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp_dvd
          have hp_ab : p ∣ a * b := dvd_trans hp_lcm (Nat.lcm_dvd_mul a b)
          rcases hp.dvd_mul.mp hp_ab with hpa | hpb
          · rcases hpa with ⟨c, rfl⟩
            exact hp.ne_one (Nat.isUnit_iff.mp (hsf1 p ⟨c, by ring⟩))
          · rcases hpb with ⟨c, rfl⟩
            exact hp.ne_one (Nat.isUnit_iff.mp (hsf2 p ⟨c, by ring⟩))
        · have hcop_p2 : Nat.Coprime (p * p) d₂ :=
            (hp.coprime_iff_not_dvd.mpr hp2').mul_left (hp.coprime_iff_not_dvd.mpr hp2')
          exact hp.ne_one (Nat.isUnit_iff.mp (hsf1 p (hcop_p2.dvd_of_dvd_mul_right hpp_mul)))
      · have hp1' : ¬ (p ∣ d₁) := by
          by_contra h1
          rcases h1 with ⟨a, rfl⟩
          rcases hp2 with ⟨b, rfl⟩
          have hlcm_pab : Nat.lcm (p * a) (p * b) = p * Nat.lcm a b := Nat.lcm_mul_left p a b
          rw [hlcm_pab] at hpp_dvd
          have hp_ab : p ∣ a * b :=
            dvd_trans ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp_dvd) (Nat.lcm_dvd_mul a b)
          rcases hp.dvd_mul.mp hp_ab with ⟨c, rfl⟩ | ⟨c, rfl⟩
          · exact hp.ne_one (Nat.isUnit_iff.mp (hsf1 p ⟨c, by ring⟩))
          · exact hp.ne_one (Nat.isUnit_iff.mp (hsf2 p ⟨c, by ring⟩))
        have hcop_p1 : Nat.Coprime (p * p) d₁ :=
          (hp.coprime_iff_not_dvd.mpr hp1').mul_left (hp.coprime_iff_not_dvd.mpr hp1')
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf2 p (hcop_p1.dvd_of_dvd_mul_left hpp_mul)))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlcm_pos, hlcm_le⟩, hsf_lcm,
       (hcp1.mul_left hcp2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)⟩
  have hlcm_triple_mem : ∀ q ∈ Q_primes, ∀ d₁ ∈ S_W, ∀ d₂ ∈ S_W,
      Nat.lcm q (Nat.lcm d₁ d₂) ∈ S_M := by
    intro q hq d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    rcases Finset.mem_Ioc.mp hq_ioc with ⟨hq_gt_w, hq_le_y⟩
    have hl := hlcm_pair_mem d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hl with ⟨hl_icc, hsf_l, hcp_l⟩
    rcases Finset.mem_Icc.mp hl_icc with ⟨hl_pos, hl_hi⟩
    have hq_cpW : Nat.Coprime q W := by
      rw [hW_eq]
      refine Nat.Coprime.prod_right fun p hp_mem => ?_
      have hp_le_w : p ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
      exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
        have heq := (hp_pr.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one
        omega
    have hpos3 : 1 ≤ Nat.lcm q (Nat.lcm d₁ d₂) := Nat.lcm_pos hq_pr.one_le hl_pos
    have hhi3 : Nat.lcm q (Nat.lcm d₁ d₂) ≤ y * R ^ 2 :=
      le_trans (Nat.le_of_dvd (Nat.mul_pos hq_pr.one_le hl_pos) (Nat.lcm_dvd_mul q _))
        (Nat.mul_le_mul hq_le_y hl_hi)
    have hsf3 : Squarefree (Nat.lcm q (Nat.lcm d₁ d₂)) := by
      by_cases hql : q ∣ Nat.lcm d₁ d₂
      · rwa [Nat.lcm_eq_right hql]
      · have hcop_ql : Nat.Coprime q (Nat.lcm d₁ d₂) := hq_pr.coprime_iff_not_dvd.mpr hql
        rw [hcop_ql.lcm_eq_mul]
        exact Nat.squarefree_mul_iff.mpr ⟨hcop_ql, hq_pr.squarefree, hsf_l⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos3, hhi3⟩, hsf3,
       (hq_cpW.mul_left hcp_l).coprime_dvd_left (Nat.lcm_dvd_mul q _)⟩
  have hexp_q : ∀ q ∈ Q_primes,
      ν q *
        (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) =
      ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
        (ν q * (lam d₁ * lam d₂)) *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter
              (fun m => Nat.lcm q (Nat.lcm d₁ d₂) ∣ (W * m + b₀ + 2)), mPrimeLog m) := by
    intro q _
    rw [hw_exp ((Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← mul_assoc]
    congr 2
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun m _ => ?_
    exact ⟨fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2,
      fun hl => ⟨dvd_trans (Nat.dvd_lcm_left _ _) hl,
        dvd_trans (Nat.dvd_lcm_right _ _) hl⟩⟩
  rw [Finset.sum_congr rfl hexp_q]
  unfold shiftedSelberg1DPrimeDivForm
  have hrhs2 :
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
        (∑ q ∈ Q_primes,
          ν q *
            ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
              lam d₁ * lam d₂ / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ)) =
      ∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
        (ν q * (lam d₁ * lam d₂)) *
          ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (1 / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hrhs2]
  let Triple := Q_primes ×ˢ (S_W ×ˢ S_W)
  have hflat_lhs :
      (∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
        (ν q * (lam d₁ * lam d₂)) *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter
              (fun m => Nat.lcm q (Nat.lcm d₁ d₂) ∣ (W * m + b₀ + 2)), mPrimeLog m)) =
      ∑ t ∈ Triple,
        (ν t.1 * (lam t.2.1 * lam t.2.2)) *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter
              (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) := by
    symm
    dsimp [Triple]
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_product _ _ _
  have hflat_rhs :
      (∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
        (ν q * (lam d₁ * lam d₂)) *
          ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (1 / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ)))) =
      ∑ t ∈ Triple,
        (ν t.1 * (lam t.2.1 * lam t.2.2)) *
          ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ))) := by
    symm
    dsimp [Triple]
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_product _ _ _
  rw [hflat_lhs, hflat_rhs, ← Finset.sum_sub_distrib]
  have hmaps3 : ∀ t ∈ Triple, Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∈ S_M :=
    fun t ht => hlcm_triple_mem t.1 (Finset.mem_product.mp ht).1
      t.2.1 (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
      t.2.2 (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
  have hpt3 : ∀ t ∈ Triple,
      |(ν t.1 * (lam t.2.1 * lam t.2.2)) *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter
              (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
        (ν t.1 * (lam t.2.1 * lam t.2.2)) *
          ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ)))| ≤
      Λ_max ^ 2 *
        (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
          maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) := by
    intro t ht
    rw [← mul_sub, abs_mul, abs_mul]
    have hν1 : |ν t.1| * |lam t.2.1 * lam t.2.2| ≤ Λ_max ^ 2 := by
      calc |ν t.1| * |lam t.2.1 * lam t.2.2|
          ≤ 1 * Λ_max ^ 2 :=
            mul_le_mul (hν_le1 t.1 (Finset.mem_product.mp ht).1)
              (hlam_prod t.2.1 t.2.2) (abs_nonneg _) zero_le_one
        _ = Λ_max ^ 2 := one_mul _
    exact mul_le_mul hν1 (herr_pt _ (hmaps3 t ht)) (abs_nonneg _) (sq_nonneg _)
  have hfiber3 : ∀ D ∈ S_M,
      (Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D)).card ≤
        D.divisors.card ^ 3 := by
    intro D hD
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
    have hsub :
        Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D) ⊆
          D.divisors ×ˢ (D.divisors ×ˢ D.divisors) := by
      intro t ht
      have hl := (Finset.mem_filter.mp ht).2
      have h1 : t.1 ∣ D := hl ▸ Nat.dvd_lcm_left _ _
      have h23 : Nat.lcm t.2.1 t.2.2 ∣ D := hl ▸ Nat.dvd_lcm_right _ _
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨h1, by omega⟩,
         Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) h23, by omega⟩,
           Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) h23, by omega⟩⟩⟩
    have hc3 :
        (Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D)).card ≤
          (D.divisors ×ˢ (D.divisors ×ˢ D.divisors)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_product] at hc3
    have hp3 : D.divisors.card * (D.divisors.card * D.divisors.card) = D.divisors.card ^ 3 := by
      ring
    rwa [hp3] at hc3
  calc |∑ t ∈ Triple,
          ((ν t.1 * (lam t.2.1 * lam t.2.2)) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
          (ν t.1 * (lam t.2.1 * lam t.2.2)) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ))))|
      ≤ ∑ t ∈ Triple,
          Λ_max ^ 2 *
            (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
              maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt3)
    _ = Λ_max ^ 2 *
          ∑ D ∈ S_M,
            ∑ t ∈ Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D),
              (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
                maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) := by
        rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps3]
    _ ≤ Λ_max ^ 2 *
          ∑ D ∈ S_M,
            ((D.divisors.card : ℝ) ^ 3) *
              (maxChebyshevThetaAPError Y₂ (W * D) + maxChebyshevThetaAPError Y₁ (W * D)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D hD => ?_) (sq_nonneg _)
        have hc :
            (∑ t ∈ Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D),
              (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
                maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)))) =
            ((Triple.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D)).card : ℝ) *
              (maxChebyshevThetaAPError Y₂ (W * D) + maxChebyshevThetaAPError Y₁ (W * D)) := by
          rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hc]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hfiber3 D hD)
          (add_nonneg (maxChebyshevThetaAPError_nonneg _ _) (maxChebyshevThetaAPError_nonneg _ _))
    _ = Λ_max ^ 2 * (Err Y₂ + Err Y₁) := by
        dsimp [Err, S_M]
        congr 1
        simp_rw [mul_add]
        exact Finset.sum_add_distrib

private def listAbsSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => |x| + listAbsSum xs

private theorem listAbsSum_nonneg : ∀ bs : List ℝ, 0 ≤ listAbsSum bs
  | [] => le_rfl
  | x :: xs => add_nonneg (abs_nonneg x) (listAbsSum_nonneg xs)

private theorem le_listAbsSum_of_mem : ∀ {b : ℝ} {bs : List ℝ}, b ∈ bs → b ≤ listAbsSum bs
  | b, x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_trans (le_abs_self b) (le_add_of_nonneg_right (listAbsSum_nonneg xs))
    · exact le_trans (le_listAbsSum_of_mem hmem) (le_add_of_nonneg_left (abs_nonneg x))

private theorem exists_nat_ge_and_forall_le_log (N : ℕ) (bs : List ℝ) :
    ∃ X : ℕ, 4 ≤ X ∧ N ≤ X ∧ ∀ b ∈ bs, b ≤ Real.log (X : ℝ) := by
  let L : ℝ := listAbsSum bs
  obtain ⟨X_raw, hX_raw⟩ := exists_nat_gt (Real.exp L)
  refine ⟨max X_raw (max 4 N), le_trans (le_max_left 4 N) (le_max_right _ _),
    le_trans (le_max_right 4 N) (le_max_right _ _), fun b hb => ?_⟩
  have hexp : Real.exp L < ((max X_raw (max 4 N) : ℕ) : ℝ) :=
    lt_of_lt_of_le hX_raw (by exact_mod_cast le_max_left X_raw (max 4 N))
  have hlt : L < Real.log ((max X_raw (max 4 N) : ℕ) : ℝ) := by
    rw [← Real.log_exp L]
    exact Real.log_lt_log (Real.exp_pos L) hexp
  exact le_of_lt (lt_of_le_of_lt (le_listAbsSum_of_mem hb) hlt)

/-- Continuous two-regime Kuhn–Richert prime weight on `(w, y]`: equal to `1` on `(w, z₀]`
(eliminating all prime factors `≤ z₀`) and `a * (1 - ln q / ln y)` on `(z₀, y]`. -/
def kuhnRichertNu (z₀ y : ℕ) (a : ℝ) (q : ℕ) : ℝ :=
  if q ≤ z₀ then (1 : ℝ) else a * (1 - Real.log (q : ℝ) / Real.log (y : ℝ))

private theorem kuhnRichert_weighted_quadraticForm_gap_lo
    {w z₀ R₁ R y W X : ℕ}
    {a β c c'₁ η δ_c gap_main C_tail : ℝ}
    (hw5 : 5 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hw2_le_z₀ : w + 2 ≤ z₀) (hz₀_le_R₁ : z₀ ≤ R₁)
    (hR₁_le_R : R₁ ≤ R) (hR_le_y : R ≤ y)
    (hX1 : 1 ≤ X) (hlogX_ge2 : 2 ≤ Real.log (X : ℝ))
    (ha_pos : 0 < a) (ha_le1 : a ≤ 1)
    (hc_pos : 0 < c) (hβ_pos : 0 < β) (hc'₁_pos : 0 < c'₁)
    (hc'₁_ge_half : c / 2 ≤ c'₁) (hη_lt_c : η < c) (hc_le_β : c ≤ β)
    (hgap_main_pos : 0 < gap_main)
    (hw_sieve_factor :
      (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) *
        (((1 - a) * η + a * η ^ 2 / β) + a * c * (Real.log (β / c'₁) + c / (2 * β))) ≤
      c - gap_main / 2)
    (hLR_lo : c * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (R : ℝ))
    (hLR_le : Real.log (R : ℝ) ≤ c * Real.log (X : ℝ))
    (hL₁_ge_c'₁ : c'₁ * Real.log (X : ℝ) ≤ Real.log (R₁ : ℝ))
    (hlogz₀_le_η : Real.log (z₀ : ℝ) ≤ η * Real.log (X : ℝ))
    (hlog_Ly_L₁_le : Real.log (Real.log (y : ℝ) / Real.log (R₁ : ℝ)) ≤ Real.log (β / c'₁))
    (hL₁_2Ly_le : Real.log (R₁ : ℝ) / (2 * Real.log (y : ℝ)) ≤ c / (2 * β))
    (hz₀_Ly_le : Real.log (z₀ : ℝ) / Real.log (y : ℝ) ≤ η / β)
    (hRR₁_sqrt_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2) ≤ Real.sqrt ((R / R₁ : ℕ) : ℝ))
    (hR_le_X : (R : ℝ) ≤ (X : ℝ)) (hy_le_X : (y : ℝ) ≤ (X : ℝ))
    (hC1_le_log : totientAsymptoticConst 1 ≤ Real.log (X : ℝ))
    (hCtail_X : (1 + Real.log (X : ℝ)) ^ (2 : ℕ) ≤ C_tail * (X : ℝ) ^ (δ_c / 2))
    (hconst_le :
      ((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W +
        24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) +
        384 * C_tail + 1 ≤
      ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ))
    (hsub_le :
      ((360 * totientAsymptoticConst W + 1) /
        (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8))) ^ 2 ≤ Real.log (X : ℝ)) :
    let Q_primes := (Finset.Ioc w y).filter Nat.Prime
    let lam := shiftedSelberg1DLambda R W
    (∀ q ∈ Q_primes, 0 ≤ kuhnRichertNu z₀ y a q ∧
      kuhnRichertNu z₀ y a q ≤ 1 ∧ |kuhnRichertNu z₀ y a q| ≤ 1) ∧
    (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 4) * Real.log (X : ℝ) ≤
      shiftedSelberg1DQuadraticForm R W lam -
        ∑ q ∈ Q_primes, kuhnRichertNu z₀ y a q * shiftedSelberg1DPrimeDivForm R W q lam) := by
  intro Q_primes lam
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have htotW_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hW_pos)
  have hW_pos_r : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have htotW_ratio_pos : 0 < (W.totient : ℝ) / (W : ℝ) := div_pos htotW_pos hW_pos_r
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_w_ge1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ w))
  have hsqrt_w_pos : 0 < Real.sqrt (w : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_w_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge2]
  have hw1_le_R₁ : w + 1 ≤ R₁ := by omega
  have hR_ge1 : 1 ≤ R := by omega
  have hy_ge2 : 2 ≤ y := by omega
  have hy_ge1 : 1 ≤ y := by omega
  obtain ⟨L_X, hLX_eq⟩ : ∃ L_X : ℝ, L_X = 1 + Real.log (X : ℝ) := ⟨_, rfl⟩
  have hLX_pos : 0 < L_X := by rw [hLX_eq]; linarith only [hlogX_pos]
  have hC1_le_LX : totientAsymptoticConst 1 ≤ L_X := by rw [hLX_eq]; linarith only [hC1_le_log]
  let L₁ : ℝ := Real.log (R₁ : ℝ)
  let L_R : ℝ := Real.log (R : ℝ)
  let L_y : ℝ := Real.log (y : ℝ)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (mul_pos hc'₁_pos hlogX_pos) hL₁_ge_c'₁
  have hL₁_le_LR : L₁ ≤ L_R :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hR₁_le_R)
  have hLR_le_Ly : L_R ≤ L_y :=
    Real.log_le_log (Nat.cast_pos.mpr hR_ge1) (by exact_mod_cast hR_le_y)
  have hLy_pos : 0 < L_y := lt_of_lt_of_le hL₁_pos (le_trans hL₁_le_LR hLR_le_Ly)
  have hν_bounds : ∀ q ∈ Q_primes,
      0 ≤ kuhnRichertNu z₀ y a q ∧ kuhnRichertNu z₀ y a q ≤ 1 ∧ |kuhnRichertNu z₀ y a q| ≤ 1 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    have hqy : q ≤ y := (Finset.mem_Ioc.mp hq_ioc).2
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
    have hlogq_le_Ly : Real.log (q : ℝ) ≤ L_y :=
      Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hqy)
    unfold kuhnRichertNu
    change 0 ≤ (if q ≤ z₀ then (1 : ℝ) else a * (1 - Real.log (q : ℝ) / L_y)) ∧ _
    split_ifs with hqz
    · exact ⟨zero_le_one, le_rfl, by norm_num⟩
    · have hf_nn : 0 ≤ 1 - Real.log (q : ℝ) / L_y :=
        sub_nonneg.mpr ((div_le_one hLy_pos).mpr hlogq_le_Ly)
      have hf_le1 : 1 - Real.log (q : ℝ) / L_y ≤ 1 :=
        sub_le_self 1 (div_nonneg hlogq_nn (le_of_lt hLy_pos))
      have hnn : 0 ≤ a * (1 - Real.log (q : ℝ) / L_y) := mul_nonneg (le_of_lt ha_pos) hf_nn
      have hle1 : a * (1 - Real.log (q : ℝ) / L_y) ≤ 1 :=
        le_trans (mul_le_mul ha_le1 hf_le1 hf_nn zero_le_one) (one_mul 1).le
      exact ⟨hnn, hle1, by rw [abs_of_nonneg hnn]; exact hle1⟩
  refine ⟨hν_bounds, ?_⟩
  have hQ_main_lo :
      ((W.totient : ℝ) / (W : ℝ)) * c * Real.log (X : ℝ) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W) ≤
        shiftedSelberg1DQuadraticForm R W lam := by
    have h1 := (shiftedSelberg1DQuadraticForm_diagonalization (R := R) h2W).2
    have h2 := (abs_le.mp (sqfree_coprime_inv_totient_log_approx hW_pos
      (by exact_mod_cast hR_ge1 : (1 : ℝ) ≤ (R : ℝ)))).1
    have hmul_W :
        ((W.totient : ℝ) / (W : ℝ)) * (c * Real.log (X : ℝ) - Real.log 2) ≤
          ((W.totient : ℝ) / (W : ℝ)) * L_R :=
      mul_le_mul_of_nonneg_left hLR_lo (le_of_lt htotW_ratio_pos)
    dsimp [lam, L_R] at hmul_W ⊢
    linarith only [h1, h2, hmul_W]
  let G : ℕ → ℝ := fun k =>
    min (1 : ℝ) (L₁ / Real.log (k : ℝ)) * (1 - Real.log (k : ℝ) / L_y)
  have hLR_div_L₁_ge1 : 1 ≤ L_R / L₁ := (one_le_div hL₁_pos).mpr hL₁_le_LR
  have hLR_div_L₁_le2 : L_R / L₁ ≤ 2 := by
    rw [div_le_iff₀ hL₁_pos]
    have hL₁_half : (c / 2) * Real.log (X : ℝ) ≤ L₁ :=
      le_trans (mul_le_mul_of_nonneg_right hc'₁_ge_half (le_of_lt hlogX_pos)) hL₁_ge_c'₁
    linarith only [hLR_le, hL₁_half]
  have hQ_div_weighted_pt : ∀ q ∈ Q_primes,
      kuhnRichertNu z₀ y a q * shiftedSelberg1DPrimeDivForm R W q lam ≤
        (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            ((if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) +
              a * (L_R / L₁) * (G q * (Real.log (q : ℝ) / ((q : ℝ) - 1)))) +
          (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
            8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1))) := by
    intro q hq
    have hν_b := hν_bounds q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    rcases Finset.mem_Ioc.mp hq_ioc with ⟨hq_gt_w, hq_le_y⟩
    have hq_cpW : Nat.Coprime q W := by
      rw [hW_eq]
      refine Nat.Coprime.prod_right fun p hp_mem => ?_
      have hp_le_w : p ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
      exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
        have heq := (hp_pr.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one
        omega
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith only [h2q]
    have hlogq_pos : 0 < Real.log (q : ℝ) :=
      Real.log_pos (by exact_mod_cast hq_pr.one_lt)
    have hlogq_le_Ly : Real.log (q : ℝ) ≤ L_y :=
      Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hq_le_y)
    have hf_nn : 0 ≤ 1 - Real.log (q : ℝ) / L_y :=
      sub_nonneg.mpr ((div_le_one hLy_pos).mpr hlogq_le_Ly)
    have hrem_nn :
        0 ≤ ((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
          8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)) := by
      have := totientAsymptoticConst_pos hW_pos
      positivity
    by_cases hq_le_R₁ : q ≤ R₁
    · have hq_le_R : q ≤ R := le_trans hq_le_R₁ hR₁_le_R
      have hlogq_le_L₁ : Real.log (q : ℝ) ≤ L₁ :=
        Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hq_le_R₁)
      have hGq_eq : G q = 1 - Real.log (q : ℝ) / L_y := by
        dsimp [G]
        rw [min_eq_left ((one_le_div hlogq_pos).mpr hlogq_le_L₁), one_mul]
      have hq_mem : q ∈ sqfreeCoprimeFinset R W :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_R⟩, hq_pr.squarefree, hq_cpW⟩
      have hdiv_raw :
          shiftedSelberg1DPrimeDivForm R W q lam ≤
            (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
              (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1))) := by
        dsimp [lam]
        rw [shiftedSelberg1DPrimeDivForm_diagonalization h2W hq_pr hq_mem]
        have hstrip := sum_inv_totientMinusTwo_strip_le hw5 hR_ge1 hq_pr.one_le hq_le_R hW_eq
        have hdiv_mono : R / R₁ ≤ R / q := Nat.div_le_div_left hq_le_R₁ hq_pr.pos
        have hsqrt_Rq_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2) ≤ Real.sqrt ((R / q : ℕ) : ℝ) :=
          le_trans hRR₁_sqrt_ge (Real.sqrt_le_sqrt (by exact_mod_cast hdiv_mono))
        have hCR_le_2LX : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
          have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
          rw [hLX_eq] at hC1_le_LX ⊢
          linarith only [hC1_le_LX, hlogR_le]
        have htail_le :
            2 * (totientAsymptoticConst 1 + Real.log (R : ℝ)) / Real.sqrt ((R / q : ℕ) : ℝ) ≤
              8 * L_X / (X : ℝ) ^ (δ_c / 2) := by
          have hden_pos : 0 < (1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2) :=
            mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _)
          calc 2 * (totientAsymptoticConst 1 + Real.log (R : ℝ)) / Real.sqrt ((R / q : ℕ) : ℝ)
              ≤ 2 * (2 * L_X) / ((1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hCR_le_2LX (by norm_num)) hden_pos hsqrt_Rq_ge
            _ = 8 * L_X / (X : ℝ) ^ (δ_c / 2) := by field_simp; ring
        have hcomb := mul_le_mul_of_nonneg_left (le_trans hstrip (add_le_add le_rfl htail_le))
          (one_div_nonneg.mpr (le_of_lt hq1_pos))
        linarith only [hcomb,
          show (1 / ((q : ℝ) - 1)) *
              ((1 + 2 / Real.sqrt (w : ℝ)) *
                (((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) + 2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) =
            (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
              (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1))) by ring]
      have hmul_ν := mul_le_mul_of_nonneg_left hdiv_raw hν_b.1
      have hν_rem :
          kuhnRichertNu z₀ y a q * (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
              8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1))) ≤
            ((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
              8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)) := by
        calc kuhnRichertNu z₀ y a q * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hν_b.2.1 hrem_nn
          _ = _ := one_mul _
      have hν_lead :
          kuhnRichertNu z₀ y a q * (Real.log (q : ℝ) / ((q : ℝ) - 1)) ≤
            (if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) +
              a * (L_R / L₁) * (G q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) := by
        rw [hGq_eq]
        have hfrac_nn : 0 ≤ Real.log (q : ℝ) / ((q : ℝ) - 1) :=
          div_nonneg (le_of_lt hlogq_pos) (le_of_lt hq1_pos)
        have ha_scale :
            a * (1 - Real.log (q : ℝ) / L_y) ≤
              a * (L_R / L₁) * (1 - Real.log (q : ℝ) / L_y) := by
          have h1 : 1 * (a * (1 - Real.log (q : ℝ) / L_y)) ≤
              (L_R / L₁) * (a * (1 - Real.log (q : ℝ) / L_y)) :=
            mul_le_mul_of_nonneg_right hLR_div_L₁_ge1 (mul_nonneg (le_of_lt ha_pos) hf_nn)
          linarith only [h1, show (L_R / L₁) * (a * (1 - Real.log (q : ℝ) / L_y)) =
            a * (L_R / L₁) * (1 - Real.log (q : ℝ) / L_y) by ring]
        unfold kuhnRichertNu
        change (if q ≤ z₀ then (1 : ℝ) else a * (1 - Real.log (q : ℝ) / L_y)) * _ ≤ _
        split_ifs with hqz
        · have hlogq_le_z₀ : Real.log (q : ℝ) ≤ Real.log (z₀ : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hqz)
          have hqz_div : Real.log (q : ℝ) / L_y ≤ Real.log (z₀ : ℝ) / L_y :=
            div_le_div_of_nonneg_right hlogq_le_z₀ (le_of_lt hLy_pos)
          have h1_le :
              (1 : ℝ) ≤ ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) +
                a * (L_R / L₁) * (1 - Real.log (q : ℝ) / L_y) := by
            have hdecomp : (1 : ℝ) = ((1 - a) + a * (Real.log (q : ℝ) / L_y)) +
                a * (1 - Real.log (q : ℝ) / L_y) := by ring
            have hex : a * (Real.log (q : ℝ) / L_y) ≤ a * (Real.log (z₀ : ℝ) / L_y) :=
              mul_le_mul_of_nonneg_left hqz_div (le_of_lt ha_pos)
            linarith only [hdecomp, hex, ha_scale]
          have hm := mul_le_mul_of_nonneg_right h1_le hfrac_nn
          linarith only [hm,
            show (((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) +
                a * (L_R / L₁) * (1 - Real.log (q : ℝ) / L_y)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) =
              ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                  (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
                a * (L_R / L₁) * ((1 - Real.log (q : ℝ) / L_y) *
                  (Real.log (q : ℝ) / ((q : ℝ) - 1))) by ring]
        · have hm := mul_le_mul_of_nonneg_right ha_scale hfrac_nn
          linarith only [hm,
            show (a * (L_R / L₁) * (1 - Real.log (q : ℝ) / L_y)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) =
              0 + a * (L_R / L₁) * ((1 - Real.log (q : ℝ) / L_y) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1))) by ring]
      have hlead_mul := mul_le_mul_of_nonneg_left hν_lead
        (by positivity : 0 ≤ (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)))
      linarith only [hmul_ν, hν_rem, hlead_mul,
        show kuhnRichertNu z₀ y a q *
            ((1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
              (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)))) =
          (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
              (kuhnRichertNu z₀ y a q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) +
            kuhnRichertNu z₀ y a q * (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
              8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1))) by ring]
    · have hq_gt_R₁ : R₁ < q := not_le.mp hq_le_R₁
      have hnot_qz : ¬ (q ≤ z₀) := by omega
      have hL₁_le_logq : L₁ ≤ Real.log (q : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast le_of_lt hq_gt_R₁)
      have hGq_eq :
          (L_R / L₁) * (G q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) =
            (1 - Real.log (q : ℝ) / L_y) * (L_R / ((q : ℝ) - 1)) := by
        dsimp [G]
        rw [min_eq_right ((div_le_one hlogq_pos).mpr hL₁_le_logq)]
        have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁_pos
        have hlogq_ne : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlogq_pos
        field_simp
      have hν_eq : kuhnRichertNu z₀ y a q = a * (1 - Real.log (q : ℝ) / L_y) := by
        unfold kuhnRichertNu; rw [if_neg hnot_qz]
      have hle_quad := shiftedSelberg1DPrimeDivForm_le_div_pred_mul_quadraticForm (R := R) h2W hq_pr hq_cpW
      have hquad_up := shiftedSelberg1DQuadraticForm_upper_le hw5 hR_ge1 hW_eq
      have hcomb1 :
          shiftedSelberg1DPrimeDivForm R W q lam ≤
            (1 / ((q : ℝ) - 1)) *
              ((1 + 2 / Real.sqrt (w : ℝ)) *
                (((W.totient : ℝ) / (W : ℝ)) * L_R + totientAsymptoticConst W)) :=
        le_trans hle_quad (mul_le_mul_of_nonneg_left hquad_up (one_div_nonneg.mpr (le_of_lt hq1_pos)))
      have hmul_ν := mul_le_mul_of_nonneg_left hcomb1 hν_b.1
      rw [if_neg hnot_qz, zero_add, mul_assoc a (L_R / L₁) _, hGq_eq]
      have hcW_nn : 0 ≤ totientAsymptoticConst W := le_of_lt (totientAsymptoticConst_pos hW_pos)
      have hrem_split :
          kuhnRichertNu z₀ y a q * ((1 / ((q : ℝ) - 1)) *
              ((1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W)) ≤
            ((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
              8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)) := by
        have h1 :
            kuhnRichertNu z₀ y a q * ((1 / ((q : ℝ) - 1)) *
                ((1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W)) ≤
              1 * ((1 / ((q : ℝ) - 1)) *
                ((1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W)) :=
          mul_le_mul_of_nonneg_right hν_b.2.1 (by positivity)
        have h2 :
            1 * ((1 / ((q : ℝ) - 1)) *
                ((1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W)) ≤
              ((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)) := by
          rw [one_mul, mul_comm (1 / ((q : ℝ) - 1)) _]
          refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (le_of_lt hq1_pos))
          have hw1_cW : (1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W ≤
              (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcW_nn]) (by positivity)
          have ht : 0 ≤ 8 * L_X / (X : ℝ) ^ (δ_c / 2) := by positivity
          linarith only [hw1_cW, ht]
        exact le_trans h1 h2
      have halg :
          kuhnRichertNu z₀ y a q * ((1 / ((q : ℝ) - 1)) *
              ((1 + 2 / Real.sqrt (w : ℝ)) *
                (((W.totient : ℝ) / (W : ℝ)) * L_R + totientAsymptoticConst W))) =
            (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                (a * ((1 - Real.log (q : ℝ) / L_y) * (L_R / ((q : ℝ) - 1)))) +
              kuhnRichertNu z₀ y a q * ((1 / ((q : ℝ) - 1)) *
                ((1 + 2 / Real.sqrt (w : ℝ)) * totientAsymptoticConst W)) := by
        rw [hν_eq]; ring
      linarith only [hmul_ν, halg, hrem_split]
  have hw_1_2_le3 : 1 + 2 / Real.sqrt (w : ℝ) ≤ 3 := by
    have : 2 / Real.sqrt (w : ℝ) ≤ 2 := (div_le_iff₀ hsqrt_w_pos).mpr (by linarith only [hsqrt_w_ge1])
    linarith only [this]
  have hw_1_w_le2 : 1 + 1 / (w : ℝ) ≤ 2 := by
    have : 1 / (w : ℝ) ≤ 1 := (div_le_one hw_pos_r).mpr (by exact_mod_cast (by omega : 1 ≤ w))
    linarith only [this]
  have hsum_z₀ :
      (∑ q ∈ Q_primes,
          if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
            (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) ≤
        (1 + 1 / (w : ℝ)) *
          ((((1 - a) * η + a * η ^ 2 / β) * Real.log (X : ℝ)) + 2 * Real.log 4) := by
    have hfilt_eq :
        Q_primes.filter (fun q => q ≤ z₀) = (Finset.Ioc w z₀).filter Nat.Prime := by
      ext q
      simp only [Q_primes, Finset.mem_filter, Finset.mem_Ioc]
      have hz_y : z₀ ≤ y := le_trans hz₀_le_R₁ (le_trans hR₁_le_R hR_le_y)
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hpr⟩, h3⟩; exact ⟨⟨h1, h3⟩, hpr⟩
      · rintro ⟨⟨h1, h3⟩, hpr⟩; exact ⟨⟨⟨h1, le_trans h3 hz_y⟩, hpr⟩, h3⟩
    rw [← Finset.sum_filter, hfilt_eq, ← Finset.mul_sum]
    have hcoef_le :
        (1 - a) + a * (Real.log (z₀ : ℝ) / L_y) ≤ (1 - a) + a * (η / β) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz₀_Ly_le (le_of_lt ha_pos))
    have hcoef_le2 : (1 - a) + a * (η / β) ≤ 2 := by
      have hηβ : η / β ≤ 1 := (div_le_one hβ_pos).mpr (le_trans (le_of_lt hη_lt_c) hc_le_β)
      nlinarith only [ha_pos, ha_le1, hηβ]
    have hcheb_z₀ :
        (∑ q ∈ (Finset.Ioc w z₀).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1)) ≤
          (1 + 1 / (w : ℝ)) * (η * Real.log (X : ℝ) + Real.log 4) := by
      refine le_trans (sum_prime_log_div_pred_Ioc_le (by omega) (by omega)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hlogz₀_le_η]
    have hsum_nn :
        0 ≤ ∑ q ∈ (Finset.Ioc w z₀).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1) :=
      Finset.sum_nonneg fun q hq => by
        have hqp := (Finset.mem_filter.mp hq).2
        have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le))
          (by linarith only [h2q])
    have hcoef_rhs_nn : 0 ≤ (1 - a) + a * (η / β) :=
      le_trans
        (add_nonneg (sub_nonneg.mpr ha_le1)
          (mul_nonneg (le_of_lt ha_pos)
            (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀)))
              (le_of_lt hLy_pos))))
        hcoef_le
    calc ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
            (∑ q ∈ (Finset.Ioc w z₀).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1))
        ≤ ((1 - a) + a * (η / β)) *
            ((1 + 1 / (w : ℝ)) * (η * Real.log (X : ℝ) + Real.log 4)) :=
          mul_le_mul hcoef_le hcheb_z₀ hsum_nn hcoef_rhs_nn
      _ = (1 + 1 / (w : ℝ)) *
            ((((1 - a) * η + a * η ^ 2 / β) * Real.log (X : ℝ)) +
              ((1 - a) + a * (η / β)) * Real.log 4) := by ring
      _ ≤ (1 + 1 / (w : ℝ)) *
            ((((1 - a) * η + a * η ^ 2 / β) * Real.log (X : ℝ)) + 2 * Real.log 4) := by
          have hl4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith only [hcoef_le2, hl4_nn]
  have hsum_abel :
      a * (L_R / L₁) * (∑ q ∈ Q_primes, G q * (Real.log (q : ℝ) / ((q : ℝ) - 1))) ≤
        (1 + 1 / (w : ℝ)) *
          ((a * c * (Real.log (β / c'₁) + c / (2 * β))) * Real.log (X : ℝ) +
            2 * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4)) := by
    have hab := kuhnRichert_abel_telescoping_bound hw5 hw1_le_R₁ (le_trans hR₁_le_R hR_le_y)
    have hm1 := mul_le_mul_of_nonneg_left hab
      (mul_nonneg (le_of_lt ha_pos) (div_nonneg (le_trans (le_of_lt hL₁_pos) hL₁_le_LR) (le_of_lt hL₁_pos)))
    have hcancel_L₁ :
        a * (L_R / L₁) *
            ((1 + 1 / (w : ℝ)) *
              (L₁ * (Real.log (L_y / L₁) + L₁ / (2 * L_y)) +
                Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4)) =
          (1 + 1 / (w : ℝ)) *
            (a * L_R * (Real.log (L_y / L₁) + L₁ / (2 * L_y)) +
              a * (L_R / L₁) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4)) := by
      have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁_pos
      field_simp; ring
    rw [hcancel_L₁] at hm1
    refine le_trans hm1 (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · have hlog_nn : 0 ≤ Real.log (L_y / L₁) + L₁ / (2 * L_y) :=
        add_nonneg
          (Real.log_nonneg ((one_le_div hL₁_pos).mpr (le_trans hL₁_le_LR hLR_le_Ly)))
          (by positivity)
      calc a * L_R * (Real.log (L_y / L₁) + L₁ / (2 * L_y))
          ≤ (a * (c * Real.log (X : ℝ))) * (Real.log (β / c'₁) + c / (2 * β)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hLR_le (le_of_lt ha_pos))
              (add_le_add hlog_Ly_L₁_le hL₁_2Ly_le)
              hlog_nn (by positivity)
        _ = (a * c * (Real.log (β / c'₁) + c / (2 * β))) * Real.log (X : ℝ) := by ring
    · have hw4_nn : 0 ≤ Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4 :=
        add_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1)))
          (Real.log_nonneg (by norm_num))
      have haLR_le2 : a * (L_R / L₁) ≤ 2 := by
        nlinarith only [ha_pos, ha_le1, hLR_div_L₁_ge1, hLR_div_L₁_le2]
      exact mul_le_mul_of_nonneg_right haLR_le2 hw4_nn
  have hlead_sum :
      (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
          ((∑ q ∈ Q_primes,
              if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) +
            a * (L_R / L₁) * (∑ q ∈ Q_primes, G q * (Real.log (q : ℝ) / ((q : ℝ) - 1)))) ≤
        ((W.totient : ℝ) / (W : ℝ)) * (c - gap_main / 2) * Real.log (X : ℝ) +
          24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by
    have hab_comb := add_le_add hsum_z₀ hsum_abel
    have hmul_lead := mul_le_mul_of_nonneg_left hab_comb
      (by positivity : 0 ≤ (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)))
    have halg_rhs :
        (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            ((1 + 1 / (w : ℝ)) *
                ((((1 - a) * η + a * η ^ 2 / β) * Real.log (X : ℝ)) + 2 * Real.log 4) +
              (1 + 1 / (w : ℝ)) *
                ((a * c * (Real.log (β / c'₁) + c / (2 * β))) * Real.log (X : ℝ) +
                  2 * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4))) =
          ((W.totient : ℝ) / (W : ℝ)) *
              ((1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) *
                (((1 - a) * η + a * η ^ 2 / β) + a * c * (Real.log (β / c'₁) + c / (2 * β)))) *
              Real.log (X : ℝ) +
            ((1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ))) * ((W.totient : ℝ) / (W : ℝ)) *
              (2 * Real.log ((w + 1 : ℕ) : ℝ) + 4 * Real.log 4) := by ring
    rw [halg_rhs] at hmul_lead
    have hsieve_W :
        ((W.totient : ℝ) / (W : ℝ)) *
            ((1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) *
              (((1 - a) * η + a * η ^ 2 / β) + a * c * (Real.log (β / c'₁) + c / (2 * β)))) *
            Real.log (X : ℝ) ≤
          ((W.totient : ℝ) / (W : ℝ)) * (c - gap_main / 2) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_sieve_factor (le_of_lt htotW_ratio_pos))
        (le_of_lt hlogX_pos)
    have hprod6 : (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) ≤ 6 := by
      calc (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ))
          ≤ 3 * 2 := mul_le_mul hw_1_2_le3 hw_1_w_le2 (by positivity) (by norm_num)
        _ = 6 := by norm_num
    have hconst24 :
        ((1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ))) * ((W.totient : ℝ) / (W : ℝ)) *
            (2 * Real.log ((w + 1 : ℕ) : ℝ) + 4 * Real.log 4) ≤
          24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by
      have hw1_nn : 0 ≤ Real.log ((w + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
      have h4 : 2 * Real.log ((w + 1 : ℕ) : ℝ) + 4 * Real.log 4 ≤
          4 * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) := by linarith only [hw1_nn]
      have hm := mul_le_mul
        (mul_le_mul_of_nonneg_right hprod6 (le_of_lt htotW_ratio_pos))
        h4 (by
          have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity) (by positivity)
      linarith only [hm]
    linarith only [hmul_lead, hsieve_W, hconst24]
  have hinv_sum_raw :
      (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
        8 * (1 + Real.log (2 * Real.log (X : ℝ))) := by
    have hsub3 : Q_primes ⊆ (Finset.Icc 3 y).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hq_ioc).1; omega,
          (Finset.mem_Ioc.mp hq_ioc).2⟩, hq_pr⟩
    have hle_y := le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub3
        (fun q hq _ => one_div_nonneg.mpr (by
          have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          linarith only [h2q])))
      (sum_prime_inv_sub_one_le_eight_one_add_log hy_ge2)
    have hlog2y_pos : 0 < 2 * Real.log (y : ℝ) :=
      mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hy_ge2))
    have hlog_mono :
        Real.log (2 * Real.log (y : ℝ)) ≤ Real.log (2 * Real.log (X : ℝ)) :=
      Real.log_le_log hlog2y_pos
        (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hy_ge1) hy_le_X)
          (by norm_num))
    linarith only [hle_y, hlog_mono]
  have h1_add_log2u_le :
      1 + Real.log (2 * Real.log (X : ℝ)) ≤ 5 * Real.sqrt (Real.log (X : ℝ)) := by
    have hu_pos : 0 < 2 * Real.log (X : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * Real.log (X : ℝ)) := Real.sqrt_pos.mpr hu_pos
    have hlog_le_2sq : Real.log (2 * Real.log (X : ℝ)) ≤ 2 * Real.sqrt (2 * Real.log (X : ℝ)) := by
      have h1 : Real.log (2 * Real.log (X : ℝ)) = 2 * Real.log (Real.sqrt (2 * Real.log (X : ℝ))) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hu_pos), Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos hsq_pos
      linarith only [h1, h2]
    have hsqrt2_le2 : Real.sqrt (2 * Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (Real.log (X : ℝ))),
        mul_pow, Real.sq_sqrt (le_of_lt hlogX_pos)]
      exact Real.sqrt_le_sqrt (by linarith only [hlogX_pos])
    have h1_le_sq : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hlogX_ge2])
    linarith only [hlog_le_2sq, hsqrt2_le2, h1_le_sq]
  have hinv_sum_sqrt :
      (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 40 * Real.sqrt (Real.log (X : ℝ)) :=
    le_trans hinv_sum_raw (by linarith only [h1_add_log2u_le])
  have hinv_sum_LX :
      (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 48 * L_X := by
    have hsq_le_log : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogX_ge2])
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      rwa [one_mul, Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2
    rw [hLX_eq]; linarith only [hinv_sum_sqrt, hsq_le_log, hlogX_pos]
  have htail_prod_le :
      (8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
        384 * C_tail := by
    have hLX2 : L_X ^ 2 ≤ C_tail * (X : ℝ) ^ (δ_c / 2) := by rwa [hLX_eq]
    have hquot : L_X ^ 2 / (X : ℝ) ^ (δ_c / 2) ≤ C_tail :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mpr hLX2
    have hCtail_nn : 0 ≤ C_tail :=
      le_trans (div_nonneg (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hX_pos _))) hquot
    calc (8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1))
        ≤ (8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (48 * L_X) :=
          mul_le_mul_of_nonneg_left hinv_sum_LX (by positivity)
      _ = 384 * (L_X ^ 2 / (X : ℝ) ^ (δ_c / 2)) := by ring
      _ ≤ 384 * C_tail := mul_le_mul_of_nonneg_left hquot (by norm_num)
  have hsub_prod_le :
      (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
          (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
        ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ) := by
    have hcW_nn : 0 ≤ totientAsymptoticConst W := le_of_lt (totientAsymptoticConst_pos hW_pos)
    let C_sub_sieve : ℝ := 360 * totientAsymptoticConst W + 1
    have hC_sub_pos : 0 < C_sub_sieve := by dsimp [C_sub_sieve]; linarith only [hcW_nn]
    have h1 :
        (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
            (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
          C_sub_sieve * Real.sqrt (Real.log (X : ℝ)) := by
      calc (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
              (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1))
          ≤ (3 * (2 * totientAsymptoticConst W)) * (40 * Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hw_1_2_le3 (by positivity))
              hinv_sum_sqrt
              (Finset.sum_nonneg fun q hq => one_div_nonneg.mpr (by
                have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
                linarith only [h2q]))
              (by positivity)
        _ ≤ C_sub_sieve * Real.sqrt (Real.log (X : ℝ)) := by
            have hsq_nn : 0 ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_nonneg _
            dsimp [C_sub_sieve]; nlinarith only [hsq_nn, hcW_nn]
    have hden_pos : 0 < ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) :=
      mul_pos htotW_ratio_pos (by positivity)
    have hsq_ge :
        C_sub_sieve / (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)) ≤
          Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_sq (div_nonneg (le_of_lt hC_sub_pos) (le_of_lt hden_pos))]
      exact Real.sqrt_le_sqrt hsub_le
    have hmul_sq :
        C_sub_sieve * Real.sqrt (Real.log (X : ℝ)) ≤
          (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)) * Real.log (X : ℝ) := by
      have hm := (div_le_iff₀ hden_pos).mp hsq_ge
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (Real.log (X : ℝ)))
      calc C_sub_sieve * Real.sqrt (Real.log (X : ℝ))
          ≤ (Real.sqrt (Real.log (X : ℝ)) * (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8))) *
              Real.sqrt (Real.log (X : ℝ)) := hm2
        _ = (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)) *
              (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) := by ring
        _ = (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)) * Real.log (X : ℝ) := by
              rw [Real.mul_self_sqrt (le_of_lt hlogX_pos)]
    linarith only [h1, hmul_sq]
  have hsum_Q_div :
      (∑ q ∈ Q_primes, kuhnRichertNu z₀ y a q * shiftedSelberg1DPrimeDivForm R W q lam) ≤
        ((W.totient : ℝ) / (W : ℝ)) * (c - gap_main / 2) * Real.log (X : ℝ) +
          24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) +
          ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ) +
          384 * C_tail := by
    calc (∑ q ∈ Q_primes, kuhnRichertNu z₀ y a q * shiftedSelberg1DPrimeDivForm R W q lam)
        ≤ ∑ q ∈ Q_primes,
            ((1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                ((if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                    (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) +
                  a * (L_R / L₁) * (G q * (Real.log (q : ℝ) / ((q : ℝ) - 1)))) +
              (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                8 * L_X / (X : ℝ) ^ (δ_c / 2)) * (1 / ((q : ℝ) - 1)))) :=
          Finset.sum_le_sum hQ_div_weighted_pt
      _ = (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            ((∑ q ∈ Q_primes,
                if q ≤ z₀ then ((1 - a) + a * (Real.log (z₀ : ℝ) / L_y)) *
                  (Real.log (q : ℝ) / ((q : ℝ) - 1)) else 0) +
              a * (L_R / L₁) * (∑ q ∈ Q_primes, G q * (Real.log (q : ℝ) / ((q : ℝ) - 1)))) +
          (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
            (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) +
          (8 * L_X / (X : ℝ) ^ (δ_c / 2)) *
            (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ (((W.totient : ℝ) / (W : ℝ)) * (c - gap_main / 2) * Real.log (X : ℝ) +
            24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4)) +
          ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ) +
          384 * C_tail :=
          add_le_add (add_le_add hlead_sum hsub_prod_le) htail_prod_le
      _ = _ := by ring
  linarith only [hQ_main_lo, hsum_Q_div, hconst_le]

private theorem kuhnRichert_good_candidate_properties
    {N r w z₀ y R W X m : ℕ} {a β η₀ η_mid δ_η δ_comb : ℝ} {lam : ℕ → ℝ}
    (hw5 : 5 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hw2_le_z₀ : w + 2 ≤ z₀) (hz₀_le_y : z₀ ≤ y)
    (hXN : N ≤ X) (hX1 : 1 ≤ X) (_hlogX_pos : 0 < Real.log (X : ℝ))
    (ha_pos : 0 < a) (hβ_pos : 0 < β)
    (hη₀_pos : 0 < η₀) (hδ_η_pos : 0 < δ_η) (hη_mid_eq : η_mid = η₀ + δ_η / 2)
    (hcomb_gt1 : 1 < ((r + 1 : ℕ) : ℝ) * a - a / β)
    (hδ_comb_pos : 0 < δ_comb)
    (hδ_comb_eq : δ_comb = (((r + 1 : ℕ) : ℝ) * a - 1) * β - a)
    (hz₀_half : (1 / 2 : ℝ) * (X : ℝ) ^ η_mid ≤ (z₀ : ℝ))
    (hLy_pos : 0 < Real.log (y : ℝ))
    (hLy_lo : β * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (y : ℝ))
    (hL_rough : Real.log (2 * (3 * (W : ℝ)) ^ η₀ + 1) / (δ_η / 2) ≤ Real.log (X : ℝ))
    (hL_comb :
      (a * Real.log (4 * (W : ℝ)) + (((r + 1 : ℕ) : ℝ) * a) * Real.log 2 + 1) / δ_comb ≤
        Real.log (X : ℝ))
    (hν_nn : ∀ q ∈ (Finset.Ioc w y).filter Nat.Prime, 0 ≤ kuhnRichertNu z₀ y a q)
    (hm_icc : m ∈ Finset.Icc X (2 * X))
    (hm_not_bad :
      ¬ (z₀ < (W * m + (W - 1) + 2).minFac ∧ ¬ Squarefree (W * m + (W - 1) + 2)))
    (hm_wt_pos :
      0 < shiftedSelberg1DWeight R W lam (W * m + (W - 1) + 2) *
        (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0) *
        (1 - ∑ q ∈ ((Finset.Ioc w y).filter Nat.Prime).filter
          (fun q => q ∣ (W * m + (W - 1) + 2)), kuhnRichertNu z₀ y a q)) :
    let p : ℕ := W * m + (W - 1)
    N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ r := by
  intro p
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun x hx => (Finset.mem_filter.mp hx).2.pos)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hy_ge1 : 1 ≤ y := le_trans (by omega : 1 ≤ z₀) hz₀_le_y
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
  have hp_ge_N : N ≤ p :=
    le_trans hXN (le_trans hm_lo (le_trans
      (by rw [one_mul] : m ≤ 1 * m)
      (le_trans (Nat.mul_le_mul_right m hW_pos) (Nat.le_add_right (W * m) (W - 1)))))
  let mPL : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0
  let Q_primes := (Finset.Ioc w y).filter Nat.Prime
  change 0 < shiftedSelberg1DWeight R W lam (p + 2) * mPL *
    (1 - ∑ q ∈ Q_primes.filter (fun q => q ∣ (p + 2)), kuhnRichertNu z₀ y a q) at hm_wt_pos
  have hw_nn : 0 ≤ shiftedSelberg1DWeight R W lam (p + 2) := sq_nonneg _
  have hmPL_nn : 0 ≤ mPL := by
    dsimp [mPL]
    split_ifs with hpr
    · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
    · exact le_rfl
  have hp_prime : Nat.Prime p := by
    by_contra hnot_pr
    have h0 : mPL = 0 := if_neg hnot_pr
    rw [h0, mul_zero, zero_mul] at hm_wt_pos
    exact lt_irrefl _ hm_wt_pos
  have h1_sub_ν_pos :
      0 < 1 - ∑ q ∈ Q_primes.filter (fun q => q ∣ (p + 2)), kuhnRichertNu z₀ y a q := by
    by_contra hle0
    push_neg at hle0
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw_nn hmPL_nn) hle0) hm_wt_pos
  have hz₀_lt_minFac : z₀ < (p + 2).minFac := by
    let q₀ := (p + 2).minFac
    have hq₀_pr : Nat.Prime q₀ :=
      Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_pos p)))
    have hq₀_dvd : q₀ ∣ (p + 2) := Nat.minFac_dvd (p + 2)
    by_contra hle_z₀
    push_neg at hle_z₀
    by_cases hle_w : q₀ ≤ w
    · have hq₀_Pw : q₀ ∈ (Finset.Icc 2 w).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₀_pr.two_le, hle_w⟩, hq₀_pr⟩
      have hq₀_W : q₀ ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) hq₀_Pw
      have hp2_eq : p + 2 = W * (m + 1) + 1 := by
        change W * m + (W - 1) + (1 + 1) = W * (m + 1) + 1
        rw [← Nat.add_assoc (W * m + (W - 1)) 1 1, Nat.add_assoc (W * m) (W - 1) 1,
          Nat.sub_add_cancel hW_pos]
        ring
      rw [hp2_eq] at hq₀_dvd
      have hq₀_1 : q₀ ∣ 1 :=
        (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hq₀_W (m + 1))).mpr hq₀_dvd
      exact not_lt_of_ge (Nat.le_of_dvd one_pos hq₀_1) hq₀_pr.one_lt
    · have hq₀_gt_w : w < q₀ := lt_of_not_ge hle_w
      have hq₀_Q : q₀ ∈ Q_primes :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₀_gt_w, le_trans hle_z₀ hz₀_le_y⟩, hq₀_pr⟩
      have hq₀_mem : q₀ ∈ Q_primes.filter (fun q => q ∣ (p + 2)) :=
        Finset.mem_filter.mpr ⟨hq₀_Q, hq₀_dvd⟩
      have hν_q₀ : kuhnRichertNu z₀ y a q₀ = 1 := by unfold kuhnRichertNu; rw [if_pos hle_z₀]
      have hsum_ge1 : 1 ≤ ∑ q ∈ Q_primes.filter (fun q => q ∣ (p + 2)), kuhnRichertNu z₀ y a q := by
        rw [← hν_q₀]
        exact Finset.single_le_sum (fun q hq => hν_nn q (Finset.mem_filter.mp hq).1) hq₀_mem
      linarith only [h1_sub_ν_pos, hsum_ge1]
  have hp2_sf : Squarefree (p + 2) := by
    by_contra hnot_sf
    exact hm_not_bad ⟨hz₀_lt_minFac, hnot_sf⟩
  have hW_le_WX : W ≤ W * X := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * X := Nat.mul_le_mul_left W hX1
  have hp_rough : (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) := by
    have hp_le_3WX : (p : ℝ) ≤ 3 * (W : ℝ) * (X : ℝ) := by
      have hnat : p ≤ 3 * W * X := by
        dsimp [p]
        calc W * m + (W - 1)
            ≤ W * (2 * X) + W := Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1)
          _ ≤ W * (2 * X) + W * X := Nat.add_le_add_left hW_le_WX _
          _ = 3 * W * X := by ring
      calc (p : ℝ) ≤ ((3 * W * X : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 3 * (W : ℝ) * (X : ℝ) := by push_cast; ring
    let K_rough : ℝ := 2 * (3 * (W : ℝ)) ^ η₀ + 1
    have hK_rough_pos : 0 < K_rough := by
      dsimp [K_rough]
      have : 0 < (3 * (W : ℝ)) ^ η₀ := Real.rpow_pos_of_pos (by positivity) η₀
      linarith only [this]
    have hKrough_le : K_rough ≤ (X : ℝ) ^ (δ_η / 2) := by
      have h2 : Real.log K_rough ≤ Real.log (X : ℝ) * (δ_η / 2) :=
        (div_le_iff₀ (by positivity : 0 < δ_η / 2)).mp hL_rough
      conv_lhs => rw [← Real.exp_log hK_rough_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have h3W_lt : (3 * (W : ℝ)) ^ η₀ < (1 / 2 : ℝ) * (X : ℝ) ^ (δ_η / 2) := by
      dsimp [K_rough] at hKrough_le
      linarith only [hKrough_le]
    calc (p : ℝ) ^ η₀
        ≤ (3 * (W : ℝ) * (X : ℝ)) ^ η₀ :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_3WX (le_of_lt hη₀_pos)
      _ = (3 * (W : ℝ)) ^ η₀ * (X : ℝ) ^ η₀ := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hX_pos)]
      _ < ((1 / 2 : ℝ) * (X : ℝ) ^ (δ_η / 2)) * (X : ℝ) ^ η₀ :=
          mul_lt_mul_of_pos_right h3W_lt (Real.rpow_pos_of_pos hX_pos η₀)
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ (δ_η / 2) * (X : ℝ) ^ η₀) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ η_mid := by
          rw [← Real.rpow_add hX_pos]; congr 2; rw [hη_mid_eq]; ring
      _ ≤ (z₀ : ℝ) := hz₀_half
      _ < ((p + 2).minFac : ℝ) := by exact_mod_cast hz₀_lt_minFac
  have hp_omega : primeOmega (p + 2) ≤ r := by
    let L_y : ℝ := Real.log (y : ℝ)
    rw [primeOmega_eq_card_primeFactors_of_squarefree
      (Nat.succ_le_succ (Nat.zero_le (p + 1))) hp2_sf]
    by_contra hgt_r
    have hk_ge : r + 1 ≤ (p + 2).primeFactors.card := Nat.succ_le_of_lt (not_le.mp hgt_r)
    have hsub_pf : Q_primes.filter (fun q => q ∣ (p + 2)) =
        (p + 2).primeFactors.filter (fun q => q ∈ Q_primes) := by
      ext q
      simp only [Q_primes, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqQ, hdvd⟩
        exact ⟨⟨hqQ.2, hdvd, Nat.succ_ne_zero (p + 1)⟩, hqQ⟩
      · rintro ⟨⟨_, hdvd, _⟩, hqQ⟩
        exact ⟨hqQ, hdvd⟩
    have hpt_pf : ∀ q ∈ (p + 2).primeFactors,
        a * (1 - Real.log (q : ℝ) / L_y) ≤ (if q ∈ Q_primes then kuhnRichertNu z₀ y a q else 0) := by
      intro q hq_pf
      rcases Nat.mem_primeFactors.mp hq_pf with ⟨hq_pr, hq_dvd, _⟩
      have hq_gt_z₀ : z₀ < q :=
        lt_of_lt_of_le hz₀_lt_minFac (Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd)
      have hq_gt_w : w < q :=
        lt_of_le_of_lt (le_trans (Nat.le_add_right w 2) hw2_le_z₀) hq_gt_z₀
      by_cases hqy : q ≤ y
      · have hqQ : q ∈ Q_primes :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_w, hqy⟩, hq_pr⟩
        rw [if_pos hqQ]
        unfold kuhnRichertNu
        rw [if_neg (not_le.mpr hq_gt_z₀)]
      · have hq_gt_y : y < q := not_le.mp hqy
        have hnotQ : q ∉ Q_primes := fun h =>
          not_lt_of_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2 hq_gt_y
        rw [if_neg hnotQ]
        have hLy_le_q : L_y ≤ Real.log (q : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hy_ge1) (by exact_mod_cast le_of_lt hq_gt_y)
        have h1_le : 1 ≤ Real.log (q : ℝ) / L_y := (one_le_div hLy_pos).mpr hLy_le_q
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) (by linarith only [h1_le])
    have hsum_pf_le :
        (((p + 2).primeFactors.card : ℝ) * a) -
            (a / L_y) * (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) ≤
          ∑ q ∈ Q_primes.filter (fun q => q ∣ (p + 2)), kuhnRichertNu z₀ y a q := by
      rw [hsub_pf, Finset.sum_filter]
      have h1 := Finset.sum_le_sum hpt_pf
      have h2 :
          (∑ q ∈ (p + 2).primeFactors, a * (1 - Real.log (q : ℝ) / L_y)) =
            (((p + 2).primeFactors.card : ℝ) * a) -
              (a / L_y) * (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) := by
        have hpt_eq : ∀ q : ℕ,
            a * (1 - Real.log (q : ℝ) / L_y) = a - (a / L_y) * Real.log (q : ℝ) := fun q => by ring
        simp_rw [hpt_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rwa [h2] at h1
    have hprod_dvd : (∏ q ∈ (p + 2).primeFactors, q) ∣ (p + 2) := by
      have hfin : ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q ∧ q ∣ (p + 2)) → (∏ q ∈ P, q) ∣ (p + 2) := by
        intro P
        induction P using Finset.induction_on with
        | empty => intro _; simp
        | @insert q P' hq_not ih =>
          intro hP
          rcases hP q (Finset.mem_insert_self q P') with ⟨hq_pr, hq_d⟩
          have hP' : ∀ q' ∈ P', Nat.Prime q' ∧ q' ∣ (p + 2) :=
            fun q' hq' => hP q' (Finset.mem_insert_of_mem hq')
          have hcop : Nat.Coprime q (∏ q' ∈ P', q') :=
            Nat.Coprime.prod_right fun q' hq' =>
              hq_pr.coprime_iff_not_dvd.mpr fun hdvd =>
                hq_not (((hP' q' hq').1.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one ▸ hq')
          rw [Finset.prod_insert hq_not]
          exact hcop.mul_dvd_of_dvd_of_dvd hq_d (ih hP')
      exact hfin _ fun q hq => ⟨(Nat.mem_primeFactors.mp hq).1, (Nat.mem_primeFactors.mp hq).2.1⟩
    have hlog_pf_le :
        (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) ≤
          Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) := by
      have hprod_pos : 0 < ∏ q ∈ (p + 2).primeFactors, q :=
        Finset.prod_pos fun q hq => (Nat.mem_primeFactors.mp hq).1.pos
      have hprod_le_p2 : (∏ q ∈ (p + 2).primeFactors, q) ≤ p + 2 :=
        Nat.le_of_dvd (Nat.succ_pos (p + 1)) hprod_dvd
      have hp2_le_4WX : p + 2 ≤ 4 * W * X := by
        dsimp [p]
        calc W * m + (W - 1) + 2
            ≤ (W * (2 * X) + W) + W * X :=
              Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1))
                (le_trans hW_ge2 hW_le_WX)
          _ ≤ (W * (2 * X) + W * X) + W * X :=
              Nat.add_le_add_right (Nat.add_le_add_left hW_le_WX _) _
          _ = 4 * W * X := by ring
      have hlog_eq :
          (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) =
            Real.log ((∏ q ∈ (p + 2).primeFactors, q : ℕ) : ℝ) := by
        rw [Nat.cast_prod,
          Real.log_prod (fun q hq => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hq).1.ne_zero)]
      rw [hlog_eq]
      calc Real.log ((∏ q ∈ (p + 2).primeFactors, q : ℕ) : ℝ)
          ≤ Real.log (4 * (W : ℝ) * (X : ℝ)) :=
            Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by
              calc ((∏ q ∈ (p + 2).primeFactors, q : ℕ) : ℝ)
                  ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast le_trans hprod_le_p2 hp2_le_4WX
                _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring)
        _ = Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) :=
            Real.log_mul (by positivity) (ne_of_gt hX_pos)
    have hν_sum_ge1 :
        1 ≤ ∑ q ∈ Q_primes.filter (fun q => q ∣ (p + 2)), kuhnRichertNu z₀ y a q := by
      have hk_r : ((r + 1 : ℕ) : ℝ) * a ≤ ((p + 2).primeFactors.card : ℝ) * a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge) (le_of_lt ha_pos)
      have hra_sub1_pos : 0 < ((r + 1 : ℕ) : ℝ) * a - 1 := by
        have : 0 < a / β := div_pos ha_pos hβ_pos
        linarith only [hcomb_gt1, this]
      have hm_comb := (div_le_iff₀ hδ_comb_pos).mp hL_comb
      have hl2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hLy_ineq :
          a * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ)) ≤
            (((r + 1 : ℕ) : ℝ) * a - 1) * L_y := by
        have h1 :
            (((r + 1 : ℕ) : ℝ) * a - 1) * (β * Real.log (X : ℝ) - Real.log 2) ≤
              (((r + 1 : ℕ) : ℝ) * a - 1) * L_y :=
          mul_le_mul_of_nonneg_left hLy_lo (le_of_lt hra_sub1_pos)
        rw [hδ_comb_eq] at hm_comb
        nlinarith only [h1, hm_comb, hl2_nn]
      have hdiv_Ly :
          (a / L_y) * (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) ≤
            ((r + 1 : ℕ) : ℝ) * a - 1 := by
        have h1 :
            (a / L_y) * (∑ q ∈ (p + 2).primeFactors, Real.log (q : ℝ)) ≤
              (a * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ))) / L_y := by
          have hm := mul_le_mul_of_nonneg_left hlog_pf_le
            (div_nonneg (le_of_lt ha_pos) (le_of_lt hLy_pos))
          linarith only [hm,
            show (a / L_y) * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ)) =
              (a * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ))) / L_y by ring]
        exact le_trans h1 ((div_le_iff₀ hLy_pos).mpr hLy_ineq)
      linarith only [hsum_pf_le, hk_r, hdiv_Ly]
    linarith only [h1_sub_ν_pos, hν_sum_ge1]
  exact ⟨hp_ge_N, hp_prime, hp2_sf, hp_rough, hp_omega⟩

set_option maxHeartbeats 800000 in
/-- **Master Parametric Kuhn–Richert Squarefree `(p, P_r)` Shifted-Prime Twin Engine**:
For any distribution level `0 < θ ≤ 1` (`PrimeThetaDistributionLevel θ`), multiplicity `r : ℕ`,
weight slope `0 < a ≤ 1`, prime cutoff exponent `β`, Selberg level exponent `c`, and polynomial
roughness exponent `0 < η₀ < c ≤ β` satisfying:
1. `β + 2 * c < θ` (level-of-distribution envelope `y * R^2 ≤ X^(θ - ε)`),
2. `1 < (r + 1) * a - a / β` (combinatorial `Ω(p + 2) ≤ r` cutoff on squarefree `p + 2`), and
3. `((1 - a) * η₀ + a * η₀ ^ 2 / β) / c + a * (ln(β / c) + c / (2 * β)) < 1`
   (Kuhn–Selberg two-regime sieve positivity),
there exist infinitely many primes `p` such that `Squarefree (p + 2)`,
`(p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ)`, and `primeOmega (p + 2) ≤ r`. -/
theorem kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel
    {r : ℕ} {θ a β c η₀ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (ha_pos : 0 < a) (ha_le1 : a ≤ 1)
    (hη₀_pos : 0 < η₀) (hη₀_lt_c : η₀ < c)
    (hc_le_β : c ≤ β) (hβ_2c_lt : β + 2 * c < θ)
    (hcomb_gt1 : 1 < ((r + 1 : ℕ) : ℝ) * a - a / β)
    (hsieve_lt1 :
      ((1 - a) * η₀ + a * η₀ ^ 2 / β) / c +
        a * (Real.log (β / c) + c / (2 * β)) < 1)
    (hDist : PrimeThetaDistributionLevel θ) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ r := by
  intro N
  have hc_pos : 0 < c := lt_trans hη₀_pos hη₀_lt_c
  have hβ_pos : 0 < β := lt_of_lt_of_le hc_pos hc_le_β
  have h1_sub_a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha_le1
  have hbc_ge1 : 1 ≤ β / c := (one_le_div hc_pos).mpr hc_le_β
  have hlog_bc_nn : 0 ≤ Real.log (β / c) := Real.log_nonneg hbc_ge1
  have hlhs_sieve_nn :
      0 ≤ ((1 - a) * η₀ + a * η₀ ^ 2 / β) / c +
        a * (Real.log (β / c) + c / (2 * β)) := by positivity
  let δ_sieve : ℝ :=
    1 - (((1 - a) * η₀ + a * η₀ ^ 2 / β) / c +
      a * (Real.log (β / c) + c / (2 * β)))
  have hδ_sieve_pos : 0 < δ_sieve := sub_pos.mpr hsieve_lt1
  have hδ_sieve_le1 : δ_sieve ≤ 1 := by dsimp [δ_sieve]; linarith only [hlhs_sieve_nn]
  obtain ⟨δ_η, hδ_η_pos, hδ_η_c4, hδ_η_s12⟩ :
      ∃ δ_η : ℝ, 0 < δ_η ∧ δ_η ≤ (c - η₀) / 4 ∧ δ_η ≤ c * δ_sieve / 12 :=
    ⟨min ((c - η₀) / 4) (c * δ_sieve / 12),
      lt_min (by linarith) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  let η : ℝ := η₀ + δ_η
  let η_mid : ℝ := η₀ + δ_η / 2
  have hη_mid_gt_η₀ : η₀ < η_mid := by dsimp [η_mid]; linarith
  have hη_gt_mid : η_mid < η := by dsimp [η, η_mid]; linarith
  have hη_lt_c : η < c := by dsimp [η]; linarith
  have hη_mid_pos : 0 < η_mid := lt_trans hη₀_pos hη_mid_gt_η₀
  have hη_pos : 0 < η := lt_trans hη_mid_pos hη_gt_mid
  obtain ⟨δ_c, hδ_c_pos, hδ_c_gap, hδ_c_s32⟩ :
      ∃ δ_c : ℝ, 0 < δ_c ∧ δ_c ≤ (c - η) / 4 ∧ δ_c ≤ c * δ_sieve / 32 :=
    ⟨min ((c - η) / 4) (c * δ_sieve / 32),
      lt_min (by linarith) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  let c₁ : ℝ := c - δ_c
  let c'₁ : ℝ := c - 2 * δ_c
  have hc'₁_gt_η : η < c'₁ := by dsimp [c'₁]; linarith
  have hc'₁_lt_c₁ : c'₁ < c₁ := by dsimp [c₁, c'₁]; linarith
  have hc₁_lt_c : c₁ < c := by dsimp [c₁]; linarith
  have hc'₁_ge_half : c / 2 ≤ c'₁ := by
    have : δ_c ≤ c / 32 := by nlinarith only [hδ_c_s32, hδ_sieve_le1, hc_pos]
    dsimp [c'₁]; linarith
  have hc'₁_pos : 0 < c'₁ := lt_of_lt_of_le (by positivity) hc'₁_ge_half
  have hc₁_pos : 0 < c₁ := lt_trans hc'₁_pos hc'₁_lt_c₁
  let K_env : ℝ :=
    ((1 - a) * η + a * η ^ 2 / β) / c +
      a * (Real.log (β / c'₁) + c / (2 * β))
  have hK_env_nn : 0 ≤ K_env := by
    have hbc'₁ : 1 ≤ β / c'₁ :=
      (one_le_div hc'₁_pos).mpr (le_trans (le_of_lt (lt_trans hc'₁_lt_c₁ hc₁_lt_c)) hc_le_β)
    have hlog_nn : 0 ≤ Real.log (β / c'₁) := Real.log_nonneg hbc'₁
    dsimp [K_env]; positivity
  have hK_env_le : K_env ≤ 1 - (5 / 8 : ℝ) * δ_sieve := by
    have hdiff_η :
        ((1 - a) * η + a * η ^ 2 / β) / c -
          ((1 - a) * η₀ + a * η₀ ^ 2 / β) / c ≤ δ_sieve / 4 := by
      have heq :
          ((1 - a) * η + a * η ^ 2 / β) / c -
            ((1 - a) * η₀ + a * η₀ ^ 2 / β) / c =
          ((1 - a) + a * ((η + η₀) / β)) * (δ_η / c) := by
        dsimp [η]
        have hc_ne : c ≠ 0 := ne_of_gt hc_pos
        have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
        field_simp; ring
      rw [heq]
      have hsum_2β : (η + η₀) / β ≤ 2 := by
        rw [div_le_iff₀ hβ_pos]
        linarith only [hη₀_lt_c, hη_lt_c, hc_le_β]
      have hcoef3 : (1 - a) + a * ((η + η₀) / β) ≤ 3 := by
        nlinarith only [ha_pos, ha_le1, hsum_2β]
      have hquot_δ : δ_η / c ≤ δ_sieve / 12 := by
        rw [div_le_iff₀ hc_pos]
        linarith only [hδ_η_s12, show (δ_sieve / 12) * c = c * δ_sieve / 12 by ring]
      calc ((1 - a) + a * ((η + η₀) / β)) * (δ_η / c)
          ≤ 3 * (δ_sieve / 12) :=
            mul_le_mul hcoef3 hquot_δ (by positivity) (by norm_num)
        _ = δ_sieve / 4 := by ring
    have hdiff_c :
        a * (Real.log (β / c'₁) + c / (2 * β)) -
          a * (Real.log (β / c) + c / (2 * β)) ≤ δ_sieve / 8 := by
      have hlog_eq : Real.log (β / c'₁) - Real.log (β / c) = Real.log (c / c'₁) := by
        rw [← Real.log_div (ne_of_gt (div_pos hβ_pos hc'₁_pos)) (ne_of_gt (div_pos hβ_pos hc_pos))]
        congr 1
        have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
        have hc_ne : c ≠ 0 := ne_of_gt hc_pos
        have hc'₁_ne : c'₁ ≠ 0 := ne_of_gt hc'₁_pos
        field_simp
      have hlog_le : Real.log (c / c'₁) ≤ (2 * δ_c) / c'₁ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hc_pos hc'₁_pos)
        have h2 : c / c'₁ - 1 = (2 * δ_c) / c'₁ := by
          have hc'₁_ne : c'₁ ≠ 0 := ne_of_gt hc'₁_pos
          field_simp; dsimp [c'₁]; ring
        linarith only [h1, h2]
      have hquot_c'₁ : (2 * δ_c) / c'₁ ≤ (4 * δ_c) / c := by
        rw [div_le_div_iff₀ hc'₁_pos hc_pos]
        nlinarith only [hδ_c_pos, hc'₁_ge_half]
      have h4δ : (4 * δ_c) / c ≤ δ_sieve / 8 := by
        rw [div_le_iff₀ hc_pos]
        linarith only [hδ_c_s32, show (δ_sieve / 8) * c = 4 * (c * δ_sieve / 32) by ring]
      have hsub_eq :
          a * (Real.log (β / c'₁) + c / (2 * β)) -
            a * (Real.log (β / c) + c / (2 * β)) =
          a * (Real.log (β / c'₁) - Real.log (β / c)) := by ring
      rw [hsub_eq, hlog_eq]
      have hcc'₁_nn : 0 ≤ Real.log (c / c'₁) :=
        Real.log_nonneg ((one_le_div hc'₁_pos).mpr (by dsimp [c'₁]; linarith))
      calc a * Real.log (c / c'₁) ≤ 1 * Real.log (c / c'₁) :=
            mul_le_mul_of_nonneg_right ha_le1 hcc'₁_nn
        _ = Real.log (c / c'₁) := one_mul _
        _ ≤ δ_sieve / 8 := le_trans hlog_le (le_trans hquot_c'₁ h4δ)
    dsimp [K_env, δ_sieve] at hdiff_η hdiff_c ⊢
    linarith only [hdiff_η, hdiff_c]
  obtain ⟨gap_main, hgap_main_eq⟩ : ∃ gap_main : ℝ, gap_main = c * δ_sieve := ⟨_, rfl⟩
  have hgap_main_pos : 0 < gap_main := by rw [hgap_main_eq]; exact mul_pos hc_pos hδ_sieve_pos
  obtain ⟨w, hw5, hw_ge_sq⟩ :
      ∃ w : ℕ, 5 ≤ w ∧ (40 * (c * K_env + 1) / gap_main) ^ 2 ≤ (w : ℝ) := by
    obtain ⟨w_raw, hw_raw⟩ := exists_nat_gt ((40 * (c * K_env + 1) / gap_main) ^ 2)
    exact ⟨max 5 w_raw, le_max_left 5 w_raw,
      le_trans (le_of_lt hw_raw) (by exact_mod_cast le_max_right 5 w_raw)⟩
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_w_ge1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ w))
  have hsqrt_w_pos : 0 < Real.sqrt (w : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_w_ge1
  have hw_sieve_factor :
      (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) *
        (((1 - a) * η + a * η ^ 2 / β) + a * c * (Real.log (β / c'₁) + c / (2 * β))) ≤
      c - gap_main / 2 := by
    have hcK_def :
        ((1 - a) * η + a * η ^ 2 / β) + a * c * (Real.log (β / c'₁) + c / (2 * β)) =
          c * K_env := by
      dsimp [K_env]; have : c ≠ 0 := ne_of_gt hc_pos; field_simp
    rw [hcK_def]
    have h40_le : 40 * (c * K_env + 1) / gap_main ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (by positivity) (le_of_lt hgap_main_pos))]
      exact Real.sqrt_le_sqrt hw_ge_sq
    have h5_le : 5 * (c * K_env) / Real.sqrt (w : ℝ) ≤ gap_main / 8 := by
      rw [div_le_iff₀ hsqrt_w_pos]
      have h1 := (div_le_iff₀ hgap_main_pos).mp h40_le
      have hcK_nn : 0 ≤ c * K_env := mul_nonneg (le_of_lt hc_pos) hK_env_nn
      nlinarith only [h1, hcK_nn, hsqrt_w_pos]
    let t : ℝ := 1 / Real.sqrt (w : ℝ)
    have ht_pos : 0 < t := one_div_pos.mpr hsqrt_w_pos
    have ht_le1 : t ≤ 1 := (div_le_one hsqrt_w_pos).mpr hsqrt_w_ge1
    have h2t : 2 / Real.sqrt (w : ℝ) = 2 * t := by dsimp [t]; ring
    have ht_sq : 1 / (w : ℝ) = t ^ 2 := by
      dsimp [t]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hw_pos_r)]
    have hprod_le_15 : (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) ≤ 1 + 5 * t := by
      rw [h2t, ht_sq]; nlinarith only [ht_pos, ht_le1, sq_nonneg t]
    have hmul_cK :
        (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * (c * K_env) ≤
          c * K_env + 5 * (c * K_env) / Real.sqrt (w : ℝ) := by
      have hcK_nn : 0 ≤ c * K_env := mul_nonneg (le_of_lt hc_pos) hK_env_nn
      have h1 := mul_le_mul_of_nonneg_right hprod_le_15 hcK_nn
      have h2 : (1 + 5 * t) * (c * K_env) = c * K_env + 5 * (c * K_env) / Real.sqrt (w : ℝ) := by
        dsimp [t]; ring
      linarith only [h1, h2]
    have hcK_le : c * K_env ≤ c - (5 / 8 : ℝ) * gap_main := by
      have hm := mul_le_mul_of_nonneg_left hK_env_le (le_of_lt hc_pos)
      rw [hgap_main_eq]; linarith only [hm]
    linarith only [hmul_cK, h5_le, hcK_le]
  let P_w := (Finset.Icc 2 w).filter Nat.Prime
  obtain ⟨W, hW_eq⟩ : ∃ W : ℕ, W = ∏ p ∈ P_w, p := ⟨_, rfl⟩
  let b₀ : ℕ := W - 1
  have h2_mem : 2 ∈ P_w :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW_sf : Squarefree W := by
    rw [hW_eq]
    have hfin : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → Squarefree (∏ p ∈ P, p) := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert p P' hp_not ih =>
        intro hP
        have hp : Nat.Prime p := hP p (Finset.mem_insert_self p P')
        have hP' : ∀ q ∈ P', Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ P', q) :=
          Nat.Coprime.prod_right fun q hq =>
            hp.coprime_iff_not_dvd.mpr fun hdvd =>
              hp_not (((hP' q hq).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one ▸ hq)
        rw [Finset.prod_insert hp_not]
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih hP'⟩
    exact hfin P_w fun _ hp => (Finset.mem_filter.mp hp).2
  have htotW_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hW_pos)
  have hW_pos_r : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have htotW_ratio_pos : 0 < (W.totient : ℝ) / (W : ℝ) := div_pos htotW_pos hW_pos_r
  let M_om : ℕ := Nat.floor (1 / η_mid) + 1
  have hMom_gt1 : 1 < ((M_om + 1 : ℕ) : ℝ) * η_mid := by
    have hgt : 1 / η_mid < (M_om : ℝ) := by
      dsimp [M_om]; push_cast; exact Nat.lt_floor_add_one (1 / η_mid)
    have h1 : 1 < (M_om : ℝ) * η_mid := (div_lt_iff₀ hη_mid_pos).mp hgt
    push_cast; nlinarith only [h1, hη_mid_pos]
  let δ_Mom : ℝ := ((M_om + 1 : ℕ) : ℝ) * η_mid - 1
  have hδ_Mom_pos : 0 < δ_Mom := sub_pos.mpr hMom_gt1
  let ε : ℝ := θ - (β + 2 * c)
  have hε_pos : 0 < ε := sub_pos.mpr hβ_2c_lt
  let δ_comb : ℝ := (((r + 1 : ℕ) : ℝ) * a - 1) * β - a
  have hδ_comb_pos : 0 < δ_comb := by
    have hm := (div_lt_iff₀ hβ_pos).mp
      (show a / β < ((r + 1 : ℕ) : ℝ) * a - 1 by linarith only [hcomb_gt1])
    dsimp [δ_comb]; linarith only [hm]
  obtain ⟨δ_sq, hδ_sq_pos, hδ_sq_le_η, hδ_sq_le_quarter⟩ :
      ∃ δ_sq : ℝ, 0 < δ_sq ∧ δ_sq ≤ η_mid / 2 ∧ δ_sq ≤ 1 / 4 :=
    ⟨min (η_mid / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨B_BV, hB_nn, C_BV, hC_BV_pos, hBV_all⟩ := hDist 85 (by norm_num)
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by linarith only [hε_pos] : 0 < ε / 2)
  obtain ⟨C_tail, hCtail_pos, hCtail_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := 2) (by norm_num) (by positivity : 0 < δ_c / 2)
  obtain ⟨C_sq_log, hCsq_pos, hCsq_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := 11) (by norm_num) hδ_sq_pos
  obtain ⟨K_mod, hK_mod_eq⟩ : ∃ K_mod : ℝ, K_mod = (W : ℝ) * C_B * (4 * (W : ℝ)) ^ (ε / 2) := ⟨_, rfl⟩
  have hK_mod_pos : 0 < K_mod := by
    rw [hK_mod_eq]
    exact mul_pos (mul_pos hW_pos_r hCB_pos)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) hW_pos_r) _)
  obtain ⟨K_E, hK_E_eq⟩ :
      ∃ K_E : ℝ, K_E = 4 * (2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ)) := ⟨_, rfl⟩
  have hK_E_nn : 0 ≤ K_E := by rw [hK_E_eq]; positivity
  obtain ⟨C_const_sieve, hC_const_eq⟩ : ∃ C_const_sieve : ℝ, C_const_sieve =
      ((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W +
        24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) +
        384 * C_tail + 1 := ⟨_, rfl⟩
  obtain ⟨K_omega, hK_omega_eq⟩ : ∃ K_omega : ℝ, K_omega = 4 * (W : ℝ) + 1 := ⟨_, rfl⟩
  have hK_omega_pos : 0 < K_omega := by rw [hK_omega_eq]; positivity
  obtain ⟨K_bad, hK_bad_eq⟩ : ∃ K_bad : ℝ, K_bad =
      (4 : ℝ) ^ M_om * (2 : ℝ) ^ 11 * C_sq_log * (2 + Real.sqrt (4 * (W : ℝ))) + 1 := ⟨_, rfl⟩
  have hK_bad_pos : 0 < K_bad := by rw [hK_bad_eq]; positivity
  -- Choose `X` via `exists_nat_ge_and_forall_le_log` (zero `max` trees)
  obtain ⟨X, hX4, hXN, hbs⟩ := exists_nat_ge_and_forall_le_log N
    [2,
     totientAsymptoticConst 1,
     Real.log (4 * (W : ℝ)),
     Real.log ((w + 2 : ℕ) : ℝ) / η_mid,
     Real.log 4 / (δ_c / 2),
     Real.log K_mod / (ε / 2),
     Real.log 2 / (ε / 2),
     C_const_sieve / (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)),
     ((360 * totientAsymptoticConst W + 1) / (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8))) ^ 2,
     (16 * K_E + 1) / (gap_main / 4),
     Real.log (2 * (3 * (W : ℝ)) ^ η₀ + 1) / (δ_η / 2),
     Real.log K_omega / δ_Mom,
     Real.log 2 / δ_c,
     (c * Real.log 2) / (β * δ_c),
     (2 * η * Real.log 2) / (β * δ_η),
     (a * Real.log (4 * (W : ℝ)) + (((r + 1 : ℕ) : ℝ) * a) * Real.log 2 + 1) / δ_comb,
     Real.log (16 * K_bad / gap_main) / δ_sq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbs
  rcases hbs with ⟨hlogX_ge2, hC1_le_log, hlog4W_le_log, hL_w2, hL_δc4, hL_mod, hL_ε2,
    hL_const, hL_sub, hL_err, hL_rough, hL_Mom, hL_ratio1, hL_ratio2, hL_ratio3, hL_comb, hL_bad⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge2]
  obtain ⟨L_X, hLX_eq⟩ : ∃ L_X : ℝ, L_X = 1 + Real.log (X : ℝ) := ⟨_, rfl⟩
  have hLX_pos : 0 < L_X := by rw [hLX_eq]; linarith only [hlogX_pos]
  have hC1_le_LX : totientAsymptoticConst 1 ≤ L_X := by rw [hLX_eq]; linarith only [hC1_le_log]
  have hlog4W_le_LX : Real.log (4 * (W : ℝ)) ≤ L_X := by rw [hLX_eq]; linarith only [hlog4W_le_log]
  -- Integer scales `z₀ = ⌊X^η_mid⌋`, `R₁ = ⌊X^c₁⌋`, `R = ⌊X^c⌋`, `y = ⌊X^β⌋`
  let z₀ : ℕ := Nat.floor ((X : ℝ) ^ η_mid)
  let R₁ : ℕ := Nat.floor ((X : ℝ) ^ c₁)
  let R : ℕ := Nat.floor ((X : ℝ) ^ c)
  let y : ℕ := Nat.floor ((X : ℝ) ^ β)
  have hXη_ge_w2 : ((w + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ η_mid := by
    have h2 : Real.log ((w + 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) * η_mid :=
      (div_le_iff₀ hη_mid_pos).mp hL_w2
    conv_lhs => rw [← Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < w + 2))]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h2
  have hw2_le_z₀ : w + 2 ≤ z₀ :=
    (Nat.le_floor_iff (le_of_lt (Real.rpow_pos_of_pos hX_pos η_mid))).mpr hXη_ge_w2
  have hz₀_le_R₁ : z₀ ≤ R₁ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1
      (le_of_lt (lt_trans hη_gt_mid (lt_trans hc'₁_gt_η hc'₁_lt_c₁))))
  have hR₁_le_R : R₁ ≤ R :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_of_lt hc₁_lt_c))
  have hR_le_y : R ≤ y :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 hc_le_β)
  have hR_ge1 : 1 ≤ R := by omega
  have hy_ge1 : 1 ≤ y := by omega
  have hz₀_ge1 : 1 ≤ z₀ := by omega
  have hz₀_le_Xηm : (z₀ : ℝ) ≤ (X : ℝ) ^ η_mid :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos η_mid))
  have hR₁_le_Xc₁ : (R₁ : ℝ) ≤ (X : ℝ) ^ c₁ :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c₁))
  have hR_le_Xc : (R : ℝ) ≤ (X : ℝ) ^ c :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
  have hy_le_Xβ : (y : ℝ) ≤ (X : ℝ) ^ β :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos β))
  have hz₀_half : (1 / 2 : ℝ) * (X : ℝ) ^ η_mid ≤ (z₀ : ℝ) := by
    have hlt : (X : ℝ) ^ η_mid - 1 < (z₀ : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ η_mid :=
      le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2
    linarith only [hlt, hge2]
  have hR₁_half : (1 / 2 : ℝ) * (X : ℝ) ^ c₁ ≤ (R₁ : ℝ) := by
    have hlt : (X : ℝ) ^ c₁ - 1 < (R₁ : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ c₁ :=
      le_trans (le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2)
        (Real.rpow_le_rpow_of_exponent_le hX_ge1
          (le_of_lt (lt_trans hη_gt_mid (lt_trans hc'₁_gt_η hc'₁_lt_c₁))))
    linarith only [hlt, hge2]
  have hR_half : (1 / 2 : ℝ) * (X : ℝ) ^ c ≤ (R : ℝ) := by
    have hlt : (X : ℝ) ^ c - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ c :=
      le_trans (le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2)
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_of_lt (lt_trans hη_gt_mid hη_lt_c)))
    linarith only [hlt, hge2]
  have hy_half : (1 / 2 : ℝ) * (X : ℝ) ^ β ≤ (y : ℝ) := by
    have hlt : (X : ℝ) ^ β - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ β :=
      le_trans (le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2)
        (Real.rpow_le_rpow_of_exponent_le hX_ge1
          (le_trans (le_of_lt (lt_trans hη_gt_mid hη_lt_c)) hc_le_β))
    linarith only [hlt, hge2]
  let L₁ : ℝ := Real.log (R₁ : ℝ)
  let L_R : ℝ := Real.log (R : ℝ)
  let L_y : ℝ := Real.log (y : ℝ)
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ η_mid * Real.log (X : ℝ) := by
    calc Real.log (z₀ : ℝ) ≤ Real.log ((X : ℝ) ^ η_mid) :=
          Real.log_le_log (Nat.cast_pos.mpr hz₀_ge1) hz₀_le_Xηm
      _ = η_mid * Real.log (X : ℝ) := Real.log_rpow hX_pos η_mid
  have hlogz₀_le_η : Real.log (z₀ : ℝ) ≤ η * Real.log (X : ℝ) :=
    le_trans hlogz₀_le (mul_le_mul_of_nonneg_right (le_of_lt hη_gt_mid) (le_of_lt hlogX_pos))
  have hL₁_le : L₁ ≤ c₁ * Real.log (X : ℝ) := by
    calc L₁ ≤ Real.log ((X : ℝ) ^ c₁) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hR₁_le_Xc₁
      _ = c₁ * Real.log (X : ℝ) := Real.log_rpow hX_pos c₁
  have hLR_le : L_R ≤ c * Real.log (X : ℝ) := by
    calc L_R ≤ Real.log ((X : ℝ) ^ c) :=
          Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_Xc
      _ = c * Real.log (X : ℝ) := Real.log_rpow hX_pos c
  have hLy_le : L_y ≤ β * Real.log (X : ℝ) := by
    calc L_y ≤ Real.log ((X : ℝ) ^ β) :=
          Real.log_le_log (Nat.cast_pos.mpr hy_ge1) hy_le_Xβ
      _ = β * Real.log (X : ℝ) := Real.log_rpow hX_pos β
  have hL₁_lo : c₁ * Real.log (X : ℝ) - Real.log 2 ≤ L₁ := by
    have hl := Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c₁)) hR₁_half
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c₁)),
      Real.log_rpow hX_pos c₁, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
    dsimp [L₁]; linarith only [hl]
  have hLR_lo : c * Real.log (X : ℝ) - Real.log 2 ≤ L_R := by
    have hl := Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c)) hR_half
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c)),
      Real.log_rpow hX_pos c, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
    dsimp [L_R]; linarith only [hl]
  have hLy_lo : β * Real.log (X : ℝ) - Real.log 2 ≤ L_y := by
    have hl := Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos β)) hy_half
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos β)),
      Real.log_rpow hX_pos β, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
    dsimp [L_y]; linarith only [hl]
  have hL₁_ge_c'₁ : c'₁ * Real.log (X : ℝ) ≤ L₁ := by
    have h1 : Real.log 2 ≤ δ_c * Real.log (X : ℝ) := by
      have hm := (div_le_iff₀ hδ_c_pos).mp hL_ratio1
      linarith only [hm, mul_comm (Real.log (X : ℝ)) δ_c]
    dsimp [c'₁, c₁] at hL₁_lo ⊢
    linarith only [hL₁_lo, h1]
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (mul_pos hc'₁_pos hlogX_pos) hL₁_ge_c'₁
  have hL₁_le_LR : L₁ ≤ L_R :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hR₁_le_R)
  have hLR_le_Ly : L_R ≤ L_y :=
    Real.log_le_log (Nat.cast_pos.mpr hR_ge1) (by exact_mod_cast hR_le_y)
  have hLy_pos : 0 < L_y := lt_of_lt_of_le hL₁_pos (le_trans hL₁_le_LR hLR_le_Ly)
  have hlog_Ly_L₁_le : Real.log (L_y / L₁) ≤ Real.log (β / c'₁) := by
    have hquot : L_y / L₁ ≤ β / c'₁ := by
      rw [div_le_div_iff₀ hL₁_pos hc'₁_pos]
      calc L_y * c'₁ ≤ (β * Real.log (X : ℝ)) * c'₁ :=
            mul_le_mul_of_nonneg_right hLy_le (le_of_lt hc'₁_pos)
        _ = β * (c'₁ * Real.log (X : ℝ)) := by ring
        _ ≤ β * L₁ := mul_le_mul_of_nonneg_left hL₁_ge_c'₁ (le_of_lt hβ_pos)
    exact Real.log_le_log (div_pos hLy_pos hL₁_pos) hquot
  have hL₁_2Ly_le : L₁ / (2 * L_y) ≤ c / (2 * β) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := (div_le_iff₀ (mul_pos hβ_pos hδ_c_pos)).mp hL_ratio2
    dsimp [c₁] at hL₁_le
    nlinarith only [hL₁_le, hLy_lo, hm, hc_pos, hβ_pos]
  have hz₀_Ly_le : Real.log (z₀ : ℝ) / L_y ≤ η / β := by
    rw [div_le_div_iff₀ hLy_pos hβ_pos]
    have hm := (div_le_iff₀ (mul_pos hβ_pos hδ_η_pos)).mp hL_ratio3
    dsimp [η, η_mid] at hlogz₀_le hm ⊢
    nlinarith only [hlogz₀_le, hLy_lo, hm, hη₀_pos, hδ_η_pos, hβ_pos]
  have hXδc2_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (δ_c / 2) := by
    have h2 : Real.log 4 ≤ Real.log (X : ℝ) * (δ_c / 2) :=
      (div_le_iff₀ (by positivity : 0 < δ_c / 2)).mp hL_δc4
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr h2
  have hXδc_ge16 : (16 : ℝ) ≤ (X : ℝ) ^ δ_c := by
    have hsq : (4 : ℝ) ^ 2 ≤ ((X : ℝ) ^ (δ_c / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hXδc2_ge4 2
    rw [← Real.rpow_natCast ((X : ℝ) ^ (δ_c / 2)) 2, ← Real.rpow_mul (le_of_lt hX_pos)] at hsq
    have he : (δ_c / 2) * ((2 : ℕ) : ℝ) = δ_c := by push_cast; ring
    rw [he] at hsq; linarith only [hsq]
  have hRR₁_sqrt_ge :
      (1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2) ≤ Real.sqrt ((R / R₁ : ℕ) : ℝ) := by
    have hR₁_pos : 1 ≤ R₁ := by omega
    have hR₁_pos_r : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr hR₁_pos
    have hquot : (1 / 2 : ℝ) * (X : ℝ) ^ δ_c ≤ (R : ℝ) / (R₁ : ℝ) := by
      rw [le_div_iff₀ hR₁_pos_r]
      calc (1 / 2 : ℝ) * (X : ℝ) ^ δ_c * (R₁ : ℝ)
          ≤ (1 / 2 : ℝ) * (X : ℝ) ^ δ_c * (X : ℝ) ^ c₁ :=
            mul_le_mul_of_nonneg_left hR₁_le_Xc₁ (by positivity)
        _ = (1 / 2 : ℝ) * ((X : ℝ) ^ δ_c * (X : ℝ) ^ c₁) := by ring
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ c := by
            rw [← Real.rpow_add hX_pos]; congr 2; dsimp [c₁]; ring
        _ ≤ (R : ℝ) := hR_half
    have hdiv_lt : R < R₁ * (R / R₁ + 1) := by
      calc R = R₁ * (R / R₁) + R % R₁ := (Nat.div_add_mod R R₁).symm
        _ < R₁ * (R / R₁) + R₁ := Nat.add_lt_add_left (Nat.mod_lt R hR₁_pos) _
        _ = R₁ * (R / R₁ + 1) := by rw [Nat.mul_add, mul_one]
    have hsub1 : (R : ℝ) / (R₁ : ℝ) - 1 ≤ ((R / R₁ : ℕ) : ℝ) := by
      have h1 : (R : ℝ) ≤ (R₁ : ℝ) * (((R / R₁ : ℕ) : ℝ) + 1) := by
        exact_mod_cast le_of_lt hdiv_lt
      have hd : (R : ℝ) / (R₁ : ℝ) ≤ ((R / R₁ : ℕ) : ℝ) + 1 :=
        (div_le_iff₀ hR₁_pos_r).mpr
          (by linarith only [h1, mul_comm (R₁ : ℝ) (((R / R₁ : ℕ) : ℝ) + 1)])
      linarith only [hd]
    have hquarter : (1 / 4 : ℝ) * (X : ℝ) ^ δ_c ≤ ((R / R₁ : ℕ) : ℝ) := by
      linarith only [hquot, hsub1, hXδc_ge16]
    have hlhs_sq :
        ((1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2)) ^ 2 = (1 / 4 : ℝ) * (X : ℝ) ^ δ_c := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (δ_c / 2)) 2,
        ← Real.rpow_mul (le_of_lt hX_pos)]
      have he : (δ_c / 2) * ((2 : ℕ) : ℝ) = δ_c := by push_cast; ring
      rw [he]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (δ_c / 2)), hlhs_sq]
    exact Real.sqrt_le_sqrt hquarter
  let M : ℕ := y * R ^ 2
  have hM1 : 1 ≤ M := Nat.mul_pos hy_ge1 (by rw [sq]; exact Nat.mul_pos hR_ge1 hR_ge1)
  have hM_le_Xθ_sub : (M : ℝ) ≤ (X : ℝ) ^ (θ - ε) := by
    have hcast : (M : ℝ) = (y : ℝ) * (R : ℝ) ^ 2 := by dsimp [M]; push_cast; rfl
    rw [hcast]
    have hR2_le : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 * c) := by
      calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xc 2
        _ = (X : ℝ) ^ (2 * c) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
            congr 1; push_cast; ring
    calc (y : ℝ) * (R : ℝ) ^ 2
        ≤ (X : ℝ) ^ β * (X : ℝ) ^ (2 * c) :=
          mul_le_mul hy_le_Xβ hR2_le (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hX_pos β))
      _ = (X : ℝ) ^ (β + 2 * c) := (Real.rpow_add hX_pos β (2 * c)).symm
      _ = (X : ℝ) ^ (θ - ε) := by congr 1; dsimp [ε]; ring
  have hXε2_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) * (ε / 2) :=
      (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 2)).mp hL_ε2
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr h2
  have hM_le_X : M ≤ X := by
    have h1 : (M : ℝ) ≤ (X : ℝ) :=
      le_trans hM_le_Xθ_sub (by
        calc (X : ℝ) ^ (θ - ε) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hθ_le, hε_pos])
          _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by
    have h1 : R ≤ M := by
      dsimp [M]; rw [sq]
      calc R = 1 * (R * 1) := by ring
        _ ≤ y * (R * R) := Nat.mul_le_mul hy_ge1 (Nat.mul_le_mul_left R hR_ge1)
    exact_mod_cast le_trans h1 hM_le_X
  have hy_le_X : (y : ℝ) ≤ (X : ℝ) := by
    have h1 : y ≤ M := by
      dsimp [M]; rw [sq]
      calc y = y * (1 * 1) := by ring
        _ ≤ y * (R * R) := Nat.mul_le_mul_left y (Nat.mul_le_mul hR_ge1 hR_ge1)
    exact_mod_cast le_trans h1 hM_le_X
  -- Invoke `kuhnRichert_weighted_quadraticForm_gap_lo`
  have hCtail_X : (1 + Real.log (X : ℝ)) ^ (2 : ℕ) ≤ C_tail * (X : ℝ) ^ (δ_c / 2) := by
    have h := hCtail_bound (X : ℝ) hX_ge1
    have h2c : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2c, Real.rpow_natCast] at h; exact h
  have hconst_le :
      ((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W +
          24 * ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((w + 1 : ℕ) : ℝ) + Real.log 4) +
          384 * C_tail + 1 ≤
        ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ) := by
    have hden_pos : 0 < ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) :=
      mul_pos htotW_ratio_pos (by positivity)
    have hm := (div_le_iff₀ hden_pos).mp hL_const
    rw [hC_const_eq] at hm
    linarith only [hm, show Real.log (X : ℝ) * (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8)) =
      ((W.totient : ℝ) / (W : ℝ)) * (gap_main / 8) * Real.log (X : ℝ) by ring]
  rcases kuhnRichert_weighted_quadraticForm_gap_lo
      hw5 hW_eq hw2_le_z₀ hz₀_le_R₁ hR₁_le_R hR_le_y hX1 hlogX_ge2
      ha_pos ha_le1 hc_pos hβ_pos hc'₁_pos hc'₁_ge_half hη_lt_c hc_le_β
      hgap_main_pos hw_sieve_factor hLR_lo hLR_le hL₁_ge_c'₁ hlogz₀_le_η
      hlog_Ly_L₁_le hL₁_2Ly_le hz₀_Ly_le hRR₁_sqrt_ge hR_le_X hy_le_X
      hC1_le_log hCtail_X hconst_le hL_sub with ⟨hν_bounds, hQ_gap_lo⟩
  let lam := shiftedSelberg1DLambda R W
  let Q_primes := (Finset.Ioc w y).filter Nat.Prime
  let ν : ℕ → ℝ := kuhnRichertNu z₀ y a
  -- Progression error bound via `hBV_all`
  let Λ_max : ℝ := (2 * L_X) ^ 5
  have hΛ_nn : 0 ≤ Λ_max := by dsimp [Λ_max]; positivity
  have hlam_le : ∀ d : ℕ, |lam d| ≤ Λ_max := by
    intro d
    have h1 := abs_shiftedSelberg1DLambda_le hR_ge1 h2W d
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
    have hCR_le : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
      rw [hLX_eq] at hC1_le_LX ⊢; linarith only [hC1_le_LX, hlogR_le]
    exact le_trans h1
      (pow_le_pow_left₀
        (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (Real.log_nonneg (by exact_mod_cast hR_ge1))) hCR_le 5)
  let Y₂ : ℝ := ((2 * W * X + b₀ : ℕ) : ℝ)
  let Y₁ : ℝ := ((W * X + b₀ - 1 : ℕ) : ℝ)
  have hBV_at_Y : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 4 * (W : ℝ) * (X : ℝ) →
      (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q) ≤
        C_BV * Y / (1 + Real.log Y) ^ (85 : ℕ) := by
    intro Y hXY hY4WX
    have hY_ge2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
    have hY_ge1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY_ge2
    have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := by positivity
    have hlogY_B : (1 + Real.log Y) ^ B_BV ≤ C_B * (4 * (W : ℝ)) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
      calc (1 + Real.log Y) ^ B_BV
          ≤ C_B * Y ^ (ε / 2) := hCB_bound Y hY_ge1
        _ ≤ C_B * (4 * (W : ℝ) * (X : ℝ)) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith only [hY_ge1]) hY4WX (by linarith only [hε_pos]))
              (le_of_lt hCB_pos)
        _ = C_B * (4 * (W : ℝ)) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
            rw [Real.mul_rpow (le_of_lt h4W_pos) (le_of_lt hX_pos)]; ring
    have hKmod_le : K_mod ≤ (X : ℝ) ^ (ε / 2) := by
      have h2 : Real.log K_mod ≤ Real.log (X : ℝ) * (ε / 2) :=
        (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 2)).mp hL_mod
      conv_lhs => rw [← Real.exp_log hK_mod_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have hWM_prod : ((W * M : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV ≤ Y ^ θ := by
      have hcast : ((W * M : ℕ) : ℝ) = (W : ℝ) * (M : ℝ) := by push_cast; rfl
      rw [hcast]
      calc (W : ℝ) * (M : ℝ) * (1 + Real.log Y) ^ B_BV
          ≤ ((W : ℝ) * (X : ℝ) ^ (θ - ε)) *
              (C_B * (4 * (W : ℝ)) ^ (ε / 2) * (X : ℝ) ^ (ε / 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hM_le_Xθ_sub (le_of_lt hW_pos_r))
              hlogY_B
              (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hY_ge1)) _)
              (by positivity)
        _ = K_mod * ((X : ℝ) ^ (θ - ε) * (X : ℝ) ^ (ε / 2)) := by rw [hK_mod_eq]; ring
        _ = K_mod * (X : ℝ) ^ (θ - ε / 2) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
        _ ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (θ - ε / 2) :=
            mul_le_mul_of_nonneg_right hKmod_le (by positivity)
        _ = (X : ℝ) ^ θ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        _ ≤ Y ^ θ := Real.rpow_le_rpow (le_of_lt hX_pos) hXY (le_of_lt hθ_pos)
    have hlogY_B_pos : 0 < (1 + Real.log Y) ^ B_BV :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hY_ge1)) _
    have hWM_fl : W * M ≤ Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV) :=
      Nat.le_floor ((le_div_iff₀ hlogY_B_pos).mpr hWM_prod)
    have hsub_q : Finset.Icc 1 (W * M) ⊆
        Finset.Icc 1 (Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV)) :=
      fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hWM_fl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_q
      (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
    have h2 := hBV_all Y hY_ge2
    have h85c : (85 : ℝ) = ((85 : ℕ) : ℝ) := by norm_num
    rw [h85c, Real.rpow_natCast] at h2
    exact le_trans h1 h2
  have hY₁_lo : (X : ℝ) ≤ Y₁ := by
    dsimp [Y₁, b₀]
    have hWX : 1 * X ≤ W * X := Nat.mul_le_mul_right X hW_pos
    have : X ≤ W * X + (W - 1) - 1 := by omega
    exact_mod_cast this
  have hY₁_le_Y₂ : Y₁ ≤ Y₂ := by
    dsimp [Y₁, Y₂]
    have hWX : W * X ≤ 2 * W * X := by
      have : 1 * (W * X) ≤ 2 * (W * X) := Nat.mul_le_mul_right (W * X) (by norm_num)
      linarith only [this]
    have : W * X + b₀ - 1 ≤ 2 * W * X + b₀ := by omega
    exact_mod_cast this
  have hY₂_hi : Y₂ ≤ 4 * (W : ℝ) * (X : ℝ) := by
    dsimp [Y₂, b₀]
    have h1 : 2 * W * X + (W - 1) ≤ 4 * W * X := by
      have hWX : W * 1 ≤ W * X := Nat.mul_le_mul_left W hX1
      have h4 : 4 * W * X = 2 * W * X + W * X + W * X := by ring
      omega
    calc ((2 * W * X + (W - 1) : ℕ) : ℝ)
        ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
  have hWM_le_Y₁ : ((W * M : ℕ) : ℝ) ≤ Y₁ := by
    have h2M_le_X : 2 * (M : ℝ) ≤ (X : ℝ) := by
      calc 2 * (M : ℝ)
          ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (θ - ε) :=
            mul_le_mul hXε2_ge2 hM_le_Xθ_sub (Nat.cast_nonneg M) (by positivity)
        _ = (X : ℝ) ^ (θ - ε / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hθ_le, hε_pos])
        _ = (X : ℝ) := Real.rpow_one _
    have h2M_nat : 2 * M ≤ X := by exact_mod_cast h2M_le_X
    dsimp [Y₁, b₀]
    have hnat : W * M ≤ W * X + (W - 1) - 1 := by
      have hWM_WX : W * M ≤ W * X := Nat.mul_le_mul_left W hM_le_X
      omega
    exact_mod_cast hnat
  let Err : ℝ → ℝ := fun Y =>
    ∑ D ∈ sqfreeCoprimeFinset M W,
      ((D.divisors.card : ℝ) ^ 3) * maxChebyshevThetaAPError Y (W * D)
  have hErr_bound : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ Y₂ → ((W * M : ℕ) : ℝ) ≤ Y →
      Λ_max ^ 2 * Err Y ≤ ((2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))) * (X : ℝ) := by
    intro Y hXY hYY₂ hWMY
    have hY2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
    have hcs := sqfreeCoprime_general_cauchy_schwarz hM1 hW_pos hW_sf hY2 hYY₂ hWMY
    have h1M_le_LX : (1 + Real.log (M : ℝ)) ^ 64 ≤ L_X ^ 64 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM1)))
        (by
          have : Real.log (M : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hM1) (by exact_mod_cast hM_le_X)
          rw [hLX_eq]; linarith only [this]) 64
    have hY₂W_le : Y₂ / (W : ℝ) ≤ 4 * (X : ℝ) :=
      (div_le_iff₀ hW_pos_r).mpr (by linarith only [hY₂_hi])
    have hlogY₂_le : totientAsymptoticConst 1 + 3 * Real.log Y₂ ≤ 7 * L_X := by
      have hl : Real.log Y₂ ≤ Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) := by
        calc Real.log Y₂ ≤ Real.log (4 * (W : ℝ) * (X : ℝ)) :=
              Real.log_le_log (lt_of_lt_of_le hX_pos (le_trans hY₁_lo hY₁_le_Y₂)) hY₂_hi
          _ = Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) :=
              Real.log_mul (by positivity) (ne_of_gt hX_pos)
      rw [hLX_eq] at hC1_le_LX hlog4W_le_LX ⊢
      linarith only [hl, hC1_le_LX, hlog4W_le_LX, hlogX_pos]
    have hBV_Y := hBV_at_Y Y hXY (le_trans hYY₂ hY₂_hi)
    have hLX_le_Y : L_X ≤ 1 + Real.log Y := by
      have : Real.log (X : ℝ) ≤ Real.log Y := Real.log_le_log hX_pos hXY
      rw [hLX_eq]; linarith only [this]
    have hBV_LX :
        (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q) ≤
          (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ 85 := by
      calc (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q)
          ≤ C_BV * Y / (1 + Real.log Y) ^ 85 := hBV_Y
        _ ≤ C_BV * (4 * (W : ℝ) * (X : ℝ)) / L_X ^ 85 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (le_trans hYY₂ hY₂_hi) (le_of_lt hC_BV_pos))
              (pow_pos hLX_pos 85)
              (pow_le_pow_left₀ (le_of_lt hLX_pos) hLX_le_Y 85)
        _ = (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ 85 := by ring
    have hErr_sq :
        (Λ_max ^ 2 * Err Y) ^ 2 ≤
          (((2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))) * (X : ℝ)) ^ 2 := by
      have hΛ4 : Λ_max ^ 4 = (2 : ℝ) ^ 20 * L_X ^ 20 := by
        dsimp [Λ_max]; rw [← pow_mul, mul_pow]
      have hrhs_sq :
          (((2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))) * (X : ℝ)) ^ 2 =
            (2 : ℝ) ^ 20 * (112 * C_BV * (W : ℝ)) * (X : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, hΛ4, hrhs_sq]
      have hcs_top :
          (Err Y) ^ 2 ≤
            L_X ^ 64 * ((4 * (X : ℝ)) * (7 * L_X) * ((4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ 85)) :=
        le_trans hcs
          (mul_le_mul h1M_le_LX
            (mul_le_mul
              (mul_le_mul hY₂W_le hlogY₂_le
                (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                  (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hX_ge1, hY₁_lo, hY₁_le_Y₂]))))
                (by positivity))
              hBV_LX
              (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg _ _)
              (mul_nonneg (by positivity) (by positivity)))
            (mul_nonneg
              (mul_nonneg (div_nonneg (le_trans (le_of_lt hX_pos) (le_trans hY₁_lo hY₁_le_Y₂)) (le_of_lt hW_pos_r))
                (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                  (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hX_ge1, hY₁_lo, hY₁_le_Y₂])))))
              (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg _ _))
            (pow_nonneg (le_of_lt hLX_pos) 64))
      have hmul20 := mul_le_mul_of_nonneg_left hcs_top (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 20 * L_X ^ 20)
      have hcancel85 :
          (2 : ℝ) ^ 20 * L_X ^ 20 *
              (L_X ^ 64 * ((4 * (X : ℝ)) * (7 * L_X) * ((4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ 85))) =
            (2 : ℝ) ^ 20 * (112 * C_BV * (W : ℝ)) * (X : ℝ) ^ 2 := by
        have hLX_ne : L_X ≠ 0 := ne_of_gt hLX_pos
        field_simp
        ring
      rwa [hcancel85] at hmul20
    have hlhs_nn : 0 ≤ Λ_max ^ 2 * Err Y :=
      mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (maxChebyshevThetaAPError_nonneg _ _))
    have hrhs_nn : 0 ≤ ((2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))) * (X : ℝ) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hErr_sq
  -- Lower-bound `S_main - S_div_ν ≥ (gap_main / 8) * X * ln X` and prune `BadSq`
  let mPrimeLog : ℕ → ℝ := fun m =>
    if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0
  have hw_le_y : w ≤ y := le_trans (le_trans (Nat.le_add_right w 2) hw2_le_z₀)
    (le_trans hz₀_le_R₁ (le_trans hR₁_le_R hR_le_y))
  have hS_main_approx :=
    (shiftedSelberg1D_progression_main_and_primeDiv_approx
      hw5 hw_le_y hR_ge1 hX1 hW_eq hΛ_nn hlam_le (X := X)).1
  have hS_div_approx :=
    shiftedSelberg1D_weighted_primeDiv_approx
      hw5 hw_le_y hR_ge1 hX1 hW_eq hΛ_nn hlam_le
      (fun q hq => (hν_bounds q hq).2.2) (X := X)
  let S_main := ∑ m ∈ Finset.Icc X (2 * X),
    shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m
  let S_div_ν := ∑ q ∈ Q_primes,
    ν q *
      ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m
  have hmain_lo :
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (shiftedSelberg1DQuadraticForm R W lam -
            ∑ q ∈ Q_primes, ν q * shiftedSelberg1DPrimeDivForm R W q lam) ≥
        (gap_main / 4) * (X : ℝ) * Real.log (X : ℝ) := by
    have hWX_le : ((W * X : ℕ) : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hquot :
        ((W : ℝ) / (W.totient : ℝ)) * (X : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ) := by
      have h1 : ((W : ℝ) / (W.totient : ℝ)) * (X : ℝ) = ((W * X : ℕ) : ℝ) / (W.totient : ℝ) := by
        push_cast; ring
      rw [h1]
      exact div_le_div_of_nonneg_right hWX_le (le_of_lt htotW_pos)
    have hcancel_W :
        (((W : ℝ) / (W.totient : ℝ)) * (X : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 4) * Real.log (X : ℝ)) =
          (gap_main / 4) * (X : ℝ) * Real.log (X : ℝ) := by
      have hW_ne : (W : ℝ) ≠ 0 := ne_of_gt hW_pos_r
      have htot_ne : (W.totient : ℝ) ≠ 0 := ne_of_gt htotW_pos
      field_simp
    calc (gap_main / 4) * (X : ℝ) * Real.log (X : ℝ)
        = (((W : ℝ) / (W.totient : ℝ)) * (X : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * (gap_main / 4) * Real.log (X : ℝ)) := hcancel_W.symm
      _ ≤ (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (shiftedSelberg1DQuadraticForm R W lam -
              ∑ q ∈ Q_primes, ν q * shiftedSelberg1DPrimeDivForm R W q lam) :=
          mul_le_mul hquot hQ_gap_lo (by positivity) (by positivity)
  have herr_tot_le :
      2 * Λ_max ^ 2 * (Err Y₂ + Err Y₁) ≤ (gap_main / 8) * (X : ℝ) * Real.log (X : ℝ) := by
    have he₂ := hErr_bound Y₂ (le_trans hY₁_lo hY₁_le_Y₂) le_rfl (le_trans hWM_le_Y₁ hY₁_le_Y₂)
    have he₁ := hErr_bound Y₁ hY₁_lo hY₁_le_Y₂ hWM_le_Y₁
    have hsum_KE : 2 * Λ_max ^ 2 * (Err Y₂ + Err Y₁) ≤ K_E * (X : ℝ) := by
      rw [hK_E_eq]; linarith only [he₂, he₁]
    have hKE_le : K_E ≤ (gap_main / 8) * Real.log (X : ℝ) := by
      have hm := (div_le_iff₀ (by positivity : 0 < gap_main / 4)).mp hL_err
      nlinarith only [hm, hK_E_nn]
    nlinarith only [hsum_KE, mul_le_mul_of_nonneg_right hKE_le (le_of_lt hX_pos)]
  have hdiff_lo :
      (gap_main / 8) * (X : ℝ) * Real.log (X : ℝ) ≤ S_main - S_div_ν := by
    have hb1 := (abs_le.mp hS_main_approx).1
    have hb2 := (abs_le.mp hS_div_approx).2
    change -(Λ_max ^ 2 * (Err Y₂ + Err Y₁)) ≤ S_main -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * shiftedSelberg1DQuadraticForm R W lam at hb1
    change S_div_ν - (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
      (∑ q ∈ Q_primes, ν q * shiftedSelberg1DPrimeDivForm R W q lam) ≤
      Λ_max ^ 2 * (Err Y₂ + Err Y₁) at hb2
    linarith only [hb1, hb2, hmain_lo, herr_tot_le]
  let wt : ℕ → ℝ := fun m =>
    shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
      (1 - ∑ q ∈ Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2)), ν q)
  have hS_div_swap :
      S_div_ν = ∑ m ∈ Finset.Icc X (2 * X),
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
          (∑ q ∈ Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2)), ν q) := by
    change (∑ q ∈ Q_primes,
      ν q *
        ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) = _
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hite : ∀ q : ℕ,
        ν q *
          (if q ∣ W * m + b₀ + 2 then
            shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m else 0) =
        (shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) *
          (if q ∣ W * m + b₀ + 2 then ν q else 0) := by
      intro q; split_ifs <;> ring
    exact Finset.sum_congr rfl fun q _ => hite q
  have hdiff_sum :
      S_main - S_div_ν = ∑ m ∈ Finset.Icc X (2 * X), wt m := by
    rw [hS_div_swap]
    dsimp [S_main, wt]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let BadSq := (Finset.Icc X (2 * X)).filter
    (fun m => z₀ < (W * m + b₀ + 2).minFac ∧ ¬ Squarefree (W * m + b₀ + 2))
  have hMom_bound : 4 * W * X < (z₀ + 1) ^ (M_om + 1) := by
    have hK_le : K_omega ≤ (X : ℝ) ^ δ_Mom := by
      have h2 : Real.log K_omega ≤ Real.log (X : ℝ) * δ_Mom :=
        (div_le_iff₀ hδ_Mom_pos).mp hL_Mom
      conv_lhs => rw [← Real.exp_log hK_omega_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have h4W_lt : 4 * (W : ℝ) < (X : ℝ) ^ δ_Mom := by
      rw [hK_omega_eq] at hK_le; linarith only [hK_le]
    have hz1_gt : (X : ℝ) ^ η_mid < ((z₀ + 1 : ℕ) : ℝ) := by
      dsimp [z₀]; push_cast; exact Nat.lt_floor_add_one ((X : ℝ) ^ η_mid)
    have hpow_gt :
        (X : ℝ) ^ (δ_Mom + 1) < (((z₀ + 1) ^ (M_om + 1) : ℕ) : ℝ) := by
      have hexp : δ_Mom + 1 = η_mid * ((M_om + 1 : ℕ) : ℝ) := by dsimp [δ_Mom]; ring
      rw [hexp, Real.rpow_mul (le_of_lt hX_pos), Real.rpow_natCast,
        Nat.cast_pow (z₀ + 1) (M_om + 1)]
      exact pow_lt_pow_left₀ hz1_gt (le_of_lt (Real.rpow_pos_of_pos hX_pos η_mid))
        (by omega : M_om + 1 ≠ 0)
    have hreal_lt : ((4 * W * X : ℕ) : ℝ) < (((z₀ + 1) ^ (M_om + 1) : ℕ) : ℝ) := by
      calc ((4 * W * X : ℕ) : ℝ)
          = (4 * (W : ℝ)) * (X : ℝ) := by push_cast; ring
        _ < (X : ℝ) ^ δ_Mom * (X : ℝ) := mul_lt_mul_of_pos_right h4W_lt hX_pos
        _ = (X : ℝ) ^ (δ_Mom + 1) := by
            conv_lhs => enter [2]; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_add hX_pos]
        _ < (((z₀ + 1) ^ (M_om + 1) : ℕ) : ℝ) := hpow_gt
    exact_mod_cast hreal_lt
  have hBadSq_lt :
      (∑ m ∈ BadSq, wt m) < (gap_main / 8) * (X : ℝ) * Real.log (X : ℝ) := by
    have hwt_le_base : ∀ m ∈ BadSq,
        wt m ≤ shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m := by
      intro m _
      dsimp [wt]
      have hw_nn : 0 ≤ shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) := sq_nonneg _
      have hmPL_nn : 0 ≤ mPrimeLog m := by
        dsimp [mPrimeLog]
        split_ifs with hpr
        · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
        · exact le_rfl
      have hsum_nn : 0 ≤ ∑ q ∈ Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2)), ν q :=
        Finset.sum_nonneg fun q hq => (hν_bounds q (Finset.mem_filter.mp hq).1).1
      calc shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
              (1 - ∑ q ∈ Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2)), ν q)
          ≤ shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 hsum_nn) (mul_nonneg hw_nn hmPL_nn)
        _ = _ := mul_one _
    have hprune := shifted_rough_nonSquarefree_sum_le
      hw5 (le_trans (Nat.le_add_right w 2) hw2_le_z₀) hR_ge1 hX1 hW_eq hMom_bound hΛ_nn hlam_le
    have hlog3_le : Real.log ((3 * W * X : ℕ) : ℝ) ≤ 2 * L_X := by
      have hle4 : ((3 * W * X : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
        push_cast; nlinarith only [hW_pos_r, hX_pos]
      have hl : Real.log ((3 * W * X : ℕ) : ℝ) ≤ Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) := by
        calc Real.log ((3 * W * X : ℕ) : ℝ)
            ≤ Real.log (4 * (W : ℝ) * (X : ℝ)) :=
              Real.log_le_log
                (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by norm_num) hW_pos) hX1)) hle4
          _ = Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) :=
              Real.log_mul (by positivity) (ne_of_gt hX_pos)
      rw [hLX_eq] at hlog4W_le_LX ⊢
      linarith only [hl, hlog4W_le_LX, hlogX_pos]
    have hΛ_log_le :
        Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) ≤
          (2 : ℝ) ^ 11 * C_sq_log * (X : ℝ) ^ δ_sq := by
      have hΛ2 : Λ_max ^ 2 = (2 : ℝ) ^ 10 * L_X ^ 10 := by
        dsimp [Λ_max]; rw [← pow_mul, mul_pow]
      have hLX11 : L_X ^ 11 ≤ C_sq_log * (X : ℝ) ^ δ_sq := by
        have h := hCsq_bound (X : ℝ) hX_ge1
        have h11 : (11 : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
        rw [h11, Real.rpow_natCast, ← hLX_eq] at h
        exact h
      calc Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ 10 * L_X ^ 10) * (2 * L_X) := by
            rw [hΛ2]; exact mul_le_mul_of_nonneg_left hlog3_le (by positivity)
        _ = (2 : ℝ) ^ 11 * L_X ^ 11 := by ring
        _ ≤ (2 : ℝ) ^ 11 * (C_sq_log * (X : ℝ) ^ δ_sq) :=
            mul_le_mul_of_nonneg_left hLX11 (by norm_num)
        _ = (2 : ℝ) ^ 11 * C_sq_log * (X : ℝ) ^ δ_sq := by ring
    have htail_X :
        (X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) ≤
          (2 + Real.sqrt (4 * (W : ℝ))) * (X : ℝ) ^ (1 - δ_sq) := by
      have h1 : (X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ)) ≤ 2 * (X : ℝ) ^ (1 - δ_sq) := by
        have hz_pos : (0 : ℝ) < (z₀ : ℝ) := Nat.cast_pos.mpr hz₀_ge1
        have hquot : (X : ℝ) / (z₀ : ℝ) ≤ 2 * (X : ℝ) ^ (1 - η_mid) := by
          rw [div_le_iff₀ hz_pos]
          calc (X : ℝ) = (X : ℝ) ^ ((1 - η_mid) + η_mid) := by
                have he : (1 - η_mid) + η_mid = 1 := by ring
                rw [he, Real.rpow_one]
            _ = (X : ℝ) ^ (1 - η_mid) * (X : ℝ) ^ η_mid := Real.rpow_add hX_pos _ _
            _ = 2 * (X : ℝ) ^ (1 - η_mid) * ((1 / 2 : ℝ) * (X : ℝ) ^ η_mid) := by ring
            _ ≤ 2 * (X : ℝ) ^ (1 - η_mid) * (z₀ : ℝ) :=
                mul_le_mul_of_nonneg_left hz₀_half (by positivity)
        calc (X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ))
            ≤ (X : ℝ) ^ δ_sq * (2 * (X : ℝ) ^ (1 - η_mid)) :=
              mul_le_mul_of_nonneg_left hquot (by positivity)
          _ = 2 * ((X : ℝ) ^ δ_sq * (X : ℝ) ^ (1 - η_mid)) := by ring
          _ = 2 * (X : ℝ) ^ (δ_sq + (1 - η_mid)) := by rw [← Real.rpow_add hX_pos]
          _ ≤ 2 * (X : ℝ) ^ (1 - δ_sq) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ_sq_le_η]))
                (by norm_num)
      have h2 :
          (X : ℝ) ^ δ_sq * Real.sqrt ((4 * W * X : ℕ) : ℝ) ≤
            Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (1 - δ_sq) := by
        have hsq_split :
            Real.sqrt ((4 * W * X : ℕ) : ℝ) = Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          have hc : ((4 * W * X : ℕ) : ℝ) = (4 * (W : ℝ)) * (X : ℝ) := by push_cast; ring
          rw [hc, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (X : ℝ)]
        rw [hsq_split]
        calc (X : ℝ) ^ δ_sq * (Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ))
            = Real.sqrt (4 * (W : ℝ)) * ((X : ℝ) ^ δ_sq * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (δ_sq + 1 / 2) := by rw [← Real.rpow_add hX_pos]
          _ ≤ Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (1 - δ_sq) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ_sq_le_quarter]))
                (Real.sqrt_nonneg _)
      linarith only [h1, h2,
        show (X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) =
          (X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ)) +
            (X : ℝ) ^ δ_sq * Real.sqrt ((4 * W * X : ℕ) : ℝ) by ring,
        show (2 + Real.sqrt (4 * (W : ℝ))) * (X : ℝ) ^ (1 - δ_sq) =
          2 * (X : ℝ) ^ (1 - δ_sq) + Real.sqrt (4 * (W : ℝ)) * (X : ℝ) ^ (1 - δ_sq) by ring]
    have hsum_Kbad :
        (∑ m ∈ BadSq, wt m) ≤ K_bad * (X : ℝ) ^ (1 - δ_sq) := by
      have h1 := le_trans (Finset.sum_le_sum hwt_le_base) hprune
      have h2 :
          (4 : ℝ) ^ M_om * Λ_max ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) *
              ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) ≤
            K_bad * (X : ℝ) ^ (1 - δ_sq) := by
        have hm1 := mul_le_mul_of_nonneg_left hΛ_log_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ M_om)
        have hm2 := mul_le_mul_of_nonneg_right hm1
          (by positivity : 0 ≤ (X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ))
        have halg1 :
            ((4 : ℝ) ^ M_om * ((2 : ℝ) ^ 11 * C_sq_log * (X : ℝ) ^ δ_sq)) *
                ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) =
              ((4 : ℝ) ^ M_om * (2 : ℝ) ^ 11 * C_sq_log) *
                ((X : ℝ) ^ δ_sq * ((X : ℝ) / (z₀ : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ))) := by ring
        have hm3 := mul_le_mul_of_nonneg_left htail_X
          (by positivity : 0 ≤ (4 : ℝ) ^ M_om * (2 : ℝ) ^ 11 * C_sq_log)
        have hX_nn : 0 ≤ (X : ℝ) ^ (1 - δ_sq) := Real.rpow_nonneg (le_of_lt hX_pos) _
        rw [hK_bad_eq]
        nlinarith only [hm2, halg1, hm3, hX_nn]
      exact le_trans h1 h2
    have h16K_le : 16 * K_bad / gap_main ≤ (X : ℝ) ^ δ_sq := by
      have h2 : Real.log (16 * K_bad / gap_main) ≤ Real.log (X : ℝ) * δ_sq :=
        (div_le_iff₀ hδ_sq_pos).mp hL_bad
      conv_lhs => rw [← Real.exp_log (div_pos (mul_pos (by norm_num) hK_bad_pos) hgap_main_pos)]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have hKbad_X : K_bad * (X : ℝ) ^ (1 - δ_sq) ≤ (gap_main / 16) * (X : ℝ) := by
      have hm := (div_le_iff₀ hgap_main_pos).mp h16K_le
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (le_of_lt hX_pos) (1 - δ_sq))
      have hpow_eq : (X : ℝ) ^ δ_sq * (X : ℝ) ^ (1 - δ_sq) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        have he : δ_sq + (1 - δ_sq) = 1 := by ring
        rw [he, Real.rpow_one]
      have halg : ((X : ℝ) ^ δ_sq * gap_main) * (X : ℝ) ^ (1 - δ_sq) =
          gap_main * ((X : ℝ) ^ δ_sq * (X : ℝ) ^ (1 - δ_sq)) := by ring
      rw [halg, hpow_eq] at hm2
      linarith only [hm2]
    have hstrict : (gap_main / 16) * (X : ℝ) < (gap_main / 8) * (X : ℝ) * Real.log (X : ℝ) := by
      have hgpX : 0 < gap_main * (X : ℝ) := mul_pos hgap_main_pos hX_pos
      nlinarith only [hgpX, hlogX_ge2]
    exact lt_of_le_of_lt (le_trans hsum_Kbad hKbad_X) hstrict
  let Good := (Finset.Icc X (2 * X)).filter (fun m => m ∉ BadSq)
  have hGood_pos : 0 < ∑ m ∈ Good, wt m := by
    have hsplit :
        (∑ m ∈ Finset.Icc X (2 * X), wt m) =
          (∑ m ∈ BadSq, wt m) + (∑ m ∈ Good, wt m) := by
      have hBad_eq :
          BadSq = (Finset.Icc X (2 * X)).filter (fun m => m ∈ BadSq) := by
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
      conv_rhs => enter [1]; rw [hBad_eq]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc X (2 * X)) (fun m => m ∈ BadSq) wt).symm
    rw [hdiff_sum, hsplit] at hdiff_lo
    linarith only [hdiff_lo, hBadSq_lt]
  obtain ⟨m, hm_good, hm_wt_pos⟩ : ∃ m ∈ Good, 0 < wt m := by
    by_contra hall
    push_neg at hall
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hGood_pos (Finset.sum_nonpos hall))
  rcases Finset.mem_filter.mp hm_good with ⟨hm_icc, hm_not_bad⟩
  have hm_not_bad' :
      ¬ (z₀ < (W * m + (W - 1) + 2).minFac ∧ ¬ Squarefree (W * m + (W - 1) + 2)) :=
    fun h => hm_not_bad (Finset.mem_filter.mpr ⟨hm_icc, h⟩)
  exact ⟨W * m + (W - 1), kuhnRichert_good_candidate_properties
    hw5 hW_eq hw2_le_z₀ (le_trans hz₀_le_R₁ (le_trans hR₁_le_R hR_le_y))
    hXN hX1 hlogX_pos ha_pos hβ_pos hη₀_pos hδ_η_pos rfl
    hcomb_gt1 hδ_comb_pos rfl hz₀_half hLy_pos hLy_lo hL_rough hL_comb
    (fun q hq => (hν_bounds q hq).1) hm_icc hm_not_bad' hm_wt_pos⟩

/-!
## 3. Squarefree `(p, P_4)` from `BombieriVinogradovTheorem` / `SiegelWalfiszTheorem` & Squarefree `(p, P_3)` at `θ = 5 / 8`
-/

/-- **Squarefree `(p, P_4)` Prime + `4`-Almost-Prime Twins from `BombieriVinogradovTheorem`**:
Instantiating `kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel` at
`r = 4`, `θ = 1 / 2`, `a = 11 / 20`, `β = 11 / 34`, `c = 17 / 200`, `η₀ = 1 / 100`
(`β + 2 c = 1678 / 3400 < 1 / 2`, `5 a - a / β = 21 / 20 > 1`, and `β / c = 1100 / 289 < 2 ^ 2`)
upgrades `(p, P_6)` under `BombieriVinogradovTheorem` to **squarefree `(p, P_4)`**: infinitely many
primes `p` such that `Squarefree (p + 2)`, `(p + 2).minFac > p ^ (1 / 100)`, and
`primeOmega (p + 2) ≤ 4`. -/
theorem almostPrimeTwins_squarefree_P4_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 4 := by
  refine kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel
    (θ := 1 / 2) (a := 11 / 20) (β := 11 / 34) (c := 17 / 200) (η₀ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hBV
  have hlt4 : (11 / 34 : ℝ) / (17 / 200) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog_lt : Real.log ((11 / 34 : ℝ) / (17 / 200)) < 2 * 0.6931471808 := by
    have h1 := Real.log_lt_log (by norm_num) hlt4
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9]
  linarith only [hlog_lt]

/-- **Squarefree `(p, P_4)` Twins Directly from `MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov`)**:
With zero auxiliary hypotheses, `MellendijkBombieriVinogradov` yields infinitely many primes `p` such
that `Squarefree (p + 2)`, `(p + 2).minFac > p ^ (1 / 100)`, and `primeOmega (p + 2) ≤ 4`. -/
theorem almostPrimeTwins_squarefree_P4_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 4 :=
  almostPrimeTwins_squarefree_P4_of_bombieriVinogradov
    (bombieriVinogradov_of_mellendijk_chebyPsi hMBV)

/-- **Squarefree `(p, P_4)` Twins Directly from `SiegelWalfiszTheorem`**:
Chaining `siegelWalfisz_implies_mellendijk_and_bombieriVinogradov` with
`almostPrimeTwins_squarefree_P4_of_bombieriVinogradov` proves squarefree `(p, P_4)` shifted-prime twins
from `SiegelWalfiszTheorem` alone. -/
theorem almostPrimeTwins_squarefree_P4_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 4 :=
  almostPrimeTwins_squarefree_P4_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

/-- **Two-Curve Shtuka Graph Squarefree `(p, P_4)` Dichotomy Directly from `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem`, there exist infinitely many primes `p` (lying on `(p - 1) f(p) = ln p`)
with `Squarefree (p + 2)` such that either `TwinPrimePair p` holds on the bottom twin-prime curve
`(p + 1) f(p + 2) = ln(p + 2)`, or `p + 2` is a squarefree rough `P_4` with `2`, `3`, or `4` distinct
prime factors (`> p ^ (1 / 100)`) jumping strictly above the twin-prime curve by at least `p ^ (1 / 100)`. -/
theorem twoCurve_shtukaGraph_squarefree_P4_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((TwinPrimePair p ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ 2 ≤ primeOmega (p + 2) ∧ primeOmega (p + 2) ≤ 4 ∧
          (p : ℝ) ^ (1 / 100 : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2))) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_omega⟩ :=
    almostPrimeTwins_squarefree_P4_of_siegelWalfisz hSW N
  have hp_rail : ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) := by
    rw [shtukaOrdinalf_prime hp_pr]
    unfold primeWeight
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith only [h2p]
    field_simp
  refine ⟨p, hpN, hp_pr, hp2_sf, hp_rail, ?_⟩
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
    have homega_ge2 : 2 ≤ primeOmega (p + 2) := by
      let q := (p + 2).minFac
      let k := (p + 2) / q
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      have hqk : q * k = p + 2 := Nat.mul_div_cancel' (Nat.minFac_dvd (p + 2))
      have hk2 : 2 ≤ k := by
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd (p + 2))) hq.pos
        by_contra hlt2
        have hk_eq1 : k = 1 := by omega
        rw [← hqk, hk_eq1, mul_one] at hp2_pr
        exact hp2_pr hq
      have hkp : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
      have hk_omega_ge1 : 1 ≤ primeOmega k := by
        have hkm : k.minFac * (k / k.minFac) = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
        have hdiv_ne0 : k / k.minFac ≠ 0 := fun h0 => by rw [h0, mul_zero] at hkm; omega
        rw [← hkm, primeOmega_mul hkp.ne_zero hdiv_ne0, primeOmega_prime hkp]
        omega
      rw [← hqk, primeOmega_mul hq.ne_zero (by omega), primeOmega_prime hq]
      omega
    have hgap := composite_pred_mul_shtukaOrdinalf_gt_minFac_mul_log (by omega : 2 ≤ p + 2) hp2_pr
    have hp2_sub : p + 2 - 1 = p + 1 := by omega
    rw [hp2_sub] at hgap
    have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
    exact ⟨hp2_pr, homega_ge2, hp_omega,
      lt_trans (mul_lt_mul_of_pos_right hp_rough hlog_pos) hgap⟩

/-- **Squarefree `(p, P_3)` Prime + `3`-Almost-Prime Twins at Distribution Level `θ = 5 / 8`**:
Instantiating `kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel` at
`r = 3`, `θ = 5 / 8`, `a = 3 / 4`, `β = 8 / 21`, `c = 3 / 25`, `η₀ = 1 / 200`
(`β + 2 c = 326 / 525 < 5 / 8`, `4 a - a / β = 33 / 32 > 1`, and `(β / c) ^ 3 = (200 / 63) ^ 3 < 2 ^ 5`)
proves that `PrimeThetaDistributionLevel (5 / 8)` already suffices for squarefree `(p, P_3)` twins
(previously requiring `ElliottHalberstamConjecture` at `θ = 13 / 14`). -/
theorem almostPrimeTwins_squarefree_P3_of_theta_five_eighths
    (hDist58 : PrimeThetaDistributionLevel (5 / 8)) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 200 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 3 := by
  refine kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel
    (θ := 5 / 8) (a := 3 / 4) (β := 8 / 21) (c := 3 / 25) (η₀ := 1 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hDist58
  have hcube_lt : (((8 / 21 : ℝ) / (3 / 25)) ^ (3 : ℕ)) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog_lt : Real.log ((8 / 21 : ℝ) / (3 / 25)) < (5 / 3 : ℝ) * 0.6931471808 := by
    have h1 := Real.log_lt_log (by norm_num) hcube_lt
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9]
  linarith only [hlog_lt]

/-!
## 4. Elliott–Halberstam Squarefree `(p, P_2)` Twins, Exact Two-Curve `(n - 1) f(n)` Shtuka Collapse, & Separator-Line Theorem
-/

/-- **Chen-Level Squarefree `(p, P_2)` Prime + Semiprime Twins from `ElliottHalberstamConjecture`**:
Instantiating `kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel` at
`r = 2`, `θ = 99 / 100`, `a = 1`, `β = 251 / 500`, `c = 121 / 500`, `η₀ = 1 / 100`
(`β + 2 c = 493 / 500 < 99 / 100`, `3 a - a / β = 253 / 251 > 1`, and
`β / c = 251 / 121 = 2 * (251 / 242)`) proves that under `ElliottHalberstamConjecture`, there exist
infinitely many primes `p` such that `Squarefree (p + 2)`, `(p + 2).minFac > p ^ (1 / 100)`, and
`primeOmega (p + 2) ≤ 2`. -/
theorem almostPrimeTwins_squarefree_P2_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 2 := by
  refine kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel
    (θ := 99 / 100) (a := 1) (β := 251 / 500) (c := 121 / 500) (η₀ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (hEH (99 / 100) (by norm_num) (by norm_num))
  have hsplit : (251 / 500 : ℝ) / (121 / 500) = 2 * (251 / 242) := by norm_num
  have hlog_lt : Real.log ((251 / 500 : ℝ) / (121 / 500)) < 0.6931471808 + 9 / 242 := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
    have hsub1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 251 / 242)
    linarith only [Real.log_two_lt_d9, hsub1]
  linarith only [hlog_lt]

/-- **Strict Two-Sided `(q₁ * q₂ - 1) f(q₁ * q₂)` Pinch on Distinct-Prime Semiprimes (`q₁ < q₂`)**:
For any two strictly ordered primes `q₁ < q₂`, `(q₁ * q₂ - 1) f(q₁ * q₂)` is strictly pinched between
`(q₁ + 1) ln(q₁ * q₂)` and `(q₂ + 1) ln(q₁ * q₂)`. -/
theorem strict_semiprime_pred_mul_shtukaOrdinalf_pinch
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hlt : q₁ < q₂) :
    ((q₁ + 1 : ℕ) : ℝ) * Real.log ((q₁ * q₂ : ℕ) : ℝ) <
        (((q₁ * q₂ : ℕ) : ℝ) - 1) * shtukaOrdinalf (q₁ * q₂) ∧
      (((q₁ * q₂ : ℕ) : ℝ) - 1) * shtukaOrdinalf (q₁ * q₂) <
        ((q₂ + 1 : ℕ) : ℝ) * Real.log ((q₁ * q₂ : ℕ) : ℝ) := by
  rcases semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds hq₁ hq₂ (le_of_lt hlt) with
    ⟨hid_lo, hid_hi, _, _⟩
  rcases log_div_pred_le_one_lt_mul_log_div_pred hq₁.two_le with ⟨hle₁, hgt₁⟩
  rcases log_div_pred_le_one_lt_mul_log_div_pred hq₂.two_le with ⟨hle₂, hgt₂⟩
  have hdiff_pos : (0 : ℝ) < (q₂ : ℝ) - (q₁ : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hlt)
  have hpos_lo :
      0 < ((q₂ : ℝ) - (q₁ : ℝ)) *
        ((q₁ : ℝ) * Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1) -
          Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1)) :=
    mul_pos hdiff_pos (by linarith only [hgt₁, hle₂])
  have hpos_hi :
      0 < ((q₂ : ℝ) - (q₁ : ℝ)) *
        ((q₂ : ℝ) * Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1) -
          Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) :=
    mul_pos hdiff_pos (by linarith only [hgt₂, hle₁])
  exact ⟨by linarith only [hid_lo, hpos_lo], by linarith only [hid_hi, hpos_hi]⟩

/-- **Exact Two-Curve `(n - 1) f(n)` Shtuka Graph `(p, P_2)` Collapse (`ElliottHalberstamConjecture`)**:
Under `ElliottHalberstamConjecture`, every higher multiplicity curve `Ω(p + 2) ≥ 3` and every
prime-square `q ^ 2` disappears completely: there exist infinitely many primes `p` (lying on the exact
prime rail `(p - 1) f(p) = ln p`) with `Squarefree (p + 2)` and `(p + 2).minFac > p ^ (1 / 100)` such
that `p + 2` lies on **exclusively one of two curves**:
1. **Bottom Twin-Prime Curve (`Ω(p + 2) = 1`)**: `TwinPrimePair p` (`Nat.Prime (p + 2)`) and
   `((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)`; **or**
2. **Exact First Semiprime Parity Curve (`Ω(p + 2) = 2`)**: `p + 2 = q₁ * q₂` for two distinct primes
   `p ^ (1 / 100) < q₁ < q₂` (`q₁ = (p + 2).minFac`), with `(p + 1) f(p + 2)` pinched strictly between
   `(q₁ + 1) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)`. -/
theorem strict_twoCurve_shtukaGraph_P2_collapse_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((TwinPrimePair p ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 2 ∧
          ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧
            (p : ℝ) ^ (1 / 100 : ℝ) < (q₁ : ℝ) ∧ q₁ < q₂ ∧
            q₁ = (p + 2).minFac ∧ p + 2 = q₁ * q₂ ∧
            ((q₁ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
              ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ∧
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) <
              ((q₂ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ))) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
    almostPrimeTwins_squarefree_P2_of_elliottHalberstam hEH N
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
    obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hq₁_min, hp2_eq⟩ :=
      squarefree_semiprime_factorization (by omega : 2 ≤ p + 2) hp2_sf hp2_pr hp_omega2
    have homega_eq2 : primeOmega (p + 2) = 2 := by
      rw [hp2_eq, primeOmega_mul hq₁.ne_zero hq₂.ne_zero, primeOmega_prime hq₁, primeOmega_prime hq₂]
    rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨hpinch_lo, hpinch_hi⟩
    rw [← hp2_eq] at hpinch_lo hpinch_hi
    have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub] at hpinch_lo hpinch_hi
    have hq₁_rough : (p : ℝ) ^ (1 / 100 : ℝ) < (q₁ : ℝ) := by rwa [hq₁_min]
    exact ⟨hp2_pr, homega_eq2, q₁, q₂, hq₁, hq₂, hq₁_rough, hlt, hq₁_min, hp2_eq,
      hpinch_lo, hpinch_hi⟩

/-- **Pointwise Two-Curve Separator-Line Principle (`(p + 1) f(p + 2) ≤ (p^η₀ + 1) ln(p + 2) ⟹ TwinPrimePair p`)**:
On any prime `p` whose shifted neighbor `p + 2` is a squarefree `P_2` (`Squarefree (p + 2)`,
`primeOmega (p + 2) ≤ 2`) with minimum prime factor `(p + 2).minFac > p ^ η₀`, drawing any upper
separator line `(p + 1) f(p + 2) ≤ (p ^ η₀ + 1) ln(p + 2)` between the bottom twin-prime rail
`ln(p + 2)` and the first semiprime parity curve `> ((p + 2).minFac + 1) ln(p + 2)` rules out the
semiprime branch and forces `TwinPrimePair p` (`Nat.Prime p ∧ Nat.Prime (p + 2)`). -/
theorem twoCurve_shtukaOrdinalf_cutoff_forces_twinPrime
    {p : ℕ} {η₀ : ℝ}
    (hp : Nat.Prime p) (hp2_sf : Squarefree (p + 2))
    (hp_rough : (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ))
    (hp_omega2 : primeOmega (p + 2) ≤ 2)
    (hsep : ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ≤
      ((p : ℝ) ^ η₀ + 1) * Real.log ((p + 2 : ℕ) : ℝ)) :
    TwinPrimePair p := by
  refine ⟨hp, ?_⟩
  by_contra hp2_not_pr
  obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hq₁_min, hp2_eq⟩ :=
    squarefree_semiprime_factorization (by omega : 2 ≤ p + 2) hp2_sf hp2_not_pr hp_omega2
  rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨hpinch_lo, _⟩
  rw [← hp2_eq] at hpinch_lo
  have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub] at hpinch_lo
  have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
  have hq₁_gt : (p : ℝ) ^ η₀ + 1 < ((q₁ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, hq₁_min]
    linarith only [hp_rough]
  have hsep_lt :
      ((p : ℝ) ^ η₀ + 1) * Real.log ((p + 2 : ℕ) : ℝ) <
        ((q₁ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_right hq₁_gt hlog_pos
  linarith only [hsep, hsep_lt, hpinch_lo]

/-- **Global Two-Curve Separator Deduction of `TwinPrimeConjecture`**:
Combining `ElliottHalberstamConjecture` (which collapses infinitely many `(p, p + 2)` pairs onto the
two-curve squarefree `(p, P_2)` graph with `(p + 2).minFac > p ^ (1 / 100)`) with an upper separator
bound `(p + 1) f(p + 2) ≤ (p ^ (1 / 100) + 1) ln(p + 2)` on rough squarefree `P_2` shifted neighbors
proves `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_elliottHalberstam_and_twoCurve_separator
    (hEH : ElliottHalberstamConjecture)
    (hSep : ∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
      Squarefree (p + 2) →
      (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) →
      primeOmega (p + 2) ≤ 2 →
      ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ≤
        ((p : ℝ) ^ (1 / 100 : ℝ) + 1) * Real.log ((p + 2 : ℕ) : ℝ)) :
    TwinPrimeConjecture := by
  intro N
  rcases hSep with ⟨N₀, hSep_all⟩
  obtain ⟨p, hp_ge, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
    almostPrimeTwins_squarefree_P2_of_elliottHalberstam hEH (max N N₀)
  exact ⟨p, le_trans (le_max_left N N₀) hp_ge,
    twoCurve_shtukaOrdinalf_cutoff_forces_twinPrime hp_pr hp2_sf hp_rough hp_omega2
      (hSep_all p (le_trans (le_max_right N N₀) hp_ge) hp_pr hp2_sf hp_rough hp_omega2)⟩


end

end F1.ThetaLinkModel
