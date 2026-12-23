import ShtukaMultiplicity.ShtukaDispersionBilinearReduction_candidate
import Mathlib.NumberTheory.Chebyshev

/-!
# Active Frontier: Chen-Type `(p, P_6)` and `(p, P_3)` Prime + Almost-Prime Twins on the Two-Curve Shtuka Graph

This module formalizes the 1-dimensional shifted-prime Richert–Selberg sieve over `W`-tricked prime
progressions `p ≡ b₀ (mod W)`, proving that any unweighted prime level of distribution `0 < θ ≤ 1`
(`PrimeThetaDistributionLevel θ`) produces infinitely many shifted primes `(p, p + 2)` where `p` is
prime (`(p - 1) f(p) = ln p`, `ρ_shtuka(p) = 1`) and `p + 2` has polynomial roughness
`(p + 2).minFac > p^η` and bounded prime-factor multiplicity `Ω(p + 2) ≤ r` whenever
`3 < (r + 1) · θ`:

1. **Section 1 — Prime-Factor Multiplicity `Ω(n)`, Exact 1D `totientMinusTwo` Selberg Möbius
   Inversion, `𝒬(λ)` & `𝒬^{(q)}(λ)` Diagonalization, and `(1 + 2 / √w) (φ(W)/W) ln q` Strip Bound**:
   - `primeOmega`, `pow_minFac_primeOmega_le`, `primeOmega_le_of_minFac_gt_of_lt_pow`:
     exact `n.minFac ^ Ω(n) ≤ n` multiplicity bound.
   - `shiftedSelberg1DLambda_moebius_inversion`,
     `shiftedSelberg1DQuadraticForm_diagonalization`,
     `shiftedSelberg1DPrimeDivForm_diagonalization`: exact 1D Selberg diagonalization over
     `1 / φ(lcm(d₁, d₂))` and `1 / φ(lcm(q, lcm(d₁, d₂)))`, showing `y^{(q)}_u = 0` identically
     for `q * u ≤ R` and `y^{(q)}_u = 1` for `R < q * u ≤ q * R`.
   - `inv_totientMinusTwo_conv_identity` & `sum_inv_totientMinusTwo_strip_le`: exact Dirichlet
     convolution `1 / φ_2(u) = ∑_{e ∣ u} (1 / (φ(e) φ_2(e))) · (1 / φ(u / e))` and `(1 / (e √e))`
     telescoping strip bound `(1 + 2 / √w) ((φ(W)/W) ln q + 2 C_W) + 2 (C_1 + ln R) / √(⌊R / q⌋)`.

2. **Section 2 — `(p, P_r)` Prime + Almost-Prime Twins (`(p, P_6)` under `BombieriVinogradovTheorem`
   / `MellendijkBombieriVinogradov`, `(p, P_3)` under `ElliottHalberstamConjecture`) & Two-Curve
   Shtuka Graph Collapse**:
   - Elementary Chebyshev–factorial prime harmonic bounds `∑_{2 ≤ q ≤ z, Prime q} ln q / q ≤ ln z + ln 4`
     and dyadic reciprocal bound `∑_{3 ≤ q ≤ z, Prime q} 1 / (q - 1) ≤ 8 (1 + ln(2 ln z))`.
   - General Cauchy–Schwarz progression error bound on `sqfreeCoprimeFinset M W` for `M = z * R^2`.
   - `almostPrimeTwins_of_primeThetaDistributionLevel`,
     `almostPrimeTwins_P6_of_bombieriVinogradov`,
     `almostPrimeTwins_P6_of_mellendijkBombieriVinogradov`,
     `almostPrimeTwins_P3_of_elliottHalberstam`, and Two-Curve Shtuka Graph dichotomy
     (`twoCurve_shtukaGraph_almostPrimeTwin_collapse`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Prime-Factor Multiplicity `Ω(n)` & Exact 1D `totientMinusTwo` Selberg Sieve Diagonalization
-/

/-- Total prime-factor multiplicity `Ω(n) = ∑_{p ∣ n} v_p(n)`. -/
def primeOmega (n : ℕ) : ℕ :=
  n.factorization.sum (fun _ e => e)

@[simp]
theorem primeOmega_one : primeOmega 1 = 0 := by
  simp [primeOmega]

theorem primeOmega_prime {p : ℕ} (hp : Nat.Prime p) : primeOmega p = 1 := by
  unfold primeOmega
  rw [hp.factorization, Finsupp.sum_single_index rfl]

theorem primeOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeOmega (a * b) = primeOmega a + primeOmega b := by
  unfold primeOmega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- For every positive integer `n ≥ 1`, `n.minFac ^ Ω(n) ≤ n`. -/
theorem pow_minFac_primeOmega_le : ∀ {n : ℕ}, 1 ≤ n → n.minFac ^ primeOmega n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp
    · let p := n.minFac
      let m := n / p
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
      have homega : primeOmega n = 1 + primeOmega m := by
        rw [← hpm, primeOmega_mul hp.ne_zero (by omega), primeOmega_prime hp]
      rw [homega, pow_add, pow_one]
      rcases eq_or_lt_of_le hm1 with h1 | hm2
      · rw [← h1, primeOmega_one, pow_zero, mul_one]
        exact Nat.le_of_dvd (by omega) hp_dvd
      · have hmp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
        have hm_dvd_n : m.minFac ∣ n :=
          dvd_trans (Nat.minFac_dvd m) ⟨p, by rw [mul_comm, hpm]⟩
        have hp_le_mm : p ≤ m.minFac := Nat.minFac_le_of_dvd hmp.two_le hm_dvd_n
        calc p * p ^ primeOmega m
            ≤ p * m.minFac ^ primeOmega m :=
              Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp_le_mm _)
          _ ≤ p * m := Nat.mul_le_mul_left p (ih m hm_lt hm1)
          _ = n := hpm

/-- Whenever `1 ≤ n`, `z < n.minFac`, and `n < (z + 1)^(r + 1)`, `Ω(n) ≤ r`. -/
theorem primeOmega_le_of_minFac_gt_of_lt_pow
    {n z r : ℕ} (hn1 : 1 ≤ n) (hz : z < n.minFac) (hlt : n < (z + 1) ^ (r + 1)) :
    primeOmega n ≤ r := by
  by_contra hgt
  have hr1 : r + 1 ≤ primeOmega n := by omega
  have h1 : (z + 1) ^ (r + 1) ≤ n.minFac ^ (r + 1) :=
    Nat.pow_le_pow_left (by omega) (r + 1)
  have h2 : n.minFac ^ (r + 1) ≤ n.minFac ^ primeOmega n :=
    Nat.pow_le_pow_right (lt_of_le_of_lt (Nat.zero_le z) hz) hr1
  have h3 : n.minFac ^ primeOmega n ≤ n := pow_minFac_primeOmega_le hn1
  omega

/-- Every element `u ∈ sqfreeCoprimeFinset R W` with `2 ∣ W` is odd, so every prime factor `p ∣ u`
satisfies `p ≥ 3` and `1 ≤ totientMinusTwo u`. -/
lemma one_le_totientMinusTwo_of_mem_sqfreeCoprime {R W u : ℕ}
    (h2W : 2 ∣ W) (hu : u ∈ sqfreeCoprimeFinset R W) :
    1 ≤ totientMinusTwo u := by
  have hcpW : Nat.Coprime u W := (Finset.mem_filter.mp hu).2.2
  unfold totientMinusTwo
  have h1 : (∏ _p ∈ u.primeFactors, (1 : ℝ)) ≤ ∏ p ∈ u.primeFactors, ((p : ℝ) - 2) := by
    refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp => ?_
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpu, _⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h21 : 2 ∣ 1 := hcpW.gcd_eq_one ▸ Nat.dvd_gcd hpu h2W
      have := Nat.le_of_dvd one_pos h21
      omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hp_pr.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    linarith
  simpa using h1

/-- Unnormalized optimal 1-dimensional shifted-prime Selberg divisor profile on
`sqfreeCoprimeFinset R W`:
`λ_d = μ(d) · φ(d) · ∑_{r ∈ S_W(R), d ∣ r} 1 / totientMinusTwo r`. -/
def shiftedSelberg1DLambda (R W d : ℕ) : ℝ :=
  if d ∈ sqfreeCoprimeFinset R W then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d.totient : ℝ) *
      ∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), (1 / totientMinusTwo r)
  else 0

/-- 1-dimensional squared Selberg weight `(∑_{d ∈ S_W(R), d ∣ n} λ_d)^2 ≥ 0` evaluated at `n = p + 2`. -/
def shiftedSelberg1DWeight (R W : ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ sqfreeCoprimeFinset R W, if d ∣ n then lam d else 0) ^ 2

/-- Main 1-dimensional shifted-prime Selberg quadratic form
`𝒬(λ) = ∑_{d₁, d₂ ∈ S_W(R)} λ_{d₁} λ_{d₂} / φ(lcm(d₁, d₂))`. -/
def shiftedSelberg1DQuadraticForm (R W : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ sqfreeCoprimeFinset R W,
    ∑ d₂ ∈ sqfreeCoprimeFinset R W,
      lam d₁ * lam d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)

/-- Prime-divisibility 1-dimensional Selberg quadratic form for a fixed prime `q`:
`𝒬^{(q)}(λ) = ∑_{d₁, d₂ ∈ S_W(R)} λ_{d₁} λ_{d₂} / φ(lcm(q, lcm(d₁, d₂)))`. -/
def shiftedSelberg1DPrimeDivForm (R W q : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ sqfreeCoprimeFinset R W,
    ∑ d₂ ∈ sqfreeCoprimeFinset R W,
      lam d₁ * lam d₂ / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ)

/-- **Exact 1D Selberg Möbius Inversion**:
For every `u ∈ sqfreeCoprimeFinset R W`,
`∑_{d ∈ S_W(R), u ∣ d} shiftedSelberg1DLambda R W d / φ(d) = μ(u) / totientMinusTwo u`. -/
theorem shiftedSelberg1DLambda_moebius_inversion {R W u : ℕ}
    (hu : u ∈ sqfreeCoprimeFinset R W) :
    (∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => u ∣ d),
      shiftedSelberg1DLambda R W d / (d.totient : ℝ)) =
    ((ArithmeticFunction.moebius u : ℤ) : ℝ) / totientMinusTwo u := by
  let S_W := sqfreeCoprimeFinset R W
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  have hpt : ∀ d ∈ S_W.filter (fun d => u ∣ d),
      shiftedSelberg1DLambda R W d / (d.totient : ℝ) =
        ∑ r ∈ S_W.filter (fun r => u ∣ r),
          if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℝ) / totientMinusTwo r else 0 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdS, hud⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1).1
    have htot_ne : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hd1))
    unfold shiftedSelberg1DLambda
    rw [if_pos hdS]
    have hcancel :
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d.totient : ℝ) *
          ∑ r ∈ S_W.filter (fun r => d ∣ r), (1 / totientMinusTwo r)) / (d.totient : ℝ) =
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ r ∈ S_W.filter (fun r => d ∣ r), (1 / totientMinusTwo r) := by
      field_simp
    rw [hcancel, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt_eq :
        (S_W.filter (fun r => u ∣ r)).filter (fun r => d ∣ r) =
          S_W.filter (fun r => d ∣ r) := by
      ext r
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, dvd_trans hud h.2⟩, h.2⟩⟩
    rw [hfilt_eq]
    exact Finset.sum_congr rfl fun _ _ => mul_one_div _ _
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hinner : ∀ r ∈ S_W.filter (fun r => u ∣ r),
      (∑ d ∈ S_W.filter (fun d => u ∣ d),
        if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℝ) / totientMinusTwo r else 0) =
      if r = u then ((ArithmeticFunction.moebius u : ℤ) : ℝ) / totientMinusTwo u else 0 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrS, hur⟩
    rcases Finset.mem_filter.mp hrS with ⟨hr_icc, hsf_r, hcp_r⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrR⟩
    rw [← Finset.sum_filter]
    -- Biject `{d ∈ S_W | u ∣ d ∧ d ∣ r}` with `(r / u).divisors` via `e ↦ u * e`!
    have hbij :
        (∑ d ∈ (S_W.filter (fun d => u ∣ d)).filter (fun d => d ∣ r),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / totientMinusTwo r) =
        (((ArithmeticFunction.moebius u : ℤ) : ℝ) / totientMinusTwo r) *
          (∑ e ∈ (r / u).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun e _ => u * e) ?_ ?_ ?_ ?_
      · intro e he
        dsimp only
        have he_dvd : e ∣ r / u := Nat.dvd_of_mem_divisors he
        have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors he
        have hue_dvd_r : u * e ∣ r := by
          rcases he_dvd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          calc r = u * (r / u) := (Nat.mul_div_cancel' hur).symm
            _ = u * (e * k) := by rw [hk]
            _ = (u * e) * k := (mul_assoc u e k).symm
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 he_pos, le_trans (Nat.le_of_dvd hr1 hue_dvd_r) hrR⟩,
               hsf_r.squarefree_of_dvd hue_dvd_r,
               hcp_r.coprime_dvd_left hue_dvd_r⟩,
             dvd_mul_right u e⟩,
           hue_dvd_r⟩
      · intro e₁ _ e₂ _ h
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_left hu1 h
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_u, hdr⟩
        have hud : u ∣ d := (Finset.mem_filter.mp hd_u).2
        have hd_pos : 1 ≤ d :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd_u).1).1).1
        have hdu_dvd : d / u ∣ r / u := by
          rcases hdr with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have h1 : u * ((d / u) * k) = u * (r / u) := by
            calc u * ((d / u) * k) = (u * (d / u)) * k := (mul_assoc _ _ _).symm
              _ = d * k := by rw [Nat.mul_div_cancel' hud]
              _ = r := hk.symm
              _ = u * (r / u) := (Nat.mul_div_cancel' hur).symm
          exact (Nat.eq_of_mul_eq_mul_left hu1 h1).symm
        refine ⟨d / u, Nat.mem_divisors.mpr ⟨hdu_dvd, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hr1 hur) hu1)⟩,
          Nat.mul_div_cancel' hud⟩
      · intro e he
        dsimp only
        have he_dvd : e ∣ r / u := Nat.dvd_of_mem_divisors he
        have hue_dvd_r : u * e ∣ r := by
          rcases he_dvd with ⟨k, hk⟩
          exact ⟨k, by calc r = u * (r / u) := (Nat.mul_div_cancel' hur).symm
            _ = u * (e * k) := by rw [hk]
            _ = (u * e) * k := (mul_assoc _ _ _).symm⟩
        have hsf_ue : Squarefree (u * e) := hsf_r.squarefree_of_dvd hue_dvd_r
        have hcop_ue : Nat.Coprime u e := (Nat.squarefree_mul_iff.mp hsf_ue).1
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ue]
        push_cast
        ring
    rw [hbij]
    have hru_pos : 1 ≤ r / u := Nat.div_pos (Nat.le_of_dvd hr1 hur) hu1
    rw [sum_divisors_moebius_eq_ite hru_pos]
    by_cases hru1 : r / u = 1
    · have hru_eq : r = u := by
        calc r = u * (r / u) := (Nat.mul_div_cancel' hur).symm
          _ = u * 1 := by rw [hru1]
          _ = u := mul_one u
      rw [if_pos hru1, if_pos hru_eq, hru_eq, mul_one]
    · have hr_ne_u : r ≠ u := fun h => hru1 (by rw [h, Nat.div_self hu1])
      rw [if_neg hru1, if_neg hr_ne_u, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hu_mem : u ∈ S_W.filter (fun r => u ∣ r) :=
    Finset.mem_filter.mpr ⟨hu, dvd_rfl⟩
  rw [Finset.sum_eq_single u]
  · rw [if_pos rfl]
  · intro r _ hr_ne; rw [if_neg hr_ne]
  · intro hnot; exact absurd hu_mem hnot

/-- Polylogarithmic point bound `|shiftedSelberg1DLambda R W d| ≤ (C₁ + ln R)^5` for `1 ≤ R` and
`2 ∣ W`. -/
theorem abs_shiftedSelberg1DLambda_le {R W : ℕ}
    (hR : 1 ≤ R) (h2W : 2 ∣ W) (d : ℕ) :
    |shiftedSelberg1DLambda R W d| ≤
      (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ 5 := by
  let B_log : ℝ := totientAsymptoticConst 1 + Real.log (R : ℝ)
  have hS1_le : sqfreeCoprimeTotientSum 1 (R : ℝ) ≤ B_log := by
    have h := (abs_le.mp (sqfree_coprime_inv_totient_log_approx le_rfl
      (by exact_mod_cast hR : (1 : ℝ) ≤ (R : ℝ)))).2
    simp only [Nat.totient_one, Nat.cast_one, div_self one_ne_zero, one_mul] at h
    dsimp [B_log]; linarith
  have hBlog_nn : 0 ≤ B_log := by
    dsimp [B_log]
    exact add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
      (Real.log_nonneg (by exact_mod_cast hR))
  -- Helper: for every `m ∈ sqfreeCoprimeFinset R W`, `m.totient / totientMinusTwo m ≤ (m / m.totient)^2 ≤ B_log^2`
  have hratio_le_Blog : ∀ m ∈ sqfreeCoprimeFinset R W,
      (m.totient : ℝ) / totientMinusTwo m ≤ B_log ^ 2 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hsf_m, hcp_m⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmR⟩
    have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf_m]
      rw [Nat.cast_prod]
    have htot_prod : (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      have hnat : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul m, Nat.prod_primeFactors_of_squarefree hsf_m,
          Nat.div_self hm1, one_mul]
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
    have hle_div : (m.totient : ℝ) / totientMinusTwo m ≤ ((m : ℝ) / (m.totient : ℝ)) ^ 2 := by
      unfold totientMinusTwo
      rw [hm_prod, htot_prod, div_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_le_prod
        (fun p hp => by
          rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpm, _⟩
          have hp_ne2 : p ≠ 2 := fun h2 => by
            subst h2
            have h21 : 2 ∣ 1 := hcp_m.gcd_eq_one ▸ Nat.dvd_gcd hpm h2W
            have := Nat.le_of_dvd one_pos h21; omega
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp_pr.two_le; exact_mod_cast (by omega : 3 ≤ p)
          exact div_nonneg (by linarith) (by linarith))
        fun p hp => ?_
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpm, _⟩
      have hp_ne2 : p ≠ 2 := fun h2 => by
        subst h2
        have h21 : 2 ∣ 1 := hcp_m.gcd_eq_one ▸ Nat.dvd_gcd hpm h2W
        have := Nat.le_of_dvd one_pos h21; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp_pr.two_le; exact_mod_cast (by omega : 3 ≤ p)
      rw [div_le_div_iff₀ (by linarith) (pow_pos (by linarith) 2)]
      have hdiff : (p : ℝ) ^ 2 * ((p : ℝ) - 2) - ((p : ℝ) - 1) ^ 3 =
          (p : ℝ) * ((p : ℝ) - 3) + 1 := by ring
      nlinarith
    have hm_le_Blog : (m : ℝ) / (m.totient : ℝ) ≤ B_log := by
      rw [sqfree_div_totient_eq_sum_divisors hm1 hsf_m]
      have hsub : m.divisors ⊆
          (Finset.Icc 1 (Nat.floor (R : ℝ))).filter (fun u => Squarefree u ∧ Nat.Coprime u 1) := by
        intro u hu
        rw [Nat.floor_natCast]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu,
            le_trans (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hu)) hmR⟩,
           hsf_m.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu),
           Nat.coprime_one_right u⟩
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
        hS1_le
    exact le_trans hle_div (pow_le_pow_left₀ (by positivity) hm_le_Blog 2)
  unfold shiftedSelberg1DLambda
  by_cases hd : d ∈ sqfreeCoprimeFinset R W
  · rw [if_pos hd]
    have hsum_nn :
        0 ≤ ∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), (1 / totientMinusTwo r) :=
      Finset.sum_nonneg fun r hr =>
        one_div_nonneg.mpr
          (le_trans zero_le_one
            (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W (Finset.mem_filter.mp hr).1))
    rw [abs_mul, abs_mul, abs_of_nonneg hsum_nn,
      abs_of_nonneg (a := (d.totient : ℝ)) (Nat.cast_nonneg d.totient)]
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    -- Bound `(d.totient : ℝ) * ∑_{d ∣ r ∈ S_W} (1 / φ_2(r))` by reindexing `e = r / d ∈ S_W`
    have hinner_le :
        (d.totient : ℝ) *
          (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), (1 / totientMinusTwo r)) ≤
        B_log ^ 5 := by
      rw [Finset.mul_sum]
      have hpt_r : ∀ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
          (d.totient : ℝ) * (1 / totientMinusTwo r) ≤
            B_log ^ 4 * (1 / ((r / d).totient : ℝ)) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hdr⟩
        rcases Finset.mem_filter.mp hrS with ⟨hr_icc, hsf_r, hcp_r⟩
        rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrR⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        let e := r / d
        have hde : d * e = r := Nat.mul_div_cancel' hdr
        have hcop_de : Nat.Coprime d e :=
          (Nat.squarefree_mul_iff.mp (hde.symm ▸ hsf_r)).1
        have he_mem : e ∈ sqfreeCoprimeFinset R W :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd1,
              le_trans (Nat.div_le_self r d) hrR⟩,
             hsf_r.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr),
             hcp_r.coprime_dvd_left (Nat.div_dvd_of_dvd hdr)⟩
        have he_tot_pos : (0 : ℝ) < (e.totient : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd1))
        have hfac :
            (d.totient : ℝ) * (1 / totientMinusTwo r) =
              ((d.totient : ℝ) / totientMinusTwo d) *
                ((e.totient : ℝ) / totientMinusTwo e) *
                (1 / (e.totient : ℝ)) := by
          conv_lhs => rw [← hde, totientMinusTwo_mul_of_coprime hcop_de]
          have hne_e : (e.totient : ℝ) ≠ 0 := ne_of_gt he_tot_pos
          field_simp
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (le_of_lt he_tot_pos))
        have hb4 : B_log ^ 4 = B_log ^ 2 * B_log ^ 2 := by ring
        rw [hb4]
        exact mul_le_mul (hratio_le_Blog d hd) (hratio_le_Blog e he_mem)
          (div_nonneg (Nat.cast_nonneg _)
            (le_trans zero_le_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W he_mem)))
          (sq_nonneg _)
      -- Inject `r ↦ r / d` from `(S_W).filter (d ∣ ·)` into `S₁`
      let S₁ := (Finset.Icc 1 (Nat.floor (R : ℝ))).filter (fun u => Squarefree u ∧ Nat.Coprime u 1)
      have hmaps : ∀ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), r / d ∈ S₁ := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hdr⟩
        rcases Finset.mem_filter.mp hrS with ⟨hr_icc, hsf_r, _⟩
        rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrR⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        dsimp [S₁]
        rw [Nat.floor_natCast]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd1,
            le_trans (Nat.div_le_self r d) hrR⟩,
           hsf_r.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr),
           Nat.coprime_one_right _⟩
      have hinj : ∀ r₁ ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
          ∀ r₂ ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
          r₁ / d = r₂ / d → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2, heq]
      have hsum_e_le :
          (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
            (1 / ((r / d).totient : ℝ))) ≤ B_log := by
        calc (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
                (1 / ((r / d).totient : ℝ)))
            ≤ ∑ e ∈ S₁, (1 / (e.totient : ℝ)) := by
              rw [← Finset.sum_fiberwise_of_maps_to hmaps]
              refine Finset.sum_le_sum fun e _ => ?_
              have hc :
                  (∑ r ∈ ((sqfreeCoprimeFinset R W).filter (fun r => d ∣ r)).filter
                      (fun r => r / d = e), (1 / ((r / d).totient : ℝ))) =
                  ((((sqfreeCoprimeFinset R W).filter (fun r => d ∣ r)).filter
                      (fun r => r / d = e)).card : ℝ) * (1 / (e.totient : ℝ)) := by
                have h1 : ∀ r ∈ ((sqfreeCoprimeFinset R W).filter (fun r => d ∣ r)).filter
                    (fun r => r / d = e), (1 / ((r / d).totient : ℝ)) = 1 / (e.totient : ℝ) :=
                  fun r hr => by rw [(Finset.mem_filter.mp hr).2]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
              rw [hc]
              have hle1 :
                  (((sqfreeCoprimeFinset R W).filter (fun r => d ∣ r)).filter
                    (fun r => r / d = e)).card ≤ 1 :=
                Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ =>
                  hinj r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1
                    ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
              calc (_ : ℝ) * (1 / (e.totient : ℝ))
                  ≤ 1 * (1 / (e.totient : ℝ)) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
                _ = 1 / (e.totient : ℝ) := one_mul _
          _ ≤ B_log := hS1_le
      calc (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
              (d.totient : ℝ) * (1 / totientMinusTwo r))
          ≤ ∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
              (B_log ^ 4 * (1 / ((r / d).totient : ℝ))) := Finset.sum_le_sum hpt_r
        _ = B_log ^ 4 *
              (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r),
                (1 / ((r / d).totient : ℝ))) := (Finset.mul_sum _ _ _).symm
        _ ≤ B_log ^ 4 * B_log := mul_le_mul_of_nonneg_left hsum_e_le (pow_nonneg hBlog_nn 4)
        _ = B_log ^ 5 := by ring
    calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * (d.totient : ℝ) *
            (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), (1 / totientMinusTwo r))
        = |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
            ((d.totient : ℝ) *
              (∑ r ∈ (sqfreeCoprimeFinset R W).filter (fun r => d ∣ r), (1 / totientMinusTwo r))) :=
          mul_assoc _ _ _
      _ ≤ 1 * B_log ^ 5 :=
          mul_le_mul hmu hinner_le
            (mul_nonneg (Nat.cast_nonneg _) hsum_nn) zero_le_one
      _ = B_log ^ 5 := one_mul _
  · rw [if_neg hd, abs_zero]
    exact pow_nonneg hBlog_nn 5

/-- Totient product relation `φ(lcm(a, b)) · φ(gcd(a, b)) = φ(a) · φ(b)` on squarefree positive
integers `a, b ≥ 1`. -/
lemma totient_lcm_mul_totient_gcd_of_squarefree {a b : ℕ}
    (ha1 : 1 ≤ a) (_hb1 : 1 ≤ b) (hsfa : Squarefree a) (hsfb : Squarefree b) :
    Nat.totient (Nat.lcm a b) * Nat.totient (Nat.gcd a b) =
      Nat.totient a * Nat.totient b := by
  let g := Nat.gcd a b
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha1
  let a' := a / g
  let b' := b / g
  have hga : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop_ga' : Nat.Coprime g a' := (Nat.squarefree_mul_iff.mp (hga.symm ▸ hsfa)).1
  have hcop_gb' : Nat.Coprime g b' := (Nat.squarefree_mul_iff.mp (hgb.symm ▸ hsfb)).1
  have hcop_a'b' : Nat.Coprime a' b' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : g * Nat.gcd a' b' = g := by
      calc g * Nat.gcd a' b' = Nat.gcd (g * a') (g * b') := (Nat.gcd_mul_left g a' b').symm
        _ = Nat.gcd a b := by rw [hga, hgb]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
  have hlcm_eq : Nat.lcm a b = a * b' := by
    unfold Nat.lcm
    exact Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)
  have hcop_ab' : Nat.Coprime a b' := by
    rw [← hga]
    exact Nat.Coprime.mul_left hcop_gb' hcop_a'b'
  change Nat.totient (Nat.lcm a b) * Nat.totient g = Nat.totient a * Nat.totient b
  rw [hlcm_eq, Nat.totient_mul hcop_ab', ← hgb, Nat.totient_mul hcop_gb']
  ring

/-- Universal 1D Selberg bilinear identity: for **any** `R, W : ℕ` and profile `lam : ℕ → ℝ`,
`shiftedSelberg1DQuadraticForm R W lam =
  ∑_{u ∈ sqfreeCoprimeFinset R W} totientMinusTwo u * (∑_{d ∈ sqfreeCoprimeFinset R W, u ∣ d} lam d / φ(d))^2`. -/
theorem shiftedSelberg1DQuadraticForm_general_identity (R W : ℕ) (lam : ℕ → ℝ) :
    shiftedSelberg1DQuadraticForm R W lam =
      ∑ u ∈ sqfreeCoprimeFinset R W,
        totientMinusTwo u *
          (∑ d ∈ (sqfreeCoprimeFinset R W).filter (fun d => u ∣ d),
            lam d / (d.totient : ℝ)) ^ 2 := by
  let S_W := sqfreeCoprimeFinset R W
  unfold shiftedSelberg1DQuadraticForm
  have hpair : ∀ d₁ ∈ S_W, ∀ d₂ ∈ S_W,
      lam d₁ * lam d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
        ∑ u ∈ S_W,
          if u ∣ d₁ ∧ u ∣ d₂ then
            totientMinusTwo u * (lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ))
          else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hd₁ with ⟨hd₁_icc, hsf₁, hcp₁⟩
    rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_icc, hsf₂, _⟩
    have h1_1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁_icc).1
    have h1_2 : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂_icc).1
    have h1_R : d₁ ≤ R := (Finset.mem_Icc.mp hd₁_icc).2
    let g := Nat.gcd d₁ d₂
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ h1_1
    have hsf_g : Squarefree g := hsf₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have htot_id :
        ((Nat.totient (Nat.lcm d₁ d₂) : ℝ)) * (g.totient : ℝ) =
          (d₁.totient : ℝ) * (d₂.totient : ℝ) := by
      exact_mod_cast totient_lcm_mul_totient_gcd_of_squarefree h1_1 h1_2 hsf₁ hsf₂
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.lcm_pos h1_1 h1_2
    have hne_lcm : (Nat.totient (Nat.lcm d₁ d₂) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hlcm_pos))
    have hne_1 : (d₁.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr h1_1))
    have hne_2 : (d₂.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr h1_2))
    have hinv_lcm :
        1 / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
          (g.totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ)) := by
      rw [div_eq_div_iff hne_lcm (mul_ne_zero hne_1 hne_2), one_mul]
      linarith [htot_id]
    have hg_div_eq :
        S_W.filter (fun u => u ∣ d₁ ∧ u ∣ d₂) = g.divisors := by
      ext u
      simp only [S_W, sqfreeCoprimeFinset, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd_u1, hd_u2⟩
        exact ⟨Nat.dvd_gcd hd_u1 hd_u2, Nat.ne_of_gt hg1⟩
      · rintro ⟨hug, _⟩
        have hud1 : u ∣ d₁ := dvd_trans hug (Nat.gcd_dvd_left d₁ d₂)
        have hud2 : u ∣ d₂ := dvd_trans hug (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hud1 h1_1, le_trans (Nat.le_of_dvd h1_1 hud1) h1_R⟩,
          hsf₁.squarefree_of_dvd hud1, hcp₁.coprime_dvd_left hud1⟩, hud1, hud2⟩
    calc lam d₁ * lam d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)
        = (lam d₁ * lam d₂) * (1 / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) := by ring
      _ = (lam d₁ * lam d₂) * ((g.totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ))) := by
          rw [hinv_lcm]
      _ = (g.totient : ℝ) * ((lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ))) := by
          field_simp
      _ = (∑ u ∈ g.divisors, totientMinusTwo u) *
            ((lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ))) := by
          rw [sum_divisors_totientMinusTwo hg1 hsf_g]
      _ = ∑ u ∈ S_W.filter (fun u => u ∣ d₁ ∧ u ∣ d₂),
            totientMinusTwo u * (lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ)) := by
          rw [← hg_div_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u ∈ S_W,
            if u ∣ d₁ ∧ u ∣ d₂ then
              totientMinusTwo u * (lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ))
            else 0 := by
          rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂))]
  trans (∑ d₁ ∈ S_W, ∑ u ∈ S_W, ∑ d₂ ∈ S_W,
    if u ∣ d₁ ∧ u ∣ d₂ then
      totientMinusTwo u * (lam d₁ / (d₁.totient : ℝ)) * (lam d₂ / (d₂.totient : ℝ))
    else 0)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases h1 : u ∣ d₁
    · by_cases h2 : u ∣ d₂
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring

/-- **Exact Diagonalization & Totient Lower Bound of `shiftedSelberg1DQuadraticForm`**:
For `2 ∣ W`,
1. `shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) = ∑_{u ∈ S_W(R)} (1 / totientMinusTwo u)`;
2. `sqfreeCoprimeTotientSum W R ≤ shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W)`. -/
theorem shiftedSelberg1DQuadraticForm_diagonalization {R W : ℕ} (h2W : 2 ∣ W) :
    shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) =
      (∑ u ∈ sqfreeCoprimeFinset R W, (1 / totientMinusTwo u)) ∧
    sqfreeCoprimeTotientSum W (R : ℝ) ≤
      shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) := by
  have heq :
      shiftedSelberg1DQuadraticForm R W (shiftedSelberg1DLambda R W) =
        ∑ u ∈ sqfreeCoprimeFinset R W, (1 / totientMinusTwo u) := by
    rw [shiftedSelberg1DQuadraticForm_general_identity]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [shiftedSelberg1DLambda_moebius_inversion hu]
    have hsf_u : Squarefree u := (Finset.mem_filter.mp hu).2.1
    have hmu_sq : ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf_u
    have hne : totientMinusTwo u ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hu))
    rw [div_pow, hmu_sq]
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold sqfreeCoprimeTotientSum sqfreeCoprimeFinset
  rw [Nat.floor_natCast]
  refine Finset.sum_le_sum fun u hu => ?_
  rcases Finset.mem_filter.mp hu with ⟨hu_icc, hsf_u, _⟩
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
  have htot_prod : (u.totient : ℝ) = ∏ p ∈ u.primeFactors, ((p : ℝ) - 1) := by
    have hnat : u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul u, Nat.prod_primeFactors_of_squarefree hsf_u,
        Nat.div_self hu1, one_mul]
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
  have hle_tot : totientMinusTwo u ≤ (u.totient : ℝ) := by
    unfold totientMinusTwo
    rw [htot_prod]
    refine Finset.prod_le_prod
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        linarith)
      (fun p _ => by linarith)
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hu))
    hle_tot

/-- **Exact Diagonalization of the Prime-Divisor Form `shiftedSelberg1DPrimeDivForm`**:
For `2 ∣ W` and any prime `q ∈ sqfreeCoprimeFinset R W`,
`shiftedSelberg1DPrimeDivForm R W q (shiftedSelberg1DLambda R W) =
  (1 / (q - 1)) * ∑_{u ∈ sqfreeCoprimeFinset R (q * W), R < q * u} (1 / totientMinusTwo u)`
(all terms with `q * u ≤ R` cancel identically to zero!). -/
theorem shiftedSelberg1DPrimeDivForm_diagonalization {R W q : ℕ}
    (h2W : 2 ∣ W) (hq_pr : Nat.Prime q) (hq_mem : q ∈ sqfreeCoprimeFinset R W) :
    shiftedSelberg1DPrimeDivForm R W q (shiftedSelberg1DLambda R W) =
      (1 / ((q : ℝ) - 1)) *
        ∑ u ∈ (sqfreeCoprimeFinset R (q * W)).filter (fun u => R < q * u),
          (1 / totientMinusTwo u) := by
  let lam := shiftedSelberg1DLambda R W
  let lam_q : ℕ → ℝ := fun d' => lam d' + lam (q * d')
  let S_W := sqfreeCoprimeFinset R W
  let S_qW := sqfreeCoprimeFinset R (q * W)
  have hq_cpW : Nat.Coprime q W := (Finset.mem_filter.mp hq_mem).2.2
  have h2_qW : 2 ∣ q * W := dvd_mul_of_dvd_right h2W q
  -- Partition `S_W` into `q ∤ d` (`S_qW`) and `q ∣ d` (`q * d'` with `d' ∈ S_qW` and `q * d' ≤ R`)
  have hsum_d : ∀ f : ℕ → ℝ,
      (∀ d : ℕ, d ∉ S_W → f d = 0) →
      (∑ d ∈ S_W, f d) = ∑ d' ∈ S_qW, (f d' + f (q * d')) := by
    intro f hf_out
    rw [← Finset.sum_filter_add_sum_filter_not S_W (fun d => q ∣ d) f, add_comm,
        Finset.sum_add_distrib]
    congr 1
    · have hset : S_W.filter (fun d => ¬ (q ∣ d)) = S_qW := by
        ext d
        simp only [S_W, S_qW, sqfreeCoprimeFinset, Finset.mem_filter,
          Nat.coprime_mul_iff_right, hq_pr.coprime_iff_not_dvd.symm]
        constructor
        · rintro ⟨⟨hicc, hsf, hcpW⟩, hcpq⟩
          exact ⟨hicc, hsf, hcpq.symm, hcpW⟩
        · rintro ⟨hicc, hsf, hcpq, hcpW⟩
          exact ⟨⟨hicc, hsf, hcpW⟩, hcpq.symm⟩
      rw [hset]
    · -- Match `S_W.filter (q ∣ ·)` with `S_qW.filter (fun d' => q * d' ≤ R)` via `d' ↦ q * d'`
      have hsub_q :
          (∑ d' ∈ S_qW, f (q * d')) =
            ∑ d' ∈ S_qW.filter (fun d' => q * d' ≤ R), f (q * d') := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d' hd' hnot => ?_
        have hgt : R < q * d' := by
          by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hd', by omega⟩)
        have hnot_SW : q * d' ∉ S_W := fun hm =>
          absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (by omega)
        exact hf_out (q * d') hnot_SW
      rw [hsub_q]
      symm
      refine Finset.sum_bij (fun d' _ => q * d') ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d' hd'
        dsimp only
        rcases Finset.mem_filter.mp hd' with ⟨hd'_qW, hqd'_le⟩
        rcases Finset.mem_filter.mp hd'_qW with ⟨hd'_icc, hsf_d', hcp_qd'⟩
        rcases Nat.coprime_mul_iff_right.mp hcp_qd' with ⟨hcp_d'q, hcp_d'W⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_pr.pos (Finset.mem_Icc.mp hd'_icc).1, hqd'_le⟩,
             Nat.squarefree_mul_iff.mpr ⟨hcp_d'q.symm, hq_pr.squarefree, hsf_d'⟩,
             Nat.Coprime.mul_left hq_cpW hcp_d'W⟩,
           dvd_mul_right q d'⟩
      · intro d'₁ _ d'₂ _ h
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_left hq_pr.pos h
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hqd⟩
        rcases Finset.mem_filter.mp hdS with ⟨hd_icc, hsf_d, hcp_dW⟩
        rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdR⟩
        let d' := d / q
        have hqd' : q * d' = d := Nat.mul_div_cancel' hqd
        have hcop_qd' : Nat.Coprime q d' := (Nat.squarefree_mul_iff.mp (hqd'.symm ▸ hsf_d)).1
        refine ⟨d', Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hqd) hq_pr.pos,
              le_trans (Nat.div_le_self d q) hdR⟩,
             hsf_d.squarefree_of_dvd (Nat.div_dvd_of_dvd hqd),
             Nat.coprime_mul_iff_right.mpr
               ⟨hcop_qd'.symm, hcp_dW.coprime_dvd_left (Nat.div_dvd_of_dvd hqd)⟩⟩,
           by rw [hqd']; exact hdR⟩,
          hqd'⟩
  have hlam_out : ∀ d : ℕ, d ∉ S_W → lam d = 0 := by
    intro d hd; dsimp [lam]; unfold shiftedSelberg1DLambda; exact if_neg hd
  -- Collapse `shiftedSelberg1DPrimeDivForm R W q lam` to `(1 / (q - 1)) * shiftedSelberg1DQuadraticForm R (q * W) lam_q`
  have hform_eq :
      shiftedSelberg1DPrimeDivForm R W q lam =
        (1 / ((q : ℝ) - 1)) * shiftedSelberg1DQuadraticForm R (q * W) lam_q := by
    unfold shiftedSelberg1DPrimeDivForm shiftedSelberg1DQuadraticForm
    rw [hsum_d _ (fun d₁ hd₁ => by rw [hlam_out d₁ hd₁]; simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d'₁ hd'₁ => ?_
    have hcp1 : Nat.Coprime q d'₁ :=
      (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd'₁).2.2).1.symm
    rw [← Finset.sum_add_distrib,
        hsum_d _ (fun d₂ hd₂ => by rw [hlam_out d₂ hd₂]; simp),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun d'₂ hd'₂ => ?_
    have hcp2 : Nat.Coprime q d'₂ :=
      (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd'₂).2.2).1.symm
    let L := Nat.lcm d'₁ d'₂
    have hcp_qL : Nat.Coprime q L :=
      (hcp1.mul_right hcp2).coprime_dvd_right (Nat.lcm_dvd_mul d'₁ d'₂)
    have hlcm00 : Nat.lcm q (Nat.lcm d'₁ d'₂) = q * L := hcp_qL.lcm_eq_mul
    have hlcm01 : Nat.lcm q (Nat.lcm d'₁ (q * d'₂)) = q * L := by
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (dvd_mul_right q L)
          (Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_left _ _) (dvd_mul_left L q))
            (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right _ _)))
      · rw [← hlcm00]
        exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
          (dvd_trans (Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
            (dvd_trans (dvd_mul_left d'₂ q) (Nat.dvd_lcm_right _ _)))
            (Nat.dvd_lcm_right _ _))
    have hlcm10 : Nat.lcm q (Nat.lcm (q * d'₁) d'₂) = q * L := by
      rw [Nat.lcm_comm (q * d'₁) d'₂]
      have hL_sym : Nat.lcm d'₂ d'₁ = L := Nat.lcm_comm d'₂ d'₁
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (dvd_mul_right q L)
          (Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right d'₁ d'₂) (dvd_mul_left L q))
            (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left d'₁ d'₂)))
      · rw [← hlcm00]
        exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
          (dvd_trans (Nat.lcm_dvd
            (dvd_trans (dvd_mul_left d'₁ q) (Nat.dvd_lcm_right d'₂ (q * d'₁)))
            (Nat.dvd_lcm_left d'₂ (q * d'₁)))
            (Nat.dvd_lcm_right _ _))
    have hlcm11 : Nat.lcm q (Nat.lcm (q * d'₁) (q * d'₂)) = q * L := by
      rw [Nat.lcm_mul_left q d'₁ d'₂]
      exact Nat.lcm_eq_right (dvd_mul_right q L)
    have htot_qL : (Nat.totient (q * L) : ℝ) = ((q : ℝ) - 1) * (Nat.totient L : ℝ) := by
      rw [Nat.totient_mul hcp_qL, Nat.totient_prime hq_pr, Nat.cast_mul,
        Nat.cast_sub hq_pr.one_le, Nat.cast_one]
    change (lam d'₁ * lam d'₂ / (Nat.totient (Nat.lcm q (Nat.lcm d'₁ d'₂)) : ℝ) +
        lam (q * d'₁) * lam d'₂ / (Nat.totient (Nat.lcm q (Nat.lcm (q * d'₁) d'₂)) : ℝ)) +
      (lam d'₁ * lam (q * d'₂) / (Nat.totient (Nat.lcm q (Nat.lcm d'₁ (q * d'₂))) : ℝ) +
        lam (q * d'₁) * lam (q * d'₂) /
          (Nat.totient (Nat.lcm q (Nat.lcm (q * d'₁) (q * d'₂))) : ℝ)) =
      1 / ((q : ℝ) - 1) * (lam_q d'₁ * lam_q d'₂ / (Nat.totient (Nat.lcm d'₁ d'₂) : ℝ))
    rw [hlcm00, hlcm10, hlcm01, hlcm11, htot_qL]
    dsimp [lam_q, L]
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith
    field_simp
  rw [hform_eq, shiftedSelberg1DQuadraticForm_general_identity]
  congr 1
  -- Evaluate `∑_{d' ∈ S_qW, u ∣ d'} lam_q d' / φ(d')` for each `u ∈ S_qW`: `0` if `q * u ≤ R`, `μ(u) / φ_2(u)` if `R < q * u`!
  have hu_eval : ∀ u ∈ S_qW,
      totientMinusTwo u *
        (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam_q d' / (d'.totient : ℝ)) ^ 2 =
      if R < q * u then 1 / totientMinusTwo u else 0 := by
    intro u hu
    have hu_SW : u ∈ S_W := by
      rcases Finset.mem_filter.mp hu with ⟨hicc, hsf, hcp⟩
      exact Finset.mem_filter.mpr ⟨hicc, hsf, (Nat.coprime_mul_iff_right.mp hcp).2⟩
    have hcp_uq : Nat.Coprime u q :=
      (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hu).2.2).1
    have hq_ne2 : q ≠ 2 := fun h2 => by
      subst h2
      have h21 : 2 ∣ 1 := hq_cpW.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2W
      have := Nat.le_of_dvd one_pos h21; omega
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by have := hq_pr.two_le; exact_mod_cast (by omega : 3 ≤ q)
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq2_ne : (q : ℝ) - 2 ≠ 0 := by linarith
    -- Split `shiftedSelberg1DLambda_moebius_inversion hu_SW` into `q ∤ d` and `q ∣ d`
    have hinv_u := shiftedSelberg1DLambda_moebius_inversion hu_SW
    have hsplit_u :
        (∑ d ∈ S_W.filter (fun d => u ∣ d), lam d / (d.totient : ℝ)) =
          (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam d' / (d'.totient : ℝ)) +
          (1 / ((q : ℝ) - 1)) *
            (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam (q * d') / (d'.totient : ℝ)) := by
      have hf_u :
          (∑ d ∈ S_W.filter (fun d => u ∣ d), lam d / (d.totient : ℝ)) =
            ∑ d ∈ S_W, (if u ∣ d then lam d / (d.totient : ℝ) else 0) :=
        Finset.sum_filter _ _
      rw [hf_u, hsum_d _ (fun d hd => by
        by_cases hud : u ∣ d
        · rw [if_pos hud, hlam_out d hd, zero_div]
        · exact if_neg hud)]
      rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have hcp_qd' : Nat.Coprime q d' :=
        (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd').2.2).1.symm
      have hdvd_iff : u ∣ q * d' ↔ u ∣ d' :=
        ⟨fun h => hcp_uq.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h q⟩
      by_cases hud' : u ∣ d'
      · rw [if_pos (hdvd_iff.mpr hud'), if_pos hud', Nat.totient_mul hcp_qd',
          Nat.totient_prime hq_pr, Nat.cast_mul, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
        field_simp
      · rw [if_neg (mt hdvd_iff.mp hud'), if_neg hud', mul_zero]
    rw [hsplit_u] at hinv_u
    have hlam_q_split :
        (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam_q d' / (d'.totient : ℝ)) =
          (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam d' / (d'.totient : ℝ)) +
          (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam (q * d') / (d'.totient : ℝ)) := by
      dsimp [lam_q]
      simp_rw [add_div]
      exact Finset.sum_add_distrib
    by_cases hgt : R < q * u
    · rw [if_pos hgt]
      -- Every `d' ∈ S_qW` with `u ∣ d'` has `R < q * u ≤ q * d'`, so `lam (q * d') = 0`!
      have hzero_q :
          (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam (q * d') / (d'.totient : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun d' hd' => ?_
        rcases Finset.mem_filter.mp hd' with ⟨hd'_qW, hud'⟩
        have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd'_qW).1).1
        have hqu_le : q * u ≤ q * d' := Nat.mul_le_mul_left q (Nat.le_of_dvd hd'1 hud')
        have hnot_SW : q * d' ∉ S_W := fun hm =>
          absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (by omega)
        rw [hlam_out (q * d') hnot_SW, zero_div]
      rw [hzero_q, mul_zero, add_zero] at hinv_u
      rw [hlam_q_split, hzero_q, add_zero, hinv_u]
      have hsf_u : Squarefree u := (Finset.mem_filter.mp hu).2.1
      have hmu_sq : ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf_u
      have hne : totientMinusTwo u ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hu_SW))
      rw [div_pow, hmu_sq]
      field_simp
    · rw [if_neg hgt]
      have hqu_le : q * u ≤ R := by omega
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have hsf_u : Squarefree u := (Finset.mem_filter.mp hu).2.1
      have hcp_uW : Nat.Coprime u W := (Finset.mem_filter.mp hu_SW).2.2
      have hqu_SW : q * u ∈ S_W :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_pr.pos hu1, hqu_le⟩,
           Nat.squarefree_mul_iff.mpr ⟨hcp_uq.symm, hq_pr.squarefree, hsf_u⟩,
           Nat.Coprime.mul_left hq_cpW hcp_uW⟩
      have hinv_qu := shiftedSelberg1DLambda_moebius_inversion hqu_SW
      -- Identify `∑_{d ∈ S_W, q * u ∣ d} lam d / φ(d) = (1 / (q - 1)) * ∑_{d' ∈ S_qW, u ∣ d'} lam (q * d') / φ(d')`
      have hqu_match :
          (∑ d ∈ S_W.filter (fun d => q * u ∣ d), lam d / (d.totient : ℝ)) =
            (1 / ((q : ℝ) - 1)) *
              (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam (q * d') / (d'.totient : ℝ)) := by
        have hf_qu :
            (∑ d ∈ S_W.filter (fun d => q * u ∣ d), lam d / (d.totient : ℝ)) =
              ∑ d ∈ S_W, (if q * u ∣ d then lam d / (d.totient : ℝ) else 0) :=
          Finset.sum_filter _ _
        rw [hf_qu, hsum_d _ (fun d hd => by
          by_cases hqud : q * u ∣ d
          · rw [if_pos hqud, hlam_out d hd, zero_div]
          · exact if_neg hqud)]
        rw [Finset.sum_add_distrib]
        have hfirst0 :
            (∑ d' ∈ S_qW, (if q * u ∣ d' then lam d' / (d'.totient : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun d' hd' => ?_
          have hcp_qd' : Nat.Coprime q d' :=
            (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd').2.2).1.symm
          have hnot_q : ¬ (q * u ∣ d') := by
            intro hdvd
            have hq_dvd_d' : q ∣ d' := dvd_trans (dvd_mul_right q u) hdvd
            have hq1_dvd : q ∣ 1 := hcp_qd'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_dvd_d'
            have := Nat.le_of_dvd one_pos hq1_dvd
            have := hq_pr.two_le; omega
          exact if_neg hnot_q
        rw [hfirst0, zero_add, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' hd' => ?_
        have hcp_qd' : Nat.Coprime q d' :=
          (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd').2.2).1.symm
        have hdvd_iff : q * u ∣ q * d' ↔ u ∣ d' :=
          Nat.mul_dvd_mul_iff_left hq_pr.pos
        by_cases hud' : u ∣ d'
        · rw [if_pos (hdvd_iff.mpr hud'), if_pos hud', Nat.totient_mul hcp_qd',
            Nat.totient_prime hq_pr, Nat.cast_mul, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
          field_simp
        · rw [if_neg (mt hdvd_iff.mp hud'), if_neg hud', mul_zero]
      rw [hqu_match] at hinv_qu
      -- Evaluate `μ(q * u) / φ_2(q * u) = - μ(u) / ((q - 2) * φ_2(u))`
      have hmu_qu :
          ((ArithmeticFunction.moebius (q * u) : ℤ) : ℝ) / totientMinusTwo (q * u) =
            -(((ArithmeticFunction.moebius u : ℤ) : ℝ) /
              (((q : ℝ) - 2) * totientMinusTwo u)) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcp_uq.symm,
          ArithmeticFunction.moebius_apply_prime hq_pr,
          totientMinusTwo_mul_of_coprime hcp_uq.symm]
        have htm_q : totientMinusTwo q = (q : ℝ) - 2 := by
          unfold totientMinusTwo; rw [hq_pr.primeFactors, Finset.prod_singleton]
        rw [htm_q]
        push_cast
        ring
      rw [hmu_qu] at hinv_qu
      have hne_tm : totientMinusTwo u ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hu_SW))
      have hsum_zero :
          (∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam_q d' / (d'.totient : ℝ)) = 0 := by
        rw [hlam_q_split]
        set A := ∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam d' / (d'.totient : ℝ)
        set B := ∑ d' ∈ S_qW.filter (fun d' => u ∣ d'), lam (q * d') / (d'.totient : ℝ)
        set M_u := ((ArithmeticFunction.moebius u : ℤ) : ℝ) / totientMinusTwo u
        have hB : B = -(((q : ℝ) - 1) / ((q : ℝ) - 2)) * M_u := by
          have h1 : (1 / ((q : ℝ) - 1)) * B = -(M_u / ((q : ℝ) - 2)) := by
            dsimp [M_u]
            calc (1 / ((q : ℝ) - 1)) * B
                = -(((ArithmeticFunction.moebius u : ℤ) : ℝ) /
                    (((q : ℝ) - 2) * totientMinusTwo u)) := hinv_qu
              _ = -((((ArithmeticFunction.moebius u : ℤ) : ℝ) / totientMinusTwo u) /
                    ((q : ℝ) - 2)) := by field_simp
          have h2 := congrArg (fun x => ((q : ℝ) - 1) * x) h1
          dsimp only at h2
          have h3 : ((q : ℝ) - 1) * ((1 / ((q : ℝ) - 1)) * B) = B := by field_simp
          rw [h3] at h2
          rw [h2]
          field_simp
        have hA : A = M_u - (1 / ((q : ℝ) - 1)) * B := by linarith [hinv_u]
        rw [hA, hB]
        field_simp
        ring
      rw [hsum_zero, zero_pow (by norm_num), mul_zero]
  rw [Finset.sum_congr rfl hu_eval, ← Finset.sum_filter]

/-- **Exact Reciprocal `totientMinusTwo` Convolution Identity**:
For every odd squarefree positive integer `u ≥ 1` (`Coprime u 2`),
`1 / totientMinusTwo u = ∑_{e ∈ u.divisors} (1 / (φ(e) · totientMinusTwo e)) * (1 / φ(u / e))`. -/
theorem inv_totientMinusTwo_conv_identity {u : ℕ}
    (hu1 : 1 ≤ u) (hsf : Squarefree u) (hodd : Nat.Coprime u 2) :
    1 / totientMinusTwo u =
      ∑ e ∈ u.divisors,
        ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((u / e).totient : ℝ))) := by
  revert hsf hodd
  refine nat_pos_primePow_coprime_induction
    (P := fun n => Squarefree n → Nat.Coprime n 2 →
      1 / totientMinusTwo n =
        ∑ e ∈ n.divisors,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((n / e).totient : ℝ))))
    (fun _ _ => by simp [totientMinusTwo_one]) ?_ ?_ u hu1
  · intro p k hp hk hsf_pk hodd_pk
    have hk1 : k = 1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pk |>.2
    subst hk1
    rw [pow_one] at hodd_pk ⊢
    have hp_ne2 : p ≠ 2 := fun h2 => by
      subst h2
      have h21 : 2 ∣ 1 := hodd_pk.gcd_eq_one ▸ dvd_rfl
      have := Nat.le_of_dvd one_pos h21; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
    have htm_p : totientMinusTwo p = (p : ℝ) - 2 := by
      unfold totientMinusTwo; rw [hp.primeFactors, Finset.prod_singleton]
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
      Nat.totient_one, Nat.totient_prime hp, totientMinusTwo_one, htm_p,
      Nat.cast_one, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
    ring
  · intro a b ha hb hcop iha ihb hsf_ab hodd_ab
    rcases (Nat.squarefree_mul_iff.mp hsf_ab).2 with ⟨hsfa, hsfb⟩
    rcases Nat.coprime_mul_iff_left.mp hodd_ab with ⟨hodda, hoddb⟩
    rw [totientMinusTwo_mul_of_coprime hcop, ← one_div_mul_one_div,
      iha hsfa hodda, ihb hsfb hoddb]
    have hconv := dirichletConv_mul_of_coprime
      (α := fun e => 1 / ((e.totient : ℝ) * totientMinusTwo e))
      (β := fun v => 1 / (v.totient : ℝ))
      (fun e₁ e₂ hc => by
        dsimp only
        rw [Nat.totient_mul hc, totientMinusTwo_mul_of_coprime hc, Nat.cast_mul]
        ring)
      (fun v₁ v₂ hc => by
        dsimp only
        rw [Nat.totient_mul hc, Nat.cast_mul]
        ring)
      ha hb hcop
    exact hconv.symm

/-- Elementary `1 / (k √k)` telescoping sum bound: for every `1 ≤ A ≤ B`,
`∑_{k ∈ Icc (A + 1) B} 1 / (k · √k) ≤ 2 / √A`. -/
lemma sum_inv_mul_sqrt_Icc_le {A B : ℕ} (hA : 1 ≤ A) :
    (∑ k ∈ Finset.Icc (A + 1) B, (1 / ((k : ℝ) * Real.sqrt (k : ℝ)))) ≤
      2 / Real.sqrt (A : ℝ) := by
  by_cases hAB : A + 1 ≤ B
  · have hstep : ∀ j ∈ Finset.range (B - A),
        (1 / (((A + 1 + j : ℕ) : ℝ) * Real.sqrt ((A + 1 + j : ℕ) : ℝ))) ≤
          2 / Real.sqrt ((A + j : ℕ) : ℝ) - 2 / Real.sqrt ((A + 1 + j : ℕ) : ℝ) := by
      intro j _
      let k : ℕ := A + 1 + j
      have hk_sub : A + j = k - 1 := by omega
      change 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 / Real.sqrt ((A + j : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)
      rw [hk_sub]
      have hk2 : 2 ≤ k := by omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_km1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
      have hsq_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hcast_km1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hpoly2 : ((2 * (k : ℝ) + 1) ^ 2) * ((k : ℝ) - 1) ≤ 4 * (k : ℝ) ^ 3 := by
        have hdiff : 4 * (k : ℝ) ^ 3 - ((2 * (k : ℝ) + 1) ^ 2) * ((k : ℝ) - 1) =
            3 * (k : ℝ) + 1 := by ring
        linarith
      have hsqrt_ineq2 :
          (2 * (k : ℝ) + 1) * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
        have hlhs_nn : 0 ≤ (2 * (k : ℝ) + 1) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
        have hrhs_nn : 0 ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by positivity
        rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt (le_of_lt hkm1_pos), hcast_km1, mul_pow,
          Real.sq_sqrt (le_of_lt hk_pos)]
        nlinarith [hpoly2]
      have hdiv2 :
          (2 * (k : ℝ) + 1) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
            2 / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hk_pos hsq_k_pos) hsq_km1_pos]
        linarith [hsqrt_ineq2]
      have hsplit2 :
          (2 * (k : ℝ) + 1) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
            2 / Real.sqrt (k : ℝ) + 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsq_k_pos
        field_simp
      linarith [hdiv2, hsplit2]
    have hbij :
        (∑ k ∈ Finset.Icc (A + 1) B, (1 / ((k : ℝ) * Real.sqrt (k : ℝ)))) =
          ∑ j ∈ Finset.range (B - A),
            (1 / (((A + 1 + j : ℕ) : ℝ) * Real.sqrt ((A + 1 + j : ℕ) : ℝ))) := by
      symm
      refine Finset.sum_bij (fun j _ => A + 1 + j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; dsimp only
        have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; dsimp only at h; omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact ⟨k - (A + 1), Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    rw [hbij]
    calc (∑ j ∈ Finset.range (B - A),
            (1 / (((A + 1 + j : ℕ) : ℝ) * Real.sqrt ((A + 1 + j : ℕ) : ℝ))))
        ≤ ∑ j ∈ Finset.range (B - A),
            (2 / Real.sqrt ((A + j : ℕ) : ℝ) - 2 / Real.sqrt ((A + 1 + j : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 / Real.sqrt (A : ℝ) - 2 / Real.sqrt ((A + (B - A) : ℕ) : ℝ) := by
          have htele := Finset.sum_range_sub'
            (fun j : ℕ => 2 / Real.sqrt ((A + j : ℕ) : ℝ)) (B - A)
          have hcongr :
              (∑ j ∈ Finset.range (B - A),
                (2 / Real.sqrt ((A + j : ℕ) : ℝ) - 2 / Real.sqrt ((A + 1 + j : ℕ) : ℝ))) =
              ∑ j ∈ Finset.range (B - A),
                (2 / Real.sqrt ((A + j : ℕ) : ℝ) - 2 / Real.sqrt ((A + (j + 1) : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun j _ => by
              have h1 : A + 1 + j = A + (j + 1) := by omega
              rw [h1]
          rw [hcongr, htele, Nat.add_zero]
      _ ≤ 2 / Real.sqrt (A : ℝ) := by
          have : 0 ≤ 2 / Real.sqrt ((A + (B - A) : ℕ) : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc (A + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- **Asymptotic Strip Upper Bound on `∑_{u ∈ S_{qW}(R), R < q * u} (1 / totientMinusTwo u)`**:
Whenever `5 ≤ w`, `W = ∏_{p ≤ w, Prime p} p`, `1 ≤ R`, and `1 ≤ q ≤ R`,
`∑_{u ∈ sqfreeCoprimeFinset R (q * W), R < q * u} (1 / totientMinusTwo u) ≤
  (1 + 2 / √w) * ((φ(W) / W) * ln q + 2 * totientAsymptoticConst W) +
    2 * (totientAsymptoticConst 1 + ln R) / √(R / q)`. -/
theorem sum_inv_totientMinusTwo_strip_le {w R W q : ℕ}
    (hw : 5 ≤ w) (hR : 1 ≤ R) (hq1 : 1 ≤ q) (hq_le_R : q ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) :
    (∑ u ∈ (sqfreeCoprimeFinset R (q * W)).filter (fun u => R < q * u),
      (1 / totientMinusTwo u)) ≤
    (1 + 2 / Real.sqrt (w : ℝ)) *
      (((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) + 2 * totientAsymptoticConst W) +
    2 * (totientAsymptoticConst 1 + Real.log (R : ℝ)) / Real.sqrt ((R / q : ℕ) : ℝ) := by
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  let S_W := sqfreeCoprimeFinset R W
  let Strip := (sqfreeCoprimeFinset R W).filter (fun u => R < q * u)
  have hsub_strip :
      (sqfreeCoprimeFinset R (q * W)).filter (fun u => R < q * u) ⊆ Strip := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_qW, hgt⟩
    rcases Finset.mem_filter.mp hu_qW with ⟨hicc, hsf, hcp⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hicc, hsf, (Nat.coprime_mul_iff_right.mp hcp).2⟩, hgt⟩
  -- Pointwise `(e.totient * totientMinusTwo e)^2 ≥ e^3`, so `1 / (φ(e) φ_2(e)) ≤ 1 / (e √e)` on `S_W`!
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
        have hp_mem : p ∈ (Finset.Icc 2 w).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp⟩
        have hpW : p ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) hp_mem
        have hp1_dvd : p ∣ 1 := hcp_e.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd e) hpW
        have := Nat.le_of_dvd one_pos hp1_dvd
        have := hp.two_le; omega
      omega
    have he_prod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf_e]
      rw [Nat.cast_prod]
    have htot_prod : (e.totient : ℝ) = ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
      have hnat : e.totient = ∏ p ∈ e.primeFactors, (p - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul e, Nat.prod_primeFactors_of_squarefree hsf_e,
          Nat.div_self he1, one_mul]
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
    have hsq_ge : (e : ℝ) ^ 3 ≤ ((e.totient : ℝ) * totientMinusTwo e) ^ 2 := by
      unfold totientMinusTwo
      rw [he_prod, htot_prod, ← Finset.prod_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod
        (fun p hp => pow_nonneg (Nat.cast_nonneg p) 3)
        fun p hp => ?_
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpe, _⟩
      have hp_gt_w : w < p := by
        by_contra hle
        have hp_mem : p ∈ (Finset.Icc 2 w).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, by omega⟩, hp_pr⟩
        have hpW : p ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun x => x) hp_mem
        have hp1_dvd : p ∣ 1 := hcp_e.gcd_eq_one ▸ Nat.dvd_gcd hpe hpW
        have := Nat.le_of_dvd one_pos hp1_dvd
        have := hp_pr.two_le; omega
      have hp6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ p)
      have hdiff : (((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 2) ^ 2) - (p : ℝ) ^ 3 =
          (p : ℝ) ^ 2 * ((p : ℝ) - 6) * ((p : ℝ) - 1) +
            (p : ℝ) * (7 * (p : ℝ) - 12) + 4 := by ring
      have h1_nn : 0 ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 6) * ((p : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
      nlinarith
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
  let VSet : ℕ → Finset ℕ := fun e =>
    S_W.filter (fun (v : ℕ) => (R : ℝ) / ((q * e : ℕ) : ℝ) < (v : ℝ) ∧ (v : ℝ) ≤ (R : ℝ) / (e : ℝ))
  -- Expand `∑_{u ∈ Strip} 1 / totientMinusTwo u` by `inv_totientMinusTwo_conv_identity` and group by `e ∈ S_W`
  have hexp_strip :
      (∑ u ∈ Strip, (1 / totientMinusTwo u)) ≤
        ∑ e ∈ S_W,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) *
            ∑ v ∈ VSet e, (1 / (v.totient : ℝ))) := by
    have hpt_u : ∀ u ∈ Strip,
        1 / totientMinusTwo u =
          ∑ e ∈ u.divisors,
            ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((u / e).totient : ℝ))) := by
      intro u hu
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨hu_icc, hsf_u, hcp_u⟩
      have hodd_u : Nat.Coprime u 2 := hcp_u.coprime_dvd_right h2W
      exact inv_totientMinusTwo_conv_identity (Finset.mem_Icc.mp hu_icc).1 hsf_u hodd_u
    rw [Finset.sum_congr rfl hpt_u]
    let Sig := Strip.sigma (fun u => u.divisors)
    let φ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    let Target := S_W.sigma VSet
    let toSig : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1, p.2⟩
    have hmaps : ∀ x ∈ Sig, toSig (φ_pair x) ∈ Target := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hu_st, he_div⟩
      rcases Finset.mem_filter.mp hu_st with ⟨huS, hqu_gt⟩
      rcases Finset.mem_filter.mp huS with ⟨hu_icc, hsf_u, hcp_u⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huR⟩
      have he_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors he_div
      have he1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors he_div
      have hev : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' he_dvd
      have he_SW : x.2 ∈ S_W :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨he1, le_trans (Nat.le_of_dvd hu1 he_dvd) huR⟩,
           hsf_u.squarefree_of_dvd he_dvd, hcp_u.coprime_dvd_left he_dvd⟩
      have hv_SW : x.1 / x.2 ∈ S_W :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 he_dvd) he1,
            le_trans (Nat.div_le_self _ _) huR⟩,
           hsf_u.squarefree_of_dvd (Nat.div_dvd_of_dvd he_dvd),
           hcp_u.coprime_dvd_left (Nat.div_dvd_of_dvd he_dvd)⟩
      have hv_lo : (R : ℝ) / ((q * x.2 : ℕ) : ℝ) < ((x.1 / x.2 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hq1 he1))]
        have hnat : R < (x.1 / x.2) * (q * x.2) := by
          calc R < q * x.1 := hqu_gt
            _ = q * (x.2 * (x.1 / x.2)) := by rw [hev]
            _ = (x.1 / x.2) * (q * x.2) := by ring
        exact_mod_cast hnat
      have hv_hi : ((x.1 / x.2 : ℕ) : ℝ) ≤ (R : ℝ) / (x.2 : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr he1)]
        have hnat : (x.1 / x.2) * x.2 ≤ R := by rw [mul_comm, hev]; exact huR
        exact_mod_cast hnat
      dsimp [toSig, φ_pair, Target, VSet]
      exact Finset.mem_sigma.mpr ⟨he_SW, Finset.mem_filter.mpr ⟨hv_SW, hv_lo, hv_hi⟩⟩
    have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, toSig (φ_pair x₁) = toSig (φ_pair x₂) → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp [toSig, φ_pair] at heq
      have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
      have h2 : x₁.1 / x₁.2 = x₂.1 / x₂.2 := by
        cases x₁; cases x₂; dsimp at heq h1 ⊢
        subst h1
        exact eq_of_heq (Sigma.mk.inj heq).2
      have hd1 : x₁.2 ∣ x₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
      have hd2 : x₂.2 ∣ x₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
      have h0 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
      cases x₁; cases x₂; dsimp at h0 h1; subst h0; subst h1; rfl
    have hsig_eq :
        (∑ u ∈ Strip, ∑ e ∈ u.divisors,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * (1 / ((u / e).totient : ℝ)))) =
        ∑ x ∈ Sig,
          ((1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ))) :=
      (Finset.sum_sigma Strip (fun u => u.divisors)
        (fun x : Σ _ : ℕ, ℕ =>
          (1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ)))).symm
    have htar_eq :
        (∑ e ∈ S_W,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) *
            ∑ v ∈ VSet e, (1 / (v.totient : ℝ)))) =
        ∑ y ∈ Target,
          ((1 / ((y.1.totient : ℝ) * totientMinusTwo y.1)) * (1 / (y.2.totient : ℝ))) := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_sigma S_W VSet
        (fun y : Σ _ : ℕ, ℕ =>
          (1 / ((y.1.totient : ℝ) * totientMinusTwo y.1)) * (1 / (y.2.totient : ℝ)))).symm
    rw [hsig_eq, htar_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy1_SW : y.1 ∈ S_W := (Finset.mem_sigma.mp hy).1
    have htm_pos : 0 < totientMinusTwo y.1 :=
      lt_of_lt_of_le zero_lt_one (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W hy1_SW)
    have hval_nn : 0 ≤ (1 / ((y.1.totient : ℝ) * totientMinusTwo y.1)) * (1 / (y.2.totient : ℝ)) :=
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (le_of_lt htm_pos)))
        (one_div_nonneg.mpr (Nat.cast_nonneg _))
    have hc :
        (∑ x ∈ Sig.filter (fun x => toSig (φ_pair x) = y),
          ((1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ)))) =
        ((Sig.filter (fun x => toSig (φ_pair x) = y)).card : ℝ) *
          ((1 / ((y.1.totient : ℝ) * totientMinusTwo y.1)) * (1 / (y.2.totient : ℝ))) := by
      have h1 : ∀ x ∈ Sig.filter (fun x => toSig (φ_pair x) = y),
          ((1 / ((x.2.totient : ℝ) * totientMinusTwo x.2)) * (1 / ((x.1 / x.2).totient : ℝ))) =
            ((1 / ((y.1.totient : ℝ) * totientMinusTwo y.1)) * (1 / (y.2.totient : ℝ))) := by
        intro x hx
        have heq := (Finset.mem_filter.mp hx).2
        have hfst : x.2 = y.1 := congrArg Sigma.fst heq
        have hsnd : x.1 / x.2 = y.2 := by
          cases x; cases y; dsimp [toSig, φ_pair] at heq hfst ⊢
          subst hfst; exact eq_of_heq (Sigma.mk.inj heq).2
        rw [hsnd, hfst]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hc]
    have hle1 : (Sig.filter (fun x => toSig (φ_pair x) = y)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
        hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
    calc (_ : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hval_nn
      _ = _ := one_mul _
  -- Split `e ∈ S_W` at `B := R / q`: `e ≤ B` (where `R / (q * e) ≥ 1`) vs `B < e ≤ R`
  let B := R / q
  have hB1 : 1 ≤ B := Nat.div_pos hq_le_R hq1
  let L_q : ℝ := ((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) + 2 * totientAsymptoticConst W
  have hLq_nn : 0 ≤ L_q :=
    add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq1)))
      (mul_nonneg (by norm_num) (le_of_lt (totientAsymptoticConst_pos hW_pos)))
  let B_log1 : ℝ := totientAsymptoticConst 1 + Real.log (R : ℝ)
  have hBlog1_nn : 0 ≤ B_log1 :=
    add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
      (Real.log_nonneg (by exact_mod_cast hR))
  -- Inner `v`-sum bound for `e ≤ B`: `≤ L_q`
  have hv_le_B : ∀ e ∈ S_W.filter (fun e => e ≤ B),
      (∑ v ∈ VSet e, (1 / (v.totient : ℝ))) ≤ L_q := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heS, heB⟩
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp heS).1).1
    let Y₂ : ℝ := (R : ℝ) / (e : ℝ)
    let Y₁ : ℝ := (R : ℝ) / ((q * e : ℕ) : ℝ)
    have hqe_le_R : q * e ≤ R :=
      le_trans (Nat.mul_le_mul_left q heB) (Nat.mul_div_le R q)
    have hY₁_ge1 : 1 ≤ Y₁ :=
      (one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hq1 he1))).mpr (by exact_mod_cast hqe_le_R)
    have hY₂_ge1 : 1 ≤ Y₂ :=
      (one_le_div (Nat.cast_pos.mpr he1)).mpr
        (by exact_mod_cast le_trans (Nat.le_mul_of_pos_left e hq1) hqe_le_R)
    -- Express the filtered `v`-sum as `sqfreeCoprimeTotientSum W Y₂ - sqfreeCoprimeTotientSum W Y₁`
    let F₂ := (Finset.Icc 1 (Nat.floor Y₂)).filter (fun v => Squarefree v ∧ Nat.Coprime v W)
    let F₁ := (Finset.Icc 1 (Nat.floor Y₁)).filter (fun v => Squarefree v ∧ Nat.Coprime v W)
    have hY₁_le_Y₂ : Y₁ ≤ Y₂ := by
      dsimp [Y₁, Y₂]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg R) (Nat.cast_pos.mpr he1)
        (by exact_mod_cast Nat.le_mul_of_pos_left e hq1)
    have hF₁_sub : F₁ ⊆ F₂ := fun v hv =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1,
          le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2 (Nat.floor_mono hY₁_le_Y₂)⟩,
         (Finset.mem_filter.mp hv).2⟩
    have hset_eq : VSet e = F₂ \ F₁ := by
      ext v
      simp only [VSet, Y₁, Y₂, S_W, F₂, F₁, sqfreeCoprimeFinset, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hv1, _⟩, hsf, hcp⟩, hlo, hhi⟩
        refine ⟨⟨⟨hv1, (Nat.le_floor_iff (by linarith)).mpr hhi⟩, hsf, hcp⟩, ?_⟩
        rintro ⟨⟨_, hv_fl₁⟩, _⟩
        linarith [le_trans (by exact_mod_cast hv_fl₁ : (v : ℝ) ≤ _) (Nat.floor_le (by linarith))]
      · rintro ⟨⟨⟨hv1, hv_fl₂⟩, hsf, hcp⟩, hnot₁⟩
        have hhi : (v : ℝ) ≤ (R : ℝ) / (e : ℝ) :=
          le_trans (by exact_mod_cast hv_fl₂) (Nat.floor_le (by linarith))
        have hv_le_R : v ≤ R := by
          have hY₂_le_R : (R : ℝ) / (e : ℝ) ≤ (R : ℝ) :=
            div_le_self (Nat.cast_nonneg R) (by exact_mod_cast he1)
          exact Nat.cast_le (α := ℝ).mp (le_trans hhi hY₂_le_R)
        have hlo : (R : ℝ) / ((q * e : ℕ) : ℝ) < (v : ℝ) := by
          by_contra hle₁
          push_neg at hle₁
          exact hnot₁ ⟨⟨hv1, (Nat.le_floor_iff (by linarith)).mpr hle₁⟩, hsf, hcp⟩
        exact ⟨⟨⟨hv1, hv_le_R⟩, hsf, hcp⟩, hlo, hhi⟩
    have hdiff_tot :
        (∑ v ∈ VSet e, (1 / (v.totient : ℝ))) =
          sqfreeCoprimeTotientSum W Y₂ - sqfreeCoprimeTotientSum W Y₁ := by
      rw [hset_eq]
      unfold sqfreeCoprimeTotientSum
      exact Finset.sum_sdiff_eq_sub hF₁_sub
    rw [hdiff_tot]
    have hb₂ := (abs_le.mp (sqfree_coprime_inv_totient_log_approx hW_pos hY₂_ge1)).2
    have hb₁ := (abs_le.mp (sqfree_coprime_inv_totient_log_approx hW_pos hY₁_ge1)).1
    have hlog_diff : Real.log Y₂ - Real.log Y₁ = Real.log (q : ℝ) := by
      have hdiv_Y : Y₂ / Y₁ = (q : ℝ) := by
        dsimp [Y₂, Y₁]
        push_cast
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [← Real.log_div (by linarith) (by linarith), hdiv_Y]
    have hlog_mul :
        ((W.totient : ℝ) / (W : ℝ)) * Real.log Y₂ -
          ((W.totient : ℝ) / (W : ℝ)) * Real.log Y₁ =
        ((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) := by
      rw [← mul_sub, hlog_diff]
    dsimp [L_q]
    linarith
  -- Inner `v`-sum bound for `e > B`: `≤ B_log1`
  have hv_gt_B : ∀ e ∈ S_W.filter (fun e => ¬ (e ≤ B)),
      (∑ v ∈ VSet e, (1 / (v.totient : ℝ))) ≤ B_log1 := by
    intro e _
    have hS1_le : sqfreeCoprimeTotientSum 1 (R : ℝ) ≤ B_log1 := by
      have h := (abs_le.mp (sqfree_coprime_inv_totient_log_approx le_rfl
        (by exact_mod_cast hR : (1 : ℝ) ≤ (R : ℝ)))).2
      simp only [Nat.totient_one, Nat.cast_one, div_self one_ne_zero, one_mul] at h
      dsimp [B_log1]; linarith
    have hsub :
        VSet e ⊆
        (Finset.Icc 1 (Nat.floor (R : ℝ))).filter (fun v => Squarefree v ∧ Nat.Coprime v 1) := by
      intro v hv
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨hicc, hsf, _⟩
      rw [Nat.floor_natCast]
      exact Finset.mem_filter.mpr ⟨hicc, hsf, Nat.coprime_one_right v⟩
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
      hS1_le
  -- Bound the two `e`-sums via `he_decay` + `sum_inv_mul_sqrt_Icc_le`
  have he_sum_le_B :
      (∑ e ∈ S_W.filter (fun e => e ≤ B), (1 / ((e.totient : ℝ) * totientMinusTwo e))) ≤
        1 + 2 / Real.sqrt (w : ℝ) := by
    have h1_mem : (1 : ℕ) ∈ S_W.filter (fun e => e ≤ B) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one,
          Nat.coprime_one_left W⟩, hB1⟩
    rw [← Finset.add_sum_erase (S_W.filter (fun e => e ≤ B)) _ h1_mem]
    have h1_val : (1 : ℝ) / (((1 : ℕ).totient : ℝ) * totientMinusTwo 1) = 1 := by
      simp [totientMinusTwo_one]
    rw [h1_val]
    have hsub_w :
        (S_W.filter (fun e => e ≤ B)).erase 1 ⊆ Finset.Icc (w + 1) B := by
      intro e he
      rcases Finset.mem_erase.mp he with ⟨hne1, he_f⟩
      rcases Finset.mem_filter.mp he_f with ⟨heS, heB⟩
      exact Finset.mem_Icc.mpr ⟨(he_decay e heS).2 hne1, heB⟩
    have hrest :
        (∑ e ∈ (S_W.filter (fun e => e ≤ B)).erase 1,
          (1 / ((e.totient : ℝ) * totientMinusTwo e))) ≤
        2 / Real.sqrt (w : ℝ) := by
      calc (∑ e ∈ (S_W.filter (fun e => e ≤ B)).erase 1,
              (1 / ((e.totient : ℝ) * totientMinusTwo e)))
          ≤ ∑ e ∈ (S_W.filter (fun e => e ≤ B)).erase 1,
              (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
            Finset.sum_le_sum fun e he =>
              (he_decay e (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1).1
        _ ≤ ∑ e ∈ Finset.Icc (w + 1) B, (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_w (fun _ _ _ => by positivity)
        _ ≤ 2 / Real.sqrt (w : ℝ) := sum_inv_mul_sqrt_Icc_le (by omega)
    linarith
  have he_sum_gt_B :
      (∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)), (1 / ((e.totient : ℝ) * totientMinusTwo e))) ≤
        2 / Real.sqrt (B : ℝ) := by
    have hsub_B : S_W.filter (fun e => ¬ (e ≤ B)) ⊆ Finset.Icc (B + 1) R := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hnotB⟩
      have heR : e ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp heS).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, heR⟩
    calc (∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)),
            (1 / ((e.totient : ℝ) * totientMinusTwo e)))
        ≤ ∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)), (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
          Finset.sum_le_sum fun e he => (he_decay e (Finset.mem_filter.mp he).1).1
      _ ≤ ∑ e ∈ Finset.Icc (B + 1) R, (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_B (fun _ _ _ => by positivity)
      _ ≤ 2 / Real.sqrt (B : ℝ) := sum_inv_mul_sqrt_Icc_le hB1
  -- Combine everything
  calc (∑ u ∈ (sqfreeCoprimeFinset R (q * W)).filter (fun u => R < q * u),
          (1 / totientMinusTwo u))
      ≤ ∑ u ∈ Strip, (1 / totientMinusTwo u) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_strip (fun u hu _ =>
          one_div_nonneg.mpr (le_trans zero_le_one
            (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W (Finset.mem_filter.mp hu).1)))
    _ ≤ ∑ e ∈ S_W,
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) *
            ∑ v ∈ VSet e, (1 / (v.totient : ℝ))) := hexp_strip
    _ = (∑ e ∈ S_W.filter (fun e => e ≤ B),
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) *
            ∑ v ∈ VSet e, (1 / (v.totient : ℝ)))) +
        (∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)),
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) *
            ∑ v ∈ VSet e, (1 / (v.totient : ℝ)))) :=
        (Finset.sum_filter_add_sum_filter_not S_W (fun e => e ≤ B) _).symm
    _ ≤ (∑ e ∈ S_W.filter (fun e => e ≤ B),
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * L_q)) +
        (∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)),
          ((1 / ((e.totient : ℝ) * totientMinusTwo e)) * B_log1)) := by
        refine add_le_add (Finset.sum_le_sum fun e he => ?_) (Finset.sum_le_sum fun e he => ?_)
        · exact mul_le_mul_of_nonneg_left (hv_le_B e he)
            (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
              (le_trans zero_le_one
                (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W (Finset.mem_filter.mp he).1))))
        · exact mul_le_mul_of_nonneg_left (hv_gt_B e he)
            (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
              (le_trans zero_le_one
                (one_le_totientMinusTwo_of_mem_sqfreeCoprime h2W (Finset.mem_filter.mp he).1))))
    _ = (∑ e ∈ S_W.filter (fun e => e ≤ B),
          (1 / ((e.totient : ℝ) * totientMinusTwo e))) * L_q +
        (∑ e ∈ S_W.filter (fun e => ¬ (e ≤ B)),
          (1 / ((e.totient : ℝ) * totientMinusTwo e))) * B_log1 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (1 + 2 / Real.sqrt (w : ℝ)) * L_q + (2 / Real.sqrt (B : ℝ)) * B_log1 :=
        add_le_add (mul_le_mul_of_nonneg_right he_sum_le_B hLq_nn)
          (mul_le_mul_of_nonneg_right he_sum_gt_B hBlog1_nn)
    _ = (1 + 2 / Real.sqrt (w : ℝ)) * L_q + 2 * B_log1 / Real.sqrt (B : ℝ) := by ring

/-!
## 2. `(p, P_r)` Prime + Almost-Prime Twins (`(p, P_6)` under `BombieriVinogradovTheorem`, `(p, P_3)` under `ElliottHalberstamConjecture`) & Two-Curve Shtuka Graph Dichotomy
-/

/-- Elementary Chebyshev–factorial Mertens upper bound: for every `z ≥ 1`,
`∑_{2 ≤ q ≤ z, Prime q} ln q / q ≤ ln z + ln 4`. -/
theorem sum_prime_log_div_le {z : ℕ} (hz : 1 ≤ z) :
    (∑ q ∈ (Finset.Icc 2 z).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)) ≤
      Real.log (z : ℝ) + Real.log 4 := by
  have hprod_fact : ∀ m : ℕ, (∏ k ∈ Finset.Icc 1 m, k) = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]
  have hfact_le : ∀ m : ℕ, m.factorial ≤ m ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 1)
        (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ m) m))
  have hpow_dvd_fact : ∀ {q : ℕ}, 1 ≤ q → q ^ (z / q) ∣ z.factorial := by
    intro q hq1
    let Img := (Finset.Icc 1 (z / q)).image (fun j => q * j)
    have hsub : Img ⊆ Finset.Icc 1 z := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_hi⟩
      exact Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hq1 hj1, le_trans (Nat.mul_le_mul_left q hj_hi) (Nat.mul_div_le z q)⟩
    have hdvd_sub : (∏ x ∈ Img, x) ∣ z.factorial := by
      rw [← hprod_fact z]
      exact Finset.prod_dvd_prod_of_subset Img (Finset.Icc 1 z) (fun x => x) hsub
    have hprod_img : (∏ x ∈ Img, x) = q ^ (z / q) * (z / q).factorial := by
      dsimp [Img]
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_left hq1 h),
        Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        hprod_fact (z / q)]
    exact dvd_trans ⟨(z / q).factorial, hprod_img⟩ hdvd_sub
  let P_z := (Finset.Icc 2 z).filter Nat.Prime
  have hprod_P_dvd : (∏ q ∈ P_z, q ^ (z / q)) ∣ z.factorial := by
    have hrec : ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) →
        (∏ q ∈ S, q ^ (z / q)) ∣ z.factorial := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S' hp_not ih =>
        intro hS
        have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S')
        have hS' : ∀ q ∈ S', Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (p ^ (z / p)) (∏ q ∈ S', q ^ (z / q)) :=
          Nat.Coprime.prod_right fun q hq =>
            (hp.coprime_iff_not_dvd.mpr fun hdvd =>
              hp_not (((hS' q hq).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one ▸ hq)).pow _ _
        rw [Finset.prod_insert hp_not]
        exact hcop.mul_dvd_of_dvd_of_dvd (hpow_dvd_fact hp.one_le) (ih hS')
    exact hrec P_z fun _ hq => (Finset.mem_filter.mp hq).2
  have hprod_le_zz : (∏ q ∈ P_z, q ^ (z / q)) ≤ z ^ z :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos z) hprod_P_dvd) (hfact_le z)
  have hprod_pos : (0 : ℝ) < ((∏ q ∈ P_z, q ^ (z / q) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos _)
  have hlog_ineq :
      Real.log ((∏ q ∈ P_z, q ^ (z / q) : ℕ) : ℝ) ≤ Real.log ((z ^ z : ℕ) : ℝ) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hprod_le_zz)
  have hlog_lhs :
      Real.log ((∏ q ∈ P_z, q ^ (z / q) : ℕ) : ℝ) =
        ∑ q ∈ P_z, ((z / q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [Nat.cast_prod,
      Real.log_prod (fun q hq => ne_of_gt (by
        exact_mod_cast pow_pos (Finset.mem_filter.mp hq).2.pos (z / q)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hlog_rhs : Real.log ((z ^ z : ℕ) : ℝ) = (z : ℝ) * Real.log (z : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hfloor_step :
      (z : ℝ) * (∑ q ∈ P_z, Real.log (q : ℝ) / (q : ℝ)) - (∑ q ∈ P_z, Real.log (q : ℝ)) ≤
        ∑ q ∈ P_z, ((z / q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
    have hdiv_lt : z < q * (z / q + 1) := by
      have h1 := Nat.div_add_mod z q
      have h2 := Nat.mod_lt z hq_pr.pos
      nlinarith
    have hdiv_r : (z : ℝ) / (q : ℝ) - 1 ≤ ((z / q : ℕ) : ℝ) := by
      have hcast : (z : ℝ) ≤ (q : ℝ) * (((z / q : ℕ) : ℝ) + 1) := by
        exact_mod_cast le_of_lt hdiv_lt
      have hdiv := (div_le_iff₀ hq_pos).mpr (by linarith : (z : ℝ) ≤ (((z / q : ℕ) : ℝ) + 1) * (q : ℝ))
      linarith
    calc (z : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) - Real.log (q : ℝ)
        = ((z : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) := by ring
      _ ≤ ((z / q : ℕ) : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_r hlogq_nn
  have htheta_eq : (∑ q ∈ P_z, Real.log (q : ℝ)) = Chebyshev.theta (z : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    congr 1
    ext q
    simp only [P_z, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hq2, hqz⟩, hpr⟩
      exact ⟨⟨by omega, hqz⟩, hpr⟩
    · rintro ⟨⟨_, hqz⟩, hpr⟩
      exact ⟨⟨hpr.two_le, hqz⟩, hpr⟩
  have htheta_le : (∑ q ∈ P_z, Real.log (q : ℝ)) ≤ Real.log 4 * (z : ℝ) := by
    rw [htheta_eq]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg z)
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have hmul_z :
      (z : ℝ) * (∑ q ∈ P_z, Real.log (q : ℝ) / (q : ℝ)) ≤
        (z : ℝ) * (Real.log (z : ℝ) + Real.log 4) := by
    linarith [hlog_ineq, hfloor_step, htheta_le]
  exact le_of_mul_le_mul_left hmul_z hz_pos

/-- Shifted-denominator Chebyshev–Mertens bound on `(w, z]`: for `1 ≤ w` and `1 ≤ z`,
`∑_{w < q ≤ z, Prime q} ln q / (q - 1) ≤ (1 + 1 / w) * (ln z + ln 4)`. -/
theorem sum_prime_log_div_pred_Ioc_le {w z : ℕ} (hw : 1 ≤ w) (hz : 1 ≤ z) :
    (∑ q ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1)) ≤
      (1 + 1 / (w : ℝ)) * (Real.log (z : ℝ) + Real.log 4) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hpt : ∀ q ∈ (Finset.Ioc w z).filter Nat.Prime,
      Real.log (q : ℝ) / ((q : ℝ) - 1) ≤
        (1 + 1 / (w : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    have hqw : w + 1 ≤ q := (Finset.mem_Ioc.mp hq_ioc).1
    have hqw_r : (w : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqw
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
    have hinv : 1 / ((q : ℝ) - 1) ≤ (((w : ℝ) + 1) / (w : ℝ)) * (1 / (q : ℝ)) := by
      rw [mul_one_div, div_div, div_le_div_iff₀ hq1_pos (mul_pos hw_pos hq_pos)]
      nlinarith
    have hw_eq : 1 + 1 / (w : ℝ) = ((w : ℝ) + 1) / (w : ℝ) := by
      have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
      field_simp
    calc Real.log (q : ℝ) / ((q : ℝ) - 1)
        = (1 / ((q : ℝ) - 1)) * Real.log (q : ℝ) := by ring
      _ ≤ ((((w : ℝ) + 1) / (w : ℝ)) * (1 / (q : ℝ))) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hinv hlog_nn
      _ = (1 + 1 / (w : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) := by rw [hw_eq]; ring
  have hsub : (Finset.Ioc w z).filter Nat.Prime ⊆ (Finset.Icc 2 z).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, (Finset.mem_Ioc.mp hq_ioc).2⟩, hq_pr⟩
  calc (∑ q ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1))
      ≤ ∑ q ∈ (Finset.Ioc w z).filter Nat.Prime,
          (1 + 1 / (w : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (1 + 1 / (w : ℝ)) *
          (∑ q ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + 1 / (w : ℝ)) *
          (∑ q ∈ (Finset.Icc 2 z).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q hq _ => div_nonneg
              (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
              (Nat.cast_nonneg q)))
          (by positivity)
    _ ≤ (1 + 1 / (w : ℝ)) * (Real.log (z : ℝ) + Real.log 4) :=
        mul_le_mul_of_nonneg_left (sum_prime_log_div_le hz) (by positivity)

/-- Dyadic Chebyshev reciprocal-prime bound: for every `z ≥ 2`,
`∑_{3 ≤ q ≤ z, Prime q} 1 / (q - 1) ≤ 8 * (1 + ln(2 * ln z))`. -/
theorem sum_prime_inv_sub_one_le_eight_one_add_log {z : ℕ} (hz : 2 ≤ z) :
    (∑ q ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) ≤
      8 * (1 + Real.log (2 * Real.log (z : ℝ))) := by
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp, Real.log_pow] at hl
    push_cast at hl
    linarith
  have hlogz_ge_log2 : Real.log 2 ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hz)
  have h2logz_gt1 : 1 < 2 * Real.log (z : ℝ) := by linarith
  rcases eq_or_lt_of_le hz with rfl | hz3
  · have hemp : (Finset.Icc 3 2).filter Nat.Prime = ∅ := by decide
    rw [hemp, Finset.sum_empty]
    have hnn : 0 ≤ Real.log (2 * Real.log ((2 : ℕ) : ℝ)) :=
      Real.log_nonneg (le_of_lt h2logz_gt1)
    linarith
  · let K := Nat.log 2 z
    have hK1 : 1 ≤ K := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    let P₃ := (Finset.Icc 3 z).filter Nat.Prime
    -- Partition `P₃` by `k = Nat.log 2 q ∈ Finset.Icc 1 K`
    have hmaps : ∀ q ∈ P₃, Nat.log 2 q ∈ Finset.Icc 1 K := by
      intro q hq
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1 with ⟨hq3, hqz⟩
      exact Finset.mem_Icc.mpr
        ⟨(Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega),
         Nat.log_mono_right hqz⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    -- Bound each dyadic fiber `k ∈ Finset.Icc 1 K` by `8 / (k : ℝ)` via `Chebyshev.theta_le_log4_mul_x`
    have hdyadic : ∀ k ∈ Finset.Icc 1 K,
        (∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), (1 : ℝ) / ((q : ℝ) - 1)) ≤
          8 * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
      have h2km1_pos : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (by omega) _)
      let D_k : ℝ := ((2 ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)
      have hDk_pos : 0 < D_k := mul_pos h2km1_pos (mul_pos hk_pos hlog2_pos)
      have hpt_q : ∀ q ∈ P₃.filter (fun q => Nat.log 2 q = k),
          (1 : ℝ) / ((q : ℝ) - 1) ≤ (1 / D_k) * Real.log (q : ℝ) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqP, hlog_eq⟩
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).1
        have h2k_le_q : 2 ^ k ≤ q := by
          rw [← hlog_eq]
          exact Nat.pow_log_le_self 2 (by omega)
        have h2km1_le_qm1 : 2 ^ (k - 1) ≤ q - 1 := by
          have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
          have h1_le : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
          omega
        have hqm1_r : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
          have h1 : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h2km1_le_qm1
          rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
        have hlogq_ge : (k : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
          have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega) k)) (by exact_mod_cast h2k_le_q)
          rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
        have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := lt_of_lt_of_le h2km1_pos hqm1_r
        rw [one_div_mul_eq_div, div_le_div_iff₀ hqm1_pos hDk_pos]
        dsimp [D_k]
        calc 1 * (((2 ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) * Real.log 2))
            = ((2 ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) * Real.log 2) := one_mul _
          _ ≤ ((q : ℝ) - 1) * Real.log (q : ℝ) :=
              mul_le_mul hqm1_r hlogq_ge (le_of_lt (mul_pos hk_pos hlog2_pos)) (le_of_lt hqm1_pos)
          _ = Real.log (q : ℝ) * ((q : ℝ) - 1) := mul_comm _ _
      have hsub_theta :
          P₃.filter (fun q => Nat.log 2 q = k) ⊆
            (Finset.Ioc 0 (Nat.floor ((2 ^ (k + 1) : ℕ) : ℝ))).filter Nat.Prime := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqP, hlog_eq⟩
        have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hqP).2
        have hq_lt : q < 2 ^ (k + 1) := by
          rw [← hlog_eq]
          exact Nat.lt_pow_succ_log_self (by omega) q
        rw [Nat.floor_natCast]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_pr.pos, le_of_lt hq_lt⟩, hq_pr⟩
      have htheta_k :
          (∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ)) ≤
            Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
        calc (∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ))
            ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
              unfold Chebyshev.theta
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_theta
                (fun q hq _ => Real.log_nonneg
                  (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
          _ ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
              Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      have hratio_8 :
          (1 / D_k) * (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) = 8 * ((1 : ℝ) / (k : ℝ)) := by
        dsimp [D_k]
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hpow_k1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 4 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
          have hn : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
            have hk_eq : k + 1 = (k - 1) + 2 := by omega
            rw [hk_eq, pow_add]; ring
          exact_mod_cast hn
        rw [hlog4, hpow_k1]
        have h1_ne : ((2 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt h2km1_pos
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hl_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
        field_simp
        ring
      calc (∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), (1 : ℝ) / ((q : ℝ) - 1))
          ≤ ∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), (1 / D_k) * Real.log (q : ℝ) :=
            Finset.sum_le_sum hpt_q
        _ = (1 / D_k) * (∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / D_k) * (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left htheta_k (by positivity)
        _ = 8 * ((1 : ℝ) / (k : ℝ)) := hratio_8
    have hharm_K : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
      have hrec : ∀ M : ℕ, 1 ≤ M →
          (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ m ih =>
          intro _
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
            have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤
                Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos_r hm1_pos)
              rw [Real.log_div (ne_of_gt hm_pos_r) (ne_of_gt hm1_pos)] at h1
              have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              rw [h2] at h1; linarith
            linarith [ih hm_pos, hstep]
      exact hrec K hK1
    have hK_le_2logz : (K : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have h2K : (2 : ℝ) ^ K ≤ (z : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
      have hl := Real.log_le_log (by positivity) h2K
      rw [Real.log_pow] at hl
      have hmul : (K : ℝ) * (1 / 2) ≤ (K : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt_half) (Nat.cast_nonneg K)
      linarith
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (2 * Real.log (z : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hK1) hK_le_2logz
    calc (∑ k ∈ Finset.Icc 1 K, ∑ q ∈ P₃.filter (fun q => Nat.log 2 q = k),
            (1 : ℝ) / ((q : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 1 K, 8 * ((1 : ℝ) / (k : ℝ)) := Finset.sum_le_sum hdyadic
      _ = 8 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (1 + Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left hharm_K (by norm_num)
      _ ≤ 8 * (1 + Real.log (2 * Real.log (z : ℝ))) := by linarith

/-- Generalized Cauchy–Schwarz divisor-elimination lemma on `sqfreeCoprimeFinset M W` (`M ≥ 1`)
with cubic divisor multiplicity `d(D)^3` (`d(D)^6 = 64^{ω(D)}`):
`(∑_{D ∈ sqfreeCoprimeFinset M W} d(D)^3 * maxChebyshevThetaAPError Y (W * D))^2 ≤
  (1 + ln M)^64 * (Y₂ / W) * (totientAsymptoticConst 1 + 3 * ln Y₂) *
    ∑_{q ∈ Icc 1 (W * M)} maxChebyshevThetaAPError Y q`. -/
lemma sqfreeCoprime_general_cauchy_schwarz {M W : ℕ} {Y Y₂ : ℝ}
    (hM1 : 1 ≤ M) (hW_pos : 1 ≤ W) (hW_sf : Squarefree W)
    (hY2 : 2 ≤ Y) (hYY2 : Y ≤ Y₂) (hWMY : ((W * M : ℕ) : ℝ) ≤ Y) :
    (∑ D ∈ sqfreeCoprimeFinset M W,
      ((D.divisors.card : ℝ) ^ 3) * maxChebyshevThetaAPError Y (W * D)) ^ 2 ≤
    (1 + Real.log (M : ℝ)) ^ 64 *
      ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
        (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q)) := by
  let S_M := sqfreeCoprimeFinset M W
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY₂0 : 0 ≤ Y₂ := le_trans hY0 hYY2
  let f_cs : ℕ → ℝ := fun D => ((D.divisors.card : ℝ) ^ 3) / Real.sqrt (D : ℝ)
  let g_cs : ℕ → ℝ := fun D => Real.sqrt (D : ℝ) * maxChebyshevThetaAPError Y (W * D)
  have hfg_eq : ∀ D ∈ S_M,
      ((D.divisors.card : ℝ) ^ 3) * maxChebyshevThetaAPError Y (W * D) =
        f_cs D * g_cs D := by
    intro D hD
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
    have hsq_ne : Real.sqrt (D : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD1))
    dsimp [f_cs, g_cs]
    field_simp
  rw [Finset.sum_congr rfl hfg_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_M f_cs g_cs
  have hf_sq_le :
      (∑ D ∈ S_M, (f_cs D) ^ 2) ≤ (1 + Real.log (M : ℝ)) ^ 64 := by
    have hpt_f : ∀ D ∈ S_M,
        (f_cs D) ^ 2 = (((64 : ℕ) : ℝ) ^ D.primeFactors.card) / (D : ℝ) := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hD_icc, hsf_D, _⟩
      have hD1 : 1 ≤ D := (Finset.mem_Icc.mp hD_icc).1
      dsimp [f_cs]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg D), sqfree_card_divisors_eq_two_pow hD1 hsf_D]
      congr 1
      rw [← pow_mul, ← pow_mul]
      push_cast
      have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [h64, ← pow_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hpt_f]
    have hsub_sf : S_M ⊆ (Finset.Icc 1 M).filter Squarefree := fun D hD =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2.1⟩
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_sf
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
      (sum_sqfree_pow_primeFactors_div_le 64 hM1)
  have hg_sq_le :
      (∑ D ∈ S_M, (g_cs D) ^ 2) ≤
        (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
          (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q) := by
    have hpt_g : ∀ D ∈ S_M,
        (g_cs D) ^ 2 ≤
          (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            maxChebyshevThetaAPError Y (W * D) := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hD_icc, hsf_D, hcp_D⟩
      rcases Finset.mem_Icc.mp hD_icc with ⟨hD1, hD_le⟩
      dsimp [g_cs]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), sq]
      have hWD_pos : 1 ≤ W * D := Nat.mul_pos hW_pos hD1
      have hWD_le_Y : ((W * D : ℕ) : ℝ) ≤ Y :=
        le_trans (by exact_mod_cast Nat.mul_le_mul_left W hD_le) hWMY
      have hWD_sf : Squarefree (W * D) :=
        Nat.squarefree_mul_iff.mpr ⟨hcp_D.symm, hW_sf, hsf_D⟩
      have htriv := maxChebyshevThetaAPError_sqfree_le hY2 hWD_pos hWD_le_Y hWD_sf
      have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_D :
          (D : ℝ) * ((Y / ((W * D : ℕ) : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y)) =
            (Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) := by
        push_cast; field_simp
      have hlog_le : Real.log Y ≤ Real.log Y₂ := Real.log_le_log (by linarith) hYY2
      have hC1_nn : 0 ≤ totientAsymptoticConst 1 + 3 * Real.log Y :=
        add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg hY1))
      have hYW_le :
          (Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) ≤
            (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) :=
        mul_le_mul
          (div_le_div_of_nonneg_right hYY2 (Nat.cast_nonneg W))
          (by linarith) hC1_nn
          (div_nonneg hY₂0 (Nat.cast_nonneg W))
      have hE_nn := maxChebyshevThetaAPError_nonneg Y (W * D)
      calc (D : ℝ) * (maxChebyshevThetaAPError Y (W * D) * maxChebyshevThetaAPError Y (W * D))
          = ((D : ℝ) * maxChebyshevThetaAPError Y (W * D)) * maxChebyshevThetaAPError Y (W * D) :=
            (mul_assoc _ _ _).symm
        _ ≤ ((D : ℝ) * ((Y / ((W * D : ℕ) : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y))) *
              maxChebyshevThetaAPError Y (W * D) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htriv (Nat.cast_nonneg D)) hE_nn
        _ = ((Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y)) *
              maxChebyshevThetaAPError Y (W * D) := by rw [hmul_D]
        _ ≤ ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂)) *
              maxChebyshevThetaAPError Y (W * D) :=
            mul_le_mul_of_nonneg_right hYW_le hE_nn
    have hinj_W :
        (∑ D ∈ S_M, maxChebyshevThetaAPError Y (W * D)) ≤
          ∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q := by
      have hmaps_W : ∀ D ∈ S_M, W * D ∈ Finset.Icc 1 (W * M) := fun D hD =>
        Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1,
           Nat.mul_le_mul_left W (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
      refine Finset.sum_le_sum fun q _ => ?_
      have hcongr :
          (∑ D ∈ S_M.filter (fun D => W * D = q), maxChebyshevThetaAPError Y (W * D)) =
            ((S_M.filter (fun D => W * D = q)).card : ℝ) * maxChebyshevThetaAPError Y q := by
        have h1 : ∀ D ∈ S_M.filter (fun D => W * D = q),
            maxChebyshevThetaAPError Y (W * D) = maxChebyshevThetaAPError Y q :=
          fun _ h => congrArg (maxChebyshevThetaAPError Y) (Finset.mem_filter.mp h).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hle1 : (S_M.filter (fun D => W * D = q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun D₁ h1 D₂ h2 =>
          Nat.eq_of_mul_eq_mul_left hW_pos
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      calc ((S_M.filter (fun D => W * D = q)).card : ℝ) * maxChebyshevThetaAPError Y q
          ≤ 1 * maxChebyshevThetaAPError Y q :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
              (maxChebyshevThetaAPError_nonneg Y q)
        _ = maxChebyshevThetaAPError Y q := one_mul _
    have hcoef_nn : 0 ≤ (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) :=
      mul_nonneg (div_nonneg hY₂0 (Nat.cast_nonneg W))
        (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg (le_trans hY1 hYY2))))
    calc (∑ D ∈ S_M, (g_cs D) ^ 2)
        ≤ ∑ D ∈ S_M,
            ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
              maxChebyshevThetaAPError Y (W * D)) := Finset.sum_le_sum hpt_g
      _ = (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            (∑ D ∈ S_M, maxChebyshevThetaAPError Y (W * D)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            (∑ q ∈ Finset.Icc 1 (W * M), maxChebyshevThetaAPError Y q) :=
          mul_le_mul_of_nonneg_left hinj_W hcoef_nn
  exact le_trans hcs
    (mul_le_mul hf_sq_le hg_sq_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM1))) _))

/-- Exact CRT progression discrepancy for a single shifted divisor `D ∣ (W * m + (W - 1) + 2)`
over prime progression terms `p = W * m + (W - 1)` (`m ∈ Icc X (2 * X)`): whenever `2 ∣ W`
(`2 ≤ W`), `1 ≤ X`, and `D ≥ 1` with `Nat.Coprime D W`,
`|(∑_{m ∈ Icc X (2*X), D ∣ (W * m + (W - 1) + 2)} 1_{Prime}(W * m + (W - 1)) · ln(W * m + (W - 1))) -
    ((W * X + 1) / φ(W)) · (1 / φ(D))| ≤
  maxChebyshevThetaAPError (2 * W * X + (W - 1)) (W * D) +
    maxChebyshevThetaAPError (W * X + (W - 1) - 1) (W * D)`. -/
lemma wTrick_shifted_div_prime_log_approx {W D X : ℕ}
    (h2W : 2 ∣ W) (hW_pos : 1 ≤ W) (hX1 : 1 ≤ X)
    (hD1 : 1 ≤ D) (hcp_DW : Nat.Coprime D W) :
    let b₀ : ℕ := W - 1
    let Y₂ : ℝ := ((2 * W * X + b₀ : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + b₀ - 1 : ℕ) : ℝ)
    |(∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => D ∣ (W * m + b₀ + 2)),
        if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0) -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / (D.totient : ℝ))| ≤
    maxChebyshevThetaAPError Y₂ (W * D) + maxChebyshevThetaAPError Y₁ (W * D) := by
  intro b₀ Y₂ Y₁
  haveI : NeZero D := ⟨by omega⟩
  let u_W : (ZMod D)ˣ := ZMod.unitOfCoprime W hcp_DW.symm
  have hu_W : (u_W : ZMod D) = (W : ZMod D) := ZMod.coe_unitOfCoprime W hcp_DW.symm
  let r_z : ZMod D := (↑(u_W⁻¹) : ZMod D) * (-((b₀ + 2 : ℕ) : ZMod D))
  let r₀ : ℕ := r_z.val
  have hr₀_lt : r₀ < D := ZMod.val_lt r_z
  -- Check `D ∣ (W * m + b₀ + 2) ↔ m % D = r₀` for all `m : ℕ`
  have hr₀_iff : ∀ m : ℕ, D ∣ (W * m + b₀ + 2) ↔ m % D = r₀ := by
    intro m
    rw [Nat.add_assoc, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro hz
      have hmul : (u_W : ZMod D) * (m : ZMod D) = -(((b₀ : ZMod D) + 2)) := by
        rw [hu_W]; linear_combination hz
      have hm_eq : (m : ZMod D) = r_z := by
        dsimp [r_z]
        push_cast
        calc (m : ZMod D) = (↑(u_W⁻¹) : ZMod D) * ((u_W : ZMod D) * (m : ZMod D)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (↑(u_W⁻¹) : ZMod D) * (-((b₀ : ZMod D) + 2)) := by rw [hmul]
      have hval := congrArg ZMod.val hm_eq
      rwa [ZMod.val_natCast] at hval
    · intro hmod
      have hm_eq : (m : ZMod D) = r_z := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast]; exact hmod
      rw [hm_eq, ← hu_W]
      dsimp [r_z]
      push_cast
      rw [← mul_assoc, Units.mul_inv, one_mul]
      ring
  have hfilt :
      (Finset.Icc X (2 * X)).filter (fun m => D ∣ (W * m + b₀ + 2)) =
        (Finset.Icc X (2 * X)).filter (fun m => m % D = r₀) :=
    Finset.filter_congr fun m _ => hr₀_iff m
  rw [hfilt, sum_Icc_mod_prime_log_eq_chebyshevThetaAP_sub hW_pos hX1 hr₀_lt]
  -- Show `Nat.Coprime (W * r₀ + b₀) (W * D)`
  let a₀ : ℕ := W * r₀ + b₀
  have ha₀_cop_W : Nat.Coprime a₀ W := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p := (Nat.gcd a₀ W).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hp_a : p ∣ a₀ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_W : p ∣ W := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have ha1 : a₀ + 1 = W * (r₀ + 1) := by
      dsimp [a₀, b₀]
      have hmul_r : W * (r₀ + 1) = W * r₀ + W := by ring
      omega
    have hp_a1 : p ∣ (a₀ + 1) := ha1 ▸ dvd_mul_of_dvd_left hp_W (r₀ + 1)
    have hp1 : p ∣ 1 := (Nat.dvd_add_iff_right hp_a).mpr hp_a1
    have := Nat.le_of_dvd one_pos hp1
    have := hp.two_le; omega
  have ha₀_cop_D : Nat.Coprime a₀ D := by
    have hD_dvd_a2 : D ∣ (a₀ + 2) := (hr₀_iff r₀).mpr (Nat.mod_eq_of_lt hr₀_lt)
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p := (Nat.gcd a₀ D).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hp_a : p ∣ a₀ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_D : p ∣ D := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_2 : p ∣ 2 := (Nat.dvd_add_iff_right hp_a).mpr (dvd_trans hp_D hD_dvd_a2)
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp_2
    have hp_eq2 : p = 2 := le_antisymm hp_le2 hp.two_le
    rw [hp_eq2] at hp_D
    have h2_1 : 2 ∣ 1 := hcp_DW.gcd_eq_one ▸ Nat.dvd_gcd hp_D h2W
    have := Nat.le_of_dvd one_pos h2_1; omega
  have ha₀_cop : Nat.Coprime a₀ (W * D) := Nat.Coprime.mul_right ha₀_cop_W ha₀_cop_D
  have hWD_pos : 1 ≤ W * D := Nat.mul_pos hW_pos hD1
  have hY₂_sub_Y₁ : Y₂ - Y₁ = ((W * X + 1 : ℕ) : ℝ) := by
    dsimp [Y₂, Y₁, b₀]
    have hW2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
    have h1 : 1 ≤ W * X + (W - 1) := by nlinarith
    rw [Nat.cast_sub h1]
    push_cast; ring
  have hWD_tot : (Nat.totient (W * D) : ℝ) = (W.totient : ℝ) * (D.totient : ℝ) := by
    rw [Nat.totient_mul hcp_DW.symm, Nat.cast_mul]
  have hmain_eq :
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / (D.totient : ℝ)) =
        Y₂ / (Nat.totient (W * D) : ℝ) - Y₁ / (Nat.totient (W * D) : ℝ) := by
    rw [← hY₂_sub_Y₁, hWD_tot]
    have hW_tot_ne : (W.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW_pos))
    have hD_tot_ne : (D.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hD1))
    field_simp
  rw [hmain_eq]
  have hsplit :
      (chebyshevThetaAP Y₂ (W * D) a₀ - chebyshevThetaAP Y₁ (W * D) a₀) -
          (Y₂ / (Nat.totient (W * D) : ℝ) - Y₁ / (Nat.totient (W * D) : ℝ)) =
        (chebyshevThetaAP Y₂ (W * D) a₀ - Y₂ / (Nat.totient (W * D) : ℝ)) -
          (chebyshevThetaAP Y₁ (W * D) a₀ - Y₁ / (Nat.totient (W * D) : ℝ)) := by ring
  rw [hsplit]
  exact le_trans (abs_sub _ _)
    (add_le_add
      (chebyshevThetaAP_error_le_max Y₂ hWD_pos ha₀_cop)
      (chebyshevThetaAP_error_le_max Y₁ hWD_pos ha₀_cop))

/-- **Unified 1D Shifted-Prime Selberg Progression Approximation (`S_main` and `∑_{w < q ≤ z} S_3(q)`)**:
For `5 ≤ w ≤ z`, `W = ∏_{2 ≤ p ≤ w, Prime p} p`, `b₀ = W - 1`, `1 ≤ R`, `1 ≤ X`, and any profile
`lam : ℕ → ℝ` with `∀ d, |lam d| ≤ Λ_max` (`0 ≤ Λ_max`), setting `Q_primes = (Ioc w z).filter Prime`,
`Y₂ = 2 * W * X + b₀`, `Y₁ = W * X + b₀ - 1`, and
`Err(Y) = ∑_{D ∈ sqfreeCoprimeFinset (z * R^2) W} d(D)^3 * maxChebyshevThetaAPError Y (W * D)`:
1. `|S_main - ((W * X + 1) / φ(W)) · shiftedSelberg1DQuadraticForm R W lam| ≤ Λ_max^2 · (Err Y₂ + Err Y₁)`;
2. `|(∑_{q ∈ Q_primes} S_3(q)) - ((W * X + 1) / φ(W)) · (∑_{q ∈ Q_primes} shiftedSelberg1DPrimeDivForm R W q lam)| ≤
     Λ_max^2 · (Err Y₂ + Err Y₁)`. -/
theorem shiftedSelberg1D_progression_main_and_primeDiv_approx
    {w z R W X : ℕ} {Λ_max : ℝ} {lam : ℕ → ℝ}
    (hw : 5 ≤ w) (hwz : w ≤ z) (_hR : 1 ≤ R) (hX1 : 1 ≤ X)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hΛ_nn : 0 ≤ Λ_max) (hlam_le : ∀ d : ℕ, |lam d| ≤ Λ_max) :
    let b₀ : ℕ := W - 1
    let Q_primes := (Finset.Ioc w z).filter Nat.Prime
    let Y₂ : ℝ := ((2 * W * X + b₀ : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + b₀ - 1 : ℕ) : ℝ)
    let mPrimeLog : ℕ → ℝ := fun m =>
      if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0
    let Err : ℝ → ℝ := fun Y =>
      ∑ D ∈ sqfreeCoprimeFinset (z * R ^ 2) W,
        ((D.divisors.card : ℝ) ^ 3) * maxChebyshevThetaAPError Y (W * D)
    |(∑ m ∈ Finset.Icc X (2 * X),
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
        shiftedSelberg1DQuadraticForm R W lam| ≤
      Λ_max ^ 2 * (Err Y₂ + Err Y₁) ∧
    |(∑ q ∈ Q_primes,
        ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
        (∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam)| ≤
      Λ_max ^ 2 * (Err Y₂ + Err Y₁) := by
  intro b₀ Q_primes Y₂ Y₁ mPrimeLog Err
  have h2_mem : 2 ∈ (Finset.Icc 2 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  let S_W := sqfreeCoprimeFinset R W
  let S_M := sqfreeCoprimeFinset (z * R ^ 2) W
  have hz1 : 1 ≤ z := by omega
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
  -- Pointwise expansion of `shiftedSelberg1DWeight R W lam n * mPrimeLog m`
  have hw_exp : ∀ (F : Finset ℕ),
      (∑ m ∈ F, shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) =
        ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          (lam d₁ * lam d₂) *
            (∑ m ∈ F.filter (fun m => Nat.lcm d₁ d₂ ∣ (W * m + b₀ + 2)), mPrimeLog m) := by
    intro F
    have hpt : ∀ m ∈ F,
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m =
          ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
            if Nat.lcm d₁ d₂ ∣ (W * m + b₀ + 2) then
              (lam d₁ * lam d₂) * mPrimeLog m
            else 0 := by
      intro m _
      unfold shiftedSelberg1DWeight
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ (W * m + b₀ + 2) <;> by_cases h2 : d₂ ∣ (W * m + b₀ + 2)
      · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
      · rw [if_pos h1, if_neg h2, mul_zero, zero_mul,
          if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl))]
      · rw [if_neg h1, zero_mul, zero_mul,
          if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl))]
      · rw [if_neg h1, if_neg h2, mul_zero, zero_mul,
          if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl))]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  -- Helper: `lcm d₁ d₂ ∈ sqfreeCoprimeFinset (R^2) W ⊆ S_M` for `d₁, d₂ ∈ S_W`
  have hlcm_pair_mem : ∀ d₁ ∈ S_W, ∀ d₂ ∈ S_W, Nat.lcm d₁ d₂ ∈ S_M := by
    intro d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hd₁ with ⟨hicc1, hsf1, hcp1⟩
    rcases Finset.mem_filter.mp hd₂ with ⟨hicc2, hsf2, hcp2⟩
    rcases Finset.mem_Icc.mp hicc1 with ⟨hd₁_1, hd₁_R⟩
    rcases Finset.mem_Icc.mp hicc2 with ⟨hd₂_1, hd₂_R⟩
    have hl_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_1 hd₂_1
    have hl_le : Nat.lcm d₁ d₂ ≤ z * R ^ 2 := by
      calc Nat.lcm d₁ d₂
          ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁_1 hd₂_1) (Nat.lcm_dvd_mul d₁ d₂)
        _ ≤ R * R := Nat.mul_le_mul hd₁_R hd₂_R
        _ = 1 * R ^ 2 := by ring
        _ ≤ z * R ^ 2 := Nat.mul_le_mul_right (R ^ 2) hz1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hl_pos, hl_le⟩,
       squarefree_lcm hsf1 hsf2,
       (hcp1.mul_left hcp2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)⟩
  constructor
  · -- Part 1: `S_main`
    rw [hw_exp (Finset.Icc X (2 * X))]
    unfold shiftedSelberg1DQuadraticForm
    have hrhs1 :
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W, lam d₁ * lam d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) =
        ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          (lam d₁ * lam d₂) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm d₁ d₂) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hrhs1, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_product']
    have hpt1 : ∀ p ∈ S_W ×ˢ S_W,
        |(lam p.1 * lam p.2) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm p.1 p.2 ∣ (W * m + b₀ + 2)), mPrimeLog m) -
          (lam p.1 * lam p.2) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm p.1 p.2) : ℝ)))| ≤
        Λ_max ^ 2 *
          (maxChebyshevThetaAPError Y₂ (W * Nat.lcm p.1 p.2) +
            maxChebyshevThetaAPError Y₁ (W * Nat.lcm p.1 p.2)) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hlam_prod p.1 p.2)
        (herr_pt (Nat.lcm p.1 p.2) (hlcm_pair_mem p.1 hp1 p.2 hp2))
        (abs_nonneg _) (sq_nonneg _)
    have hmaps1 : ∀ p ∈ S_W ×ˢ S_W, Nat.lcm p.1 p.2 ∈ S_M :=
      fun p hp => hlcm_pair_mem p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    have hfiber1 : ∀ D ∈ S_M,
        ((S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D)).card ≤ D.divisors.card ^ 3 := by
      intro D hD
      have hD1 : 1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
      have hsub :
          (S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D) ⊆
            D.divisors ×ˢ D.divisors := by
        intro p hp
        have hl := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hl ▸ Nat.dvd_lcm_left p.1 p.2, by omega⟩,
           Nat.mem_divisors.mpr ⟨hl ▸ Nat.dvd_lcm_right p.1 p.2, by omega⟩⟩
      have hc2 : ((S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D)).card ≤
          D.divisors.card ^ 2 := by
        simpa [Finset.card_product, sq] using Finset.card_le_card hsub
      have hdiv_pos : 1 ≤ D.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact le_trans hc2 (Nat.pow_le_pow_right hdiv_pos (by omega))
    calc |∑ p ∈ S_W ×ˢ S_W,
            ((lam p.1 * lam p.2) *
              (∑ m ∈ (Finset.Icc X (2 * X)).filter
                  (fun m => Nat.lcm p.1 p.2 ∣ (W * m + b₀ + 2)), mPrimeLog m) -
            (lam p.1 * lam p.2) *
              ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
                (1 / (Nat.totient (Nat.lcm p.1 p.2) : ℝ))))|
        ≤ ∑ p ∈ S_W ×ˢ S_W,
            Λ_max ^ 2 *
              (maxChebyshevThetaAPError Y₂ (W * Nat.lcm p.1 p.2) +
                maxChebyshevThetaAPError Y₁ (W * Nat.lcm p.1 p.2)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt1)
      _ = Λ_max ^ 2 *
            ∑ D ∈ S_M,
              ∑ p ∈ (S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D),
                (maxChebyshevThetaAPError Y₂ (W * Nat.lcm p.1 p.2) +
                  maxChebyshevThetaAPError Y₁ (W * Nat.lcm p.1 p.2)) := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps1]
      _ ≤ Λ_max ^ 2 *
            ∑ D ∈ S_M,
              ((D.divisors.card : ℝ) ^ 3) *
                (maxChebyshevThetaAPError Y₂ (W * D) +
                  maxChebyshevThetaAPError Y₁ (W * D)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D hD => ?_) (sq_nonneg _)
          have hc :
              (∑ p ∈ (S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D),
                (maxChebyshevThetaAPError Y₂ (W * Nat.lcm p.1 p.2) +
                  maxChebyshevThetaAPError Y₁ (W * Nat.lcm p.1 p.2))) =
              (((S_W ×ˢ S_W).filter (fun p => Nat.lcm p.1 p.2 = D)).card : ℝ) *
                (maxChebyshevThetaAPError Y₂ (W * D) +
                  maxChebyshevThetaAPError Y₁ (W * D)) := by
            rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hc]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfiber1 D hD)
            (add_nonneg (maxChebyshevThetaAPError_nonneg _ _)
              (maxChebyshevThetaAPError_nonneg _ _))
      _ = Λ_max ^ 2 * (Err Y₂ + Err Y₁) := by
          dsimp [Err, S_M]
          congr 1
          simp_rw [mul_add]
          exact Finset.sum_add_distrib
  · -- Part 2: `∑_{q ∈ Q_primes} S_3(q)`
    have hexp_q : ∀ q ∈ Q_primes,
        (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) =
        ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          (lam d₁ * lam d₂) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm q (Nat.lcm d₁ d₂) ∣ (W * m + b₀ + 2)), mPrimeLog m) := by
      intro q _
      rw [hw_exp ((Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)))]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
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
          (∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
            lam d₁ * lam d₂ / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ)) =
        ∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          (lam d₁ * lam d₂) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hrhs2, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    let Triples := Q_primes ×ˢ (S_W ×ˢ S_W)
    have hprod_sum :
        (∑ q ∈ Q_primes, ∑ d₁ ∈ S_W, ∑ d₂ ∈ S_W,
          ((lam d₁ * lam d₂) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm q (Nat.lcm d₁ d₂) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
          (lam d₁ * lam d₂) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm q (Nat.lcm d₁ d₂)) : ℝ))))) =
        ∑ t ∈ Triples,
          ((lam t.2.1 * lam t.2.2) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
          (lam t.2.1 * lam t.2.2) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ)))) := by
      dsimp [Triples]
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_product' _ _ _).symm
    rw [hprod_sum]
    have hmaps2 : ∀ t ∈ Triples, Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∈ S_M := by
      intro t ht
      rcases Finset.mem_product.mp ht with ⟨hq, hp⟩
      rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
      rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
      rcases Finset.mem_Ioc.mp hq_ioc with ⟨hq_gt_w, hq_le_z⟩
      rcases Finset.mem_filter.mp hd₁ with ⟨hicc1, hsf1, hcp1⟩
      rcases Finset.mem_filter.mp hd₂ with ⟨hicc2, hsf2, hcp2⟩
      rcases Finset.mem_Icc.mp hicc1 with ⟨hd₁_1, hd₁_R⟩
      rcases Finset.mem_Icc.mp hicc2 with ⟨hd₂_1, hd₂_R⟩
      have hq_cpW : Nat.Coprime t.1 W := by
        rw [hW_eq]
        refine Nat.Coprime.prod_right fun p hp_mem => ?_
        have hp_le_w : p ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
        exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
          have heq := (hp_pr.eq_one_or_self_of_dvd t.1 hdvd).resolve_left hq_pr.ne_one
          omega
      have hl12_pos : 1 ≤ Nat.lcm t.2.1 t.2.2 := Nat.lcm_pos hd₁_1 hd₂_1
      have hl_pos : 1 ≤ Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) := Nat.lcm_pos hq_pr.pos hl12_pos
      have hl12_le : Nat.lcm t.2.1 t.2.2 ≤ R ^ 2 := by
        calc Nat.lcm t.2.1 t.2.2
            ≤ t.2.1 * t.2.2 := Nat.le_of_dvd (Nat.mul_pos hd₁_1 hd₂_1) (Nat.lcm_dvd_mul _ _)
          _ ≤ R * R := Nat.mul_le_mul hd₁_R hd₂_R
          _ = R ^ 2 := (sq R).symm
      have hl_le : Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ≤ z * R ^ 2 := by
        calc Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)
            ≤ t.1 * Nat.lcm t.2.1 t.2.2 :=
              Nat.le_of_dvd (Nat.mul_pos hq_pr.pos hl12_pos) (Nat.lcm_dvd_mul _ _)
          _ ≤ z * R ^ 2 := Nat.mul_le_mul hq_le_z hl12_le
      have hcp_12 : Nat.Coprime (Nat.lcm t.2.1 t.2.2) W :=
        (hcp1.mul_left hcp2).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hl_pos, hl_le⟩,
         squarefree_lcm hq_pr.squarefree (squarefree_lcm hsf1 hsf2),
         (hq_cpW.mul_left hcp_12).coprime_dvd_left (Nat.lcm_dvd_mul _ _)⟩
    have hpt2 : ∀ t ∈ Triples,
        |(lam t.2.1 * lam t.2.2) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
          (lam t.2.1 * lam t.2.2) *
            ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ)))| ≤
        Λ_max ^ 2 *
          (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
            maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) := by
      intro t ht
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hlam_prod t.2.1 t.2.2)
        (herr_pt _ (hmaps2 t ht)) (abs_nonneg _) (sq_nonneg _)
    have hfiber2 : ∀ D ∈ S_M,
        (Triples.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D)).card ≤
          D.divisors.card ^ 3 := by
      intro D hD
      have hD1 : 1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
      have hsub :
          Triples.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D) ⊆
            D.divisors ×ˢ (D.divisors ×ˢ D.divisors) := by
        intro t ht
        have hl := (Finset.mem_filter.mp ht).2
        exact Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hl ▸ Nat.dvd_lcm_left _ _, by omega⟩,
           Finset.mem_product.mpr
             ⟨Nat.mem_divisors.mpr
                ⟨hl ▸ dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), by omega⟩,
              Nat.mem_divisors.mpr
                ⟨hl ▸ dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _), by omega⟩⟩⟩
      have hc3 := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_product] at hc3
      exact le_trans hc3 (by ring_nf; exact le_rfl)
    calc |∑ t ∈ Triples,
            ((lam t.2.1 * lam t.2.2) *
              (∑ m ∈ (Finset.Icc X (2 * X)).filter
                  (fun m => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ∣ (W * m + b₀ + 2)), mPrimeLog m) -
            (lam t.2.1 * lam t.2.2) *
              ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
                (1 / (Nat.totient (Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) : ℝ))))|
        ≤ ∑ t ∈ Triples,
            Λ_max ^ 2 *
              (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
                maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt2)
      _ = Λ_max ^ 2 *
            ∑ D ∈ S_M,
              ∑ t ∈ Triples.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D),
                (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
                  maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2))) := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps2]
      _ ≤ Λ_max ^ 2 *
            ∑ D ∈ S_M,
              ((D.divisors.card : ℝ) ^ 3) *
                (maxChebyshevThetaAPError Y₂ (W * D) +
                  maxChebyshevThetaAPError Y₁ (W * D)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D hD => ?_) (sq_nonneg _)
          have hc :
              (∑ t ∈ Triples.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D),
                (maxChebyshevThetaAPError Y₂ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)) +
                  maxChebyshevThetaAPError Y₁ (W * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)))) =
              ((Triples.filter (fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = D)).card : ℝ) *
                (maxChebyshevThetaAPError Y₂ (W * D) +
                  maxChebyshevThetaAPError Y₁ (W * D)) := by
            rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hc]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfiber2 D hD)
            (add_nonneg (maxChebyshevThetaAPError_nonneg _ _)
              (maxChebyshevThetaAPError_nonneg _ _))
      _ = Λ_max ^ 2 * (Err Y₂ + Err Y₁) := by
          dsimp [Err, S_M]
          congr 1
          simp_rw [mul_add]
          exact Finset.sum_add_distrib

set_option maxHeartbeats 800000 in
/-- **Main 1D Shifted-Prime Richert–Selberg Almost-Prime Twin Theorem (`(p, P_r)` for `3 < (r + 1) · θ`)**:
For any unweighted prime distribution level `0 < θ ≤ 1` (`PrimeThetaDistributionLevel θ`), any
multiplicity bound `r : ℕ`, and any polynomial roughness exponent `0 < η₀ < θ / 3` with
`1 < ((r + 1 : ℕ) : ℝ) * η₀` (which is non-empty whenever `3 < ((r + 1 : ℕ) : ℝ) * θ`), there exist
infinitely many primes `p` such that `(p + 2).minFac > p ^ η₀` and `primeOmega (p + 2) ≤ r`. -/
theorem almostPrimeTwins_of_primeThetaDistributionLevel
    {r : ℕ} {θ η₀ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < θ / 3)
    (hr_gt : 1 < ((r + 1 : ℕ) : ℝ) * η₀)
    (hDist : PrimeThetaDistributionLevel θ) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ r := by
  intro N
  let η : ℝ := (η₀ + θ / 3) / 2
  have hη_gt_η₀ : η₀ < η := by dsimp [η]; linarith
  have hη_lt_θ3 : η < θ / 3 := by dsimp [η]; linarith
  have hη_pos : 0 < η := lt_trans hη₀_pos hη_gt_η₀
  let c : ℝ := (η + θ / 3) / 2
  have hc_gt_η : η < c := by dsimp [c]; linarith
  have hc_lt_θ3 : c < θ / 3 := by dsimp [c]; linarith
  have hc_pos : 0 < c := lt_trans hη_pos hc_gt_η
  let δ_sieve : ℝ := c - η
  have hδ_pos : 0 < δ_sieve := sub_pos.mpr hc_gt_η
  let ε : ℝ := θ - (η + 2 * c)
  have hε_pos : 0 < ε := by dsimp [ε, c, η]; linarith
  have hr_η_gt1 : 1 < ((r + 1 : ℕ) : ℝ) * η := by
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  let δ_r : ℝ := ((r + 1 : ℕ) : ℝ) * η - 1
  have hδ_r_pos : 0 < δ_r := sub_pos.mpr hr_η_gt1
  let δ_rough : ℝ := η - η₀
  have hδ_rough_pos : 0 < δ_rough := sub_pos.mpr hη_gt_η₀
  -- Step 1: Choose fixed `w ≥ 5` so that `(1 + 2 / √w) * (1 + 1 / w) * η ≤ c - δ_sieve / 2`
  obtain ⟨w, hw5, hw_ge_sq⟩ : ∃ w : ℕ, 5 ≤ w ∧ (10 * η / δ_sieve) ^ 2 ≤ (w : ℝ) := by
    obtain ⟨w_raw, hw_raw⟩ := exists_nat_gt ((10 * η / δ_sieve) ^ 2)
    exact ⟨max 5 w_raw, le_max_left 5 w_raw,
      le_trans (le_of_lt hw_raw) (by exact_mod_cast le_max_right 5 w_raw)⟩
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_w_ge1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ w))
  have hsqrt_w_pos : 0 < Real.sqrt (w : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_w_ge1
  have hw_sieve_factor :
      (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * η ≤ c - δ_sieve / 2 := by
    have h10_le_sq : 10 * η / δ_sieve ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hδ_pos))]
      exact Real.sqrt_le_sqrt hw_ge_sq
    have h5_le : (5 * η) / Real.sqrt (w : ℝ) ≤ δ_sieve / 2 := by
      rw [div_le_iff₀ hsqrt_w_pos]
      have h1 := (div_le_iff₀ hδ_pos).mp h10_le_sq
      nlinarith
    let t : ℝ := 1 / Real.sqrt (w : ℝ)
    have ht_pos : 0 < t := one_div_pos.mpr hsqrt_w_pos
    have ht_le1 : t ≤ 1 := (div_le_one hsqrt_w_pos).mpr hsqrt_w_ge1
    have h2t : 2 / Real.sqrt (w : ℝ) = 2 * t := by dsimp [t]; ring
    have ht_sq : 1 / (w : ℝ) = t ^ 2 := by
      dsimp [t]
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hw_pos_r)]
    have hprod_le_15 : (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) ≤ 1 + 5 * t := by
      rw [h2t, ht_sq]
      nlinarith [sq_nonneg t]
    have hmul_η : (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * η ≤ η + (5 * η) / Real.sqrt (w : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le_15 (le_of_lt hη_pos)
      have h2 : (1 + 5 * t) * η = η + (5 * η) / Real.sqrt (w : ℝ) := by dsimp [t]; ring
      linarith
    dsimp [δ_sieve] at h5_le ⊢
    linarith
  -- Step 2: Set `W = ∏_{2 ≤ p ≤ w, Prime p} p` (as opaque `W` via `hW_eq`) and `b₀ = W - 1`
  let P_w := (Finset.Icc 2 w).filter Nat.Prime
  obtain ⟨W, hW_eq⟩ : ∃ W : ℕ, W = ∏ p ∈ P_w, p := ⟨_, rfl⟩
  let b₀ : ℕ := W - 1
  have h2_mem : 2 ∈ P_w :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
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
  -- Step 3: Invoke `PrimeThetaDistributionLevel θ` at `A = 85` and auxiliary log-power bounds
  obtain ⟨B_BV, hB_nn, C_BV, hC_BV_pos, hBV_all⟩ := hDist 85 (by norm_num)
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by linarith : 0 < ε / 2)
  obtain ⟨C_tail, hCtail_pos, hCtail_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := 2) (by norm_num) (by linarith : 0 < δ_sieve / 2)
  -- Step 4: Assemble master scale `X ≥ max N ...` with zero `max` `let`-bindings in the remaining context
  let K_mod : ℝ := (W : ℝ) * C_B * (4 * (W : ℝ)) ^ (ε / 2)
  have hK_mod_pos : 0 < K_mod :=
    mul_pos (mul_pos hW_pos_r hCB_pos)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) hW_pos_r) _)
  let K_E : ℝ := 4 * (2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))
  let C_const_sieve : ℝ :=
    ((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W +
      3 * ((W.totient : ℝ) / (W : ℝ)) * Real.log 4 + 384 * C_tail + 1
  have hC_const_pos : 0 < C_const_sieve := by
    dsimp [C_const_sieve]
    have := totientAsymptoticConst_pos hW_pos
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  let C_sub_sieve : ℝ := 240 * totientAsymptoticConst W + 1
  have hC_sub_pos : 0 < C_sub_sieve := by
    dsimp [C_sub_sieve]; have := totientAsymptoticConst_pos hW_pos; positivity
  let K_rough : ℝ := 2 * (3 * (W : ℝ)) ^ η₀ + 1
  have hK_rough_pos : 0 < K_rough := by
    dsimp [K_rough]
    have : 0 < (3 * (W : ℝ)) ^ η₀ := Real.rpow_pos_of_pos (by positivity) η₀
    linarith only [this]
  let K_omega : ℝ := 4 * (W : ℝ) + 1
  have hK_omega_pos : 0 < K_omega := by dsimp [K_omega]; positivity
  obtain ⟨X, hX4, hXN, hlogX_ge2, hC1_le_log, hlog4W_le_log,
      hL2_1, hL2_2, hL3_1, hL3_2, hL4_left, hL4_right, hL5_left, hL5_rough, hL5_omega⟩ :
      ∃ X : ℕ, 4 ≤ X ∧ N ≤ X ∧
        2 ≤ Real.log (X : ℝ) ∧
        totientAsymptoticConst 1 ≤ Real.log (X : ℝ) ∧
        Real.log (4 * (W : ℝ)) ≤ Real.log (X : ℝ) ∧
        Real.log ((w + 2 : ℕ) : ℝ) / η ≤ Real.log (X : ℝ) ∧
        Real.log 4 / (δ_sieve / 2) ≤ Real.log (X : ℝ) ∧
        Real.log K_mod / (ε / 2) ≤ Real.log (X : ℝ) ∧
        Real.log 2 / (ε / 2) ≤ Real.log (X : ℝ) ∧
        C_const_sieve / (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) ≤ Real.log (X : ℝ) ∧
        (C_sub_sieve / (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8))) ^ 2 ≤ Real.log (X : ℝ) ∧
        (8 * K_E + 1) / (δ_sieve / 4) ≤ Real.log (X : ℝ) ∧
        Real.log K_rough / δ_rough ≤ Real.log (X : ℝ) ∧
        Real.log K_omega / δ_r ≤ Real.log (X : ℝ) := by
    let L_1 : ℝ := max 2 (max (totientAsymptoticConst 1) (Real.log (4 * (W : ℝ))))
    let L_2 : ℝ := max (Real.log ((w + 2 : ℕ) : ℝ) / η) (Real.log 4 / (δ_sieve / 2))
    let L_3 : ℝ := max (Real.log K_mod / (ε / 2)) (Real.log 2 / (ε / 2))
    let L_4 : ℝ := max
      (C_const_sieve / (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)))
      ((C_sub_sieve / (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8))) ^ 2)
    let L_5 : ℝ := max
      ((8 * K_E + 1) / ((δ_sieve / 4)))
      (max (Real.log K_rough / δ_rough) (Real.log K_omega / δ_r))
    let L_master : ℝ := max (max L_1 L_2) (max L_3 (max L_4 L_5))
    obtain ⟨X_raw, hX_raw⟩ := exists_nat_gt (max ((max 4 N : ℕ) : ℝ) (Real.exp L_master))
    let X₀ : ℕ := max X_raw (max 4 N)
    have hlog_gt : L_master < Real.log (X₀ : ℝ) := by
      have hexp_lt : Real.exp L_master < (X₀ : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hX_raw (by exact_mod_cast le_max_left X_raw (max 4 N)))
      rw [← Real.log_exp L_master]
      exact Real.log_lt_log (Real.exp_pos L_master) hexp_lt
    have h1 : L_1 ≤ Real.log (X₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_gt)
    have h2 : L_2 ≤ Real.log (X₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_gt)
    have h3 : L_3 ≤ Real.log (X₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt)
    have h4 : L_4 ≤ Real.log (X₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt)
    have h5 : L_5 ≤ Real.log (X₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt)
    exact ⟨X₀,
      le_trans (le_max_left 4 N) (le_max_right X_raw _),
      le_trans (le_max_right 4 N) (le_max_right X_raw _),
      le_trans (le_max_left 2 _) h1,
      le_trans (le_trans (le_max_left _ _) (le_max_right 2 _)) h1,
      le_trans (le_trans (le_max_right _ _) (le_max_right 2 _)) h1,
      le_trans (le_max_left _ _) h2,
      le_trans (le_max_right _ _) h2,
      le_trans (le_max_left _ _) h3,
      le_trans (le_max_right _ _) h3,
      le_trans (le_max_left _ _) h4,
      le_trans (le_max_right _ _) h4,
      le_trans (le_max_left _ _) h5,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h5,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h5⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge2]
  let L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hlogX_pos]
  have hC1_le_LX : totientAsymptoticConst 1 ≤ L_X := by dsimp [L_X]; linarith only [hC1_le_log]
  have hlog4W_le_LX : Real.log (4 * (W : ℝ)) ≤ L_X := by dsimp [L_X]; linarith only [hlog4W_le_log]
  -- Step 5: Define scales `z = ⌊X^η⌋` and `R = ⌊X^c⌋` and verify `5 ≤ w ≤ z ≤ R` and `z * R^2 < X`
  let z : ℕ := Nat.floor ((X : ℝ) ^ η)
  let R : ℕ := Nat.floor ((X : ℝ) ^ c)
  have hXη_ge_w2 : ((w + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ η := by
    have h2 : Real.log ((w + 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) * η :=
      (div_le_iff₀ hη_pos).mp hL2_1
    conv_lhs => rw [← Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < w + 2))]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h2
  have hw_le_z : w ≤ z := by
    have h1 : w + 2 ≤ z := (Nat.le_floor_iff (le_of_lt (Real.rpow_pos_of_pos hX_pos η))).mpr hXη_ge_w2
    omega
  have hz_ge2 : 2 ≤ z := by omega
  have hz_ge1 : 1 ≤ z := by omega
  have hz_le_Xη : (z : ℝ) ≤ (X : ℝ) ^ η :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos η))
  have hz_half_Xη : (1 / 2 : ℝ) * (X : ℝ) ^ η ≤ (z : ℝ) := by
    have hlt : (X : ℝ) ^ η - 1 < (z : ℝ) := Nat.sub_one_lt_floor ((X : ℝ) ^ η)
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ η :=
      le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2
    linarith only [hlt, hge2]
  have hz_le_R : z ≤ R :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_of_lt hc_gt_η))
  have hR_ge1 : 1 ≤ R := le_trans hz_ge1 hz_le_R
  have hR_le_Xc : (R : ℝ) ≤ (X : ℝ) ^ c :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
  have hXc_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ c :=
    le_trans (le_trans (by exact_mod_cast (by omega : 2 ≤ w + 2)) hXη_ge_w2)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_of_lt hc_gt_η))
  have hR_half_Xc : (1 / 2 : ℝ) * (X : ℝ) ^ c ≤ (R : ℝ) := by
    have hlt : (X : ℝ) ^ c - 1 < (R : ℝ) := Nat.sub_one_lt_floor ((X : ℝ) ^ c)
    linarith only [hlt, hXc_ge2]
  have hXδ2_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (δ_sieve / 2) := by
    have h2 : Real.log 4 ≤ Real.log (X : ℝ) * (δ_sieve / 2) :=
      (div_le_iff₀ (by linarith only [hδ_pos] : 0 < δ_sieve / 2)).mp hL2_2
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h2
  have hXδ_ge16 : (16 : ℝ) ≤ (X : ℝ) ^ δ_sieve := by
    have hsq : (4 : ℝ) ^ 2 ≤ ((X : ℝ) ^ (δ_sieve / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hXδ2_ge4 2
    rw [← Real.rpow_natCast ((X : ℝ) ^ (δ_sieve / 2)) 2, ← Real.rpow_mul (le_of_lt hX_pos)] at hsq
    have he : (δ_sieve / 2) * ((2 : ℕ) : ℝ) = δ_sieve := by push_cast; ring
    rw [he] at hsq
    linarith only [hsq]
  have hRz_sqrt_ge :
      (1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2) ≤ Real.sqrt ((R / z : ℕ) : ℝ) := by
    have hRz_quot : (1 / 2 : ℝ) * (X : ℝ) ^ δ_sieve ≤ (R : ℝ) / (z : ℝ) := by
      have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_ge1
      rw [le_div_iff₀ hz_pos_r]
      calc (1 / 2 : ℝ) * (X : ℝ) ^ δ_sieve * (z : ℝ)
          ≤ (1 / 2 : ℝ) * (X : ℝ) ^ δ_sieve * (X : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hz_le_Xη (by positivity)
        _ = (1 / 2 : ℝ) * ((X : ℝ) ^ δ_sieve * (X : ℝ) ^ η) := by ring
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ c := by
            rw [← Real.rpow_add hX_pos]; congr 2; dsimp [δ_sieve]; ring
        _ ≤ (R : ℝ) := hR_half_Xc
    have hdiv_lt : R < z * (R / z + 1) := by
      calc R = z * (R / z) + R % z := (Nat.div_add_mod R z).symm
        _ < z * (R / z) + z := Nat.add_lt_add_left (Nat.mod_lt R hz_ge1) _
        _ = z * (R / z + 1) := by rw [Nat.mul_add, mul_one]
    have hRz_sub1 : (R : ℝ) / (z : ℝ) - 1 ≤ ((R / z : ℕ) : ℝ) := by
      have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_ge1
      have hcast : (R : ℝ) ≤ (((R / z : ℕ) : ℝ) + 1) * (z : ℝ) := by
        have h1 : (R : ℝ) ≤ (z : ℝ) * (((R / z : ℕ) : ℝ) + 1) := by
          exact_mod_cast le_of_lt hdiv_lt
        linarith only [h1, mul_comm (z : ℝ) (((R / z : ℕ) : ℝ) + 1)]
      have hd := (div_le_iff₀ hz_pos_r).mpr hcast
      linarith only [hd]
    have hRz_ge_quarter : (1 / 4 : ℝ) * (X : ℝ) ^ δ_sieve ≤ ((R / z : ℕ) : ℝ) := by
      linarith only [hRz_quot, hRz_sub1, hXδ_ge16]
    have hlhs_sq :
        ((1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2)) ^ 2 = (1 / 4 : ℝ) * (X : ℝ) ^ δ_sieve := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (δ_sieve / 2)) 2,
        ← Real.rpow_mul (le_of_lt hX_pos)]
      have he : (δ_sieve / 2) * ((2 : ℕ) : ℝ) = δ_sieve := by push_cast; ring
      rw [he]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2)), hlhs_sq]
    exact Real.sqrt_le_sqrt hRz_ge_quarter
  -- Bound `M := z * R^2` and show `W * M ≤ Y₁` and `M ≤ X`
  let M : ℕ := z * R ^ 2
  have hM1 : 1 ≤ M := Nat.mul_pos hz_ge1 (by rw [sq]; exact Nat.mul_pos hR_ge1 hR_ge1)
  have hM_le_Xθ_sub : (M : ℝ) ≤ (X : ℝ) ^ (θ - ε) := by
    have hcast : (M : ℝ) = (z : ℝ) * (R : ℝ) ^ 2 := by dsimp [M]; push_cast; rfl
    rw [hcast]
    have hR2_le : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 * c) := by
      calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xc 2
        _ = (X : ℝ) ^ (2 * c) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
            congr 1; push_cast; ring
    calc (z : ℝ) * (R : ℝ) ^ 2
        ≤ (X : ℝ) ^ η * (X : ℝ) ^ (2 * c) :=
          mul_le_mul hz_le_Xη hR2_le (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hX_pos η))
      _ = (X : ℝ) ^ (η + 2 * c) := (Real.rpow_add hX_pos η (2 * c)).symm
      _ = (X : ℝ) ^ (θ - ε) := by congr 1; dsimp [ε]; ring
  have hXε2_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) * (ε / 2) :=
      (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 2)).mp hL3_2
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h2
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
        _ ≤ z * (R * R) := Nat.mul_le_mul hz_ge1 (Nat.mul_le_mul_left R hR_ge1)
    exact_mod_cast le_trans h1 hM_le_X
  -- Step 6: Lower-bound the sieve quadratic-form gap `𝒬_main - ∑_{q ∈ Q_primes} 𝒬_div(q)`!
  let lam := shiftedSelberg1DLambda R W
  obtain ⟨Q_primes, hQ_primes_eq⟩ :
      ∃ Q_primes : Finset ℕ, Q_primes = (Finset.Ioc w z).filter Nat.Prime := ⟨_, rfl⟩
  have hQ_main_lo :
      ((W.totient : ℝ) / (W : ℝ)) * c * Real.log (X : ℝ) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log 2 + totientAsymptoticConst W) ≤
        shiftedSelberg1DQuadraticForm R W lam := by
    have h1 := (shiftedSelberg1DQuadraticForm_diagonalization (R := R) h2W).2
    have h2 := (abs_le.mp (sqfree_coprime_inv_totient_log_approx hW_pos
      (by exact_mod_cast hR_ge1 : (1 : ℝ) ≤ (R : ℝ)))).1
    have hlogR_lo : c * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (R : ℝ) := by
      have hpos : 0 < (1 / 2 : ℝ) * (X : ℝ) ^ c :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c)
      have hl := Real.log_le_log hpos hR_half_Xc
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c)),
        Real.log_rpow hX_pos c, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
      linarith only [hl]
    have hmul_W :
        ((W.totient : ℝ) / (W : ℝ)) * (c * Real.log (X : ℝ) - Real.log 2) ≤
          ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlogR_lo (le_of_lt htotW_ratio_pos)
    dsimp [lam]
    linarith only [h1, h2, hmul_W]
  -- Upper-bound `∑_{q ∈ Q_primes} shiftedSelberg1DPrimeDivForm R W q lam`
  have hQ_div_pt : ∀ q ∈ Q_primes,
      shiftedSelberg1DPrimeDivForm R W q lam ≤
        (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
          (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
            8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (1 / ((q : ℝ) - 1))) := by
    intro q hq
    rw [hQ_primes_eq] at hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    rcases Finset.mem_Ioc.mp hq_ioc with ⟨hq_gt_w, hq_le_z⟩
    have hq_le_R : q ≤ R := le_trans hq_le_z hz_le_R
    have hq_cpW : Nat.Coprime q W := by
      rw [hW_eq]
      refine Nat.Coprime.prod_right fun p hp_mem => ?_
      have hp_le_w : p ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
      exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
        have heq := (hp_pr.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one
        omega
    have hq_mem : q ∈ sqfreeCoprimeFinset R W :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_R⟩, hq_pr.squarefree, hq_cpW⟩
    rw [shiftedSelberg1DPrimeDivForm_diagonalization h2W hq_pr hq_mem]
    have hstrip := sum_inv_totientMinusTwo_strip_le hw5 hR_ge1 hq_pr.one_le hq_le_R hW_eq
    have hRz_le_Rq : R / z ≤ R / q := Nat.div_le_div_left hq_le_z hq_pr.pos
    have hsqrt_Rq_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2) ≤ Real.sqrt ((R / q : ℕ) : ℝ) :=
      le_trans hRz_sqrt_ge (Real.sqrt_le_sqrt (by exact_mod_cast hRz_le_Rq))
    have hCR_le_2LX : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
      dsimp [L_X] at hC1_le_LX ⊢
      linarith only [hC1_le_LX, hlogR_le]
    have htail_le :
        2 * (totientAsymptoticConst 1 + Real.log (R : ℝ)) / Real.sqrt ((R / q : ℕ) : ℝ) ≤
          8 * L_X / (X : ℝ) ^ (δ_sieve / 2) := by
      have hden_pos : 0 < (1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _)
      calc 2 * (totientAsymptoticConst 1 + Real.log (R : ℝ)) / Real.sqrt ((R / q : ℕ) : ℝ)
          ≤ 2 * (2 * L_X) / ((1 / 2 : ℝ) * (X : ℝ) ^ (δ_sieve / 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hCR_le_2LX (by norm_num)) hden_pos hsqrt_Rq_ge
        _ = 8 * L_X / (X : ℝ) ^ (δ_sieve / 2) := by field_simp; ring
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith only [h2q]
    have hcomb :
        (1 / ((q : ℝ) - 1)) *
            (∑ u ∈ (sqfreeCoprimeFinset R (q * W)).filter (fun u => R < q * u),
              (1 / totientMinusTwo u)) ≤
          (1 / ((q : ℝ) - 1)) *
            ((1 + 2 / Real.sqrt (w : ℝ)) *
              (((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) + 2 * totientAsymptoticConst W) +
              8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) :=
      mul_le_mul_of_nonneg_left (le_trans hstrip (add_le_add le_rfl htail_le))
        (one_div_nonneg.mpr (le_of_lt hq1_pos))
    linarith only [hcomb,
      show (1 / ((q : ℝ) - 1)) *
          ((1 + 2 / Real.sqrt (w : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * Real.log (q : ℝ) + 2 * totientAsymptoticConst W) +
            8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) =
        (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
          (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
            8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (1 / ((q : ℝ) - 1))) by ring]
  have hQ_gap_lo :
      ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 4) * Real.log (X : ℝ) ≤
        shiftedSelberg1DQuadraticForm R W lam -
          ∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam := by
    have hlogz_le : Real.log (z : ℝ) ≤ η * Real.log (X : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log ((X : ℝ) ^ η) :=
            Real.log_le_log (Nat.cast_pos.mpr hz_ge1) hz_le_Xη
        _ = η * Real.log (X : ℝ) := Real.log_rpow hX_pos η
    have hw_1_2_le3 : (1 + 2 / Real.sqrt (w : ℝ)) ≤ 3 := by
      have h1 : 2 / Real.sqrt (w : ℝ) ≤ 2 :=
        (div_le_iff₀ hsqrt_w_pos).mpr (by linarith only [hsqrt_w_ge1])
      linarith only [h1]
    have hfirst_sum :
        (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            (∑ q ∈ Q_primes, Real.log (q : ℝ) / ((q : ℝ) - 1)) ≤
          ((W.totient : ℝ) / (W : ℝ)) * (c - δ_sieve / 2) * Real.log (X : ℝ) +
            3 * ((W.totient : ℝ) / (W : ℝ)) * Real.log 4 := by
      have h1 := sum_prime_log_div_pred_Ioc_le (by omega : 1 ≤ w) hz_ge1
      rw [← hQ_primes_eq] at h1
      have h2 :
          (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * Real.log 4 ≤ 3 * Real.log 4 := by
        have hsqrt5_ge2 : (2 : ℝ) ≤ Real.sqrt (w : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ w))
        have h2w_le1 : 2 / Real.sqrt (w : ℝ) ≤ 1 := (div_le_one hsqrt_w_pos).mpr hsqrt5_ge2
        have h1w_half : 1 / (w : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ w))
        have h2w_nn : 0 ≤ 2 / Real.sqrt (w : ℝ) := div_nonneg (by norm_num) (le_of_lt hsqrt_w_pos)
        have h1w_nn : 0 ≤ 1 / (w : ℝ) := one_div_nonneg.mpr (le_of_lt hw_pos_r)
        have hprod3 : (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) ≤ 3 := by
          nlinarith only [h2w_le1, h1w_half, h2w_nn, h1w_nn]
        exact mul_le_mul_of_nonneg_right hprod3 (Real.log_nonneg (by norm_num))
      calc (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
              (∑ q ∈ Q_primes, Real.log (q : ℝ) / ((q : ℝ) - 1))
          ≤ (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
              ((1 + 1 / (w : ℝ)) * (Real.log (z : ℝ) + Real.log 4)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
              ((1 + 1 / (w : ℝ)) * (η * Real.log (X : ℝ) + Real.log 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith only [hlogz_le]) (by positivity)) (by positivity)
        _ = ((W.totient : ℝ) / (W : ℝ)) *
              (((1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * η) * Real.log (X : ℝ) +
                (1 + 2 / Real.sqrt (w : ℝ)) * (1 + 1 / (w : ℝ)) * Real.log 4) := by ring
        _ ≤ ((W.totient : ℝ) / (W : ℝ)) *
              ((c - δ_sieve / 2) * Real.log (X : ℝ) + 3 * Real.log 4) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right hw_sieve_factor (le_of_lt hlogX_pos)) h2)
              (le_of_lt htotW_ratio_pos)
        _ = ((W.totient : ℝ) / (W : ℝ)) * (c - δ_sieve / 2) * Real.log (X : ℝ) +
              3 * ((W.totient : ℝ) / (W : ℝ)) * Real.log 4 := by ring
    -- Bound `∑_{q ∈ Q_primes} 1 / (q - 1) ≤ 8 * (1 + ln(2 * ln X)) ≤ 40 * √(ln X)` and `≤ 48 * L_X`
    have hinv_sum_raw :
        (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
          8 * (1 + Real.log (2 * Real.log (X : ℝ))) := by
      have hsub3 : Q_primes ⊆ (Finset.Icc 3 z).filter Nat.Prime := by
        intro q hq
        rw [hQ_primes_eq] at hq
        rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hq_ioc).1; omega,
            (Finset.mem_Ioc.mp hq_ioc).2⟩, hq_pr⟩
      have hle_z := le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub3
          (fun q hq _ => one_div_nonneg.mpr (by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
            linarith only [this])))
        (sum_prime_inv_sub_one_le_eight_one_add_log hz_ge2)
      have hz_le_X : (z : ℝ) ≤ (X : ℝ) :=
        le_trans hz_le_Xη (le_trans
          (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hη_lt_θ3, hθ_le] : η ≤ 1))
          (by rw [Real.rpow_one]))
      have hlog2z_pos : 0 < 2 * Real.log (z : ℝ) :=
        mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hz_ge2))
      have hlog_mono :
          Real.log (2 * Real.log (z : ℝ)) ≤ Real.log (2 * Real.log (X : ℝ)) :=
        Real.log_le_log hlog2z_pos
          (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hz_ge1) hz_le_X)
            (by norm_num))
      linarith only [hle_z, hlog_mono]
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
      dsimp [L_X]; linarith only [hinv_sum_sqrt, hsq_le_log, hlogX_pos]
    have htail_prod_le :
        (8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
          384 * C_tail := by
      have hLX2 : L_X ^ 2 ≤ C_tail * (X : ℝ) ^ (δ_sieve / 2) := by
        have h := hCtail_bound (X : ℝ) hX_ge1
        have h2c : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2c, Real.rpow_natCast] at h
        exact h
      have hquot : L_X ^ 2 / (X : ℝ) ^ (δ_sieve / 2) ≤ C_tail :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mpr hLX2
      calc (8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1))
          ≤ (8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (48 * L_X) :=
            mul_le_mul_of_nonneg_left hinv_sum_LX (by positivity)
        _ = 384 * (L_X ^ 2 / (X : ℝ) ^ (δ_sieve / 2)) := by ring
        _ ≤ 384 * C_tail := mul_le_mul_of_nonneg_left hquot (by norm_num)
    have hsub_prod_le :
        (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
            (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) ≤
          ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) * Real.log (X : ℝ) := by
      have hcW_nn : 0 ≤ totientAsymptoticConst W := le_of_lt (totientAsymptoticConst_pos hW_pos)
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
                  rw [hQ_primes_eq] at hq
                  have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
                  linarith only [this]))
                (by positivity)
          _ ≤ C_sub_sieve * Real.sqrt (Real.log (X : ℝ)) := by
              have hsq_nn : 0 ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_nonneg _
              dsimp [C_sub_sieve]; nlinarith only [hsq_nn, hcW_nn]
      have hden_pos : 0 < ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) :=
        mul_pos htotW_ratio_pos (by linarith only [hδ_pos])
      have hsq_ge :
          C_sub_sieve / (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) ≤
            Real.sqrt (Real.log (X : ℝ)) := by
        rw [← Real.sqrt_sq (div_nonneg (le_of_lt hC_sub_pos) (le_of_lt hden_pos))]
        exact Real.sqrt_le_sqrt hL4_right
      have hmul_sq :
          C_sub_sieve * Real.sqrt (Real.log (X : ℝ)) ≤
            (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) * Real.log (X : ℝ) := by
        have hm := (div_le_iff₀ hden_pos).mp hsq_ge
        have hm2 := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (Real.log (X : ℝ)))
        calc C_sub_sieve * Real.sqrt (Real.log (X : ℝ))
            ≤ (Real.sqrt (Real.log (X : ℝ)) * (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8))) *
                Real.sqrt (Real.log (X : ℝ)) := hm2
          _ = (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) *
                (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) := by ring
          _ = (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) * Real.log (X : ℝ) := by
                rw [Real.mul_self_sqrt (le_of_lt hlogX_pos)]
      linarith only [h1, hmul_sq]
    have hconst_le :
        C_const_sieve ≤ ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) * Real.log (X : ℝ) := by
      have hden_pos : 0 < ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) :=
        mul_pos htotW_ratio_pos (by linarith only [hδ_pos])
      have hm := (div_le_iff₀ hden_pos).mp hL4_left
      linarith only [hm, show Real.log (X : ℝ) * (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8)) =
        ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) * Real.log (X : ℝ) by ring]
    have hsum_Q_div :
        (∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam) ≤
          ((W.totient : ℝ) / (W : ℝ)) * (c - δ_sieve / 2) * Real.log (X : ℝ) +
            3 * ((W.totient : ℝ) / (W : ℝ)) * Real.log 4 +
            ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) * Real.log (X : ℝ) +
            384 * C_tail := by
      calc (∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam)
          ≤ ∑ q ∈ Q_primes,
              ((1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
                  (Real.log (q : ℝ) / ((q : ℝ) - 1)) +
                (((1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) +
                  8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) * (1 / ((q : ℝ) - 1)))) :=
            Finset.sum_le_sum hQ_div_pt
        _ = (1 + 2 / Real.sqrt (w : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
              (∑ q ∈ Q_primes, Real.log (q : ℝ) / ((q : ℝ) - 1)) +
            (1 + 2 / Real.sqrt (w : ℝ)) * (2 * totientAsymptoticConst W) *
              (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) +
            (8 * L_X / (X : ℝ) ^ (δ_sieve / 2)) *
              (∑ q ∈ Q_primes, (1 : ℝ) / ((q : ℝ) - 1)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ ≤ (((W.totient : ℝ) / (W : ℝ)) * (c - δ_sieve / 2) * Real.log (X : ℝ) +
              3 * ((W.totient : ℝ) / (W : ℝ)) * Real.log 4) +
            ((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 8) * Real.log (X : ℝ) +
            384 * C_tail :=
            add_le_add (add_le_add hfirst_sum hsub_prod_le) htail_prod_le
        _ = _ := by ring
    dsimp [C_const_sieve] at hconst_le
    linarith only [hQ_main_lo, hsum_Q_div, hconst_le]
  -- Step 7: Bound the combined progression error `2 * Λ_max ^ 2 * (Err Y₂ + Err Y₁)` via `hBV_all`!
  let Λ_max : ℝ := (2 * L_X) ^ 5
  have hΛ_nn : 0 ≤ Λ_max := by dsimp [Λ_max]; positivity
  have hlam_le : ∀ d : ℕ, |lam d| ≤ Λ_max := by
    intro d
    have h1 := abs_shiftedSelberg1DLambda_le hR_ge1 h2W d
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
    have hCR_le : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
      dsimp [L_X] at hC1_le_LX ⊢; linarith only [hC1_le_LX, hlogR_le]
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
        (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 2)).mp hL3_1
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
        _ = K_mod * ((X : ℝ) ^ (θ - ε) * (X : ℝ) ^ (ε / 2)) := by dsimp [K_mod]; ring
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
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hθ_le, hε_pos])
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
          dsimp [L_X]; linarith only [this]) 64
    have hY₂W_le : Y₂ / (W : ℝ) ≤ 4 * (X : ℝ) :=
      (div_le_iff₀ hW_pos_r).mpr (by linarith only [hY₂_hi])
    have hlogY₂_le : totientAsymptoticConst 1 + 3 * Real.log Y₂ ≤ 7 * L_X := by
      have hl : Real.log Y₂ ≤ Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) := by
        calc Real.log Y₂ ≤ Real.log (4 * (W : ℝ) * (X : ℝ)) :=
              Real.log_le_log (lt_of_lt_of_le hX_pos (le_trans hY₁_lo hY₁_le_Y₂)) hY₂_hi
          _ = Real.log (4 * (W : ℝ)) + Real.log (X : ℝ) :=
              Real.log_mul (by positivity) (ne_of_gt hX_pos)
      dsimp [L_X] at hC1_le_LX hlog4W_le_LX ⊢
      linarith only [hl, hC1_le_LX, hlog4W_le_LX, hlogX_pos]
    have hBV_Y := hBV_at_Y Y hXY (le_trans hYY₂ hY₂_hi)
    have hLX_le_Y : L_X ≤ 1 + Real.log Y := by
      have : Real.log (X : ℝ) ≤ Real.log Y := Real.log_le_log hX_pos hXY
      dsimp [L_X]; linarith only [this]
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
        dsimp [Λ_max]
        rw [← pow_mul, mul_pow]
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
        have hpow85 : L_X ^ 20 * L_X ^ 64 * L_X = L_X ^ 85 := by ring
        field_simp
        ring
      rwa [hcancel85] at hmul20
    have hlhs_nn : 0 ≤ Λ_max ^ 2 * Err Y :=
      mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (maxChebyshevThetaAPError_nonneg _ _))
    have hrhs_nn : 0 ≤ ((2 : ℝ) ^ 10 * Real.sqrt (112 * C_BV * (W : ℝ))) * (X : ℝ) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hErr_sq
  -- Step 8: Deduce `0 < S_main - ∑_{q ∈ Q_primes} S_3(q)` and extract our prime `p = W * m + b₀`!
  let mPrimeLog : ℕ → ℝ := fun m =>
    if Nat.Prime (W * m + b₀) then Real.log ((W * m + b₀ : ℕ) : ℝ) else 0
  rcases shiftedSelberg1D_progression_main_and_primeDiv_approx
    hw5 hw_le_z hR_ge1 hX1 hW_eq hΛ_nn hlam_le (X := X) with ⟨hS_main_approx, hS_div_approx⟩
  rw [← hQ_primes_eq] at hS_div_approx
  let S_main := ∑ m ∈ Finset.Icc X (2 * X),
    shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m
  let S_div := ∑ q ∈ Q_primes,
    ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
      shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m
  have hmain_lo :
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (shiftedSelberg1DQuadraticForm R W lam -
            ∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam) ≥
        (δ_sieve / 4) * (X : ℝ) * Real.log (X : ℝ) := by
    have hWX_le : ((W * X : ℕ) : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hquot :
        ((W : ℝ) / (W.totient : ℝ)) * (X : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ) := by
      have h1 : ((W : ℝ) / (W.totient : ℝ)) * (X : ℝ) = ((W * X : ℕ) : ℝ) / (W.totient : ℝ) := by
        push_cast; ring
      rw [h1]
      exact div_le_div_of_nonneg_right hWX_le (le_of_lt htotW_pos)
    have hcancel_W :
        (((W : ℝ) / (W.totient : ℝ)) * (X : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 4) * Real.log (X : ℝ)) =
          (δ_sieve / 4) * (X : ℝ) * Real.log (X : ℝ) := by
      have hW_ne : (W : ℝ) ≠ 0 := ne_of_gt hW_pos_r
      have htot_ne : (W.totient : ℝ) ≠ 0 := ne_of_gt htotW_pos
      field_simp
    calc (δ_sieve / 4) * (X : ℝ) * Real.log (X : ℝ)
        = (((W : ℝ) / (W.totient : ℝ)) * (X : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * (δ_sieve / 4) * Real.log (X : ℝ)) := hcancel_W.symm
      _ ≤ (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (shiftedSelberg1DQuadraticForm R W lam -
              ∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam) :=
          mul_le_mul hquot hQ_gap_lo (by positivity) (by positivity)
  have herr_tot_lt :
      2 * Λ_max ^ 2 * (Err Y₂ + Err Y₁) < (δ_sieve / 4) * (X : ℝ) * Real.log (X : ℝ) := by
    have he₂ := hErr_bound Y₂ (le_trans hY₁_lo hY₁_le_Y₂) le_rfl (le_trans hWM_le_Y₁ hY₁_le_Y₂)
    have he₁ := hErr_bound Y₁ hY₁_lo hY₁_le_Y₂ hWM_le_Y₁
    have hsum_KE : 2 * Λ_max ^ 2 * (Err Y₂ + Err Y₁) ≤ K_E * (X : ℝ) := by
      dsimp [K_E]; linarith only [he₂, he₁]
    have hKE_lt : K_E < (δ_sieve / 4) * Real.log (X : ℝ) := by
      have hm := (div_le_iff₀ (by linarith only [hδ_pos] : 0 < δ_sieve / 4)).mp hL5_left
      have hKE_nn : 0 ≤ K_E := by dsimp [K_E]; positivity
      nlinarith only [hm, hKE_nn]
    nlinarith only [hsum_KE, mul_lt_mul_of_pos_right hKE_lt hX_pos]
  have hdiff_pos : 0 < S_main - S_div := by
    have hb1 := (abs_le.mp hS_main_approx).1
    have hb2 := (abs_le.mp hS_div_approx).2
    change -(Λ_max ^ 2 * (Err Y₂ + Err Y₁)) ≤ S_main -
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * shiftedSelberg1DQuadraticForm R W lam at hb1
    change S_div - (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
      (∑ q ∈ Q_primes, shiftedSelberg1DPrimeDivForm R W q lam) ≤
      Λ_max ^ 2 * (Err Y₂ + Err Y₁) at hb2
    linarith only [hb1, hb2, hmain_lo, herr_tot_lt]
  -- Rewrite `S_main - S_div` as a single sum over `m ∈ Finset.Icc X (2 * X)`
  have hS_div_swap :
      S_div = ∑ m ∈ Finset.Icc X (2 * X),
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
          ((Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2))).card : ℝ) := by
    change (∑ q ∈ Q_primes,
      ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => q ∣ (W * m + b₀ + 2)),
        shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) = _
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hite : ∀ q : ℕ,
        (if q ∣ W * m + b₀ + 2 then
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m else 0) =
        (shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m) *
          (if q ∣ W * m + b₀ + 2 then (1 : ℝ) else 0) := by
      intro q; split_ifs <;> ring
    simp_rw [hite, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiff_sum :
      S_main - S_div =
        ∑ m ∈ Finset.Icc X (2 * X),
          shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
            (1 - ((Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2))).card : ℝ)) := by
    rw [hS_div_swap]
    dsimp [S_main]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdiff_sum] at hdiff_pos
  obtain ⟨m, hm_icc, hm_term_pos⟩ :
      ∃ m ∈ Finset.Icc X (2 * X),
        0 < shiftedSelberg1DWeight R W lam (W * m + b₀ + 2) * mPrimeLog m *
          (1 - ((Q_primes.filter (fun q => q ∣ (W * m + b₀ + 2))).card : ℝ)) := by
    by_contra hall
    push_neg at hall
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hdiff_pos (Finset.sum_nonpos hall))
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
  let p : ℕ := W * m + b₀
  have hp_ge_N : N ≤ p := by
    dsimp [p, b₀]
    have : 1 * m ≤ W * m := Nat.mul_le_mul_right m hW_pos
    omega
  have hw_nn : 0 ≤ shiftedSelberg1DWeight R W lam (p + 2) := sq_nonneg _
  have hmPL_nn : 0 ≤ mPrimeLog m := by
    dsimp [mPrimeLog]
    split_ifs with hpr
    · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
    · exact le_rfl
  have hp_prime : Nat.Prime p := by
    by_contra hnot_pr
    have h0 : mPrimeLog m = 0 := if_neg hnot_pr
    rw [h0, mul_zero, zero_mul] at hm_term_pos
    exact lt_irrefl _ hm_term_pos
  have hcard_zero : (Q_primes.filter (fun q => q ∣ (p + 2))).card = 0 := by
    by_contra hne0
    have hge1 : 1 ≤ (Q_primes.filter (fun q => q ∣ (p + 2))).card := Nat.pos_of_ne_zero hne0
    have h1_sub_np : 1 - ((Q_primes.filter (fun q => q ∣ (p + 2))).card : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ ((Q_primes.filter (fun q => q ∣ (p + 2))).card : ℝ) := by exact_mod_cast hge1
      linarith only [this]
    have hnp :
        shiftedSelberg1DWeight R W lam (p + 2) * mPrimeLog m *
            (1 - ((Q_primes.filter (fun q => q ∣ (p + 2))).card : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw_nn hmPL_nn) h1_sub_np
    exact not_lt_of_ge hnp hm_term_pos
  -- Show `z < (p + 2).minFac`!
  have hz_lt_minFac : z < (p + 2).minFac := by
    let q₀ := (p + 2).minFac
    have hq₀_pr : Nat.Prime q₀ :=
      Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_pos p)))
    have hq₀_dvd : q₀ ∣ (p + 2) := Nat.minFac_dvd (p + 2)
    by_contra hle_z
    push_neg at hle_z
    by_cases hle_w : q₀ ≤ w
    · have hq₀_Pw : q₀ ∈ P_w :=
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
      have hq₀_Q : q₀ ∈ Q_primes := by
        rw [hQ_primes_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₀_gt_w, hle_z⟩, hq₀_pr⟩
      have hq₀_mem : q₀ ∈ Q_primes.filter (fun q => q ∣ (p + 2)) :=
        Finset.mem_filter.mpr ⟨hq₀_Q, hq₀_dvd⟩
      have hpos_c : 0 < (Q_primes.filter (fun q => q ∣ (p + 2))).card :=
        Finset.card_pos.mpr ⟨q₀, hq₀_mem⟩
      exact absurd hcard_zero (ne_of_gt hpos_c)
  -- Show `(p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ)` and `primeOmega (p + 2) ≤ r`!
  have hW_le_WX : W ≤ W * X := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * X := Nat.mul_le_mul_left W hX1
  have hp_rough : (p : ℝ) ^ η₀ < ((p + 2).minFac : ℝ) := by
    have hp_le_3WX : (p : ℝ) ≤ 3 * (W : ℝ) * (X : ℝ) := by
      have hnat : p ≤ 3 * W * X := by
        dsimp [p, b₀]
        calc W * m + (W - 1)
            ≤ W * (2 * X) + W := Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1)
          _ ≤ W * (2 * X) + W * X := Nat.add_le_add_left hW_le_WX _
          _ = 3 * W * X := by ring
      calc (p : ℝ) ≤ ((3 * W * X : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 3 * (W : ℝ) * (X : ℝ) := by push_cast; ring
    have hKrough_le : K_rough ≤ (X : ℝ) ^ δ_rough := by
      have h2 : Real.log K_rough ≤ Real.log (X : ℝ) * δ_rough :=
        (div_le_iff₀ hδ_rough_pos).mp hL5_rough
      conv_lhs => rw [← Real.exp_log hK_rough_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have h3W_lt : (3 * (W : ℝ)) ^ η₀ < (1 / 2 : ℝ) * (X : ℝ) ^ δ_rough := by
      dsimp [K_rough] at hKrough_le
      linarith only [hKrough_le]
    calc (p : ℝ) ^ η₀
        ≤ (3 * (W : ℝ) * (X : ℝ)) ^ η₀ :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_3WX (le_of_lt hη₀_pos)
      _ = (3 * (W : ℝ)) ^ η₀ * (X : ℝ) ^ η₀ := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hX_pos)]
      _ < ((1 / 2 : ℝ) * (X : ℝ) ^ δ_rough) * (X : ℝ) ^ η₀ :=
          mul_lt_mul_of_pos_right h3W_lt (Real.rpow_pos_of_pos hX_pos η₀)
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ δ_rough * (X : ℝ) ^ η₀) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ η := by
          rw [← Real.rpow_add hX_pos]; congr 2; dsimp [δ_rough]; ring
      _ ≤ (z : ℝ) := hz_half_Xη
      _ < ((p + 2).minFac : ℝ) := by exact_mod_cast hz_lt_minFac
  have hp_omega : primeOmega (p + 2) ≤ r := by
    refine primeOmega_le_of_minFac_gt_of_lt_pow
      (Nat.succ_le_succ (Nat.zero_le (p + 1))) hz_lt_minFac ?_
    have hKomega_le : K_omega ≤ (X : ℝ) ^ δ_r := by
      have h2 : Real.log K_omega ≤ Real.log (X : ℝ) * δ_r :=
        (div_le_iff₀ hδ_r_pos).mp hL5_omega
      conv_lhs => rw [← Real.exp_log hK_omega_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.mpr h2
    have hp2_le_4WX : ((p + 2 : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
      have hnat : p + 2 ≤ 4 * W * X := by
        dsimp [p, b₀]
        calc W * m + (W - 1) + 2
            ≤ (W * (2 * X) + W) + W * X :=
              Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_left W hm_hi) (Nat.sub_le W 1))
                (le_trans hW_ge2 hW_le_WX)
          _ ≤ (W * (2 * X) + W * X) + W * X :=
              Nat.add_le_add_right (Nat.add_le_add_left hW_le_WX _) _
          _ = 4 * W * X := by ring
      calc ((p + 2 : ℕ) : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
    have hz1_gt : (X : ℝ) ^ η < ((z + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ((X : ℝ) ^ η)
    have hlt_r : ((p + 2 : ℕ) : ℝ) < (((z + 1) ^ (r + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      calc ((p + 2 : ℕ) : ℝ)
          ≤ 4 * (W : ℝ) * (X : ℝ) := hp2_le_4WX
        _ < K_omega * (X : ℝ) := by
            dsimp [K_omega]; linarith only [hX_pos]
        _ ≤ (X : ℝ) ^ δ_r * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hKomega_le (le_of_lt hX_pos)
        _ = (X : ℝ) ^ (δ_r + 1) := by
            rw [Real.rpow_add hX_pos, Real.rpow_one]
        _ = ((X : ℝ) ^ η) ^ (r + 1) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ η) (r + 1), ← Real.rpow_mul (le_of_lt hX_pos)]
            congr 1; dsimp [δ_r]; ring
        _ ≤ (((z + 1 : ℕ) : ℝ)) ^ (r + 1) :=
            pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos hX_pos η)) (le_of_lt hz1_gt) (r + 1)
    exact Nat.cast_lt.mp hlt_r
  exact ⟨p, hp_ge_N, hp_prime, hp_rough, hp_omega⟩

/-- **Chen-Type `(p, P_6)` Prime + `6`-Almost-Prime Twins from `BombieriVinogradovTheorem`**:
At `θ = 1 / 2` (`7 * (1 / 2) = 7 / 2 > 3`, roughness `η₀ = 2 / 13 ∈ (1 / 7, 1 / 6)`),
`BombieriVinogradovTheorem` yields infinitely many primes `p` such that
`(p + 2).minFac > p ^ (2 / 13)` and `primeOmega (p + 2) ≤ 6`. -/
theorem almostPrimeTwins_P6_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      (p : ℝ) ^ (2 / 13 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 6 :=
  almostPrimeTwins_of_primeThetaDistributionLevel
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBV

/-- **Chen-Type `(p, P_6)` Prime + `6`-Almost-Prime Twins Directly from `MellendijkBombieriVinogradov`
(`Challenge.bombieri_vinogradov`)**:
With **zero** auxiliary postulates, `MellendijkBombieriVinogradov` implies infinitely many primes `p`
such that `(p + 2).minFac > p ^ (2 / 13)` and `primeOmega (p + 2) ≤ 6`. -/
theorem almostPrimeTwins_P6_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      (p : ℝ) ^ (2 / 13 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 6 :=
  almostPrimeTwins_P6_of_bombieriVinogradov (bombieriVinogradov_of_mellendijk_chebyPsi hMBV)

/-- **Chen-Type `(p, P_3)` Prime + `3`-Almost-Prime Twins from `ElliottHalberstamConjecture`**:
Under `ElliottHalberstamConjecture` (evaluated at `θ = 13 / 14 ∈ (0, 1)`, roughness
`η₀ = 2 / 7 ∈ (1 / 4, 13 / 42)`), there exist infinitely many primes `p` such that
`(p + 2).minFac > p ^ (2 / 7)` and `primeOmega (p + 2) ≤ 3`. -/
theorem almostPrimeTwins_P3_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      (p : ℝ) ^ (2 / 7 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 3 :=
  almostPrimeTwins_of_primeThetaDistributionLevel
    (θ := 13 / 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hEH (13 / 14) (by norm_num) (by norm_num))

/-- Universal lower bound `ln m / (m - 1) ≤ f(m)` for every `m ≥ 2` (with equality on primes). -/
theorem shtukaOrdinalf_ge_log_div_pred :
    ∀ {m : ℕ}, 2 ≤ m → Real.log (m : ℝ) / ((m : ℝ) - 1) ≤ shtukaOrdinalf m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm2
    by_cases hpr : Nat.Prime m
    · rw [shtukaOrdinalf_prime hpr]; unfold primeWeight; exact le_rfl
    · let q := m.minFac
      let k := m / q
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hqk : q * k = m := Nat.mul_div_cancel' hq_dvd
      have hk_lt : k < m := Nat.div_lt_self (by omega) hq.one_lt
      have hk2 : 2 ≤ k := by
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq.pos
        by_contra hlt2
        have hk_eq1 : k = 1 := by omega
        rw [← hqk, hk_eq1, mul_one] at hpr
        exact hpr hq
      have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hm2_r : (4 : ℝ) ≤ (m : ℝ) := by
        rw [← hqk]; push_cast; nlinarith
      have hq_sub : (q : ℝ) - 1 ≤ (m : ℝ) - 1 := by
        have : q ≤ m := Nat.le_of_dvd (by omega) hq_dvd
        have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hk_sub : (k : ℝ) - 1 ≤ (m : ℝ) - 1 := by
        have : k ≤ m := le_of_lt hk_lt
        have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      rw [← hqk, shtukaOrdinalf_mul hq.ne_zero (by omega), shtukaOrdinalf_prime hq]
      unfold primeWeight
      have hlog_mul : Real.log ((q * k : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (k : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rw [hlog_mul, add_div, hqk]
      have h1 : Real.log (q : ℝ) / ((m : ℝ) - 1) ≤ Real.log (q : ℝ) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) hq_sub
      have h2 : Real.log (k : ℝ) / ((m : ℝ) - 1) ≤ shtukaOrdinalf k :=
        le_trans
          (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) hk_sub)
          (ih k hk_lt hk2)
      linarith

/-- **Strict Multiplicative Gap Between the Prime Bottom Curve `(n - 1) f(n) = ln n` and Every
Composite Curve `(n - 1) f(n) > n.minFac · ln n`**:
For every composite integer `n ≥ 2` (`¬ Nat.Prime n`),
`(n.minFac : ℝ) * Real.log (n : ℝ) < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n`. -/
theorem composite_pred_mul_shtukaOrdinalf_gt_minFac_mul_log {n : ℕ}
    (hn2 : 2 ≤ n) (hcomp : ¬ Nat.Prime n) :
    (n.minFac : ℝ) * Real.log (n : ℝ) < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n := by
  let q := n.minFac
  let k := n / q
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hqk : q * k = n := Nat.mul_div_cancel' hq_dvd
  have hk2 : 2 ≤ k := by
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq.pos
    by_contra hlt2
    have hk_eq1 : k = 1 := by omega
    rw [← hqk, hk_eq1, mul_one] at hcomp
    exact hcomp hq
  have hkp : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
  have hq_le_k : q ≤ k :=
    le_trans
      (Nat.minFac_le_of_dvd hkp.two_le (dvd_trans (Nat.minFac_dvd k) ⟨q, by rw [mul_comm, hqk]⟩))
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd k))
  have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hqk_r : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_le_k
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hf_ge :
      Real.log (q : ℝ) / ((q : ℝ) - 1) + Real.log (k : ℝ) / ((k : ℝ) - 1) ≤ shtukaOrdinalf n := by
    rw [← hqk, shtukaOrdinalf_mul hq.ne_zero (by omega), shtukaOrdinalf_prime hq]
    unfold primeWeight
    exact add_le_add le_rfl (shtukaOrdinalf_ge_log_div_pred hk2)
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), ← hqk, Nat.cast_mul, Nat.cast_one]
  have hquot_q : (k : ℝ) < ((q : ℝ) * (k : ℝ) - 1) / ((q : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hquot_k : (q : ℝ) < ((q : ℝ) * (k : ℝ) - 1) / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hlog_n : Real.log (n : ℝ) = Real.log (q : ℝ) + Real.log (k : ℝ) := by
    rw [← hqk, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  calc (q : ℝ) * Real.log (n : ℝ)
      = (q : ℝ) * Real.log (q : ℝ) + (q : ℝ) * Real.log (k : ℝ) := by rw [hlog_n]; ring
    _ ≤ (k : ℝ) * Real.log (q : ℝ) + (q : ℝ) * Real.log (k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hqk_r (le_of_lt hlogq_pos)) le_rfl
    _ < (((q : ℝ) * (k : ℝ) - 1) / ((q : ℝ) - 1)) * Real.log (q : ℝ) +
          (((q : ℝ) * (k : ℝ) - 1) / ((k : ℝ) - 1)) * Real.log (k : ℝ) :=
        add_lt_add
          (mul_lt_mul_of_pos_right hquot_q hlogq_pos)
          (mul_lt_mul_of_pos_right hquot_k hlogk_pos)
    _ = ((n - 1 : ℕ) : ℝ) *
          (Real.log (q : ℝ) / ((q : ℝ) - 1) + Real.log (k : ℝ) / ((k : ℝ) - 1)) := by
        rw [hn1_cast]; ring
    _ ≤ ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n :=
        mul_le_mul_of_nonneg_left hf_ge (Nat.cast_nonneg _)

/-- **Two-Curve Shtuka Graph Isolation & Parity-Gap Dichotomy (`BombieriVinogradovTheorem` /
`MellendijkBombieriVinogradov`)**:
Under `BombieriVinogradovTheorem`, there exist infinitely many primes `p` (lying on the exact prime
rail `(p - 1) f(p) = ln p`) such that `1 ≤ primeOmega (p + 2) ≤ 6` and `p + 2` satisfies the strict
two-curve shtuka dichotomy:
1. **True Twin-Prime Bottom Curve (`Ω(p + 2) = 1`)**: `Nat.Prime (p + 2)` and
   `((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)`; **or**
2. **Separated Rough `P_6` Higher Parity Curves (`2 ≤ Ω(p + 2) ≤ 6`)**: `¬ Nat.Prime (p + 2)`,
   `2 ≤ primeOmega (p + 2) ≤ 6`, and `(p + 1) f(p + 2)` jumps strictly above the twin-prime curve by
   at least a factor `p ^ (2 / 13)`:
   `(p : ℝ) ^ (2 / 13 : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) < ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)`
   (while every `Ω > 6` curve and every small-factor curve is eliminated). -/
theorem twoCurve_shtukaGraph_almostPrimeTwin_collapse
    (hBV : BombieriVinogradovTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ 2 ≤ primeOmega (p + 2) ∧ primeOmega (p + 2) ≤ 6 ∧
          (p : ℝ) ^ (2 / 13 : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2))) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp_rough, hp_omega⟩ := almostPrimeTwins_P6_of_bombieriVinogradov hBV N
  have hp_rail : ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) := by
    rw [shtukaOrdinalf_prime hp_pr]
    unfold primeWeight
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith
    field_simp
  refine ⟨p, hpN, hp_pr, hp_rail, ?_⟩
  by_cases hp2_pr : Nat.Prime (p + 2)
  · left
    refine ⟨hp2_pr, primeOmega_prime hp2_pr, ?_⟩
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

end

end F1.ThetaLinkModel
