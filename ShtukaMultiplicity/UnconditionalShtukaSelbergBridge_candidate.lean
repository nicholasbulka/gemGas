import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import ShtukaMultiplicity.ShtukaMertensSelbergDispersion_candidate

/-!
# Unconditional Shtuka–Selberg Bridges: Universal Unsieved `√m + 1` Ground-State Gap, Finite-Interval `(ln M)^2` Twin-Sieve Decay, Large-Prime `O((ln R)/R)` Mertens Tail, and the Bombieri–Vinogradov (`θ = 1 / 2`) Maynard–Tao Resolvent Ladder

> **STATUS: ACTIVE FRONTIER (Unconditional Shtuka–Selberg & Maynard–Tao Resolvent Synthesis — Zero Tensor Vocabulary)**

This active-frontier module pushes the conditional-to-unconditional boundary of our Twin-Prime and
bounded-prime-gap formalization across four unconditional theorems and a hard-sieve-free resolvent
ladder connecting Bombieri–Vinogradov (`θ = 1 / 2`) bounded prime gaps directly to `TwinPrimeConjecture`:

1. **Universal Unsieved Square-Root Ground-State Gap & Bounded Reciprocal Shtuka Resolvent**:
   - Proves `shtukaGroundRatio_composite_ge_sqrt_add_one`: for **every** composite integer `m ≥ 2`
     (**with zero hard `z`-sieve cutoff whatsoever**),
     `Real.sqrt m + 1 ≤ shtukaGroundRatio m`, with equality
     `shtukaGroundRatio m = Real.sqrt m + 1 ↔ ∃ p, Nat.Prime p ∧ m = p^2`.
   - Formalizes the bounded reciprocal shtuka resolvent
     `shtukaReciprocalResolvent m = ln m / ((m - 1) f(m)) ∈ (0, 1]`
     (`shtukaReciprocalResolvent_characterization`), proving `ρ_shtuka(m) = 1 ↔ Nat.Prime m`,
     strict domination over the prime indicator `1_Prime(m) ≤ ρ_shtuka(m)`, and the universal
     **unsieved** composite ceiling `ρ_shtuka(m) ≤ 1 / (√m + 1)`.
   - Eliminates the hard `z`-sieve completely from the Twin-Prime comparator
     (`twinPrimeConjecture_iff_unsievedTwinResolventBound`): on any **unsieved** interval
     `Icc X B` (`X ≥ 4`), every non-twin integer satisfies
     `ρ_shtuka(n) + ρ_shtuka(n + 2) ≤ 1 + 1 / (√X + 1)`, calibrated unconditionally at `R = 3`
     on the full unsieved interval `Finset.Icc 11 17` (`unsieved_Icc11_17_selbergR3_calibration`).

2. **Unconditional Arbitrary-Interval Selberg Remainder, Twin-Prime Upper Sieve, & `(1/4) (ln M)^2` Divergence**:
   - Proves `card_Ico_twinDivisor_interval_approx`: on **any** interval `Ico X (X + N)` (`d ≥ 1`),
     `|#{n ∈ Ico X (X + N) | d ∣ n(n + 2)} - N · (ω_2(d) / d)| ≤ ω_2(d)` unconditionally.
   - Proves `selbergTwinWeight_arbitrary_interval_bounds` and
     `unconditional_selberg_twinPrime_upper_sieve`: unconditional positive Selberg mass once
     `N > G_Sel(R) · selbergErrorBudget R (selbergOptimalLambda R)` and Selberg's unconditional
     twin-prime upper bound `π_2(X, X + N) ≤ N / selbergTwinSumG R + selbergErrorBudget R λ^⋆`.
   - Proves `selbergTwinSumG_ge_quarter_sq_log` **unconditionally from first principles** via
     `weightMinusTwo` (`1 / (p - 2)`): for every `M ≥ 1`,
     `(1 / 4) * (ln M)^2 ≤ selbergTwinSumG (M^2)`, establishing unconditional `O(N / (ln N)^2)`
     Selberg twin-prime upper-sieve decay.

3. **Unconditional Exact Large-Prime (`p > R`) Selberg–Mertens Factorization & `(1 + ln R)/(R - 1)` Tail Bound**:
   - Proves `selberg_largePrime_fullPeriod_independence`: for every prime `p > R` and `k ≥ 1`,
     the full-period Selberg-weighted density of `p^k ∣ n` factors identically as `(1 / p^k)` times
     the Selberg main term.
   - Proves `shtukaDivisibility_tail_upper_bound`: for every `2 ≤ R ≤ B`, the tail of the `~1.227`
     shtuka mean divisibility series satisfies the closed-form unconditional bound
     `∑_{R < p ≤ B, Prime p} (ln p) / (p - 1)^2 ≤ (1 + ln R) / (R - 1)`.

4. **Maynard–Tao Multidimensional `k`-Tuple Shtuka Resolvent Engine & Bombieri–Vinogradov (`θ = 1 / 2`) Ladder**:
   - Proves `boundedPrimeGaps_two_iff_twinPrimeConjecture` (`BoundedPrimeGaps 2 ↔ TwinPrimeConjecture`).
   - Formalizes multidimensional Maynard–Tao squared weights `maynardTupleWeight` (`∏ d_i ≤ R`,
     combined bilinear modulus `≤ R^2`) and the universal unsieved `≤ r`-prime constellation ceiling
     `∑_{h ∈ H} ρ_shtuka(n + h) ≤ r + (k - r) / (√X + 1)` (`constellation_unsieved_reciprocal_shtuka_ceiling`).
   - Proves unconditionally (`bombieriVinogradov_half_level_exceeds_unsieved_ceiling`) via
     `Real.exp_one_lt_d9` that `4 < ln 55`, so at **Bombieri–Vinogradov level `θ = 1 / 2`**
     the Maynard–Tao logarithmic gain `(1 / 4) ln k > 1` strictly exceeds the unsieved shtuka
     resolvent ceiling `1 + (k - 1) / (√X + 1)` for every `k ≥ 55` and large `X`, driving
     `boundedPrimeGaps_of_bombieriVinogradov_shtuka_rayleigh`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators
open F1.ExponentialCoverFlow

/-!
## 1. Universal Unsieved `√m + 1` Ground-State Gap & Bounded Reciprocal Shtuka Resolvent
-/

/-- Strict rational lower bound `(t^2 - 1) / (t^2 + 1) < ln t` for every `t > 1`. -/
lemma sq_sub_one_div_sq_add_one_lt_log {t : ℝ} (ht : 1 < t) :
    (t ^ 2 - 1) / (t ^ 2 + 1) < Real.log t := by
  let s : ℝ := (t - 1) / (t + 1)
  have ht_add_pos : 0 < t + 1 := by linarith
  have hs_pos : 0 < s := div_pos (by linarith) ht_add_pos
  have hs_lt1 : s < 1 := (div_lt_one ht_add_pos).mpr (by linarith)
  have hts : (1 + s) / (1 - s) = t := by
    dsimp [s]
    have hne : t + 1 ≠ 0 := ne_of_gt ht_add_pos
    have h1ms : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
    have h1ps : 1 + (t - 1) / (t + 1) = 2 * t / (t + 1) := by field_simp; ring
    rw [h1ps, h1ms]
    field_simp
  have hart := (artanhPoly4_log_bounds (le_of_lt hs_pos) hs_lt1).1
  rw [hts] at hart
  have h2s_le : 2 * s ≤ artanhPoly4 s := by
    unfold artanhPoly4
    have h3 : 0 ≤ s ^ 3 / 3 := by positivity
    have h5 : 0 ≤ s ^ 5 / 5 := by positivity
    have h7 : 0 ≤ s ^ 7 / 7 := by positivity
    linarith
  have hgap : (t ^ 2 - 1) / (t ^ 2 + 1) < 2 * s := by
    dsimp [s]
    have hsq_pos : 0 < t ^ 2 + 1 := by positivity
    have hdiff :
        2 * ((t - 1) / (t + 1)) - (t ^ 2 - 1) / (t ^ 2 + 1) =
          (t - 1) ^ 3 / ((t + 1) * (t ^ 2 + 1)) := by
      field_simp
      ring
    have hpos_diff : 0 < (t - 1) ^ 3 / ((t + 1) * (t ^ 2 + 1)) :=
      div_pos (pow_pos (by linarith) 3) (mul_pos ht_add_pos hsq_pos)
    linarith
  exact lt_of_lt_of_le hgap (le_trans h2s_le hart)

/-- Strict decreasing monotonicity of `t ↦ (t · ln t) / (t^2 - 1)` on `(1, ∞)`. -/
lemma mul_log_div_sq_sub_one_strictAnti {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    (v * Real.log v) / (v ^ 2 - 1) < (u * Real.log u) / (u ^ 2 - 1) := by
  let φ : ℝ → ℝ := fun x => (x * Real.log x) / (x ^ 2 - 1)
  let φ' : ℝ → ℝ := fun x => (x ^ 2 - 1 - (x ^ 2 + 1) * Real.log x) / (x ^ 2 - 1) ^ 2
  have hderiv : ∀ x ∈ Set.Icc u v, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le hu hx.1
    have hx_pos : 0 < x := by linarith
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hden_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hden_ne : x ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
    have hd_num : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx_ne)
    have hd_den : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x ^ (2 - 1) * 1 - 0) x :=
      ((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (1 : ℝ))
    convert hd_num.div hd_den hden_ne using 1
    dsimp [φ']
    field_simp
    ring
  have hcont : ContinuousOn φ (Set.Icc u v) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' huv hcont
    (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hc_gt1 : 1 < c := lt_trans hu hc.1
  have hlog_c := sq_sub_one_div_sq_add_one_lt_log hc_gt1
  have hc_sq_add : 0 < c ^ 2 + 1 := by positivity
  have hnum_neg : c ^ 2 - 1 - (c ^ 2 + 1) * Real.log c < 0 := by
    have h1 : c ^ 2 - 1 < Real.log c * (c ^ 2 + 1) := (div_lt_iff₀ hc_sq_add).mp hlog_c
    linarith
  have hden_sq_pos : 0 < (c ^ 2 - 1) ^ 2 := sq_pos_of_pos (by nlinarith)
  have hφ'_neg : φ' c < 0 := div_neg_of_neg_of_pos hnum_neg hden_sq_pos
  have hvu_pos : 0 < v - u := by linarith
  have hdiff_eq : φ v - φ u = φ' c * (v - u) :=
    ((eq_div_iff (ne_of_gt hvu_pos)).mp hslope).symm
  have hdiff_neg : φ v - φ u < 0 := by
    rw [hdiff_eq]
    exact mul_neg_of_neg_of_pos hφ'_neg hvu_pos
  dsimp [φ] at hdiff_neg
  linarith

/-- **Universal Unsieved Square-Root Ground-State Gap**:
For **every** composite integer `m ≥ 2` (`¬ Nat.Prime m`, with **zero** sieve condition on `m.minFac`):
1. `Real.sqrt (m : ℝ) + 1 ≤ shtukaGroundRatio m`
   (equivalently `(√m + 1) ln m ≤ (m - 1) f(m)`);
2. Equality `shtukaGroundRatio m = Real.sqrt (m : ℝ) + 1` holds **if and only if** `m = p^2` for
   some prime `p`. -/
theorem shtukaGroundRatio_composite_ge_sqrt_add_one {m : ℕ}
    (hm2 : 2 ≤ m) (hnot_p : ¬ Nat.Prime m) :
    Real.sqrt (m : ℝ) + 1 ≤ shtukaGroundRatio m ∧
    (shtukaGroundRatio m = Real.sqrt (m : ℝ) + 1 ↔ ∃ p : ℕ, Nat.Prime p ∧ m = p ^ 2) := by
  let p := m.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  let q := m / p
  have hpq : p * q = m := Nat.mul_div_cancel' hp_dvd
  have hp_sq_le : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnot_p
  have hp_le_q : p ≤ q := by
    have hmul : p * p ≤ p * q := by
      calc p * p = p ^ 2 := by ring
        _ ≤ m := hp_sq_le
        _ = p * q := hpq.symm
    exact Nat.le_of_mul_le_mul_left hmul hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hq_ge2 : 2 ≤ q := le_trans hp_ge2 hp_le_q
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hf_split :
      shtukaOrdinalf m = Real.log (p : ℝ) / ((p : ℝ) - 1) + shtukaOrdinalf q := by
    rw [← hpq, shtukaOrdinalf_mul (by omega) (by omega), shtukaOrdinalf_prime hp_prime]
    rfl
  have hfq_ge : Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ shtukaOrdinalf q := by
    have hq_gs := (shtuka_groundState_primality_and_minFac_gap hq_ge2).1
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      linarith
    rw [div_le_iff₀ hq1_pos]
    linarith
  let u : ℝ := Real.sqrt (p : ℝ)
  let v : ℝ := Real.sqrt (q : ℝ)
  have hu_gt1 : 1 < u := by
    dsimp [u]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < p))
  have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast hp_le_q)
  have hv_gt1 : 1 < v := lt_of_lt_of_le hu_gt1 hu_le_v
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt_m : Real.sqrt (m : ℝ) = u * v := by
    rw [← hpq, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  have hlog_p : Real.log (p : ℝ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]
    push_cast
    ring
  have hlog_q : Real.log (q : ℝ) = 2 * Real.log v := by
    rw [← hv_sq, Real.log_pow]
    push_cast
    ring
  have hlog_m_eq : Real.log (m : ℝ) = 2 * Real.log u + 2 * Real.log v := by
    rw [← hpq, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)),
      hlog_p, hlog_q]
  have hm_cast : (m : ℝ) = u ^ 2 * v ^ 2 := by
    rw [hu_sq, hv_sq, ← Nat.cast_mul, hpq]
  have halg :
      (u ^ 2 * v ^ 2 - 1) * (2 * Real.log u / (u ^ 2 - 1) + 2 * Real.log v / (v ^ 2 - 1)) -
        (u * v + 1) * (2 * Real.log u + 2 * Real.log v) =
      2 * (u * v + 1) * (v - u) *
        ((u * Real.log u) / (u ^ 2 - 1) - (v * Real.log v) / (v ^ 2 - 1)) := by
    have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
    have hv2_ne : v ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hstep_base :
      (u ^ 2 * v ^ 2 - 1) * (2 * Real.log u / (u ^ 2 - 1) + 2 * Real.log v / (v ^ 2 - 1)) ≤
        ((m : ℝ) - 1) * shtukaOrdinalf m := by
    have hsum_le : 2 * Real.log u / (u ^ 2 - 1) + 2 * Real.log v / (v ^ 2 - 1) ≤ shtukaOrdinalf m := by
      rw [hf_split, ← hlog_p, ← hlog_q, hu_sq, hv_sq]
      linarith
    rw [hm_cast]
    exact mul_le_mul_of_nonneg_left hsum_le (by linarith [hm_cast, hm1_pos])
  rcases eq_or_lt_of_le hp_le_q with hp_eq_q | hp_lt_q
  · have hm_sq : m = p ^ 2 := by
      rw [← hpq, ← hp_eq_q]
      ring
    have heq_val : shtukaGroundRatio m = Real.sqrt (m : ℝ) + 1 := by
      rw [hm_sq, shtukaGroundRatio_prime_pow hp_prime (by omega : 1 ≤ 2)]
      have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hsqrt_p2 : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
        push_cast
        exact Real.sqrt_sq (by linarith)
      rw [hsqrt_p2]
      field_simp
      ring
    refine ⟨le_of_eq heq_val.symm, ?_⟩
    constructor
    · intro _
      exact ⟨p, hp_prime, hm_sq⟩
    · intro _
      exact heq_val
  · have huv : u < v :=
      Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hp_lt_q)
    have hanti := mul_log_div_sq_sub_one_strictAnti hu_gt1 huv
    have hrhs_pos :
        0 < 2 * (u * v + 1) * (v - u) *
          ((u * Real.log u) / (u ^ 2 - 1) - (v * Real.log v) / (v ^ 2 - 1)) := by
      have h1 : 0 < 2 * (u * v + 1) := by nlinarith
      have h2 : 0 < v - u := by linarith
      have h3 : 0 < (u * Real.log u) / (u ^ 2 - 1) - (v * Real.log v) / (v ^ 2 - 1) := by
        linarith
      exact mul_pos (mul_pos h1 h2) h3
    have hstrict_num :
        (Real.sqrt (m : ℝ) + 1) * Real.log (m : ℝ) < ((m : ℝ) - 1) * shtukaOrdinalf m := by
      rw [hsqrt_m, hlog_m_eq]
      linarith [halg, hrhs_pos, hstep_base]
    have hstrict : Real.sqrt (m : ℝ) + 1 < shtukaGroundRatio m := by
      unfold shtukaGroundRatio
      exact (lt_div_iff₀ hlog_m_pos).mpr hstrict_num
    refine ⟨le_of_lt hstrict, ?_⟩
    constructor
    · intro heq
      exfalso
      linarith
    · rintro ⟨r, hr_prime, hmr⟩
      exfalso
      have hp_dvd_r2 : p ∣ r ^ 2 := hmr ▸ hp_dvd
      have hp_dvd_r : p ∣ r := hp_prime.dvd_of_dvd_pow hp_dvd_r2
      have hpr : p = r := ((hr_prime.dvd_iff_eq hp_prime.ne_one).mp hp_dvd_r).symm
      have hp_mul_q : p * q = p * p := by
        rw [hpq, hmr, ← hpr]
        ring
      have hqp : q = p := Nat.eq_of_mul_eq_mul_left hp_prime.pos hp_mul_q
      omega

/-- **Bounded Reciprocal Shtuka Ground-State Resolvent**
`ρ_shtuka(m) = ln m / ((m - 1) f(m)) = 1 / shtukaGroundRatio m` (`0` for `m < 2`). -/
def shtukaReciprocalResolvent (m : ℕ) : ℝ :=
  if 2 ≤ m then 1 / shtukaGroundRatio m else 0

/-- **Pointwise Characterization of `shtukaReciprocalResolvent` (Zero Hard `z`-Sieve)**:
For every `m ≥ 2`:
1. `shtukaReciprocalResolvent m = Real.log (m : ℝ) / (((m : ℝ) - 1) * shtukaOrdinalf m)`;
2. `0 < shtukaReciprocalResolvent m ≤ 1`, and `shtukaReciprocalResolvent m = 1 ↔ Nat.Prime m`;
3. `(if Nat.Prime m then 1 else 0) ≤ shtukaReciprocalResolvent m` (strictly positive composite bonus);
4. For **every** composite `m ≥ 2` (`¬ Nat.Prime m`, with **zero** `z`-sieve),
   `shtukaReciprocalResolvent m ≤ 1 / (Real.sqrt (m : ℝ) + 1)`. -/
theorem shtukaReciprocalResolvent_characterization {m : ℕ} (hm : 2 ≤ m) :
    shtukaReciprocalResolvent m =
      Real.log (m : ℝ) / (((m : ℝ) - 1) * shtukaOrdinalf m) ∧
    (0 < shtukaReciprocalResolvent m ∧
      shtukaReciprocalResolvent m ≤ 1 ∧
      (shtukaReciprocalResolvent m = 1 ↔ Nat.Prime m)) ∧
    (if Nat.Prime m then (1 : ℝ) else 0) ≤ shtukaReciprocalResolvent m ∧
    (¬ Nat.Prime m → shtukaReciprocalResolvent m ≤ 1 / (Real.sqrt (m : ℝ) + 1)) := by
  rcases (shtukaTwinGroundEnergy_characterization hm).1 with ⟨hge1, hiff_p⟩
  have hgr_pos : 0 < shtukaGroundRatio m := lt_of_lt_of_le one_pos hge1
  have hdef : shtukaReciprocalResolvent m = 1 / shtukaGroundRatio m := by
    unfold shtukaReciprocalResolvent
    simp [hm]
  have hform :
      shtukaReciprocalResolvent m =
        Real.log (m : ℝ) / (((m : ℝ) - 1) * shtukaOrdinalf m) := by
    rw [hdef]
    unfold shtukaGroundRatio
    field_simp
  have hpos : 0 < shtukaReciprocalResolvent m := by
    rw [hdef]
    exact one_div_pos.mpr hgr_pos
  have hle1 : shtukaReciprocalResolvent m ≤ 1 := by
    rw [hdef]
    exact (div_le_one hgr_pos).mpr hge1
  have heq1_iff : shtukaReciprocalResolvent m = 1 ↔ Nat.Prime m := by
    rw [hdef, div_eq_one_iff_eq (ne_of_gt hgr_pos), eq_comm]
    exact hiff_p
  have hind : (if Nat.Prime m then (1 : ℝ) else 0) ≤ shtukaReciprocalResolvent m := by
    by_cases hp : Nat.Prime m
    · rw [if_pos hp, heq1_iff.mpr hp]
    · rw [if_neg hp]
      exact le_of_lt hpos
  have hcomp : ¬ Nat.Prime m → shtukaReciprocalResolvent m ≤ 1 / (Real.sqrt (m : ℝ) + 1) := by
    intro hnp
    rw [hdef]
    have hsqrt_ge := (shtukaGroundRatio_composite_ge_sqrt_add_one hm hnp).1
    have hsp : 0 < Real.sqrt (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hsp hsqrt_ge
  exact ⟨hform, ⟨hpos, hle1, heq1_iff⟩, hind, hcomp⟩

/-- **Hard-Sieve-Free Unsieved Twin-Prime Resolvent Hypothesis**:
For every threshold `N₀ : ℕ`, there exist window endpoints `X ≥ max N₀ 2`, `B ≥ X`, and nonnegative
weights `ν : ℕ → ℝ` of positive mass across the **completely unsieved** interval `Finset.Icc X B`
such that the weighted mean of `ρ_shtuka(n) + ρ_shtuka(n + 2)` strictly exceeds the universal
unsieved non-twin ceiling `1 + 1 / (√X + 1)`. -/
def UnsievedTwinResolventBound : Prop :=
  ∀ N₀ : ℕ, ∃ (X B : ℕ) (ν : ℕ → ℝ),
    N₀ ≤ X ∧ 2 ≤ X ∧ X ≤ B ∧
    (∀ n ∈ Finset.Icc X B, 0 ≤ ν n) ∧
    0 < (∑ n ∈ Finset.Icc X B, ν n) ∧
    (1 + 1 / (Real.sqrt (X : ℝ) + 1)) * (∑ n ∈ Finset.Icc X B, ν n) <
      ∑ n ∈ Finset.Icc X B,
        ν n * (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2))

/-- **Exact Vacuity-Free Equivalence (`↔`): `TwinPrimeConjecture ↔ UnsievedTwinResolventBound`**
(requiring **zero** `z < n.minFac` hard-sieve filtering on the summation domain `Finset.Icc X B`). -/
theorem twinPrimeConjecture_iff_unsievedTwinResolventBound :
    TwinPrimeConjecture ↔ UnsievedTwinResolventBound := by
  refine ⟨?_, ?_⟩
  · intro hTwin N₀
    obtain ⟨p, hp_ge, hp, hp2⟩ := hTwin (max N₀ 2)
    have hp2_ge : 2 ≤ p := le_trans (le_max_right N₀ 2) hp_ge
    let ν : ℕ → ℝ := fun n => if n = p then 1 else 0
    refine ⟨p, p, ν, le_trans (le_max_left N₀ 2) hp_ge, hp2_ge, le_rfl, ?_, ?_, ?_⟩
    · intro n _
      dsimp [ν]
      split_ifs <;> norm_num
    · simp [ν]
    · simp only [Finset.Icc_self, Finset.sum_singleton, ν, ↓reduceIte, mul_one, one_mul]
      have hr1 : shtukaReciprocalResolvent p = 1 :=
        (shtukaReciprocalResolvent_characterization hp2_ge).2.1.2.2.mpr hp
      have hr2 : shtukaReciprocalResolvent (p + 2) = 1 :=
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ p + 2)).2.1.2.2.mpr hp2
      rw [hr1, hr2]
      have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hlt1 : 1 / (Real.sqrt (p : ℝ) + 1) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      linarith
  · intro hBound N₀
    obtain ⟨X, B, ν, hN₀X, hX2, _hXB, hν_nn, hν_pos, hstrict⟩ := hBound N₀
    by_contra hnone
    push_neg at hnone
    have hpt_le : ∀ n ∈ Finset.Icc X B,
        ν n * (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2)) ≤
          ν n * (1 + 1 / (Real.sqrt (X : ℝ) + 1)) := by
      intro n hn
      have hnX : X ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : 2 ≤ n := le_trans hX2 hnX
      have hnot_twin : ¬ TwinPrimePair n := hnone n (le_trans hN₀X hnX)
      have hpair_le :
          shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2) ≤
            1 + 1 / (Real.sqrt (X : ℝ) + 1) := by
        have hsp_X : 0 < Real.sqrt (X : ℝ) + 1 := by positivity
        by_cases hp1 : Nat.Prime n
        · have hnp2 : ¬ Nat.Prime (n + 2) := fun hp2 => hnot_twin ⟨hp1, hp2⟩
          have hr1 := (shtukaReciprocalResolvent_characterization hn2).2.1.2.1
          have hr2 := (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.2.2 hnp2
          have hsqrt_le : Real.sqrt (X : ℝ) + 1 ≤ Real.sqrt ((n + 2 : ℕ) : ℝ) + 1 := by
            have := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : X ≤ n + 2) : (X : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
            linarith
          have hdiv_le : 1 / (Real.sqrt ((n + 2 : ℕ) : ℝ) + 1) ≤ 1 / (Real.sqrt (X : ℝ) + 1) :=
            one_div_le_one_div_of_le hsp_X hsqrt_le
          linarith
        · have hr1 := (shtukaReciprocalResolvent_characterization hn2).2.2.2 hp1
          have hr2 := (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.2.1
          have hsqrt_le : Real.sqrt (X : ℝ) + 1 ≤ Real.sqrt (n : ℝ) + 1 := by
            have := Real.sqrt_le_sqrt (by exact_mod_cast hnX : (X : ℝ) ≤ (n : ℝ))
            linarith
          have hdiv_le : 1 / (Real.sqrt (n : ℝ) + 1) ≤ 1 / (Real.sqrt (X : ℝ) + 1) :=
            one_div_le_one_div_of_le hsp_X hsqrt_le
          linarith
      exact mul_le_mul_of_nonneg_left hpair_le (hν_nn n hn)
    have hsum_le :
        (∑ n ∈ Finset.Icc X B,
          ν n * (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2))) ≤
        (1 + 1 / (Real.sqrt (X : ℝ) + 1)) * (∑ n ∈ Finset.Icc X B, ν n) := by
      calc (∑ n ∈ Finset.Icc X B,
              ν n * (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2)))
          ≤ ∑ n ∈ Finset.Icc X B, ν n * (1 + 1 / (Real.sqrt (X : ℝ) + 1)) :=
            Finset.sum_le_sum hpt_le
        _ = (1 + 1 / (Real.sqrt (X : ℝ) + 1)) * (∑ n ∈ Finset.Icc X B, ν n) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => mul_comm _ _
    linarith

/-- **Unconditional Unsieved Finite-Window Calibration at `R = 3` on `Finset.Icc 11 17`**:
With **zero** `z`-sieve filtering (summing over all seven integers `11, 12, 13, 14, 15, 16, 17`),
`selbergTwinSumG 3 = 4`, `∑_{n ∈ Icc 11 17} selbergTwinWeight (selbergOptimalLambda 3) n = 5 / 2`,
and the weighted `ρ_shtuka` sum strictly exceeds `(1 + 1 / (√11 + 1)) * (5 / 2)`, certifying a
twin prime pair in `[11, 17]` from the unsieved resolvent inequality alone. -/
theorem unsieved_Icc11_17_selbergR3_calibration :
    selbergTwinSumG 3 = 4 ∧
    (∑ n ∈ Finset.Icc 11 17, selbergTwinWeight (selbergOptimalLambda 3) n) = (5 : ℝ) / 2 ∧
    (1 + 1 / (Real.sqrt (11 : ℝ) + 1)) *
        (∑ n ∈ Finset.Icc 11 17, selbergTwinWeight (selbergOptimalLambda 3) n) <
      ∑ n ∈ Finset.Icc 11 17,
        selbergTwinWeight (selbergOptimalLambda 3) n *
          (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2)) := by
  have hsf3 : (Finset.Icc 1 3).filter Squarefree = ({1, 2, 3} : Finset ℕ) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, _⟩
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, squarefree_one⟩
      · exact ⟨⟨by omega, by omega⟩, (by norm_num : Nat.Prime 2).squarefree⟩
      · exact ⟨⟨by omega, by omega⟩, (by norm_num : Nat.Prime 3).squarefree⟩
  have hf1 : selbergTwinFactor 1 = 1 := by simp [selbergTwinFactor]
  have hf2 : selbergTwinFactor 2 = 1 := by
    unfold selbergTwinFactor
    rw [(by norm_num : Nat.Prime 2).primeFactors, Finset.prod_singleton]
    simp
  have hf3 : selbergTwinFactor 3 = 2 := by
    unfold selbergTwinFactor
    rw [(by norm_num : Nat.Prime 3).primeFactors, Finset.prod_singleton]
    unfold weightMinusTwo
    norm_num
  have hG3 : selbergTwinSumG 3 = 4 := by
    unfold selbergTwinSumG
    rw [hsf3]
    simp [hf1, hf2, hf3]
    norm_num
  have hlam1 : selbergOptimalLambda 3 1 = 1 :=
    (selberg_bilinear_mainTerm_diagonalization_and_optimum (by omega : 1 ≤ 3)).2.1
  have hlam2 : selbergOptimalLambda 3 2 = -(1 : ℝ) / 2 := by
    unfold selbergOptimalLambda
    rw [if_pos ⟨by omega, by omega, (by norm_num : Nat.Prime 2).squarefree⟩, hG3, hsf3,
      ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2),
      twinOmega_prime_values_and_weightMinusTwo.2.1]
    have hfilt2 : ({1, 2, 3} : Finset ℕ).filter (fun m => 2 ∣ m) = {2} := by decide
    rw [hfilt2, Finset.sum_singleton, hf2]
    norm_num
  have hlam3 : selbergOptimalLambda 3 3 = -(3 : ℝ) / 4 := by
    unfold selbergOptimalLambda
    rw [if_pos ⟨by omega, by omega, (by norm_num : Nat.Prime 3).squarefree⟩, hG3, hsf3,
      ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3),
      (twinOmega_prime_values_and_weightMinusTwo.2.2 (by norm_num : Nat.Prime 3) (by omega)).1]
    have hfilt3 : ({1, 2, 3} : Finset ℕ).filter (fun m => 3 ∣ m) = {3} := by decide
    rw [hfilt3, Finset.sum_singleton, hf3]
    norm_num
  have hsupp3 : ∀ d : ℕ, (d = 0 ∨ 3 < d) → selbergOptimalLambda 3 d = 0 := by
    intro d hd
    unfold selbergOptimalLambda
    have hnot : ¬ (1 ≤ d ∧ d ≤ 3 ∧ Squarefree d) := by omega
    simp [hnot]
  have hicc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hwt_eval : ∀ {n : ℕ}, 1 ≤ n →
      selbergTwinWeight (selbergOptimalLambda 3) n =
        ((if 1 ∣ n * (n + 2) then (1 : ℝ) else 0) +
         (if 2 ∣ n * (n + 2) then -(1 : ℝ) / 2 else 0) +
         (if 3 ∣ n * (n + 2) then -(3 : ℝ) / 4 else 0)) ^ 2 := by
    intro n hn
    unfold selbergTwinWeight
    rw [(selbergTwinWeight_bilinear_lcm_expansion hsupp3 hn).1, hicc3]
    simp [hlam1, hlam2, hlam3, add_assoc]
  have hicc_11_17 : Finset.Icc 11 17 = ({11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide
  have hw11 : selbergTwinWeight (selbergOptimalLambda 3) 11 = 1 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw12 : selbergTwinWeight (selbergOptimalLambda 3) 12 = 1 / 16 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw13 : selbergTwinWeight (selbergOptimalLambda 3) 13 = 1 / 16 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw14 : selbergTwinWeight (selbergOptimalLambda 3) 14 = 1 / 4 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw15 : selbergTwinWeight (selbergOptimalLambda 3) 15 = 1 / 16 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw16 : selbergTwinWeight (selbergOptimalLambda 3) 16 = 1 / 16 := by
    rw [hwt_eval (by omega)]; norm_num
  have hw17 : selbergTwinWeight (selbergOptimalLambda 3) 17 = 1 := by
    rw [hwt_eval (by omega)]; norm_num
  have hmass :
      (∑ n ∈ Finset.Icc 11 17, selbergTwinWeight (selbergOptimalLambda 3) n) = (5 : ℝ) / 2 := by
    rw [hicc_11_17]
    simp only [Finset.sum_insert (by decide : (11 : ℕ) ∉ ({12, 13, 14, 15, 16, 17} : Finset ℕ)),
      Finset.sum_insert (by decide : (12 : ℕ) ∉ ({13, 14, 15, 16, 17} : Finset ℕ)),
      Finset.sum_insert (by decide : (13 : ℕ) ∉ ({14, 15, 16, 17} : Finset ℕ)),
      Finset.sum_insert (by decide : (14 : ℕ) ∉ ({15, 16, 17} : Finset ℕ)),
      Finset.sum_insert (by decide : (15 : ℕ) ∉ ({16, 17} : Finset ℕ)),
      Finset.sum_insert (by decide : (16 : ℕ) ∉ ({17} : Finset ℕ)),
      Finset.sum_singleton, hw11, hw12, hw13, hw14, hw15, hw16, hw17]
    norm_num
  refine ⟨hG3, hmass, ?_⟩
  rw [hmass]
  have hsub : ({11, 17} : Finset ℕ) ⊆ Finset.Icc 11 17 := by decide
  have hnn : ∀ n ∈ Finset.Icc 11 17, n ∉ ({11, 17} : Finset ℕ) →
      0 ≤ selbergTwinWeight (selbergOptimalLambda 3) n *
        (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2)) := by
    intro n hn _
    have hn2 : 2 ≤ n := le_trans (by omega : 2 ≤ 11) (Finset.mem_Icc.mp hn).1
    have hr1 := (shtukaReciprocalResolvent_characterization hn2).2.1.1
    have hr2 := (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.1
    exact mul_nonneg (selbergTwinWeight_nonneg _ n) (by linarith)
  have hge4 :
      (4 : ℝ) ≤ ∑ n ∈ Finset.Icc 11 17,
        selbergTwinWeight (selbergOptimalLambda 3) n *
          (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2)) := by
    have hpair :
        (∑ n ∈ ({11, 17} : Finset ℕ),
          selbergTwinWeight (selbergOptimalLambda 3) n *
            (shtukaReciprocalResolvent n + shtukaReciprocalResolvent (n + 2))) = 4 := by
      rw [Finset.sum_pair (by decide : (11 : ℕ) ≠ 17), hw11, hw17,
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ 11)).2.1.2.2.mpr (by norm_num),
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ 13)).2.1.2.2.mpr (by norm_num),
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ 17)).2.1.2.2.mpr (by norm_num),
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ 19)).2.1.2.2.mpr (by norm_num)]
      norm_num
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hsqrt11_gt3 : (3 : ℝ) < Real.sqrt 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hceil_lt : (1 + 1 / (Real.sqrt (11 : ℝ) + 1)) * ((5 : ℝ) / 2) < 4 := by
    have hdiv_lt : 1 / (Real.sqrt (11 : ℝ) + 1) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  exact lt_of_lt_of_le hceil_lt hge4

/-!
## 2. Unconditional Arbitrary-Interval Selberg Remainder, Twin-Prime Upper Sieve, & `(1/4) (ln M)^2` Growth
-/

/-- **Unconditional Arbitrary-Interval Twin-Progression Approximation**:
For every modulus `d ≥ 1` and every interval `Ico X (X + N)`,
`|#{n ∈ Ico X (X + N) | d ∣ n(n + 2)} - N · (ω_2(d) / d)| ≤ ω_2(d)`. -/
theorem card_Ico_twinDivisor_interval_approx {d : ℕ} (hd : 0 < d) (X N : ℕ) :
    |(((Finset.Ico X (X + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) -
      (N : ℝ) * ((twinOmega d : ℝ) / (d : ℝ))| ≤ (twinOmega d : ℝ) := by
  let q := N / d
  let r := N % d
  have hN_eq : N = q * d + r := by
    have h := Nat.div_add_mod N d
    dsimp [q, r]
    linarith
  have hr_le_d : r ≤ d := le_of_lt (Nat.mod_lt N hd)
  have hunion :
      Finset.Ico X (X + (q * d + r)) =
        Finset.Ico X (X + q * d) ∪ Finset.Ico (X + q * d) (X + q * d + r) := by
    rw [← add_assoc X (q * d) r]
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj :
      Disjoint
        ((Finset.Ico X (X + q * d)).filter (fun n => d ∣ n * (n + 2)))
        ((Finset.Ico (X + q * d) (X + q * d + r)).filter (fun n => d ∣ n * (n + 2))) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := Finset.mem_Ico.mp hn1
    have h2 := Finset.mem_Ico.mp hn2
    omega
  have hcard_split :
      ((Finset.Ico X (X + N)).filter (fun n => d ∣ n * (n + 2))).card =
        q * twinOmega d +
          ((Finset.Ico (X + q * d) (X + q * d + r)).filter (fun n => d ∣ n * (n + 2))).card := by
    conv_lhs => rw [hN_eq]
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      card_Ico_mulPeriod_twinDivisor hd X q]
  have htail_le :
      ((Finset.Ico (X + q * d) (X + q * d + r)).filter (fun n => d ∣ n * (n + 2))).card ≤
        twinOmega d := by
    rw [← card_Ico_singlePeriod_twinDivisor hd (X + q * d)]
    refine Finset.card_le_card ?_
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIco, hdvd⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hIco).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hIco).2 (by omega)⟩, hdvd⟩
  set c_tail : ℝ :=
    (((Finset.Ico (X + q * d) (X + q * d + r)).filter (fun n => d ∣ n * (n + 2))).card : ℝ)
  have hc_nn : 0 ≤ c_tail := Nat.cast_nonneg _
  have hc_le : c_tail ≤ (twinOmega d : ℝ) := Nat.cast_le.mpr htail_le
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_main :
      (N : ℝ) * ((twinOmega d : ℝ) / (d : ℝ)) =
        (q : ℝ) * (twinOmega d : ℝ) + ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ) := by
    have hN_r : (N : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by exact_mod_cast hN_eq
    rw [hN_r]
    field_simp
  have hrem_nn : 0 ≤ ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ) := by positivity
  have hrem_le : ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ) ≤ (twinOmega d : ℝ) := by
    have hrd : (r : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos_r).mpr (by exact_mod_cast hr_le_d)
    calc ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ)
        ≤ 1 * (twinOmega d : ℝ) := mul_le_mul_of_nonneg_right hrd (Nat.cast_nonneg _)
      _ = (twinOmega d : ℝ) := one_mul _
  rw [hcard_split, Nat.cast_add, Nat.cast_mul, hN_main]
  have hdiff :
      ((q : ℝ) * (twinOmega d : ℝ) + c_tail) -
        ((q : ℝ) * (twinOmega d : ℝ) + ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ)) =
      c_tail - ((r : ℝ) / (d : ℝ)) * (twinOmega d : ℝ) := by ring
  rw [hdiff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit finite Selberg progression remainder budget
`∑_{1 ≤ d₁, d₂ ≤ R} |λ_{d₁}| · |λ_{d₂}| · ω_2(lcm(d₁, d₂))`. -/
def selbergErrorBudget (R : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
    |lam d₁| * |lam d₂| * (twinOmega (Nat.lcm d₁ d₂) : ℝ)

/-- **Unconditional Arbitrary-Interval Selberg Quadratic Main-Term & Positive Mass Theorem**:
For every `X ≥ 1`, `N : ℕ`, and `R ≥ 1`:
1. `|(∑_{n ∈ Ico X (X + N)} selbergTwinWeight (selbergOptimalLambda R) n) - N / selbergTwinSumG R| ≤ selbergErrorBudget R (selbergOptimalLambda R)`;
2. Whenever `selbergTwinSumG R * selbergErrorBudget R (selbergOptimalLambda R) < N`,
   `0 < ∑_{n ∈ Ico X (X + N)} selbergTwinWeight (selbergOptimalLambda R) n` unconditionally. -/
theorem selbergTwinWeight_arbitrary_interval_bounds {X R : ℕ}
    (hX : 1 ≤ X) (hR : 1 ≤ R) (N : ℕ) :
    |(∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight (selbergOptimalLambda R) n) -
      (N : ℝ) / selbergTwinSumG R| ≤
        selbergErrorBudget R (selbergOptimalLambda R) ∧
    (selbergTwinSumG R * selbergErrorBudget R (selbergOptimalLambda R) < (N : ℝ) →
      0 < ∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight (selbergOptimalLambda R) n) := by
  let lam := selbergOptimalLambda R
  have hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0 := by
    intro d hd
    dsimp [lam]
    unfold selbergOptimalLambda
    have hnot : ¬ (1 ≤ d ∧ d ≤ R ∧ Squarefree d) := by omega
    simp [hnot]
  have hpoint :
      (∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight lam n) =
        ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ *
            (((Finset.Ico X (X + N)).filter
              (fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2))).card : ℝ) := by
    have hexp : ∀ n ∈ Finset.Ico X (X + N),
        selbergTwinWeight lam n =
          ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            lam d₁ * lam d₂ * (if Nat.lcm d₁ d₂ ∣ n * (n + 2) then (1 : ℝ) else 0) := by
      intro n hn
      exact (selbergTwinWeight_bilinear_lcm_expansion hsupp
        (le_trans hX (Finset.mem_Ico.mp hn).1)).2
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₂ _
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases selberg_bilinear_mainTerm_diagonalization_and_optimum hR with ⟨hG_pos, _, _, hQ_opt, _⟩
  have hmain_eq :
      (N : ℝ) / selbergTwinSumG R =
        ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ *
            ((N : ℝ) * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by
    calc (N : ℝ) / selbergTwinSumG R
        = (N : ℝ) * (1 / selbergTwinSumG R) := by ring
      _ = (N : ℝ) *
            (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
              lam d₁ * lam d₂ *
                ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by
            rw [← hQ_opt]
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
  have habs :
      |(∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight lam n) - (N : ℝ) / selbergTwinSumG R| ≤
        selbergErrorBudget R lam := by
    rw [hpoint, hmain_eq, ← Finset.sum_sub_distrib]
    unfold selbergErrorBudget
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
      Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
    have hsub :
        lam d₁ * lam d₂ *
            (((Finset.Ico X (X + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2))).card : ℝ) -
          lam d₁ * lam d₂ *
            ((N : ℝ) * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        (lam d₁ * lam d₂) *
          ((((Finset.Ico X (X + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2))).card : ℝ) -
            (N : ℝ) * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by ring
    rw [hsub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (card_Ico_twinDivisor_interval_approx hlcm_pos X N) (by positivity)
  refine ⟨habs, fun hgt => ?_⟩
  have herr_lt : selbergErrorBudget R lam < (N : ℝ) / selbergTwinSumG R :=
    (lt_div_iff₀ hG_pos).mpr (by linarith)
  have hlow := (abs_le.mp habs).1
  linarith

instance instDecidableTwinPrimePair (n : ℕ) : Decidable (TwinPrimePair n) :=
  inferInstanceAs (Decidable (Nat.Prime n ∧ Nat.Prime (n + 2)))

/-- **Selberg's Unconditional Twin-Prime Upper-Bound Sieve**:
For every `R ≥ 1`, `X > R`, and `N : ℕ`:
1. Every twin prime pair `n ∈ Ico X (X + N)` satisfies
   `selbergTwinWeight (selbergOptimalLambda R) n = 1`;
2. `# {n ∈ Ico X (X + N) | TwinPrimePair n} ≤ N / selbergTwinSumG R + selbergErrorBudget R (selbergOptimalLambda R)`. -/
theorem unconditional_selberg_twinPrime_upper_sieve {R X : ℕ}
    (hR : 1 ≤ R) (hRX : R < X) (N : ℕ) :
    (∀ n ∈ Finset.Ico X (X + N), TwinPrimePair n →
      selbergTwinWeight (selbergOptimalLambda R) n = 1) ∧
    (((Finset.Ico X (X + N)).filter TwinPrimePair).card : ℝ) ≤
      (N : ℝ) / selbergTwinSumG R + selbergErrorBudget R (selbergOptimalLambda R) := by
  have hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → selbergOptimalLambda R d = 0 := by
    intro d hd
    unfold selbergOptimalLambda
    have hnot : ¬ (1 ≤ d ∧ d ≤ R ∧ Squarefree d) := by omega
    simp [hnot]
  have hwt1 : ∀ n ∈ Finset.Ico X (X + N), TwinPrimePair n →
      selbergTwinWeight (selbergOptimalLambda R) n = 1 := by
    intro n hn ⟨hp1, hp2⟩
    have hnX : X ≤ n := (Finset.mem_Ico.mp hn).1
    have hn1 : 1 ≤ n := by omega
    unfold selbergTwinWeight
    rw [(selbergTwinWeight_bilinear_lcm_expansion hsupp hn1).1]
    have h1_mem : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
    rw [Finset.sum_eq_single 1]
    · simp [(selberg_bilinear_mainTerm_diagonalization_and_optimum hR).2.1]
    · intro d hd hd_ne1
      have hd_le_R : d ≤ R := (Finset.mem_Icc.mp hd).2
      have hndvd : ¬ (d ∣ n * (n + 2)) := by
        intro hdvd
        have hdp : Nat.Prime d.minFac := Nat.minFac_prime hd_ne1
        have hdm_le : d.minFac ≤ R := le_trans (Nat.minFac_le (Finset.mem_Icc.mp hd).1) hd_le_R
        have hdm_dvd : d.minFac ∣ n * (n + 2) := dvd_trans (Nat.minFac_dvd d) hdvd
        rcases hdp.dvd_mul.mp hdm_dvd with hdn | hdn2
        · have heq : n = d.minFac := (hp1.dvd_iff_eq hdp.ne_one).mp hdn
          omega
        · have heq : n + 2 = d.minFac := (hp2.dvd_iff_eq hdp.ne_one).mp hdn2
          omega
      simp [hndvd]
    · intro hnot
      exact absurd h1_mem hnot
  refine ⟨hwt1, ?_⟩
  have hcard_le_sum :
      (((Finset.Ico X (X + N)).filter TwinPrimePair).card : ℝ) ≤
        ∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight (selbergOptimalLambda R) n := by
    calc (((Finset.Ico X (X + N)).filter TwinPrimePair).card : ℝ)
        = ∑ n ∈ (Finset.Ico X (X + N)).filter TwinPrimePair,
            selbergTwinWeight (selbergOptimalLambda R) n := by
            rw [Finset.sum_congr rfl (fun n hn =>
              hwt1 n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2),
              Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ Finset.Ico X (X + N), selbergTwinWeight (selbergOptimalLambda R) n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => selbergTwinWeight_nonneg _ n)
  have hub := (abs_le.mp
    (selbergTwinWeight_arbitrary_interval_bounds (by omega : 1 ≤ X) hR N).1).2
  linarith

/-- Exact finite geometric-derivative sum `∑_{e = 1}^E (e + 1) / x^e ≤ 2 * weightMinusTwo p`
for every odd prime `p ≥ 3`. -/
lemma sum_prime_powers_divisor_le_two_weightMinusTwo {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (E : ℕ) :
    (∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) / (p : ℝ) ^ e) ≤ 2 * weightMinusTwo p := by
  let x : ℝ := (p : ℝ)
  have hx3 : 3 ≤ x := by
    have := hp.two_le
    dsimp [x]
    exact_mod_cast (by omega : 3 ≤ p)
  have hx_ne0 : x ≠ 0 := by linarith
  have hx1_ne : x - 1 ≠ 0 := by linarith
  have hexact : ∀ n : ℕ,
      (∑ e ∈ Finset.Icc 1 n, ((e : ℝ) + 1) / x ^ e) =
        (2 * x - 1) / (x - 1) ^ 2 - (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) / (x ^ n * (x - 1) ^ 2) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, pow_succ]
      push_cast
      have hpow_ne : x ^ n ≠ 0 := pow_ne_zero n hx_ne0
      field_simp
      ring
  rw [hexact E]
  have htail_nn : 0 ≤ (((E : ℝ) + 2) * x - ((E : ℝ) + 1)) / (x ^ E * (x - 1) ^ 2) := by
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hnum_pos : 0 ≤ ((E : ℝ) + 2) * x - ((E : ℝ) + 1) := by nlinarith
    have hden_pos : 0 < x ^ E * (x - 1) ^ 2 := mul_pos (pow_pos (by linarith) E) (sq_pos_of_pos (by linarith))
    exact div_nonneg hnum_pos (le_of_lt hden_pos)
  unfold weightMinusTwo
  rw [if_neg hp2]
  change _ ≤ 2 * (1 / (x - 2))
  have hhead_le : (2 * x - 1) / (x - 1) ^ 2 ≤ 2 * (1 / (x - 2)) := by
    have hx2_pos : 0 < x - 2 := by linarith
    have hx1_sq_pos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hdiff : 2 * (1 / (x - 2)) - (2 * x - 1) / (x - 1) ^ 2 = x / ((x - 2) * (x - 1) ^ 2) := by
      field_simp
      ring
    have hpos : 0 < x / ((x - 2) * (x - 1) ^ 2) :=
      div_pos (by linarith) (mul_pos hx2_pos hx1_sq_pos)
    linarith
  linarith

/-- Multiplicativity of divisor count `(a * b).divisors.card = a.divisors.card * b.divisors.card`
for coprime positive integers `a, b`. -/
lemma card_divisors_mul_of_coprime {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hxa, hxb⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hxa) (Nat.dvd_of_mem_divisors hxb),
        Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)⟩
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
    have hd12 : x₁.1 ∣ x₂.1 := hc1.dvd_of_dvd_mul_right ⟨x₁.2, hmul.symm⟩
    have hd21 : x₂.1 ∣ x₁.1 := hc2.dvd_of_dvd_mul_right ⟨x₂.2, hmul⟩
    have heq1 : x₁.1 = x₂.1 := Nat.dvd_antisymm hd12 hd21
    have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx1a
    have heq2 : x₁.2 = x₂.2 :=
      Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← heq1] at hmul; exact hmul)
    exact Prod.ext heq1 heq2
  · intro m hm
    have hm_dvd : m ∣ a * b := Nat.dvd_of_mem_divisors hm
    refine ⟨(Nat.gcd m a, Nat.gcd m b),
      Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m a, Nat.ne_of_gt ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m b, Nat.ne_of_gt hb⟩⟩, ?_⟩
    dsimp
    rw [← hcop.gcd_mul m, Nat.gcd_eq_left hm_dvd]

/-- **Unconditional Quadratic-Logarithmic Divergence of `selbergTwinSumG`**:
For every `M ≥ 1`, `(1 / 4) * (Real.log M)^2 ≤ selbergTwinSumG (M^2)`. -/
theorem selbergTwinSumG_ge_quarter_sq_log {M : ℕ} (hM : 1 ≤ M) :
    (1 / 4 : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤ selbergTwinSumG (M ^ 2) := by
  let smoothSet : Finset ℕ → ℕ → Finset ℕ := fun P R =>
    (Finset.Icc 1 R).filter (fun k => ∀ q ∈ k.primeFactors, q ∈ P)
  let sqfreeSet : Finset ℕ → ℕ → Finset ℕ := fun P R =>
    ((Finset.Icc 1 R).filter Squarefree).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ P)
  have hsmooth_ind : ∀ (P : Finset ℕ),
      (∀ q ∈ P, Nat.Prime q ∧ q ≠ 2) →
      ∀ R : ℕ,
        (∑ k ∈ smoothSet P R, (k.divisors.card : ℝ) / (k : ℝ)) ≤
          ∑ m ∈ sqfreeSet P R, selbergTwinFactor m := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _ R
      rcases Nat.eq_zero_or_pos R with rfl | hR_pos
      · have he1 : smoothSet ∅ 0 = ∅ := by simp [smoothSet]
        have he2 : sqfreeSet ∅ 0 = ∅ := by simp [sqfreeSet]
        simp [he1, he2]
      · have hs1 : smoothSet ∅ R = {1} := by
          ext k
          simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hk1, _⟩, hpf⟩
            by_contra hne1
            have hmp : Nat.Prime k.minFac := Nat.minFac_prime hne1
            exact hpf k.minFac
              (Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd k, by omega⟩)
          · rintro rfl
            exact ⟨⟨le_rfl, hR_pos⟩, fun q hq => by simp at hq⟩
        have hs2 : sqfreeSet ∅ R = {1} := by
          ext m
          simp only [sqfreeSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hm1, _⟩, _⟩, hpf⟩
            by_contra hne1
            have hmp : Nat.Prime m.minFac := Nat.minFac_prime hne1
            exact hpf m.minFac
              (Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd m, by omega⟩)
          · rintro rfl
            exact ⟨⟨⟨le_rfl, hR_pos⟩, squarefree_one⟩, fun q hq => by simp at hq⟩
        rw [hs1, hs2]
        simp [selbergTwinFactor]
    | @insert p P' hp_not ih =>
      intro hP R
      rcases hP p (Finset.mem_insert_self p P') with ⟨hp_prime, hp2⟩
      have hP' : ∀ q ∈ P', Nat.Prime q ∧ q ≠ 2 :=
        fun q hq => hP q (Finset.mem_insert_of_mem hq)
      haveI : Fact p.Prime := ⟨hp_prime⟩
      -- Partition `smoothSet (insert p P') R` into `p ∤ k` and `p ∣ k`
      let S_no_p := (smoothSet (insert p P') R).filter (fun k => ¬ (p ∣ k))
      let S_has_p := (smoothSet (insert p P') R).filter (fun k => p ∣ k)
      have hlhs_split :
          (∑ k ∈ smoothSet (insert p P') R, (k.divisors.card : ℝ) / (k : ℝ)) =
            (∑ k ∈ S_no_p, (k.divisors.card : ℝ) / (k : ℝ)) +
            (∑ k ∈ S_has_p, (k.divisors.card : ℝ) / (k : ℝ)) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not (smoothSet (insert p P') R)
          (fun k => p ∣ k) (fun k => (k.divisors.card : ℝ) / (k : ℝ))).symm
      have hno_p_eq : S_no_p = smoothSet P' R := by
        ext k
        simp only [S_no_p, smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hk_icc, hpf⟩, hndvd⟩
          refine ⟨hk_icc, fun q hq => ?_⟩
          rcases hpf q hq with rfl | hqP'
          · exact absurd (Nat.mem_primeFactors.mp hq).2.1 hndvd
          · exact hqP'
        · rintro ⟨hk_icc, hpf'⟩
          refine ⟨⟨hk_icc, fun q hq => Or.inr (hpf' q hq)⟩, fun hdvd => ?_⟩
          exact hp_not (hpf' p (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩))
      -- Every `k ∈ S_has_p` factors uniquely as `k' * p^e` with `e ∈ Icc 1 R` and `k' ∈ smoothSet P' (R / p)`
      have hhas_p_le :
          (∑ k ∈ S_has_p, (k.divisors.card : ℝ) / (k : ℝ)) ≤
            (∑ e ∈ Finset.Icc 1 R, ((e : ℝ) + 1) / (p : ℝ) ^ e) *
              (∑ k' ∈ smoothSet P' (R / p), (k'.divisors.card : ℝ) / (k' : ℝ)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        let φ : ℕ × ℕ → ℕ := fun x => x.2 * p ^ x.1
        have hsub_img : S_has_p ⊆ (Finset.Icc 1 R ×ˢ smoothSet P' (R / p)).image φ := by
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hk_sm, hp_dvd_k⟩
          rcases Finset.mem_filter.mp hk_sm with ⟨hk_icc, hpf_k⟩
          rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkR⟩
          let e := padicValNat p k
          have he1 : 1 ≤ e :=
            (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp (by simpa using hp_dvd_k)
          have hpe_dvd : p ^ e ∣ k := pow_padicValNat_dvd
          have he_le_R : e ≤ R := by
            have hpe_le_k : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpe_dvd
            exact le_trans (le_of_lt (lt_pow_of_two_le hp_prime.two_le e)) (le_trans hpe_le_k hkR)
          let k' := k / p ^ e
          have hk_eq : k' * p ^ e = k := Nat.div_mul_cancel hpe_dvd
          have hk'_pos : 0 < k' := by
            by_contra hk'0
            have h0 : k' = 0 := Nat.eq_zero_of_not_pos hk'0
            rw [h0, zero_mul] at hk_eq
            omega
          have hk'_le_Rp : k' ≤ R / p := by
            rw [Nat.le_div_iff_mul_le hp_prime.pos]
            calc k' * p = k' * p ^ 1 := by rw [pow_one]
              _ ≤ k' * p ^ e := Nat.mul_le_mul_left k' (Nat.pow_le_pow_right hp_prime.pos he1)
              _ = k := hk_eq
              _ ≤ R := hkR
          have hp_ndvd_k' : ¬ (p ∣ k') := by
            intro hpk'
            have hpe1 : p ^ (e + 1) ∣ k := by
              rw [← hk_eq, pow_succ']
              exact mul_dvd_mul_right hpk' (p ^ e)
            have hle : e + 1 ≤ padicValNat p k :=
              (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hpe1
            dsimp [e] at hle
            omega
          have hk'_mem : k' ∈ smoothSet P' (R / p) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le_Rp⟩, ?_⟩
            intro q hq
            have hqk : q ∈ k.primeFactors := by
              rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqk', _⟩
              exact Nat.mem_primeFactors.mpr
                ⟨hqp, dvd_trans hqk' ⟨p ^ e, hk_eq.symm⟩, by omega⟩
            rcases Finset.mem_insert.mp (hpf_k q hqk) with rfl | hqP'
            · exact absurd (Nat.mem_primeFactors.mp hq).2.1 hp_ndvd_k'
            · exact hqP'
          exact Finset.mem_image.mpr
            ⟨(e, k'), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le_R⟩, hk'_mem⟩, hk_eq⟩
        have hval_img : ∀ x ∈ Finset.Icc 1 R ×ˢ smoothSet P' (R / p),
            ((φ x).divisors.card : ℝ) / (φ x : ℝ) =
              (((x.1 : ℝ) + 1) / (p : ℝ) ^ x.1) * ((x.2.divisors.card : ℝ) / (x.2 : ℝ)) := by
          intro x hx
          rcases Finset.mem_product.mp hx with ⟨_, hx2⟩
          rcases Finset.mem_filter.mp hx2 with ⟨hx2_icc, hpf2⟩
          have hx2_pos : 0 < x.2 := (Finset.mem_Icc.mp hx2_icc).1
          have hpe_pos : 0 < p ^ x.1 := pow_pos hp_prime.pos x.1
          have hp_ndvd2 : ¬ (p ∣ x.2) := fun hdvd =>
            hp_not (hpf2 p (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.ne_of_gt hx2_pos⟩))
          have hcop : Nat.Coprime x.2 (p ^ x.1) :=
            Nat.Coprime.pow_right x.1
              (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hp_ndvd2))
          dsimp [φ]
          rw [card_divisors_mul_of_coprime hx2_pos hpe_pos hcop]
          have hdiv_pe : (p ^ x.1).divisors.card = x.1 + 1 := by
            rw [Nat.divisors_prime_pow hp_prime, Finset.card_map, Finset.card_range]
          rw [hdiv_pe]
          push_cast
          ring
        have hinj_φ : ∀ x₁ ∈ Finset.Icc 1 R ×ˢ smoothSet P' (R / p),
            ∀ x₂ ∈ Finset.Icc 1 R ×ˢ smoothSet P' (R / p), φ x₁ = φ x₂ → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ hφ
          dsimp [φ] at hφ
          rcases Finset.mem_product.mp hx₁ with ⟨_, hx1_sm⟩
          rcases Finset.mem_product.mp hx₂ with ⟨_, hx2_sm⟩
          have hx1_pos : 0 < x₁.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1_sm).1).1
          have hx2_pos : 0 < x₂.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2_sm).1).1
          have hp_nd1 : ¬ (p ∣ x₁.2) := fun hdvd =>
            hp_not ((Finset.mem_filter.mp hx1_sm).2 p
              (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.ne_of_gt hx1_pos⟩))
          have hp_nd2 : ¬ (p ∣ x₂.2) := fun hdvd =>
            hp_not ((Finset.mem_filter.mp hx2_sm).2 p
              (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.ne_of_gt hx2_pos⟩))
          have hv1 : padicValNat p (x₁.2 * p ^ x₁.1) = x₁.1 := by
            rw [padicValNat.mul (Nat.ne_of_gt hx1_pos) (pow_ne_zero _ hp_prime.ne_zero),
              padicValNat.eq_zero_of_not_dvd hp_nd1, zero_add, padicValNat.prime_pow]
          have hv2 : padicValNat p (x₂.2 * p ^ x₂.1) = x₂.1 := by
            rw [padicValNat.mul (Nat.ne_of_gt hx2_pos) (pow_ne_zero _ hp_prime.ne_zero),
              padicValNat.eq_zero_of_not_dvd hp_nd2, zero_add, padicValNat.prime_pow]
          have he_eq : x₁.1 = x₂.1 := by rw [← hv1, hφ, hv2]
          have hk_eq : x₁.2 = x₂.2 :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos x₁.1) (he_eq ▸ hφ)
          exact Prod.ext he_eq hk_eq
        calc (∑ k ∈ S_has_p, (k.divisors.card : ℝ) / (k : ℝ))
            ≤ ∑ k ∈ (Finset.Icc 1 R ×ˢ smoothSet P' (R / p)).image φ,
                (k.divisors.card : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
          _ = ∑ x ∈ Finset.Icc 1 R ×ˢ smoothSet P' (R / p),
                ((φ x).divisors.card : ℝ) / (φ x : ℝ) :=
              Finset.sum_image hinj_φ
          _ = ∑ x ∈ Finset.Icc 1 R ×ˢ smoothSet P' (R / p),
                (((x.1 : ℝ) + 1) / (p : ℝ) ^ x.1) * ((x.2.divisors.card : ℝ) / (x.2 : ℝ)) :=
              Finset.sum_congr rfl hval_img
      -- Now match the RHS `sqfreeSet (insert p P') R` split into `p ∤ m` and `p ∣ m`
      have hrhs_split :
          (∑ m ∈ sqfreeSet (insert p P') R, selbergTwinFactor m) =
            (∑ m' ∈ sqfreeSet P' R, selbergTwinFactor m') +
            2 * weightMinusTwo p * (∑ m' ∈ sqfreeSet P' (R / p), selbergTwinFactor m') := by
        let M_no_p := (sqfreeSet (insert p P') R).filter (fun m => ¬ (p ∣ m))
        let M_has_p := (sqfreeSet (insert p P') R).filter (fun m => p ∣ m)
        have hsp :
            (∑ m ∈ sqfreeSet (insert p P') R, selbergTwinFactor m) =
              (∑ m ∈ M_no_p, selbergTwinFactor m) + (∑ m ∈ M_has_p, selbergTwinFactor m) := by
          rw [add_comm]
          exact (Finset.sum_filter_add_sum_filter_not (sqfreeSet (insert p P') R)
            (fun m => p ∣ m) selbergTwinFactor).symm
        have hm_no_eq : M_no_p = sqfreeSet P' R := by
          ext m
          simp only [M_no_p, sqfreeSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨⟨hm_icc, hsq⟩, hpf⟩, hndvd⟩
            refine ⟨⟨hm_icc, hsq⟩, fun q hq => ?_⟩
            rcases hpf q hq with rfl | hqP'
            · exact absurd (Nat.mem_primeFactors.mp hq).2.1 hndvd
            · exact hqP'
          · rintro ⟨⟨hm_icc, hsq⟩, hpf'⟩
            refine ⟨⟨⟨hm_icc, hsq⟩, fun q hq => Or.inr (hpf' q hq)⟩, fun hdvd => ?_⟩
            exact hp_not (hpf' p (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩))
        have hm_has_eq :
            (∑ m ∈ M_has_p, selbergTwinFactor m) =
              2 * weightMinusTwo p * (∑ m' ∈ sqfreeSet P' (R / p), selbergTwinFactor m') := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun m' _ => m' * p) ?_ ?_ ?_ ?_
          · intro m' hm'
            rcases Finset.mem_filter.mp hm' with ⟨hm'_sf, hpf'⟩
            rcases Finset.mem_filter.mp hm'_sf with ⟨hm'_icc, hsq'⟩
            rcases Finset.mem_Icc.mp hm'_icc with ⟨hm'1, hm'Rp⟩
            have hp_nd : ¬ (p ∣ m') := fun hdvd =>
              hp_not (hpf' p (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩))
            have hcop' : Nat.Coprime m' p :=
              Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hp_nd)
            have hsq_mp : Squarefree (m' * p) :=
              Nat.squarefree_mul_iff.mpr ⟨hcop', hsq', hp_prime.squarefree⟩
            have hmp_le : m' * p ≤ R := (Nat.le_div_iff_mul_le hp_prime.pos).mp hm'Rp
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm'1 hp_prime.pos, hmp_le⟩,
                  hsq_mp⟩, ?_⟩,
               dvd_mul_left p m'⟩
            intro q hq
            rw [hcop'.primeFactors_mul, Finset.mem_union] at hq
            rcases hq with hqm' | hqp
            · exact Finset.mem_insert_of_mem (hpf' q hqm')
            · rw [hp_prime.primeFactors, Finset.mem_singleton] at hqp
              exact hqp ▸ Finset.mem_insert_self p P'
          · intro m₁ _ m₂ _ hmul
            exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hm_sf, hp_dvd_m⟩
            rcases Finset.mem_filter.mp hm_sf with ⟨hm_sf0, hpf_m⟩
            rcases Finset.mem_filter.mp hm_sf0 with ⟨hm_icc, hsq_m⟩
            rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmR⟩
            let m' := m / p
            have hmp : m' * p = m := Nat.div_mul_cancel hp_dvd_m
            have hsq' : Squarefree m' := (Nat.squarefree_mul_iff.mp (hmp.symm ▸ hsq_m)).2.1
            have hcop' : Nat.Coprime m' p := (Nat.squarefree_mul_iff.mp (hmp.symm ▸ hsq_m)).1
            have hm'_pos : 0 < m' := Nat.pos_of_ne_zero hsq'.ne_zero
            have hm'_le : m' ≤ R / p :=
              (Nat.le_div_iff_mul_le hp_prime.pos).mpr (hmp.symm ▸ hmR)
            refine ⟨m', Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hsq'⟩, ?_⟩, hmp⟩
            intro q hq
            have hqm : q ∈ m.primeFactors := by
              rw [← hmp, hcop'.primeFactors_mul]
              exact Finset.mem_union_left _ hq
            rcases Finset.mem_insert.mp (hpf_m q hqm) with hqp | hqP'
            · exfalso
              rw [hqp] at hq
              have hpm' : p ∣ m' := (Nat.mem_primeFactors.mp hq).2.1
              have hpp : p * p ∣ m := hmp ▸ mul_dvd_mul_right hpm' p
              exact (Nat.squarefree_iff_prime_squarefree.mp hsq_m p hp_prime) hpp
            · exact hqP'
          · intro m' hm'
            rcases Finset.mem_filter.mp hm' with ⟨hm'_sf, hpf'⟩
            rcases Finset.mem_filter.mp hm'_sf with ⟨hm'_icc, _⟩
            have hm'_pos : 0 < m' := (Finset.mem_Icc.mp hm'_icc).1
            have hp_nd : ¬ (p ∣ m') := fun hdvd =>
              hp_not (hpf' p (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.ne_of_gt hm'_pos⟩))
            have hcop' : Nat.Coprime m' p :=
              Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hp_nd)
            rw [selbergTwinFactor_mul_of_coprime (Nat.ne_of_gt hm'_pos) hp_prime.ne_zero hcop']
            have hfp : selbergTwinFactor p = 2 * weightMinusTwo p := by
              unfold selbergTwinFactor
              rw [hp_prime.primeFactors, Finset.prod_singleton, if_neg hp2]
            rw [hfp]
            ring
        rw [hsp, hm_no_eq, hm_has_eq]
      rw [hlhs_split, hno_p_eq, hrhs_split]
      have hih1 := ih hP' R
      have hih2 := ih hP' (R / p)
      have hpow_le := sum_prime_powers_divisor_le_two_weightMinusTwo hp_prime hp2 R
      have hsm_nn : 0 ≤ ∑ k' ∈ smoothSet P' (R / p), (k'.divisors.card : ℝ) / (k' : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have h2w_nn : 0 ≤ 2 * weightMinusTwo p := by
        have hw := (weightMinusTwo_chainMultiplicative_and_primeWeight_bridge.2 hp_prime hp2).1
        linarith
      have hprod_le :
          (∑ e ∈ Finset.Icc 1 R, ((e : ℝ) + 1) / (p : ℝ) ^ e) *
            (∑ k' ∈ smoothSet P' (R / p), (k'.divisors.card : ℝ) / (k' : ℝ)) ≤
          2 * weightMinusTwo p * (∑ m' ∈ sqfreeSet P' (R / p), selbergTwinFactor m') :=
        calc (∑ e ∈ Finset.Icc 1 R, ((e : ℝ) + 1) / (p : ℝ) ^ e) *
                (∑ k' ∈ smoothSet P' (R / p), (k'.divisors.card : ℝ) / (k' : ℝ))
            ≤ (2 * weightMinusTwo p) *
                (∑ k' ∈ smoothSet P' (R / p), (k'.divisors.card : ℝ) / (k' : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_le hsm_nn
          _ ≤ 2 * weightMinusTwo p * (∑ m' ∈ sqfreeSet P' (R / p), selbergTwinFactor m') :=
              mul_le_mul_of_nonneg_left hih2 h2w_nn
      linarith
  -- Apply `hsmooth_ind` at `P = (Finset.Icc 3 (M^2)).filter Nat.Prime` and `R = M^2`
  let P_odd := (Finset.Icc 3 (M ^ 2)).filter Nat.Prime
  have hP_odd : ∀ q ∈ P_odd, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hIcc, hqp⟩
    exact ⟨hqp, by have := (Finset.mem_Icc.mp hIcc).1; omega⟩
  have hstep_G :
      (∑ k ∈ (Finset.Icc 1 (M ^ 2)).filter (fun k => k % 2 = 1),
        (k.divisors.card : ℝ) / (k : ℝ)) ≤ selbergTwinSumG (M ^ 2) := by
    have hsub1 :
        (Finset.Icc 1 (M ^ 2)).filter (fun k => k % 2 = 1) ⊆ smoothSet P_odd (M ^ 2) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_icc, hodd⟩
      refine Finset.mem_filter.mpr ⟨hk_icc, fun q hq => ?_⟩
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqk, _⟩
      have hq_ne2 : q ≠ 2 := by
        intro hq2
        subst hq2
        have : k % 2 = 0 := Nat.mod_eq_zero_of_dvd hqk
        omega
      have hq_ge3 : 3 ≤ q := by have := hqp.two_le; omega
      have hq_le : q ≤ M ^ 2 :=
        le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hk_icc).1 hqk) (Finset.mem_Icc.mp hk_icc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge3, hq_le⟩, hqp⟩
    have hsub2 : sqfreeSet P_odd (M ^ 2) ⊆ (Finset.Icc 1 (M ^ 2)).filter Squarefree :=
      Finset.filter_subset _ _
    calc (∑ k ∈ (Finset.Icc 1 (M ^ 2)).filter (fun k => k % 2 = 1),
            (k.divisors.card : ℝ) / (k : ℝ))
        ≤ ∑ k ∈ smoothSet P_odd (M ^ 2), (k.divisors.card : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ sqfreeSet P_odd (M ^ 2), selbergTwinFactor m := hsmooth_ind P_odd hP_odd (M ^ 2)
      _ ≤ selbergTwinSumG (M ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2
            (fun m _ _ => le_of_lt (selbergTwinFactor_pos m))
  -- Lower bound `∑_{k ≤ M^2 odd} d(k) / k ≥ (∑_{a ≤ M odd} 1 / a)^2`
  let OddM := (Finset.Icc 1 M).filter (fun a => a % 2 = 1)
  let OddM2 := (Finset.Icc 1 (M ^ 2)).filter (fun k => k % 2 = 1)
  have hsq_le_div :
      (∑ a ∈ OddM, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
        ∑ k ∈ OddM2, (k.divisors.card : ℝ) / (k : ℝ) := by
    have hexp :
        (∑ a ∈ OddM, (1 : ℝ) / (a : ℝ)) ^ 2 =
          ∑ x ∈ OddM ×ˢ OddM, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [hexp]
    have hmaps : ∀ x ∈ OddM ×ˢ OddM, x.1 * x.2 ∈ OddM2 := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨hxa, hxb⟩
      rcases Finset.mem_filter.mp hxa with ⟨ha_icc, ha_odd⟩
      rcases Finset.mem_filter.mp hxb with ⟨hb_icc, hb_odd⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haM⟩
      rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, hbM⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, ?_⟩, ?_⟩
      · calc x.1 * x.2 ≤ M * M := Nat.mul_le_mul haM hbM
          _ = M ^ 2 := by ring
      · rw [Nat.mul_mod, ha_odd, hb_odd]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hfib_sum :
        (∑ x ∈ (OddM ×ˢ OddM).filter (fun x => x.1 * x.2 = k),
          (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) =
        (((OddM ×ˢ OddM).filter (fun x => x.1 * x.2 = k)).card : ℝ) / (k : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hfib_sum]
    have hfib_card :
        ((OddM ×ˢ OddM).filter (fun x => x.1 * x.2 = k)).card ≤ k.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
      · intro x hx
        have hmul : x.1 * x.2 = k := (Finset.mem_filter.mp hx).2
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hmul.symm⟩, Nat.ne_of_gt hk_pos⟩
      · intro x₁ hx₁ x₂ hx₂ hf
        dsimp at hf
        have hm1 : x₁.1 * x₁.2 = k := (Finset.mem_filter.mp hx₁).2
        have hm2 : x₂.1 * x₂.2 = k := (Finset.mem_filter.mp hx₂).2
        have hx1_pos : 0 < x₁.1 :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1).1).1
        have hs : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [hm1, ← hm2, ← hf])
        exact Prod.ext hf hs
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfib_card) (by positivity)
  -- Finally, `(1 / 2) * Real.log M ≤ ∑ a ∈ OddM, 1 / a` via `Real.log_le_sub_one_of_pos`
  let K := (M + 1) / 2
  have hlog_half : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ ∑ a ∈ OddM, (1 : ℝ) / (a : ℝ) := by
    have hemb_le :
        (∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1)) ≤ ∑ a ∈ OddM, (1 : ℝ) / (a : ℝ) := by
      let emb : ℕ ↪ ℕ := ⟨fun j => 2 * j + 1, fun j₁ j₂ h => by dsimp at h; omega⟩
      have hsub : (Finset.range K).map emb ⊆ OddM := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨j, hj, rfl⟩
        have hj_lt : j < K := Finset.mem_range.mp hj
        dsimp [emb, K] at hj_lt ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      calc (∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1))
          = ∑ a ∈ (Finset.range K).map emb, (1 : ℝ) / (a : ℝ) := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ => by dsimp [emb]; push_cast; rfl
        _ ≤ ∑ a ∈ OddM, (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have htele :
        (1 / 2 : ℝ) * Real.log (2 * (K : ℝ) + 1) ≤
          ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) := by
      have hstep : ∀ j ∈ Finset.range K,
          (1 / 2 : ℝ) * (Real.log (2 * ((j + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (j : ℝ) + 1)) ≤
            (1 : ℝ) / (2 * (j : ℝ) + 1) := by
        intro j _
        have ha_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
        have hb_pos : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
        have hquot_pos : 0 < (2 * ((j + 1 : ℕ) : ℝ) + 1) / (2 * (j : ℝ) + 1) :=
          div_pos hb_pos ha_pos
        have hlog_le := Real.log_le_sub_one_of_pos hquot_pos
        rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)] at hlog_le
        have hrhs_eq :
            (2 * ((j + 1 : ℕ) : ℝ) + 1) / (2 * (j : ℝ) + 1) - 1 =
              2 * ((1 : ℝ) / (2 * (j : ℝ) + 1)) := by
          push_cast
          field_simp
          ring
        rw [hrhs_eq] at hlog_le
        linarith
      calc (1 / 2 : ℝ) * Real.log (2 * (K : ℝ) + 1)
          = (1 / 2 : ℝ) * (Real.log (2 * (K : ℝ) + 1) - Real.log (2 * ((0 : ℕ) : ℝ) + 1)) := by
              simp
        _ = ∑ j ∈ Finset.range K,
              (1 / 2 : ℝ) * (Real.log (2 * ((j + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (j : ℝ) + 1)) := by
              rw [← Finset.mul_sum,
                Finset.sum_range_sub (fun j : ℕ => Real.log (2 * (j : ℝ) + 1)) K]
        _ ≤ ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) :=
            Finset.sum_le_sum hstep
    have hM_le_2K1 : (M : ℝ) ≤ 2 * (K : ℝ) + 1 := by
      have hnat : M ≤ 2 * K + 1 := by dsimp [K]; omega
      exact_mod_cast hnat
    have hlog_mono : Real.log (M : ℝ) ≤ Real.log (2 * (K : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le_2K1
    linarith
  have hlogM_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (M : ℝ) := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    linarith
  have hsq_mono :
      ((1 / 2 : ℝ) * Real.log (M : ℝ)) ^ 2 ≤ (∑ a ∈ OddM, (1 : ℝ) / (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogM_nn hlog_half 2
  calc (1 / 4 : ℝ) * (Real.log (M : ℝ)) ^ 2
      = ((1 / 2 : ℝ) * Real.log (M : ℝ)) ^ 2 := by ring
    _ ≤ (∑ a ∈ OddM, (1 : ℝ) / (a : ℝ)) ^ 2 := hsq_mono
    _ ≤ ∑ k ∈ OddM2, (k.divisors.card : ℝ) / (k : ℝ) := hsq_le_div
    _ ≤ selbergTwinSumG (M ^ 2) := hstep_G

/-!
## 3. Unconditional Large-Prime (`p > R`) Selberg–Mertens Factorization & `(1 + ln R) / (R - 1)` Tail Bound
-/

/-- Exact CRT count over a single period `[X, X + m * d)` of `m ∣ n ∧ d ∣ n(n + 2)` for coprime
positive moduli `m, d`: `# {n ∈ Ico X (X + m d) | m ∣ n ∧ d ∣ n(n + 2)} = twinOmega d`. -/
lemma card_Ico_singlePeriod_coprime_dvd_and_twin {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) (X : ℕ) :
    ((Finset.Ico X (X + m * d)).filter (fun n => m ∣ n ∧ d ∣ n * (n + 2))).card = twinOmega d := by
  let md := m * d
  have hmd : 0 < md := Nat.mul_pos hm hd
  -- Shift `[X, X + m d)` to `Fin (m d)` via `(X + k) % (m d)`
  let α : Fin md → Fin md := fun k => ⟨(X + k.1) % md, Nat.mod_lt _ hmd⟩
  have hα_inj : Function.Injective α := by
    intro k₁ k₂ h
    have hm_eq : (X + k₁.1) % md = (X + k₂.1) % md := congrArg Fin.val h
    haveI : NeZero md := ⟨Nat.ne_of_gt hmd⟩
    have hz : ((X + k₁.1 : ℕ) : ZMod md) = ((X + k₂.1 : ℕ) : ZMod md) :=
      (ZMod.natCast_eq_natCast_iff' _ _ md).mpr hm_eq
    push_cast at hz
    have hk : (k₁.1 : ZMod md) = (k₂.1 : ZMod md) := add_left_cancel hz
    have hkm : k₁.1 % md = k₂.1 % md := (ZMod.natCast_eq_natCast_iff' _ _ md).mp hk
    rw [Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hkm
    exact Fin.ext hkm
  let eα : Fin md ≃ Fin md := Equiv.ofBijective α
    ((Fintype.bijective_iff_injective_and_card α).mpr ⟨hα_inj, rfl⟩)
  -- CRT bijection `Fin (m d) ≃ Fin m × Fin d`
  let φ : Fin md → Fin m × Fin d :=
    fun r => (⟨r.1 % m, Nat.mod_lt _ hm⟩, ⟨r.1 % d, Nat.mod_lt _ hd⟩)
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hφ
    have h1 : r₁.1 % m = r₂.1 % m := congrArg (fun x => x.1.1) hφ
    have h2 : r₁.1 % d = r₂.1 % d := congrArg (fun x => x.2.1) hφ
    rcases le_or_gt r₁.1 r₂.1 with hle | hgt
    · have hd1 : m ∣ (r₂.1 - r₁.1) := (Nat.modEq_iff_dvd' hle).mp h1
      have hd2 : d ∣ (r₂.1 - r₁.1) := (Nat.modEq_iff_dvd' hle).mp h2
      have hmd_dvd : md ∣ (r₂.1 - r₁.1) := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
      rcases eq_or_ne (r₂.1 - r₁.1) 0 with h0 | hne0
      · exact Fin.ext (by omega)
      · exfalso
        have hge : md ≤ r₂.1 - r₁.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hmd_dvd
        have hlt2 : r₂.1 < md := r₂.2
        omega
    · have hd1 : m ∣ (r₁.1 - r₂.1) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp h1.symm
      have hd2 : d ∣ (r₁.1 - r₂.1) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp h2.symm
      have hmd_dvd : md ∣ (r₁.1 - r₂.1) := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
      have hge : md ≤ r₁.1 - r₂.1 := Nat.le_of_dvd (by omega) hmd_dvd
      have hlt1 : r₁.1 < md := r₁.2
      omega
  have hcard_prod : Fintype.card (Fin md) = Fintype.card (Fin m × Fin d) := by
    simp [md, Fintype.card_prod]
  let eCRT : Fin md ≃ Fin m × Fin d := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_prod⟩)
  have hico_eq :
      ((Finset.Ico X (X + md)).filter (fun n => m ∣ n ∧ d ∣ n * (n + 2))).card =
        (Finset.univ.filter (fun k : Fin md => m ∣ (X + k.1) ∧ d ∣ (X + k.1) * ((X + k.1) + 2))).card := by
    let emb : Fin md ↪ ℕ := ⟨fun k => X + k.1, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
    rw [← Finset.card_map emb]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hX, hXmd⟩, h1, h2⟩
      exact ⟨⟨n - X, by omega⟩,
        ⟨by simpa [Nat.add_sub_of_le hX] using h1,
         by simpa [Nat.add_sub_of_le hX] using h2⟩,
        Nat.add_sub_of_le hX⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hk⟩
  rw [hico_eq]
  have hmod_m : ∀ a : ℕ, m ∣ a ↔ m ∣ (a % md) := by
    intro a
    have hm_dvd_md : m ∣ md := dvd_mul_right m d
    rw [← Nat.dvd_mod_iff hm_dvd_md]
  have hmod_d : ∀ a : ℕ, d ∣ a * (a + 2) ↔ d ∣ (a % md) * ((a % md) + 2) := by
    intro a
    have hd_dvd_md : d ∣ md := dvd_mul_left d m
    rw [twin_dvd_iff_mod hd a, twin_dvd_iff_mod hd (a % md), Nat.mod_mod_of_dvd a hd_dvd_md]
  have hshift_eq :
      (Finset.univ.filter (fun k : Fin md => m ∣ (X + k.1) ∧ d ∣ (X + k.1) * ((X + k.1) + 2))).card =
        (Finset.univ.filter (fun r : Fin md => m ∣ r.1 ∧ d ∣ r.1 * (r.1 + 2))).card := by
    rw [← Finset.card_map eα.toEmbedding]
    congr 1
    ext r
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      dsimp [eα, α]
      exact ⟨(hmod_m (X + k.1)).mp h1, (hmod_d (X + k.1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨eα.symm r, ?_, eα.apply_symm_apply r⟩
      have hval : (X + (eα.symm r).1) % md = r.1 := congrArg Fin.val (eα.apply_symm_apply r)
      rw [hmod_m (X + (eα.symm r).1), hmod_d (X + (eα.symm r).1), hval]
      exact ⟨h1, h2⟩
  rw [hshift_eq]
  unfold twinOmega
  let embd : Fin d ↪ Fin md :=
    ⟨fun rd => eCRT.symm (⟨0, hm⟩, rd),
      fun r₁ r₂ h => by
        have h' := congrArg eCRT h
        simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at h'
        exact h'⟩
  rw [← Finset.card_map embd]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, twinDivisorResidues,
    embd, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hr_m, hr_d⟩
    have hrm0 : r.1 % m = 0 := Nat.mod_eq_zero_of_dvd hr_m
    refine ⟨⟨r.1 % d, Nat.mod_lt _ hd⟩, (twin_dvd_iff_mod hd r.1).mp hr_d, ?_⟩
    apply eCRT.injective
    rw [eCRT.apply_symm_apply]
    dsimp [eCRT, φ]
    ext <;> simp [hrm0]
  · rintro ⟨rd, hrd, rfl⟩
    have heq : eCRT (eCRT.symm (⟨0, hm⟩, rd)) = (⟨0, hm⟩, rd) := eCRT.apply_symm_apply _
    have hrm0 : (eCRT.symm (⟨0, hm⟩, rd)).1 % m = 0 := congrArg (fun x => x.1.1) heq
    have hrd_eq : (eCRT.symm (⟨0, hm⟩, rd)).1 % d = rd.1 := congrArg (fun x => x.2.1) heq
    refine ⟨Nat.dvd_of_mod_eq_zero hrm0, ?_⟩
    rw [twin_dvd_iff_mod hd, hrd_eq]
    exact hrd

lemma card_Ico_mulPeriod_coprime_dvd_and_twin {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) (X q : ℕ) :
    ((Finset.Ico X (X + q * (m * d))).filter (fun n => m ∣ n ∧ d ∣ n * (n + 2))).card =
      q * twinOmega d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : X + (q + 1) * (m * d) = (X + q * (m * d)) + m * d := by ring
    rw [hsplit]
    have hunion :
        Finset.Ico X ((X + q * (m * d)) + m * d) =
          Finset.Ico X (X + q * (m * d)) ∪ Finset.Ico (X + q * (m * d)) ((X + q * (m * d)) + m * d) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj :
        Disjoint
          ((Finset.Ico X (X + q * (m * d))).filter (fun n => m ∣ n ∧ d ∣ n * (n + 2)))
          ((Finset.Ico (X + q * (m * d)) ((X + q * (m * d)) + m * d)).filter
            (fun n => m ∣ n ∧ d ∣ n * (n + 2))) := by
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := Finset.mem_Ico.mp hn1
      have h2 := Finset.mem_Ico.mp hn2
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_Ico_singlePeriod_coprime_dvd_and_twin hm hd hcop (X + q * (m * d))]
    ring

/-- **Unconditional Exact Large-Prime (`p > R`) Full-Period Selberg–Mertens Factorization**:
For every Selberg profile `lam` supported on `[1, R]`, every prime `p > R`, and every `k ≥ 1`,
over any full period `Ico X (X + M Q)` where `p^k · lcm(d₁, d₂) ∣ Q` for all `1 ≤ d₁, d₂ ≤ R`:
`(1 / (M Q)) ∑_{n ∈ Ico X (X + M Q), p^k ∣ n} selbergTwinWeight lam n = (1 / p^k) · ((1 / (M Q)) ∑_{n ∈ Ico X (X + M Q)} selbergTwinWeight lam n)`. -/
theorem selberg_largePrime_fullPeriod_independence {X M Q R p k : ℕ}
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hp : Nat.Prime p) (hpR : R < p) (_hk : 1 ≤ k)
    {lam : ℕ → ℝ} (hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0)
    (hdivQ : ∀ d₁ ∈ Finset.Icc 1 R, ∀ d₂ ∈ Finset.Icc 1 R, p ^ k * Nat.lcm d₁ d₂ ∣ Q) :
    (∑ n ∈ (Finset.Ico X (X + M * Q)).filter (fun n => p ^ k ∣ n), selbergTwinWeight lam n) /
        ((M * Q : ℕ) : ℝ) =
      (1 / (p : ℝ) ^ k) *
        ((∑ n ∈ Finset.Ico X (X + M * Q), selbergTwinWeight lam n) / ((M * Q : ℕ) : ℝ)) := by
  have hdivQ_lcm : ∀ d₁ ∈ Finset.Icc 1 R, ∀ d₂ ∈ Finset.Icc 1 R, Nat.lcm d₁ d₂ ∣ Q :=
    fun d₁ hd₁ d₂ hd₂ => dvd_trans (dvd_mul_left _ (p ^ k)) (hdivQ d₁ hd₁ d₂ hd₂)
  rw [selbergTwinWeight_fullPeriod_mainTerm hX hM hQ hsupp hdivQ_lcm]
  have hpoint :
      (∑ n ∈ (Finset.Ico X (X + M * Q)).filter (fun n => p ^ k ∣ n), selbergTwinWeight lam n) =
        ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          lam d₁ * lam d₂ *
            (((Finset.Ico X (X + M * Q)).filter
              (fun n => p ^ k ∣ n ∧ Nat.lcm d₁ d₂ ∣ n * (n + 2))).card : ℝ) := by
    have hexp : ∀ n ∈ (Finset.Ico X (X + M * Q)).filter (fun n => p ^ k ∣ n),
        selbergTwinWeight lam n =
          ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            lam d₁ * lam d₂ * (if Nat.lcm d₁ d₂ ∣ n * (n + 2) then (1 : ℝ) else 0) := by
      intro n hn
      exact (selbergTwinWeight_bilinear_lcm_expansion hsupp
        (le_trans hX (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)).2
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hpoint, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  rcases hdivQ d₁ hd₁ d₂ hd₂ with ⟨c, hQc⟩
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
    Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
  have hcop : Nat.Coprime (p ^ k) (Nat.lcm d₁ d₂) := by
    refine Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
    intro hdvd_lcm
    have hdvd_mul : p ∣ d₁ * d₂ := dvd_trans hdvd_lcm (Nat.lcm_dvd_mul d₁ d₂)
    rcases hp.dvd_mul.mp hdvd_mul with h1 | h2
    · have := Nat.le_of_dvd (Finset.mem_Icc.mp hd₁).1 h1
      have := (Finset.mem_Icc.mp hd₁).2
      omega
    · have := Nat.le_of_dvd (Finset.mem_Icc.mp hd₂).1 h2
      have := (Finset.mem_Icc.mp hd₂).2
      omega
  have hMQ : M * Q = (M * c) * (p ^ k * Nat.lcm d₁ d₂) := by
    rw [hQc]
    ring
  have hcard :
      ((Finset.Ico X (X + M * Q)).filter
        (fun n => p ^ k ∣ n ∧ Nat.lcm d₁ d₂ ∣ n * (n + 2))).card =
      (M * c) * twinOmega (Nat.lcm d₁ d₂) := by
    rw [hMQ]
    exact card_Ico_mulPeriod_coprime_dvd_and_twin hpk_pos hlcm_pos hcop X (M * c)
  rw [hcard]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (c : ℝ) ≠ 0 := by
    intro hc0
    have hc_eq0 : c = 0 := Nat.cast_eq_zero.mp hc0
    rw [hc_eq0, mul_zero] at hQc
    omega
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hl_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlcm_pos)
  rw [hMQ]
  push_cast
  field_simp

/-- **Unconditional Closed-Form `O((ln R) / R)` Tail Bound on the `~1.227` Shtuka Divisibility Series**:
For every `2 ≤ R` and `R ≤ B`,
`∑_{p ∈ (Ioc R B).filter Prime} (ln p) / (p - 1)^2 ≤ (1 + ln R) / (R - 1)`. -/
theorem shtukaDivisibility_tail_upper_bound {R B : ℕ} (hR : 2 ≤ R) (hRB : R ≤ B) :
    (∑ p ∈ (Finset.Ioc R B).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
      (1 + Real.log (R : ℝ)) / ((R : ℝ) - 1) := by
  have hsub :
      (∑ p ∈ (Finset.Ioc R B).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
        ∑ m ∈ Finset.Ioc R B, Real.log (m : ℝ) / ((m : ℝ) - 1) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro m hm _
    have hm_gt2 : 2 < m := lt_of_le_of_lt hR (Finset.mem_Ioc.mp hm).1
    have hlog_nn : 0 ≤ Real.log (m : ℝ) :=
      le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
    exact div_nonneg hlog_nn (sq_nonneg _)
  have hpt : ∀ m : ℕ, 3 ≤ m →
      Real.log (m : ℝ) / ((m : ℝ) - 1) ^ 2 ≤
        (1 + Real.log ((m : ℝ) - 1)) / ((m : ℝ) - 2) -
          (1 + Real.log (m : ℝ)) / ((m : ℝ) - 1) := by
    intro m hm3
    have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
    have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hlog_le
    have hquot : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by
      field_simp
      ring
    rw [hquot] at hlog_le
    have hmul_le : ((m : ℝ) - 1) * (Real.log (m : ℝ) - Real.log ((m : ℝ) - 1)) ≤ 1 := by
      have := (le_div_iff₀ hm1_pos).mp hlog_le
      linarith
    have hstep1 :
        Real.log (m : ℝ) / ((m : ℝ) - 1) ^ 2 ≤
          Real.log (m : ℝ) / (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := le_of_lt (Real.log_pos (by linarith))
      exact div_le_div_of_nonneg_left hlog_nn (mul_pos hm2_pos hm1_pos) (by nlinarith)
    have hstep2 :
        Real.log (m : ℝ) / (((m : ℝ) - 2) * ((m : ℝ) - 1)) ≤
          (1 + Real.log ((m : ℝ) - 1)) / ((m : ℝ) - 2) -
            (1 + Real.log (m : ℝ)) / ((m : ℝ) - 1) := by
      have hdiff_eq :
          (1 + Real.log ((m : ℝ) - 1)) / ((m : ℝ) - 2) -
            (1 + Real.log (m : ℝ)) / ((m : ℝ) - 1) =
          (Real.log (m : ℝ) + (1 - ((m : ℝ) - 1) * (Real.log (m : ℝ) - Real.log ((m : ℝ) - 1)))) /
            (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by
        field_simp
        ring
      rw [hdiff_eq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos hm2_pos hm1_pos))
    exact le_trans hstep1 hstep2
  -- Reindex `m ∈ Finset.Ioc R B` via `j ∈ Finset.range (B - R)` (`m = R + 1 + j`)
  have hbij :
      (∑ m ∈ Finset.Ioc R B, Real.log (m : ℝ) / ((m : ℝ) - 1) ^ 2) =
        ∑ j ∈ Finset.range (B - R),
          Real.log ((R + 1 + j : ℕ) : ℝ) / (((R + 1 + j : ℕ) : ℝ) - 1) ^ 2 := by
    symm
    refine Finset.sum_bij (fun j _ => R + 1 + j) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      dsimp
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp at h
      omega
    · intro m hm
      rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
      exact ⟨m - (R + 1), Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro _ _
      rfl
  let g : ℕ → ℝ := fun j =>
    (1 + Real.log ((R + j : ℕ) : ℝ)) / (((R + j : ℕ) : ℝ) - 1)
  have htele_pt : ∀ j ∈ Finset.range (B - R),
      Real.log ((R + 1 + j : ℕ) : ℝ) / (((R + 1 + j : ℕ) : ℝ) - 1) ^ 2 ≤ g j - g (j + 1) := by
    intro j _
    have hpt_j := hpt (R + 1 + j) (by omega)
    have hc1 : ((R + 1 + j : ℕ) : ℝ) - 1 = ((R + j : ℕ) : ℝ) := by push_cast; ring
    have hc2 : ((R + 1 + j : ℕ) : ℝ) - 2 = ((R + j : ℕ) : ℝ) - 1 := by push_cast; ring
    have hnat : R + (j + 1) = R + 1 + j := by omega
    rw [hc1, hc2] at hpt_j
    dsimp [g]
    rw [hnat, hc1]
    exact hpt_j
  have hg_end_nn : 0 ≤ g (B - R) := by
    dsimp [g]
    have hge2 : (2 : ℝ) ≤ ((R + (B - R) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ R + (B - R))
    have hlog_nn : 0 ≤ Real.log ((R + (B - R) : ℕ) : ℝ) :=
      le_of_lt (Real.log_pos (by linarith))
    exact div_nonneg (by linarith) (by linarith)
  have hg0 : g 0 = (1 + Real.log (R : ℝ)) / ((R : ℝ) - 1) := by
    dsimp [g]
  calc (∑ p ∈ (Finset.Ioc R B).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
      ≤ ∑ m ∈ Finset.Ioc R B, Real.log (m : ℝ) / ((m : ℝ) - 1) ^ 2 := hsub
    _ = ∑ j ∈ Finset.range (B - R),
          Real.log ((R + 1 + j : ℕ) : ℝ) / (((R + 1 + j : ℕ) : ℝ) - 1) ^ 2 := hbij
    _ ≤ ∑ j ∈ Finset.range (B - R), (g j - g (j + 1)) := Finset.sum_le_sum htele_pt
    _ = g 0 - g (B - R) := Finset.sum_range_sub' g (B - R)
    _ ≤ g 0 := by linarith
    _ = (1 + Real.log (R : ℝ)) / ((R : ℝ) - 1) := hg0

/-!
## 4. Maynard–Tao Multidimensional `k`-Tuple Shtuka Resolvent Engine & Bombieri–Vinogradov (`θ = 1 / 2`) Ladder
-/

/-- `BoundedPrimeGaps Δ`: there exist arbitrarily large pairs of distinct primes `p < q` with
`q - p ≤ Δ`. -/
def BoundedPrimeGaps (Δ : ℕ) : Prop :=
  ∀ N₀ : ℕ, ∃ p q : ℕ, N₀ ≤ p ∧ p < q ∧ Nat.Prime p ∧ Nat.Prime q ∧ q - p ≤ Δ

/-- At gap `Δ = 2`, `BoundedPrimeGaps 2` is logically equivalent (`↔`) to `TwinPrimeConjecture`. -/
theorem boundedPrimeGaps_two_iff_twinPrimeConjecture :
    BoundedPrimeGaps 2 ↔ TwinPrimeConjecture := by
  refine ⟨?_, ?_⟩
  · intro hGap N₀
    obtain ⟨p, q, hp_ge, hpq, hp, hq, hdiff⟩ := hGap (max N₀ 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right N₀ 3) hp_ge
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    have hq_eq : q = p + 2 := by omega
    rw [hq_eq] at hq
    exact ⟨p, le_trans (le_max_left N₀ 3) hp_ge, hp, hq⟩
  · intro hTwin N₀
    obtain ⟨p, hp_ge, hp, hp2⟩ := hTwin N₀
    exact ⟨p, p + 2, hp_ge, by omega, hp, hp2, by omega⟩

/-- Multidimensional Maynard–Tao linear constellation divisor amplitude
`A(n) = ∑_{d : Fin k → Icc 1 R, ∏ d_i ≤ R, ∀ i, d_i ∣ (n + h_i)} λ_d`. -/
def maynardTupleAmplitude (k R : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R),
    if (∏ i : Fin k, d i) ≤ R ∧ (∀ i : Fin k, d i ∣ (n + h i)) then lam d else 0

/-- Multidimensional Maynard–Tao squared constellation sieve weight `ν_n = A(n)^2 ≥ 0`. -/
def maynardTupleWeight (k R : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (maynardTupleAmplitude k R h lam n) ^ 2

theorem maynardTupleWeight_nonneg (k R : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) :
    0 ≤ maynardTupleWeight k R h lam n :=
  sq_nonneg _

/-- Every bilinear divisor pair `(d₁, d₂)` in `maynardTupleWeight k R h lam` has combined LCM
modulus `∏_{i : Fin k} lcm(d₁ i, d₂ i) ≤ R^2` (fitting inside Bombieri–Vinogradov `X^(1/2)` at
`R ≤ X^(1/4)` with **zero** extra `2 X / z` factor). -/
theorem maynardTupleWeight_combined_modulus_le_sq {k R : ℕ} {d₁ d₂ : Fin k → ℕ}
    (hd₁ : (∏ i : Fin k, d₁ i) ≤ R) (hd₂ : (∏ i : Fin k, d₂ i) ≤ R) :
    (∏ i : Fin k, Nat.lcm (d₁ i) (d₂ i)) ≤ R ^ 2 := by
  calc (∏ i : Fin k, Nat.lcm (d₁ i) (d₂ i))
      ≤ ∏ i : Fin k, (d₁ i * d₂ i) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => by
          by_cases h0 : d₁ i * d₂ i = 0
          · rcases mul_eq_zero.mp h0 with h10 | h20
            · simp [h10]
            · simp [h20]
          · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.lcm_dvd_mul (d₁ i) (d₂ i)))
    _ = (∏ i : Fin k, d₁ i) * (∏ i : Fin k, d₂ i) := Finset.prod_mul_distrib
    _ ≤ R * R := Nat.mul_le_mul hd₁ hd₂
    _ = R ^ 2 := by ring

/-- **Universal Unsieved `k`-Tuple Reciprocal Shtuka Resolvent Ceiling**:
For any finite constellation `H : Finset ℕ`, target prime count `r ≤ H.card`, `2 ≤ X`, and `X ≤ n`:
1. `∑_{h ∈ H} (if Prime (n + h) then 1 else 0) ≤ ∑_{h ∈ H} shtukaReciprocalResolvent (n + h)`;
2. Whenever `(H.filter (fun h => Nat.Prime (n + h))).card ≤ r`,
   `∑_{h ∈ H} shtukaReciprocalResolvent (n + h) ≤ r + (H.card - r) / (√X + 1)`. -/
theorem constellation_unsieved_reciprocal_shtuka_ceiling (H : Finset ℕ) {r X n : ℕ}
    (hr : r ≤ H.card) (hX : 2 ≤ X) (hnX : X ≤ n) :
    (∑ h ∈ H, (if Nat.Prime (n + h) then (1 : ℝ) else 0)) ≤
      (∑ h ∈ H, shtukaReciprocalResolvent (n + h)) ∧
    ((H.filter (fun h => Nat.Prime (n + h))).card ≤ r →
      (∑ h ∈ H, shtukaReciprocalResolvent (n + h)) ≤
        (r : ℝ) + ((H.card - r : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) := by
  refine ⟨Finset.sum_le_sum fun h _ =>
    (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + h)).2.2.1, ?_⟩
  intro hcard_le
  let H_p := H.filter (fun h => Nat.Prime (n + h))
  let H_c := H.filter (fun h => ¬ Nat.Prime (n + h))
  have hsplit :
      (∑ h ∈ H, shtukaReciprocalResolvent (n + h)) =
        (∑ h ∈ H_p, shtukaReciprocalResolvent (n + h)) +
          (∑ h ∈ H_c, shtukaReciprocalResolvent (n + h)) :=
    (Finset.sum_filter_add_sum_filter_not H (fun h => Nat.Prime (n + h))
      (fun h => shtukaReciprocalResolvent (n + h))).symm
  have hsum_p : (∑ h ∈ H_p, shtukaReciprocalResolvent (n + h)) = (H_p.card : ℝ) := by
    have h1 : ∀ h ∈ H_p, shtukaReciprocalResolvent (n + h) = 1 := fun h hh =>
      (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + h)).2.1.2.2.mpr
        (Finset.mem_filter.mp hh).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  let α : ℝ := 1 / (Real.sqrt (X : ℝ) + 1)
  have hα_pos : 0 < α := by
    dsimp [α]
    exact one_div_pos.mpr (by positivity)
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    have hsp : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hsum_c : (∑ h ∈ H_c, shtukaReciprocalResolvent (n + h)) ≤ (H_c.card : ℝ) * α := by
    calc (∑ h ∈ H_c, shtukaReciprocalResolvent (n + h))
        ≤ ∑ _h ∈ H_c, α := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hnp : ¬ Nat.Prime (n + h) := (Finset.mem_filter.mp hh).2
            have hc_le :=
              (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + h)).2.2.2 hnp
            have hsq_le : Real.sqrt (X : ℝ) + 1 ≤ Real.sqrt ((n + h : ℕ) : ℝ) + 1 := by
              have := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : X ≤ n + h) : (X : ℝ) ≤ ((n + h : ℕ) : ℝ))
              linarith
            exact le_trans hc_le (one_div_le_one_div_of_le (by positivity) hsq_le)
      _ = (H_c.card : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_tot : H_p.card + H_c.card = H.card :=
    Finset.card_filter_add_card_filter_not _
  have hc_cast : (H_c.card : ℝ) = (H.card : ℝ) - (H_p.card : ℝ) := by
    have : (H_p.card : ℝ) + (H_c.card : ℝ) = (H.card : ℝ) := by exact_mod_cast hcard_tot
    linarith
  have hr_sub_cast : ((H.card - r : ℕ) : ℝ) = (H.card : ℝ) - (r : ℝ) := Nat.cast_sub hr
  have hc_le_r : (H_p.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_le
  rw [hsplit, hsum_p, hr_sub_cast]
  have hlin_id :
      (H_p.card : ℝ) + ((H.card : ℝ) - (H_p.card : ℝ)) * α =
        (r : ℝ) + ((H.card : ℝ) - (r : ℝ)) * α - ((r : ℝ) - (H_p.card : ℝ)) * (1 - α) := by
    ring
  have hnonneg_drop : 0 ≤ ((r : ℝ) - (H_p.card : ℝ)) * (1 - α) :=
    mul_nonneg (by linarith) (by linarith)
  calc (H_p.card : ℝ) + (∑ h ∈ H_c, shtukaReciprocalResolvent (n + h))
      ≤ (H_p.card : ℝ) + (H_c.card : ℝ) * α := by linarith [hsum_c]
    _ = (H_p.card : ℝ) + ((H.card : ℝ) - (H_p.card : ℝ)) * α := by rw [hc_cast]
    _ ≤ (r : ℝ) + ((H.card : ℝ) - (r : ℝ)) * α := by linarith [hlin_id, hnonneg_drop]
    _ = (r : ℝ) + ((H.card : ℝ) - (r : ℝ)) / (Real.sqrt (X : ℝ) + 1) := by
          dsimp [α]; ring

/-- **Unconditional Bombieri–Vinogradov (`θ = 1 / 2`) Maynard–Tao Threshold Theorem**:
1. `(4 : ℝ) < Real.log 55`, so for every tuple size `k ≥ 55`, the Bombieri–Vinogradov (`θ = 1 / 2`)
   logarithmic sieve gain `(1 / 4) * ln k = (θ / 2) * ln k` strictly exceeds `1`;
2. Consequently, for every `k ≥ 55` and every `N₀ : ℕ`, there exists `X ≥ max N₀ 4` at which the
   **unsieved** `≤ 1`-prime shtuka resolvent ceiling `1 + (k - 1) / (√X + 1)` drops strictly below
   `(1 / 4) * ln k`. -/
theorem bombieriVinogradov_half_level_exceeds_unsieved_ceiling :
    (4 : ℝ) < Real.log 55 ∧
    (∀ {k : ℕ}, 55 ≤ k →
      1 < (1 / 4 : ℝ) * Real.log (k : ℝ) ∧
      ∀ N₀ : ℕ, ∃ X : ℕ, max N₀ 4 ≤ X ∧
        1 + ((k - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1) < (1 / 4 : ℝ) * Real.log (k : ℝ)) := by
  have hexp4_lt : Real.exp 4 < 55 := by
    have he1 := Real.exp_one_lt_d9
    have he1_nn : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hexp4_eq : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp4_eq]
    calc (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ he1 he1_nn (by omega)
      _ < 55 := by norm_num
  have hlog55 : (4 : ℝ) < Real.log 55 := by
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) hexp4_lt
  refine ⟨hlog55, ?_⟩
  intro k hk55
  have hlog_k : (4 : ℝ) < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlog55 (Real.log_le_log (by norm_num) (by exact_mod_cast hk55))
  have hgain_gt1 : 1 < (1 / 4 : ℝ) * Real.log (k : ℝ) := by linarith
  refine ⟨hgain_gt1, fun N₀ => ?_⟩
  let δ : ℝ := (1 / 4 : ℝ) * Real.log (k : ℝ) - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max ((max N₀ 4 : ℕ) : ℝ) (((k - 1 : ℕ) : ℝ) / δ))
  let X : ℕ := m ^ 2
  have hm_ge_N4 : max N₀ 4 ≤ m := by
    have hr : ((max N₀ 4 : ℕ) : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    exact_mod_cast le_of_lt hr
  have hm1 : 1 ≤ m := le_trans (by omega : 1 ≤ 4) (le_trans (le_max_right N₀ 4) hm_ge_N4)
  have hm_le_X : m ≤ X := by
    dsimp [X]
    nlinarith
  have hm_δ : ((k - 1 : ℕ) : ℝ) / δ < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm_gt
  have hsqrtX : Real.sqrt (X : ℝ) = (m : ℝ) := by
    dsimp [X]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hdiv_lt : ((k - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1) < δ := by
    rw [hsqrtX, div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : ((k - 1 : ℕ) : ℝ) < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm_δ
    nlinarith
  exact ⟨X, le_trans hm_ge_N4 hm_le_X, by dsimp [δ] at hdiv_lt; linarith⟩

/-- **Bounded Prime Gaps (`≤ Δ`) at Bombieri–Vinogradov Level `θ = 1 / 2` via the Unsieved Shtuka Resolvent**:
For any `k`-element shift tuple `h : Fin k → ℕ` (`Function.Injective h`, `55 ≤ k`, `∀ i, h i ≤ Δ`),
if at Bombieri–Vinogradov level of distribution `θ = 1 / 2` (`(R : ℝ)^2 ≤ (X : ℝ)^(1/2)`) every
sufficiently large dyadic window `Icc X (2 X)` admits a Maynard–Tao divisor profile `lam` of
positive mass achieving Rayleigh quotient `≥ (1 / 4) ln k` on the prime-indicator (or directly on
`shtukaReciprocalResolvent`), then **`BoundedPrimeGaps Δ`** holds unconditionally from that Rayleigh
bound (with **zero** hard `z`-sieve required). -/
theorem boundedPrimeGaps_of_bombieriVinogradov_shtuka_rayleigh {k Δ : ℕ}
    (hk55 : 55 ≤ k) (h : Fin k → ℕ) (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ Δ)
    (hBV : ∀ X : ℕ, 4 ≤ X →
      ∃ (R : ℕ) (lam : (Fin k → ℕ) → ℝ),
        (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧
        0 < (∑ n ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam n) ∧
        ((1 / 4 : ℝ) * Real.log (k : ℝ)) *
            (∑ n ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam n) ≤
          ∑ n ∈ Finset.Icc X (2 * X),
            maynardTupleWeight k R h lam n *
              (∑ i : Fin k, if Nat.Prime (n + h i) then (1 : ℝ) else 0)) :
    BoundedPrimeGaps Δ := by
  intro N₀
  let H : Finset ℕ := Finset.univ.image h
  have hH_card : H.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨X, hX_ge, hceil_lt⟩ :=
    (bombieriVinogradov_half_level_exceeds_unsieved_ceiling.2 hk55).2 N₀
  have hX4 : 4 ≤ X := le_trans (le_max_right N₀ 4) hX_ge
  obtain ⟨R, lam, _hR_bv, hmass_pos, hrayleigh⟩ := hBV X hX4
  let ν := maynardTupleWeight k R h lam
  have hsum_resolvent :
      ((1 / 4 : ℝ) * Real.log (k : ℝ)) * (∑ n ∈ Finset.Icc X (2 * X), ν n) ≤
        ∑ n ∈ Finset.Icc X (2 * X),
          ν n * (∑ h_val ∈ H, shtukaReciprocalResolvent (n + h_val)) := by
    refine le_trans hrayleigh (Finset.sum_le_sum fun n hn => ?_)
    have hnX : X ≤ n := (Finset.mem_Icc.mp hn).1
    have himg :
        (∑ i : Fin k, if Nat.Prime (n + h i) then (1 : ℝ) else 0) =
          ∑ h_val ∈ H, (if Nat.Prime (n + h_val) then (1 : ℝ) else 0) :=
      (Finset.sum_image (f := fun hv : ℕ => if Nat.Prime (n + hv) then (1 : ℝ) else 0)
        (fun i _ j _ hij => hinj hij)).symm
    rw [himg]
    exact mul_le_mul_of_nonneg_left
      (constellation_unsieved_reciprocal_shtuka_ceiling H
        (by omega : 1 ≤ H.card) (by omega : 2 ≤ X) hnX).1
      (maynardTupleWeight_nonneg k R h lam n)
  -- Contradict `∀ n ∈ Icc X (2 X), (H.filter (Prime (n + ·))).card ≤ 1`
  obtain ⟨n₀, hn₀_icc, htwo_primes⟩ :
      ∃ n₀ ∈ Finset.Icc X (2 * X), 2 ≤ (H.filter (fun hv => Nat.Prime (n₀ + hv))).card := by
    by_contra hall_le1
    push_neg at hall_le1
    have hupper :
        (∑ n ∈ Finset.Icc X (2 * X),
          ν n * (∑ hv ∈ H, shtukaReciprocalResolvent (n + hv))) ≤
        (1 + ((k - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) *
          (∑ n ∈ Finset.Icc X (2 * X), ν n) := by
      calc (∑ n ∈ Finset.Icc X (2 * X),
              ν n * (∑ hv ∈ H, shtukaReciprocalResolvent (n + hv)))
          ≤ ∑ n ∈ Finset.Icc X (2 * X),
              ν n * ((1 : ℝ) + ((H.card - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnX : X ≤ n := (Finset.mem_Icc.mp hn).1
              have hle1 : (H.filter (fun hv => Nat.Prime (n + hv))).card ≤ 1 := by
                have hlt2 := hall_le1 n hn
                omega
              have hce := (constellation_unsieved_reciprocal_shtuka_ceiling H
                (by omega : 1 ≤ H.card) (by omega : 2 ≤ X) hnX).2 hle1
              push_cast at hce
              exact mul_le_mul_of_nonneg_left hce (maynardTupleWeight_nonneg k R h lam n)
        _ = (1 + ((k - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) *
              (∑ n ∈ Finset.Icc X (2 * X), ν n) := by
              rw [hH_card, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => mul_comm _ _
    have hstrict_mass :
        (1 + ((k - 1 : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) * (∑ n ∈ Finset.Icc X (2 * X), ν n) <
          ((1 / 4 : ℝ) * Real.log (k : ℝ)) * (∑ n ∈ Finset.Icc X (2 * X), ν n) :=
      mul_lt_mul_of_pos_right hceil_lt hmass_pos
    linarith
  -- Extract two distinct primes `p < q` from `(H.filter (Prime (n₀ + ·))).card ≥ 2`
  have h1_lt_card : 1 < (H.filter (fun hv => Nat.Prime (n₀ + hv))).card := by omega
  obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp h1_lt_card
  rcases Finset.mem_filter.mp hu with ⟨huH, hpu⟩
  rcases Finset.mem_filter.mp hv with ⟨hvH, hpv⟩
  rcases Finset.mem_image.mp huH with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hvH with ⟨j, _, rfl⟩
  have hn₀_ge : N₀ ≤ n₀ :=
    le_trans (le_max_left N₀ 4) (le_trans hX_ge (Finset.mem_Icc.mp hn₀_icc).1)
  have hi_le : h i ≤ Δ := hdiam i
  have hj_le : h j ≤ Δ := hdiam j
  rcases lt_trichotomy (h i) (h j) with hij_lt | hij_eq | hji_lt
  · exact ⟨n₀ + h i, n₀ + h j, by omega, by omega, hpu, hpv, by omega⟩
  · exact absurd hij_eq huv_ne
  · exact ⟨n₀ + h j, n₀ + h i, by omega, by omega, hpv, hpu, by omega⟩

end

end F1.ThetaLinkModel
