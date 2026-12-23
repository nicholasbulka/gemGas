import ShtukaMultiplicity.BombieriVinogradovLargeSieveBridge_candidate

/-!
# Active Frontier: Shtuka Dispersion Bilinear Semiprime Reduction & Unconditional Rough `L^2` Progression Equidistribution

This module unbundles and sharpens the shifted-survivor shtuka dispersion condition
`ElliottHalberstamShtukaDispersion θ C_M` from `ShtukaMertensSelbergDispersion_candidate.lean`,
connecting it directly to the unconditional Multiplicative Large Sieve
(`mellendijk_large_sieve_unconditional`, `C_LS = 10`) proved in
`BombieriVinogradovLargeSieveBridge_candidate.lean`:

1. **Complete Additivity, Exact `Ω = 2` Semiprime Anatomy (`B < (z + 1)^3`), Tight Two-Sided
   `(m - 1) f(m)` Pinch, & Type-II Bilinear Decomposition**:
   - `shtukaOrdinalf_mul` & `shtukaOrdinalf_prime`: complete additivity `f(a b) = f(a) + f(b)` on
     nonzero naturals and `f(p) = ln p / (p - 1)` on primes.
   - `semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds`: exact factorized gap
     identities and tight two-sided pinch
     `(p + 1) ln(p q) ≤ (p q - 1) f(p q) ≤ (q + 1) ln(p q)` for all primes `p ≤ q` (with both
     equalities achieved if and only if `p = q`).
   - `rough_composite_eq_semiprime_and_envelope_of_lt_cube`: whenever `2 ≤ m ≤ B`,
     `z < m.minFac`, `¬ Nat.Prime m`, and `B < (z + 1)^3`, `m` is strictly an `Ω = 2` semiprime
     `p * q` (`z + 1 ≤ p ≤ q ≤ B / (z + 1)`) satisfying
     `(z + 2) ln m ≤ (m - 1) f(m) ≤ (⌊B / (z + 1)⌋ + 1) ln m`.
   - `mertensCompositeOffDiag_typeII_bilinear_decomposition`: splits `mertensCompositeOffDiag`
     identically into negligible prime squares `p^2` (unconditionally `≤ 2 B ln B · V_max`) plus
     the exact Type-II distinct-prime bilinear sum over `z < p < q ≤ B / (z + 1)` with `p q ∈ S`.

2. **Unbundling `ElliottHalberstamShtukaDispersion`: Rough Sieve-Blindness (`R ≤ z`), Quantitative
   Parity-Breaking Equivalence, `f(n)`-Free Semiprime-Fraction Reduction, & `(119, 121)` Witness**:
   - `selbergTwinWeight_eq_sq_on_zRough_of_le`: whenever `R ≤ z` and `lam` is supported on `[1, R]`,
     every joint `z`-rough survivor `n` (`z < n.minFac ∧ z < (n + 2).minFac`) satisfies
     `selbergTwinWeight lam n = (lam 1)^2` — the sieve weight is identically blind between twin
     primes `(P_1, P_1)` and `z`-rough semiprime pairs `(P_2, P_2)`, whereas `(n - 1) f(n)` jumps
     from `ln n` on primes to `≥ (z + 2) ln n` on composites.
   - `elliottHalberstamShtukaDispersion_iff_unweighted_on_R_le_z`: unbundles the `(X, z, R)` clause
     of `ElliottHalberstamShtukaDispersion` across the `R ≤ z` regime (`1 / 2 < θ ≤ 1`) into pure
     nonemptiness `S.Nonempty` plus unweighted (`ν ≡ 1`) composite swapped-Mertens bounds.
   - `mertens_dispersion_forces_strict_parity_breaking_and_twin_mass`: proves that the swapped
     Mertens dispersion bound forces the composite-rail weight sum strictly below `< 1` times total
     mass (`≤ (z / (z + 1)) ∑ ν`, upgraded to `z / (z + 2)` when `B + 2 < (z + 1)^3`), breaking
     the `k = 2` Selberg parity ceiling and extracting `≥ (1 / (z + 1)) ∑ ν` twin-prime weight.
   - `twinPrimeConjecture_of_rough_semiprime_density_beat`: pure `f(n)`-free converse reduction of
     `TwinPrimeConjecture` to beating composite-rail weight fraction
     `z / (⌊(B + 2) / (z + 1)⌋ + 1) · (ln X / ln(B + 2))` on `z`-rough twin survivors.
   - `joint_rough_without_parity_breaking_counterexample_119_121`: explicit witness `(119, 121)`
     at `X = 100, z = 6` (`(z + 1)^2 ≤ X`, `2 X + 2 < (z + 1)^3`) showing `S.Nonempty` alone allows
     `(7 · 17, 11^2)` without the `< 1` parity-breaking dispersion bound.

3. **Unconditional Barban–Davenport–Halberstam `L^2` Progression Variance up to `Q = z` for
   `z`-Rough Sequences (Powered by `mellendijk_large_sieve_unconditional`, `C_LS = 10`)**:
   - `changeLevel_apply_of_minFac_gt`: for every `1 ≤ q ≤ z`, `d ∣ q`, and `z`-rough `n ≥ 1`
     (`z < n.minFac`), `Nat.Coprime n q` and `(changeLevel hd ξ) (n : ZMod q) = ξ (n : ZMod d)`
     with zero coprimality twist loss.
   - `totient_mul_ge`, `div_totient_le_sum_sqfree_divisors`, & `sum_one_div_totient_le_cube_log`:
     `∑_{1 ≤ m ≤ M} 1 / φ(m) ≤ (1 + ln M)^3`.
   - `zRough_barban_davenport_halberstam_variance_unconditional` &
     `zRough_selectedResidue_L1_progression_bound_unconditional`: unconditional `L^2` progression
     variance `≤ 10 (1 + ln Q)^3 (N + Q^2) ∑_{1 ≤ n ≤ N} c(n)^2` (and Cauchy–Schwarz `L^1`
     residue-selection bound) across all `1 ≤ q ≤ ⌊Q⌋` up to `Q ≤ z`, with zero Siegel–Walfisz or
     `θ > 1 / 2` postulates.
   - `roughCompositeShtuka_bdh_variance_unconditional`: instantiates the unconditional `L^2`
     progression variance directly on the `z`-rough composite shtuka sequence `(n - 1) f(n)` on
     `[X, 2 X]` (`2 X < (z + 1)^3`, `Q ≤ z`), bounding its `L^2` norm via the tight Section 1
     semiprime envelope.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Exact `Ω = 2` Semiprime Anatomy (`B < (z + 1)^3`), Tight Two-Sided Pinch, & Type-II Bilinear Decomposition
-/

/-- Elementary separation `ln r / (r - 1) ≤ 1 < r · ln r / (r - 1)` for every integer `r ≥ 2`
(using `ln r ≤ r - 1` and `e < 2.7182818286 < 3 ≤ 4`). -/
lemma log_div_pred_le_one_lt_mul_log_div_pred {r : ℕ} (hr : 2 ≤ r) :
    Real.log (r : ℝ) / ((r : ℝ) - 1) ≤ 1 ∧
    1 < (r : ℝ) * Real.log (r : ℝ) / ((r : ℝ) - 1) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  refine ⟨(div_le_one hr1_pos).mpr (Real.log_le_sub_one_of_pos hr_pos), ?_⟩
  rw [one_lt_div hr1_pos]
  by_cases hr2 : r = 2
  · subst hr2
    have h4 : (2 : ℝ) * Real.log (2 : ℝ) = Real.log 4 := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    have hexp4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog4 : 1 < Real.log 4 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
    push_cast
    linarith
  · have hr3 : 3 ≤ r := by omega
    have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    have hexp_r : Real.exp 1 < (r : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog_gt1 : 1 < Real.log (r : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_r
    nlinarith

/-- **Exact Factorized Gap Identities and Tight Two-Sided Semiprime Pinch**:
For any primes `p ≤ q`:
1. `(p q - 1) f(p q) - (p + 1) ln(p q) = (q - p) · (p ln p / (p - 1) - ln q / (q - 1))`;
2. `(q + 1) ln(p q) - (p q - 1) f(p q) = (q - p) · (q ln q / (q - 1) - ln p / (p - 1))`;
3. `(p + 1) ln(p q) ≤ (p q - 1) f(p q) ≤ (q + 1) ln(p q)`, with strict inequalities whenever
   `p < q` and equalities when `p = q`. -/
theorem semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≤ q) :
    (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) -
        ((p + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) =
      ((q : ℝ) - (p : ℝ)) *
        ((p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1) -
          Real.log (q : ℝ) / ((q : ℝ) - 1)) ∧
    ((q + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) -
        (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) =
      ((q : ℝ) - (p : ℝ)) *
        ((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) -
          Real.log (p : ℝ) / ((p : ℝ) - 1)) ∧
    ((p + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) ≤
      (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) ∧
    (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) ≤
      ((q + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hf_pq :
      shtukaOrdinalf (p * q) =
        Real.log (p : ℝ) / ((p : ℝ) - 1) + Real.log (q : ℝ) / ((q : ℝ) - 1) := by
    rw [shtukaOrdinalf_mul hp.ne_zero hq.ne_zero, shtukaOrdinalf_prime hp, shtukaOrdinalf_prime hq]
    rfl
  have hlog_pq :
      Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hq.ne_zero)]
  have hid_lo :
      (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) -
          ((p + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) =
        ((q : ℝ) - (p : ℝ)) *
          ((p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1) -
            Real.log (q : ℝ) / ((q : ℝ) - 1)) := by
    rw [hf_pq, hlog_pq]
    push_cast
    field_simp
    ring
  have hid_hi :
      ((q + 1 : ℕ) : ℝ) * Real.log ((p * q : ℕ) : ℝ) -
          (((p * q : ℕ) : ℝ) - 1) * shtukaOrdinalf (p * q) =
        ((q : ℝ) - (p : ℝ)) *
          ((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) -
            Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hf_pq, hlog_pq]
    push_cast
    field_simp
    ring
  have hqp_nn : (0 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
    have : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hp_sep := log_div_pred_le_one_lt_mul_log_div_pred hp.two_le
  have hq_sep := log_div_pred_le_one_lt_mul_log_div_pred hq.two_le
  have hlo_nn :
      0 ≤ ((q : ℝ) - (p : ℝ)) *
        ((p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1) -
          Real.log (q : ℝ) / ((q : ℝ) - 1)) :=
    mul_nonneg hqp_nn (by linarith [hp_sep.2, hq_sep.1])
  have hhi_nn :
      0 ≤ ((q : ℝ) - (p : ℝ)) *
        ((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) -
          Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
    mul_nonneg hqp_nn (by linarith [hq_sep.2, hp_sep.1])
  refine ⟨hid_lo, hid_hi, ?_, ?_⟩
  · linarith [hid_lo, hlo_nn]
  · linarith [hid_hi, hhi_nn]

/-- **Exact `Ω = 2` Semiprime Collapse and Two-Sided `(m - 1) f(m)` Envelope Below `(z + 1)^3`**:
Whenever `2 ≤ m ≤ B`, `z < m.minFac`, `¬ Nat.Prime m`, and `B < (z + 1)^3`:
1. `p := m.minFac` and `q := m / m.minFac` are both prime with `p * q = m` and
   `z + 1 ≤ p ≤ q ≤ B / (z + 1)`;
2. `((z + 2 : ℕ) : ℝ) * ln m ≤ (m - 1) f(m) ≤ (⌊B / (z + 1)⌋ + 1) * ln m`. -/
theorem rough_composite_eq_semiprime_and_envelope_of_lt_cube
    {z B m : ℕ} (hm2 : 2 ≤ m) (hmB : m ≤ B) (hz : z < m.minFac)
    (hcomp : ¬ Nat.Prime m) (hcube : B < (z + 1) ^ 3) :
    Nat.Prime m.minFac ∧
    Nat.Prime (m / m.minFac) ∧
    m.minFac * (m / m.minFac) = m ∧
    z + 1 ≤ m.minFac ∧
    m.minFac ≤ m / m.minFac ∧
    m / m.minFac ≤ B / (z + 1) ∧
    ((z + 2 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ ((m : ℝ) - 1) * shtukaOrdinalf m ∧
    ((m : ℝ) - 1) * shtukaOrdinalf m ≤
      (((B / (z + 1) : ℕ) : ℝ) + 1) * Real.log (m : ℝ) := by
  let p := m.minFac
  let q := m / p
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hpq_eq : p * q = m := Nat.mul_div_cancel' hp_dvd
  have hp_ge : z + 1 ≤ p := by omega
  have hp_sq_le : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
  have hp_le_q : p ≤ q := by
    have hpp : p * p ≤ p * q := by simpa [sq, hpq_eq] using hp_sq_le
    exact Nat.le_of_mul_le_mul_left hpp hp.pos
  have hq2 : 2 ≤ q := le_trans hp.two_le hp_le_q
  have hq : Nat.Prime q := by
    by_contra hnot_q
    have hq_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnot_q
    have hqm_pr : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
    have hqm_dvd_m : q.minFac ∣ m :=
      dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [mul_comm, hpq_eq]⟩
    have hp_le_qm : p ≤ q.minFac := Nat.minFac_le_of_dvd hqm_pr.two_le hqm_dvd_m
    have hzp1_sq_le_q : (z + 1) ^ 2 ≤ q := by
      calc (z + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
        _ ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hp_le_qm 2
        _ ≤ q := hq_sq
    have hcube_le_m : (z + 1) ^ 3 ≤ m := by
      calc (z + 1) ^ 3 = (z + 1) * (z + 1) ^ 2 := by ring
        _ ≤ p * q := Nat.mul_le_mul hp_ge hzp1_sq_le_q
        _ = m := hpq_eq
    omega
  have hq_ub : q ≤ B / (z + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc q * (z + 1) = (z + 1) * q := mul_comm _ _
      _ ≤ p * q := Nat.mul_le_mul_right q hp_ge
      _ = m := hpq_eq
      _ ≤ B := hmB
  have hpinch := semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds hp hq hp_le_q
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlo : ((z + 2 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ ((m : ℝ) - 1) * shtukaOrdinalf m := by
    calc ((z + 2 : ℕ) : ℝ) * Real.log (m : ℝ)
        ≤ ((p + 1 : ℕ) : ℝ) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : z + 2 ≤ p + 1)) hlog_nn
      _ ≤ ((m : ℝ) - 1) * shtukaOrdinalf m := by
          simpa [hpq_eq] using hpinch.2.2.1
  have hhi :
      ((m : ℝ) - 1) * shtukaOrdinalf m ≤
        (((B / (z + 1) : ℕ) : ℝ) + 1) * Real.log (m : ℝ) := by
    calc ((m : ℝ) - 1) * shtukaOrdinalf m
        ≤ ((q + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
          simpa [hpq_eq] using hpinch.2.2.2
      _ ≤ (((B / (z + 1) : ℕ) : ℝ) + 1) * Real.log (m : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog_nn
          have : (q : ℝ) ≤ ((B / (z + 1) : ℕ) : ℝ) := by exact_mod_cast hq_ub
          push_cast
          linarith
  exact ⟨hp, hq, hpq_eq, hp_ge, hp_le_q, hq_ub, hlo, hhi⟩

/-- **Exact Prime-Square vs. Type-II Distinct-Prime Bilinear Decomposition of `mertensCompositeOffDiag`**:
Whenever `1 ≤ B < (z + 1)^3` and `∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac`:
1. `mertensCompositeOffDiag z B S ν` equals the prime-square sum over
   `p ∈ (Ioc z √B).filter Prime` (`p^2 ∈ S`) plus the pure Type-II bilinear distinct-prime sum
   over `(p, q)` prime with `z < p < q ≤ B / (z + 1)` and `p * q ∈ S`;
2. Whenever `∀ n ∈ S, 0 ≤ ν n ∧ ν n ≤ V_max` (`0 ≤ V_max`), the prime-square contribution is
   bounded unconditionally by `2 * B * ln B * V_max`. -/
theorem mertensCompositeOffDiag_typeII_bilinear_decomposition
    {z B : ℕ} {S : Finset ℕ} {ν : ℕ → ℝ} {V_max : ℝ}
    (hB1 : 1 ≤ B) (hcube : B < (z + 1) ^ 3)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac) :
    let P_sq := ((Finset.Ioc z (Nat.sqrt B)).filter Nat.Prime).filter (fun p => p ^ 2 ∈ S)
    let Pairs_II :=
      (((Finset.Ioc z B).filter Nat.Prime) ×ˢ
        ((Finset.Ioc z (B / (z + 1))).filter Nat.Prime)).filter
        (fun pq => pq.1 < pq.2 ∧ pq.1 * pq.2 ∈ S)
    mertensCompositeOffDiag z B S ν =
      (∑ p ∈ P_sq,
        ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ)) +
      (∑ pq ∈ Pairs_II,
        ν (pq.1 * pq.2) * (((pq.1 * pq.2 : ℕ) : ℝ) - 1) *
          (Real.log (pq.1 : ℝ) / ((pq.1 : ℝ) - 1) +
            Real.log (pq.2 : ℝ) / ((pq.2 : ℝ) - 1))) ∧
    ((0 ≤ V_max ∧ ∀ n ∈ S, 0 ≤ ν n ∧ ν n ≤ V_max) →
      (∑ p ∈ P_sq,
        ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤
      2 * (B : ℝ) * Real.log (B : ℝ) * V_max) := by
  intro P_sq Pairs_II
  let S_comp := S.filter (fun n => ¬ Nat.Prime n)
  let S_sq := S_comp.filter (fun n => n.minFac = n / n.minFac)
  let S_II := S_comp.filter (fun n => ¬ (n.minFac = n / n.minFac))
  have hbase := (swapped_mertens_diagonal_offDiagonal_split z B S ν hS).1
  have hsplit :
      (∑ n ∈ S_comp, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
        (∑ n ∈ S_sq, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) +
        (∑ n ∈ S_II, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) :=
    (Finset.sum_filter_add_sum_filter_not S_comp (fun n => n.minFac = n / n.minFac) _).symm
  -- Bijection 1: `S_sq ≃ P_sq` via `n ↦ n.minFac` (`p ↦ p^2`)
  have hsq_eq :
      (∑ n ∈ S_sq, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
        ∑ p ∈ P_sq, ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun n _ => n.minFac) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_c, heq_pq⟩
      rcases Finset.mem_filter.mp hn_c with ⟨hnS, hcomp⟩
      rcases hS n hnS with ⟨hn2, hnB, hzn⟩
      have hsemi := rough_composite_eq_semiprime_and_envelope_of_lt_cube hn2 hnB hzn hcomp hcube
      have hnsq : n.minFac ^ 2 = n := by
        calc n.minFac ^ 2 = n.minFac * n.minFac := sq _
          _ = n.minFac * (n / n.minFac) := by rw [← heq_pq]
          _ = n := hsemi.2.2.1
      have hp_le_sqrt : n.minFac ≤ Nat.sqrt B :=
        Nat.le_sqrt.mpr (by rw [← sq, hnsq]; exact hnB)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzn, hp_le_sqrt⟩, hsemi.1⟩,
         by rwa [hnsq]⟩
    · intro n₁ hn₁ n₂ hn₂ hmin_eq
      dsimp at hmin_eq
      rcases Finset.mem_filter.mp hn₁ with ⟨hn₁_c, heq₁⟩
      rcases Finset.mem_filter.mp hn₂ with ⟨hn₂_c, heq₂⟩
      rcases Finset.mem_filter.mp hn₁_c with ⟨hn₁S, hcomp₁⟩
      rcases Finset.mem_filter.mp hn₂_c with ⟨hn₂S, hcomp₂⟩
      have hs₁ := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n₁ hn₁S).1 (hS n₁ hn₁S).2.1 (hS n₁ hn₁S).2.2 hcomp₁ hcube
      have hs₂ := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n₂ hn₂S).1 (hS n₂ hn₂S).2.1 (hS n₂ hn₂S).2.2 hcomp₂ hcube
      have hsq₁ : n₁.minFac * n₁.minFac = n₁ := by
        conv_lhs => arg 2; rw [heq₁]
        exact hs₁.2.2.1
      have hsq₂ : n₂.minFac * n₂.minFac = n₂ := by
        conv_lhs => arg 2; rw [heq₂]
        exact hs₂.2.2.1
      rw [← hsq₁, ← hsq₂, hmin_eq]
    · intro p hp_mem
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_ioc_pr, hp2_S⟩
      have hp : Nat.Prime p := (Finset.mem_filter.mp hp_ioc_pr).2
      have hp2_ge4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      have hnot_pr : ¬ Nat.Prime (p ^ 2) := by
        intro hpr
        have heq := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (dvd_pow_self p (by norm_num))
        have := hp.two_le
        nlinarith
      have hmin_p2 : (p ^ 2).minFac = p := by
        have hm_pr : Nat.Prime (p ^ 2).minFac := Nat.minFac_prime (by omega)
        have hm_dvd_p : (p ^ 2).minFac ∣ p := hm_pr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ 2))
        exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp hm_dvd_p
      refine ⟨p ^ 2, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hp2_S, hnot_pr⟩, by rw [hmin_p2, sq, Nat.mul_div_right p hp.pos]⟩,
        hmin_p2⟩
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_c, heq_pq⟩
      rcases Finset.mem_filter.mp hn_c with ⟨hnS, hcomp⟩
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n hnS).1 (hS n hnS).2.1 (hS n hnS).2.2 hcomp hcube
      have hnsq : n.minFac ^ 2 = n := by
        calc n.minFac ^ 2 = n.minFac * n.minFac := sq _
          _ = n.minFac * (n / n.minFac) := by rw [← heq_pq]
          _ = n := hs.2.2.1
      have hpinch := semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds
        hs.1 hs.1 (le_refl n.minFac)
      have hval :
          (((n.minFac ^ 2 : ℕ) : ℝ) - 1) * shtukaOrdinalf (n.minFac ^ 2) =
            ((n.minFac + 1 : ℕ) : ℝ) * Real.log ((n.minFac ^ 2 : ℕ) : ℝ) := by
        have h1 : n.minFac * n.minFac = n.minFac ^ 2 := (sq _).symm
        linarith [h1 ▸ hpinch.2.2.1, h1 ▸ hpinch.2.2.2]
      rw [hnsq] at hval ⊢
      calc ν n * ((n : ℝ) - 1) * shtukaOrdinalf n
          = ν n * (((n : ℝ) - 1) * shtukaOrdinalf n) := by ring
        _ = ν n * (((n.minFac + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by rw [hval]
        _ = ν n * ((n.minFac + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by ring
  -- Bijection 2: `S_II ≃ Pairs_II` via `n ↦ (n.minFac, n / n.minFac)` (`(p, q) ↦ p * q`)
  have hII_eq :
      (∑ n ∈ S_II, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
        ∑ pq ∈ Pairs_II,
          ν (pq.1 * pq.2) * (((pq.1 * pq.2 : ℕ) : ℝ) - 1) *
            (Real.log (pq.1 : ℝ) / ((pq.1 : ℝ) - 1) +
              Real.log (pq.2 : ℝ) / ((pq.2 : ℝ) - 1)) := by
    refine Finset.sum_bij (fun n _ => (n.minFac, n / n.minFac)) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_c, hne_pq⟩
      rcases Finset.mem_filter.mp hn_c with ⟨hnS, hcomp⟩
      rcases hS n hnS with ⟨hn2, hnB, hzn⟩
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube hn2 hnB hzn hcomp hcube
      have hlt_pq : n.minFac < n / n.minFac := lt_of_le_of_ne hs.2.2.2.2.1 hne_pq
      have hp_le_B : n.minFac ≤ B :=
        le_trans hs.2.2.2.2.1 (le_trans hs.2.2.2.2.2.1 (Nat.div_le_self B (z + 1)))
      have hq_gt_z : z < n / n.minFac := lt_of_lt_of_le hzn hs.2.2.2.2.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzn, hp_le_B⟩, hs.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_z, hs.2.2.2.2.2.1⟩, hs.2.1⟩⟩,
         hlt_pq, by rwa [hs.2.2.1]⟩
    · intro n₁ hn₁ n₂ hn₂ hpair_eq
      dsimp at hpair_eq
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1 with ⟨hn₁S, hcomp₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1 with ⟨hn₂S, hcomp₂⟩
      have hs₁ := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n₁ hn₁S).1 (hS n₁ hn₁S).2.1 (hS n₁ hn₁S).2.2 hcomp₁ hcube
      have hs₂ := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n₂ hn₂S).1 (hS n₂ hn₂S).2.1 (hS n₂ hn₂S).2.2 hcomp₂ hcube
      have h1 : n₁.minFac = n₂.minFac := (Prod.mk.inj hpair_eq).1
      have h2 : n₁ / n₁.minFac = n₂ / n₂.minFac := (Prod.mk.inj hpair_eq).2
      calc n₁ = n₁.minFac * (n₁ / n₁.minFac) := hs₁.2.2.1.symm
        _ = n₁.minFac * (n₂ / n₂.minFac) := by rw [h2]
        _ = n₂.minFac * (n₂ / n₂.minFac) := by rw [h1]
        _ = n₂ := hs₂.2.2.1
    · intro pq hpq_mem
      rcases Finset.mem_filter.mp hpq_mem with ⟨hpq_prod, hlt, hpq_S⟩
      rcases Finset.mem_product.mp hpq_prod with ⟨hp_f, hq_f⟩
      have hp : Nat.Prime pq.1 := (Finset.mem_filter.mp hp_f).2
      have hq : Nat.Prime pq.2 := (Finset.mem_filter.mp hq_f).2
      have hpq_ge4 : 4 ≤ pq.1 * pq.2 := by
        have := hp.two_le; have := hq.two_le; nlinarith
      have hnot_pr : ¬ Nat.Prime (pq.1 * pq.2) := by
        intro hpr
        have heq := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (dvd_mul_right pq.1 pq.2)
        have := hp.two_le; have := hq.two_le; nlinarith
      have hmin_pq : (pq.1 * pq.2).minFac = pq.1 := by
        have hm_pr : Nat.Prime (pq.1 * pq.2).minFac := Nat.minFac_prime (by omega)
        have hm_le_p : (pq.1 * pq.2).minFac ≤ pq.1 :=
          Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right pq.1 pq.2)
        rcases hm_pr.prime.2.2 pq.1 pq.2 (Nat.minFac_dvd (pq.1 * pq.2)) with hdp | hdq
        · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp hdp
        · have heq_q := (Nat.prime_dvd_prime_iff_eq hm_pr hq).mp hdq
          omega
      have hdiv_pq : (pq.1 * pq.2) / (pq.1 * pq.2).minFac = pq.2 := by
        rw [hmin_pq, Nat.mul_div_right pq.2 hp.pos]
      refine ⟨pq.1 * pq.2, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpq_S, hnot_pr⟩,
          by rw [hmin_pq, Nat.mul_div_right pq.2 hp.pos]; exact ne_of_lt hlt⟩,
        Prod.ext hmin_pq hdiv_pq⟩
    · intro n hn
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn).1 with ⟨hnS, hcomp⟩
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (hS n hnS).1 (hS n hnS).2.1 (hS n hnS).2.2 hcomp hcube
      have hf_eq :
          shtukaOrdinalf (n.minFac * (n / n.minFac)) =
            Real.log (n.minFac : ℝ) / ((n.minFac : ℝ) - 1) +
              Real.log ((n / n.minFac : ℕ) : ℝ) / (((n / n.minFac : ℕ) : ℝ) - 1) := by
        rw [shtukaOrdinalf_mul hs.1.ne_zero hs.2.1.ne_zero, shtukaOrdinalf_prime hs.1,
          shtukaOrdinalf_prime hs.2.1]
        rfl
      rw [hs.2.2.1] at hf_eq ⊢
      rw [hf_eq]
  refine ⟨by rw [hbase, hsplit, hsq_eq, hII_eq], ?_⟩
  rintro ⟨hV_nn, hν_bd⟩
  have hsub_sq : P_sq ⊆ Finset.Icc 1 (Nat.sqrt B) := by
    intro p hp_mem
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp_mem).1 with ⟨hp_ioc, hp_pr⟩
    exact Finset.mem_Icc.mpr ⟨le_trans (by norm_num) hp_pr.two_le, (Finset.mem_Ioc.mp hp_ioc).2⟩
  have hcard_le : (P_sq.card : ℝ) ≤ (Nat.sqrt B : ℝ) := by
    have hc : P_sq.card ≤ (Finset.Icc 1 (Nat.sqrt B)).card := Finset.card_le_card hsub_sq
    simpa using (Nat.cast_le (α := ℝ).mpr hc)
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
  have hpt : ∀ p ∈ P_sq,
      ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ) ≤
        ((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) * V_max := by
    intro p hp_mem
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_f, hp2_S⟩
    have hp_le : p ≤ Nat.sqrt B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_f).1).2
    have hp2_B : p ^ 2 ≤ B := (hS (p ^ 2) hp2_S).2.1
    have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hS (p ^ 2) hp2_S).1)
    have hlog_le : Real.log ((p ^ 2 : ℕ) : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hp2_pos (by exact_mod_cast hp2_B)
    have hlog_p2_nn : 0 ≤ Real.log ((p ^ 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (hS (p ^ 2) hp2_S).1)
    rcases hν_bd (p ^ 2) hp2_S with ⟨hν_nn, hν_le⟩
    have h1 : ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ) ≤
        ((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) :=
      mul_le_mul (by exact_mod_cast Nat.add_le_add_right hp_le 1) hlog_le hlog_p2_nn
        (Nat.cast_nonneg _)
    calc ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ)
        = (((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ)) * ν (p ^ 2) := by ring
      _ ≤ (((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ)) * V_max :=
          mul_le_mul h1 hν_le hν_nn (mul_nonneg (Nat.cast_nonneg _) hlogB_nn)
      _ = ((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) * V_max := by ring
  have hsqrt_prod :
      (Nat.sqrt B : ℝ) * ((Nat.sqrt B + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by
    have hs1 : 1 ≤ Nat.sqrt B := Nat.le_sqrt.mpr (by omega)
    have hsq_le : Nat.sqrt B * Nat.sqrt B ≤ B := Nat.sqrt_le B
    have hnat : Nat.sqrt B * (Nat.sqrt B + 1) ≤ 2 * B := by nlinarith
    exact_mod_cast hnat
  calc (∑ p ∈ P_sq, ν (p ^ 2) * ((p + 1 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ))
      ≤ ∑ _p ∈ P_sq, (((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) * V_max) :=
        Finset.sum_le_sum hpt
    _ = (P_sq.card : ℝ) * (((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) * V_max) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt B : ℝ) * (((Nat.sqrt B + 1 : ℕ) : ℝ) * Real.log (B : ℝ) * V_max) :=
        mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogB_nn) hV_nn)
    _ = ((Nat.sqrt B : ℝ) * ((Nat.sqrt B + 1 : ℕ) : ℝ)) * (Real.log (B : ℝ) * V_max) := by ring
    _ ≤ (2 * (B : ℝ)) * (Real.log (B : ℝ) * V_max) :=
        mul_le_mul_of_nonneg_right hsqrt_prod (mul_nonneg hlogB_nn hV_nn)
    _ = 2 * (B : ℝ) * Real.log (B : ℝ) * V_max := by ring

/-!
## 2. Unbundling `ElliottHalberstamShtukaDispersion`: Sieve-Blindness (`R ≤ z`), Parity-Breaking Equivalence, `f(n)`-Free Reduction, & `(119, 121)` Witness
-/

/-- **Rough Sieve-Blindness Lemma (`R ≤ z`)**:
Whenever `R ≤ z` and `lam : ℕ → ℝ` is supported on `[1, R]`, every integer `n ≥ 1` whose rails
`n` and `n + 2` are both `z`-rough (`z < n.minFac ∧ z < (n + 2).minFac`) has no divisor
`1 < d ≤ R` dividing `n * (n + 2)`, so:
1. `selbergTwinAmplitude lam n = lam 1`;
2. `selbergTwinWeight lam n = (lam 1)^2` identically (unable to tell a twin prime pair apart
   from a `z`-rough semiprime pair `(p₁ p₂, q₁ q₂)` without the shtuka observable `(n - 1) f(n)`). -/
theorem selbergTwinWeight_eq_sq_on_zRough_of_le
    {R z n : ℕ} {lam : ℕ → ℝ}
    (hRz : R ≤ z)
    (hsupp : ∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0)
    (hn1 : 1 ≤ n) (hmin1 : z < n.minFac) (hmin2 : z < (n + 2).minFac) :
    selbergTwinAmplitude lam n = lam 1 ∧
    selbergTwinWeight lam n = (lam 1) ^ 2 := by
  have h1_mem : (1 : ℕ) ∈ (n * (n + 2)).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
  have hamp : selbergTwinAmplitude lam n = lam 1 := by
    unfold selbergTwinAmplitude
    rw [Finset.sum_eq_single 1]
    · intro d hd hne1
      rcases Nat.mem_divisors.mp hd with ⟨hd_dvd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne1
      have hp_le_d : p ≤ d := Nat.le_of_dvd hd_pos (Nat.minFac_dvd d)
      have hp_prod : p ∣ n * (n + 2) := dvd_trans (Nat.minFac_dvd d) hd_dvd
      have hz_lt_p : z < p := by
        rcases hp.prime.2.2 n (n + 2) hp_prod with hpn | hpn2
        · exact lt_of_lt_of_le hmin1 (Nat.minFac_le_of_dvd hp.two_le hpn)
        · exact lt_of_lt_of_le hmin2 (Nat.minFac_le_of_dvd hp.two_le hpn2)
      exact hsupp d (Or.inr (by omega))
    · intro hnot
      exact absurd h1_mem hnot
  exact ⟨hamp, by unfold selbergTwinWeight; rw [hamp]⟩

/-- Linear homogeneity of `mertensCompositeOffDiag` and `mertensShiftedCompositeOffDiag` with
respect to constant weights `fun _ => c`. -/
lemma mertensOffDiag_const_weight (z B B2 : ℕ) (S : Finset ℕ) (c : ℝ) :
    mertensCompositeOffDiag z B S (fun _ => c) =
      c * mertensCompositeOffDiag z B S (fun _ => 1) ∧
    mertensShiftedCompositeOffDiag z B2 S (fun _ => c) =
      c * mertensShiftedCompositeOffDiag z B2 S (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · unfold mertensCompositeOffDiag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, mul_comm c (primeWeight p), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · unfold mertensShiftedCompositeOffDiag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, mul_comm c (primeWeight p), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring

/-- **Exact Unbundling of `ElliottHalberstamShtukaDispersion` in the `R ≤ z` Regime**:
For every `4 ≤ X` and `1 ≤ R ≤ z` (which covers every dyadic scale `(X, z, R)` produced by
`level_of_distribution_gt_half_threshold_dichotomy` across `1 / 2 < θ ≤ 1`), the existential
Selberg-weight dispersion condition on `S = (Icc X (2 * X)).filter (z < minFac ∧ z < minFac(·+2))`
holds **if and only if** `S.Nonempty` and the unweighted (`ν ≡ 1`) composite swapped-Mertens sums
on `n` and `n + 2` each satisfy `≤ (C_M * X / z + (1 / 4) * z * ln X) * S.card`. -/
theorem elliottHalberstamShtukaDispersion_iff_unweighted_on_R_le_z
    {X z R : ℕ} {C_M : ℝ} (hX4 : 4 ≤ X) (hR1 : 1 ≤ R) (hRz : R ≤ z) :
    let S := (Finset.Icc X (2 * X)).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)
    (∃ lam : ℕ → ℝ,
      (∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) ∧
      0 < (∑ n ∈ S, selbergTwinWeight lam n) ∧
      mertensCompositeOffDiag z (2 * X) S (selbergTwinWeight lam) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (∑ n ∈ S, selbergTwinWeight lam n) ∧
      mertensShiftedCompositeOffDiag z (2 * X + 2) S (selbergTwinWeight lam) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (∑ n ∈ S, selbergTwinWeight lam n)) ↔
    (S.Nonempty ∧
      mertensCompositeOffDiag z (2 * X) S (fun _ => 1) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (S.card : ℝ) ∧
      mertensShiftedCompositeOffDiag z (2 * X + 2) S (fun _ => 1) ≤
        (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
          (S.card : ℝ)) := by
  intro S
  have hS_info : ∀ n ∈ S, 2 ≤ n ∧ n ≤ 2 * X ∧ z < n.minFac ∧ z < (n + 2).minFac := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, h1, h2⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hnX, hn2X⟩
    exact ⟨by omega, hn2X, h1, h2⟩
  constructor
  · rintro ⟨lam, hsupp, hmass, hoff1, hoff2⟩
    have hconst_on_S : ∀ n ∈ S, selbergTwinWeight lam n = (lam 1) ^ 2 := fun n hn =>
      (selbergTwinWeight_eq_sq_on_zRough_of_le hRz hsupp
        (le_trans (by norm_num) (hS_info n hn).1) (hS_info n hn).2.2.1
        (hS_info n hn).2.2.2).2
    have hsum_S : (∑ n ∈ S, selbergTwinWeight lam n) = (S.card : ℝ) * (lam 1) ^ 2 := by
      rw [Finset.sum_congr rfl hconst_on_S, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_S] at hmass hoff1 hoff2
    have hlam1_sq_pos : 0 < (lam 1) ^ 2 := by
      by_contra hle
      push_neg at hle
      have h0 : (lam 1) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [h0, mul_zero] at hmass
      linarith
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := pos_of_mul_pos_left hmass (sq_nonneg _)
    have hnonempty : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
    have hoff1_eq :
        mertensCompositeOffDiag z (2 * X) S (selbergTwinWeight lam) =
          (lam 1) ^ 2 * mertensCompositeOffDiag z (2 * X) S (fun _ => 1) := by
      rw [(swapped_mertens_diagonal_offDiagonal_split z (2 * X) S (selbergTwinWeight lam)
            (fun n hn => ⟨(hS_info n hn).1, (hS_info n hn).2.1, (hS_info n hn).2.2.1⟩)).1,
          (swapped_mertens_diagonal_offDiagonal_split z (2 * X) S (fun _ => 1)
            (fun n hn => ⟨(hS_info n hn).1, (hS_info n hn).2.1, (hS_info n hn).2.2.1⟩)).1,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hconst_on_S n (Finset.mem_filter.mp hn).1]
      ring
    have hoff2_eq :
        mertensShiftedCompositeOffDiag z (2 * X + 2) S (selbergTwinWeight lam) =
          (lam 1) ^ 2 * mertensShiftedCompositeOffDiag z (2 * X + 2) S (fun _ => 1) := by
      rw [swapped_mertens_shifted_offDiagonal_eq z (2 * X + 2) S (selbergTwinWeight lam)
            (fun n hn => ⟨(hS_info n hn).1, Nat.add_le_add_right (hS_info n hn).2.1 2,
              (hS_info n hn).2.2.2⟩),
          swapped_mertens_shifted_offDiagonal_eq z (2 * X + 2) S (fun _ => 1)
            (fun n hn => ⟨(hS_info n hn).1, Nat.add_le_add_right (hS_info n hn).2.1 2,
              (hS_info n hn).2.2.2⟩),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hconst_on_S n (Finset.mem_filter.mp hn).1]
      ring
    rw [hoff1_eq] at hoff1
    rw [hoff2_eq] at hoff2
    refine ⟨hnonempty, ?_, ?_⟩
    · exact le_of_mul_le_mul_left
        (by linarith [show (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
              ((S.card : ℝ) * (lam 1) ^ 2) =
              (lam 1) ^ 2 *
                ((C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
                  (S.card : ℝ)) by ring])
        hlam1_sq_pos
    · exact le_of_mul_le_mul_left
        (by linarith [show (C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
              ((S.card : ℝ) * (lam 1) ^ 2) =
              (lam 1) ^ 2 *
                ((C_M * (X : ℝ) / (z : ℝ) + (1 / 4 : ℝ) * (z : ℝ) * Real.log (X : ℝ)) *
                  (S.card : ℝ)) by ring])
        hlam1_sq_pos
  · rintro ⟨hnonempty, hu1, hu2⟩
    let lam₀ : ℕ → ℝ := fun d => if d = 1 then 1 else 0
    have hsupp₀ : ∀ d : ℕ, (d = 0 ∨ R < d) → lam₀ d = 0 := by
      intro d hd
      dsimp [lam₀]
      rcases hd with rfl | hgt
      · simp
      · rw [if_neg (by omega)]
    have hconst₀ : ∀ n ∈ S, selbergTwinWeight lam₀ n = 1 := by
      intro n hn
      rw [(selbergTwinWeight_eq_sq_on_zRough_of_le hRz hsupp₀
        (le_trans (by norm_num) (hS_info n hn).1) (hS_info n hn).2.2.1
        (hS_info n hn).2.2.2).2]
      dsimp [lam₀]; norm_num
    have hsum₀ : (∑ n ∈ S, selbergTwinWeight lam₀ n) = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl hconst₀, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1_eq :
        mertensCompositeOffDiag z (2 * X) S (selbergTwinWeight lam₀) =
          mertensCompositeOffDiag z (2 * X) S (fun _ => 1) := by
      rw [(swapped_mertens_diagonal_offDiagonal_split z (2 * X) S (selbergTwinWeight lam₀)
            (fun n hn => ⟨(hS_info n hn).1, (hS_info n hn).2.1, (hS_info n hn).2.2.1⟩)).1,
          (swapped_mertens_diagonal_offDiagonal_split z (2 * X) S (fun _ => 1)
            (fun n hn => ⟨(hS_info n hn).1, (hS_info n hn).2.1, (hS_info n hn).2.2.1⟩)).1]
      exact Finset.sum_congr rfl fun n hn => by rw [hconst₀ n (Finset.mem_filter.mp hn).1]
    have h2_eq :
        mertensShiftedCompositeOffDiag z (2 * X + 2) S (selbergTwinWeight lam₀) =
          mertensShiftedCompositeOffDiag z (2 * X + 2) S (fun _ => 1) := by
      rw [swapped_mertens_shifted_offDiagonal_eq z (2 * X + 2) S (selbergTwinWeight lam₀)
            (fun n hn => ⟨(hS_info n hn).1, Nat.add_le_add_right (hS_info n hn).2.1 2,
              (hS_info n hn).2.2.2⟩),
          swapped_mertens_shifted_offDiagonal_eq z (2 * X + 2) S (fun _ => 1)
            (fun n hn => ⟨(hS_info n hn).1, Nat.add_le_add_right (hS_info n hn).2.1 2,
              (hS_info n hn).2.2.2⟩)]
      exact Finset.sum_congr rfl fun n hn => by rw [hconst₀ n (Finset.mem_filter.mp hn).1]
    refine ⟨lam₀, hsupp₀, ?_, ?_, ?_⟩
    · rw [hsum₀]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hnonempty)
    · rwa [h1_eq, hsum₀]
    · rwa [h2_eq, hsum₀]

/-- **Quantitative Parity-Barrier Breaking & Twin-Prime Mass Extraction from Shtuka Dispersion**:
Whenever `2 ≤ X`, `∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac`,
`∀ n ∈ S, 0 ≤ ν n`, `0 < ∑_{n ∈ S} ν n`, and
`mertensCompositeOffDiag z B S ν + mertensShiftedCompositeOffDiag z (B + 2) S ν ≤ z · ln X · ∑_{n ∈ S} ν n`:
1. **Strict `< 1` Parity Breaking**:
   `(∑_{n ∈ S, ¬ Prime n} ν n) + (∑_{n ∈ S, ¬ Prime(n+2)} ν n) ≤ (z / (z + 1)) · ∑_{n ∈ S} ν n < ∑_{n ∈ S} ν n`
   (and if `B + 2 < (z + 1)^3`, strengthened to `≤ (z / (z + 2)) · ∑_{n ∈ S} ν n`!);
2. **Quantitative Twin-Prime Weight Lower Bound**:
   `(1 / (z + 1)) · ∑_{n ∈ S} ν n ≤ ∑_{n ∈ S, TwinPrimePair n} ν n`
   (and if `B + 2 < (z + 1)^3`, strengthened to `(2 / (z + 2)) · ∑_{n ∈ S} ν n ≤ ∑_{n ∈ S, TwinPrimePair n} ν n`). -/
theorem mertens_dispersion_forces_strict_parity_breaking_and_twin_mass
    {X B z : ℕ} {S : Finset ℕ} {ν : ℕ → ℝ}
    (hX2 : 2 ≤ X)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac)
    (hν_nn : ∀ n ∈ S, 0 ≤ ν n)
    (hν_pos : 0 < ∑ n ∈ S, ν n)
    (hdisp :
      mertensCompositeOffDiag z B S ν + mertensShiftedCompositeOffDiag z (B + 2) S ν ≤
        (z : ℝ) * Real.log (X : ℝ) * (∑ n ∈ S, ν n)) :
    let W_comp :=
      (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n) +
      (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), ν n)
    W_comp ≤ ((z : ℝ) / ((z + 1 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ∧
    W_comp < (∑ n ∈ S, ν n) ∧
    (1 / ((z + 1 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤
      (∑ n ∈ S.filter TwinPrimePair, ν n) ∧
    (B + 2 < (z + 1) ^ 3 →
      W_comp ≤ ((z : ℝ) / ((z + 2 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ∧
      (2 / ((z + 2 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤
        (∑ n ∈ S.filter TwinPrimePair, ν n)) := by
  intro W_comp
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hoff1_eq :
      mertensCompositeOffDiag z B S ν =
        ∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n * ((n : ℝ) - 1) * shtukaOrdinalf n :=
    (swapped_mertens_diagonal_offDiagonal_split z B S ν
      (fun n hn => ⟨le_trans hX2 (hS n hn).1, (hS n hn).2.1, (hS n hn).2.2.1⟩)).1
  have hoff2_eq :
      mertensShiftedCompositeOffDiag z (B + 2) S ν =
        ∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)),
          ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) :=
    swapped_mertens_shifted_offDiagonal_eq z (B + 2) S ν
      (fun n hn => ⟨le_trans hX2 (hS n hn).1, Nat.add_le_add_right (hS n hn).2.1 2,
        (hS n hn).2.2.2⟩)
  -- Pointwise `(z + 1) * ln X` lower bound on both composite rails
  have hlo1 :
      ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) *
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n) ≤
      mertensCompositeOffDiag z B S ν := by
    rw [hoff1_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp⟩
    rcases hS n hnS with ⟨hnX, _, hzn, _⟩
    have hn2 : 2 ≤ n := le_trans hX2 hnX
    have hgap := (shtuka_groundState_primality_and_minFac_gap hn2).2.1 hcomp
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast hnX)
    have hmin_ge : ((z + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast (by omega : z + 1 ≤ n.minFac)
    have hprod_le : ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n := by
      calc ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
          ≤ (n.minFac : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul hmin_ge hlog_le (le_of_lt hlogX_pos) (Nat.cast_nonneg _)
        _ ≤ ((n : ℝ) - 1) * shtukaOrdinalf n := le_of_lt hgap
    calc ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) * ν n
        = ν n * (((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ ν n * (((n : ℝ) - 1) * shtukaOrdinalf n) :=
          mul_le_mul_of_nonneg_left hprod_le (hν_nn n hnS)
      _ = ν n * ((n : ℝ) - 1) * shtukaOrdinalf n := by ring
  have hlo2 :
      ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) *
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), ν n) ≤
      mertensShiftedCompositeOffDiag z (B + 2) S ν := by
    rw [hoff2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp2⟩
    rcases hS n hnS with ⟨hnX, _, _, hzn2⟩
    have hn2_ge2 : 2 ≤ n + 2 := by omega
    have hgap := (shtuka_groundState_primality_and_minFac_gap hn2_ge2).2.1 hcomp2
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ n + 2))
    have hmin_ge : ((z + 1 : ℕ) : ℝ) ≤ ((n + 2).minFac : ℝ) := by
      exact_mod_cast (by omega : z + 1 ≤ (n + 2).minFac)
    have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    have hprod_le :
        ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by
      calc ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
          ≤ ((n + 2).minFac : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) :=
            mul_le_mul hmin_ge hlog_le (le_of_lt hlogX_pos) (Nat.cast_nonneg _)
        _ ≤ (((n + 2 : ℕ) : ℝ) - 1) * shtukaOrdinalf (n + 2) := le_of_lt hgap
        _ = ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by rw [hcast]
    calc ((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ) * ν n
        = ν n * (((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ ν n * (((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (hν_nn n hnS)
      _ = ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by ring
  have hzp1_pos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_mul :
      (((z + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) * W_comp ≤
        (z : ℝ) * Real.log (X : ℝ) * (∑ n ∈ S, ν n) := by
    dsimp [W_comp]
    linarith [hlo1, hlo2, hdisp]
  have hW_bound : W_comp ≤ ((z : ℝ) / ((z + 1 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hzp1_pos]
    have h1 : Real.log (X : ℝ) * (((z + 1 : ℕ) : ℝ) * W_comp) ≤
        Real.log (X : ℝ) * ((z : ℝ) * (∑ n ∈ S, ν n)) := by
      linarith [hW_mul]
    have h2 := le_of_mul_le_mul_left h1 hlogX_pos
    linarith
  have hratio_lt1 : (z : ℝ) / ((z + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hzp1_pos]
    push_cast; linarith
  have hW_lt : W_comp < ∑ n ∈ S, ν n :=
    lt_of_le_of_lt hW_bound (by simpa using mul_lt_mul_of_pos_right hratio_lt1 hν_pos)
  -- Union bound: `∑_{n ∈ S, ¬ TwinPrimePair n} ν n ≤ W_comp`
  have hnon_twin_le :
      (∑ n ∈ S.filter (fun n => ¬ TwinPrimePair n), ν n) ≤ W_comp := by
    dsimp [W_comp]
    have hpt_u : ∀ n ∈ S,
        (if ¬ TwinPrimePair n then ν n else 0) ≤
          (if ¬ Nat.Prime n then ν n else 0) + (if ¬ Nat.Prime (n + 2) then ν n else 0) := by
      intro n hn
      have hnn := hν_nn n hn
      by_cases hp1 : Nat.Prime n
      · by_cases hp2 : Nat.Prime (n + 2)
        · have htw : TwinPrimePair n := ⟨hp1, hp2⟩
          simp [htw, hp1, hp2]
        · have hntw : ¬ TwinPrimePair n := fun h => hp2 h.2
          simp [hntw, hp1, hp2]
      · by_cases hp2 : Nat.Prime (n + 2)
        · have hntw : ¬ TwinPrimePair n := fun h => hp1 h.1
          simp [hntw, hp1, hp2]
        · have hntw : ¬ TwinPrimePair n := fun h => hp1 h.1
          simp [hntw, hp1, hp2, hnn]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt_u
  have hsplit_twin :
      (∑ n ∈ S.filter TwinPrimePair, ν n) +
        (∑ n ∈ S.filter (fun n => ¬ TwinPrimePair n), ν n) = ∑ n ∈ S, ν n :=
    Finset.sum_filter_add_sum_filter_not S TwinPrimePair ν
  have htwin_ge :
      (1 / ((z + 1 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤ ∑ n ∈ S.filter TwinPrimePair, ν n := by
    have hsum_id :
        1 - (z : ℝ) / ((z + 1 : ℕ) : ℝ) = 1 / ((z + 1 : ℕ) : ℝ) := by
      have hne : ((z + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hzp1_pos
      push_cast; field_simp; ring
    have h1 : (∑ n ∈ S, ν n) - W_comp ≤ ∑ n ∈ S.filter TwinPrimePair, ν n := by
      linarith [hsplit_twin, hnon_twin_le]
    have h2 : (1 - (z : ℝ) / ((z + 1 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤ (∑ n ∈ S, ν n) - W_comp := by
      linarith [hW_bound]
    rw [← hsum_id]
    exact le_trans h2 h1
  refine ⟨hW_bound, hW_lt, htwin_ge, fun hcube => ?_⟩
  -- Strengthened `(z + 2)` bounds when `B + 2 < (z + 1)^3`!
  have hcube1 : B < (z + 1) ^ 3 := by omega
  have hlo1_c :
      ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) *
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ν n) ≤
      mertensCompositeOffDiag z B S ν := by
    rw [hoff1_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp⟩
    rcases hS n hnS with ⟨hnX, hnB, hzn, _⟩
    have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube
      (le_trans hX2 hnX) hnB hzn hcomp hcube1
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast hnX)
    have hprod_le : ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n :=
      le_trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)) hs.2.2.2.2.2.2.1
    calc ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) * ν n
        = ν n * (((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ ν n * (((n : ℝ) - 1) * shtukaOrdinalf n) :=
          mul_le_mul_of_nonneg_left hprod_le (hν_nn n hnS)
      _ = ν n * ((n : ℝ) - 1) * shtukaOrdinalf n := by ring
  have hlo2_c :
      ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) *
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), ν n) ≤
      mertensShiftedCompositeOffDiag z (B + 2) S ν := by
    rw [hoff2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp2⟩
    rcases hS n hnS with ⟨hnX, hnB, _, hzn2⟩
    have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube
      (by omega : 2 ≤ n + 2) (Nat.add_le_add_right hnB 2) hzn2 hcomp2 hcube
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ n + 2))
    have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    have hprod_le :
        ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by
      have h1 := le_trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)) hs.2.2.2.2.2.2.1
      rwa [hcast] at h1
    calc ((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ) * ν n
        = ν n * (((z + 2 : ℕ) : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ ν n * (((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (hν_nn n hnS)
      _ = ν n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) := by ring
  have hzp2_pos : (0 : ℝ) < ((z + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_bound_c : W_comp ≤ ((z : ℝ) / ((z + 2 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hzp2_pos]
    have h1 : Real.log (X : ℝ) * (((z + 2 : ℕ) : ℝ) * W_comp) ≤
        Real.log (X : ℝ) * ((z : ℝ) * (∑ n ∈ S, ν n)) := by
      dsimp [W_comp]
      linarith [hlo1_c, hlo2_c, hdisp]
    have h2 := le_of_mul_le_mul_left h1 hlogX_pos
    linarith
  have hsum_id_c :
      1 - (z : ℝ) / ((z + 2 : ℕ) : ℝ) = 2 / ((z + 2 : ℕ) : ℝ) := by
    have hne : ((z + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hzp2_pos
    push_cast; field_simp; ring
  have htwin_ge_c :
      (2 / ((z + 2 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤ ∑ n ∈ S.filter TwinPrimePair, ν n := by
    have h1 : (∑ n ∈ S, ν n) - W_comp ≤ ∑ n ∈ S.filter TwinPrimePair, ν n := by
      linarith [hsplit_twin, hnon_twin_le]
    have h2 : (1 - (z : ℝ) / ((z + 2 : ℕ) : ℝ)) * (∑ n ∈ S, ν n) ≤ (∑ n ∈ S, ν n) - W_comp := by
      linarith [hW_bound_c]
    rw [← hsum_id_c]
    exact le_trans h2 h1
  exact ⟨hW_bound_c, htwin_ge_c⟩

/-- **`f(n)`-Free Semiprime-Fraction Converse Reduction of `MertensSelbergOffDiagonalDispersion`
and `TwinPrimeConjecture`**:
Using the tight Section 1 semiprime upper envelope `(m - 1) f(m) ≤ (⌊(B + 2) / (z + 1)⌋ + 1) ln(B + 2)`,
any family of scales `(X, B, z)` (`max N₀ 2 ≤ X ≤ B`, `1 ≤ z`, `B + 2 < (z + 1)^3`) and Selberg
profiles `lam` supported on `[1, R]` (`1 ≤ R`) whose composite-rail weight sum across
`S = (Icc X B).filter (z < minFac ∧ z < minFac(·+2))` satisfies
`((∑_{¬ Prime n} ν_n) + (∑_{¬ Prime(n+2)} ν_n)) · (⌊(B + 2) / (z + 1)⌋ + 1) · ln(B + 2) ≤ z · ln X · ∑_{n ∈ S} ν_n`
automatically discharges `MertensSelbergOffDiagonalDispersion` and proves `TwinPrimeConjecture`
without any explicit mention of `shtukaOrdinalf` or progression moduli. -/
theorem twinPrimeConjecture_of_rough_semiprime_density_beat
    (hBeat : ∀ N₀ : ℕ, ∃ (X B z R : ℕ) (lam : ℕ → ℝ),
      max N₀ 2 ≤ X ∧ X ≤ B ∧ 1 ≤ z ∧ 1 ≤ R ∧ B + 2 < (z + 1) ^ 3 ∧
      let S := (Finset.Icc X B).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)
      (∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) ∧
      0 < (∑ n ∈ S, selbergTwinWeight lam n) ∧
      (((∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), selbergTwinWeight lam n) +
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), selbergTwinWeight lam n)) *
        ((((B + 2) / (z + 1) : ℕ) : ℝ) + 1) * Real.log ((B + 2 : ℕ) : ℝ)) ≤
        (z : ℝ) * Real.log (X : ℝ) * (∑ n ∈ S, selbergTwinWeight lam n)) :
    MertensSelbergOffDiagonalDispersion ∧ TwinPrimeConjecture := by
  have hdisp : MertensSelbergOffDiagonalDispersion := by
    intro N₀
    obtain ⟨X, B, z, R, lam, hX_ge, hXB, hz1, hR1, hcube, hsupp, hmass, hcomp_le⟩ := hBeat N₀
    let S := (Finset.Icc X B).filter (fun n => z < n.minFac ∧ z < (n + 2).minFac)
    have hX2 : 2 ≤ X := le_trans (le_max_right N₀ 2) hX_ge
    have hS_info : ∀ n ∈ S, X ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ z < (n + 2).minFac := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, h1, h2⟩
      exact ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2, h1, h2⟩
    let U : ℝ := ((((B + 2) / (z + 1) : ℕ) : ℝ) + 1) * Real.log ((B + 2 : ℕ) : ℝ)
    have hcube1 : B < (z + 1) ^ 3 := by omega
    have hoff1_le :
        mertensCompositeOffDiag z B S (selbergTwinWeight lam) ≤
          (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), selbergTwinWeight lam n) * U := by
      rw [(swapped_mertens_diagonal_offDiagonal_split z B S (selbergTwinWeight lam)
            (fun n hn => ⟨le_trans hX2 (hS_info n hn).1, (hS_info n hn).2.1,
              (hS_info n hn).2.2.1⟩)).1,
          Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp⟩
      rcases hS_info n hnS with ⟨hnX, hnB, hzn, _⟩
      have hn2 : 2 ≤ n := le_trans hX2 hnX
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube hn2 hnB hzn hcomp hcube1
      have hdiv_le : B / (z + 1) ≤ (B + 2) / (z + 1) :=
        Nat.div_le_div_right (by omega)
      have hlog_le : Real.log (n : ℝ) ≤ Real.log ((B + 2 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n ≤ B + 2))
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hub : ((n : ℝ) - 1) * shtukaOrdinalf n ≤ U := by
        dsimp [U]
        refine le_trans hs.2.2.2.2.2.2.2 ?_
        apply mul_le_mul _ hlog_le hlogn_nn (by positivity)
        have : ((B / (z + 1) : ℕ) : ℝ) ≤ (((B + 2) / (z + 1) : ℕ) : ℝ) := by
          exact_mod_cast hdiv_le
        linarith
      calc selbergTwinWeight lam n * ((n : ℝ) - 1) * shtukaOrdinalf n
          = selbergTwinWeight lam n * (((n : ℝ) - 1) * shtukaOrdinalf n) := by ring
        _ ≤ selbergTwinWeight lam n * U :=
            mul_le_mul_of_nonneg_left hub (selbergTwinWeight_nonneg lam n)
    have hoff2_le :
        mertensShiftedCompositeOffDiag z (B + 2) S (selbergTwinWeight lam) ≤
          (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), selbergTwinWeight lam n) * U := by
      rw [swapped_mertens_shifted_offDiagonal_eq z (B + 2) S (selbergTwinWeight lam)
            (fun n hn => ⟨le_trans hX2 (hS_info n hn).1,
              Nat.add_le_add_right (hS_info n hn).2.1 2, (hS_info n hn).2.2.2⟩),
          Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnS, hcomp2⟩
      rcases hS_info n hnS with ⟨hnX, hnB, _, hzn2⟩
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube
        (by omega : 2 ≤ n + 2) (Nat.add_le_add_right hnB 2) hzn2 hcomp2 hcube
      have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
      have hub : ((n : ℝ) + 1) * shtukaOrdinalf (n + 2) ≤ U := by
        dsimp [U]
        rw [← hcast]
        refine le_trans hs.2.2.2.2.2.2.2 ?_
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast Nat.add_le_add_right hnB 2))
          (by positivity)
      calc selbergTwinWeight lam n * ((n : ℝ) + 1) * shtukaOrdinalf (n + 2)
          = selbergTwinWeight lam n * (((n : ℝ) + 1) * shtukaOrdinalf (n + 2)) := by ring
        _ ≤ selbergTwinWeight lam n * U :=
            mul_le_mul_of_nonneg_left hub (selbergTwinWeight_nonneg lam n)
    refine ⟨X, B, z, R, S, lam, le_trans (le_max_left N₀ 2) hX_ge, hX2, hz1, hS_info,
      hsupp, hmass, ?_⟩
    have hsum_U :
        (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), selbergTwinWeight lam n) * U +
          (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), selbergTwinWeight lam n) * U =
        (((∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), selbergTwinWeight lam n) +
          (∑ n ∈ S.filter (fun n => ¬ Nat.Prime (n + 2)), selbergTwinWeight lam n)) *
          ((((B + 2) / (z + 1) : ℕ) : ℝ) + 1) * Real.log ((B + 2 : ℕ) : ℝ)) := by
      dsimp [U]; ring
    linarith [hoff1_le, hoff2_le, hsum_U, hcomp_le]
  exact ⟨hdisp, twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion.mpr hdisp⟩

/-- **Concrete Counterexample `(119, 121)` Showing Joint `z`-Rough Nonemptiness Alone Fails
Without the `< 1` Parity-Breaking Shtuka Dispersion Bound**:
At `X = 100`, `z = 6` (`(z + 1)^2 = 49 ≤ 100 = X` and `2 X + 2 = 202 < 343 = (z + 1)^3`), the
integer `n = 119 ∈ [100, 200]` has `6 < (119).minFac` (`119 = 7 · 17`) and `6 < (119 + 2).minFac`
(`121 = 11^2`), so `n ∈ S`, yet neither `119` nor `121` is prime (`¬ TwinPrimePair 119`). -/
theorem joint_rough_without_parity_breaking_counterexample_119_121 :
    100 ≤ (119 : ℕ) ∧ (119 : ℕ) ≤ 2 * 100 ∧
    (6 + 1 : ℕ) ^ 2 ≤ 100 ∧
    2 * 100 + 2 < (6 + 1 : ℕ) ^ 3 ∧
    6 < (119 : ℕ).minFac ∧
    6 < (119 + 2 : ℕ).minFac ∧
    ¬ Nat.Prime 119 ∧
    ¬ Nat.Prime (119 + 2) ∧
    ¬ TwinPrimePair 119 := by
  have h119_ndvd : ∀ k ∈ Finset.Icc 2 6, ¬ (k ∣ 119) := by decide
  have h121_ndvd : ∀ k ∈ Finset.Icc 2 6, ¬ (k ∣ 121) := by decide
  have hmin119 : 6 < (119 : ℕ).minFac := by
    by_contra hle
    have h2 : 2 ≤ (119 : ℕ).minFac := (Nat.minFac_prime (by decide)).two_le
    exact h119_ndvd (119 : ℕ).minFac (Finset.mem_Icc.mpr ⟨h2, by omega⟩) (Nat.minFac_dvd 119)
  have hmin121 : 6 < (119 + 2 : ℕ).minFac := by
    change 6 < (121 : ℕ).minFac
    by_contra hle
    have h2 : 2 ≤ (121 : ℕ).minFac := (Nat.minFac_prime (by decide)).two_le
    exact h121_ndvd (121 : ℕ).minFac (Finset.mem_Icc.mpr ⟨h2, by omega⟩) (Nat.minFac_dvd 121)
  refine ⟨by decide, by decide, by decide, by decide, hmin119, hmin121,
    by decide, by decide, ?_⟩
  intro htw
  exact (by decide : ¬ Nat.Prime 119) htw.1

/-!
## 3. Unconditional Barban–Davenport–Halberstam `L^2` Progression Variance up to `Q = z` for `z`-Rough Shtuka Sequences
-/

/-- Arithmetic-progression partial sum `∑_{1 ≤ n ≤ N, n ≡ a (mod q)} c(n)` of a real sequence `c`. -/
def seqAPSum (c : ℕ → ℝ) (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => n % q = a % q), c n

/-- Total sum `∑_{1 ≤ n ≤ N} c(n)` over `[1, N]`. -/
def seqTotalSum (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, c n

/-- **`z`-Rough Conductor-Invariance Lemma**:
Whenever `1 ≤ q ≤ z`, `d ∣ q`, and `1 ≤ n` satisfies `z < n.minFac`, `n` is automatically coprime
to `q`, and every induced Dirichlet character `changeLevel hd ξ` mod `q` evaluates on `n`
identically as `ξ (n : ZMod d)` with zero non-coprime character drop. -/
theorem changeLevel_apply_of_minFac_gt {z q d n : ℕ}
    (hq1 : 1 ≤ q) (hqz : q ≤ z) (hd : d ∣ q)
    (hn1 : 1 ≤ n) (hmin : z < n.minFac)
    (ξ : DirichletCharacter ℂ d) :
    Nat.Coprime n q ∧
    (DirichletCharacter.changeLevel hd ξ) (n : ZMod q) = ξ (n : ZMod d) := by
  have hcop : Nat.Coprime n q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p := (Nat.gcd n q).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hp_dvd : p ∣ Nat.gcd n q := Nat.minFac_dvd _
    have hp_n : p ∣ n := dvd_trans hp_dvd (Nat.gcd_dvd_left n q)
    have hp_q : p ∣ q := dvd_trans hp_dvd (Nat.gcd_dvd_right n q)
    have hmin_le : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_n
    have hp_le_q : p ≤ q := Nat.le_of_dvd hq1 hp_q
    omega
  refine ⟨hcop, ?_⟩
  have _ := hn1
  haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
  have hd_ne0 : d ≠ 0 := fun h0 => Nat.ne_of_gt hq1 (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
  haveI : NeZero d := ⟨hd_ne0⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime n hcop
  have hu_coe : (u : ZMod q) = (n : ZMod q) := ZMod.coe_unitOfCoprime n hcop
  have hch := DirichletCharacter.changeLevel_eq_cast_of_dvd ξ hd u
  rw [hu_coe, ZMod.cast_natCast hd n] at hch
  exact hch

/-- Supermultiplicativity of Euler's totient: `φ(a) · φ(b) ≤ φ(a · b)` for all `a, b : ℕ`. -/
lemma totient_mul_ge : ∀ a b : ℕ, a.totient * b.totient ≤ (a * b).totient := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    let p := a.minFac
    let a' := a / p
    have hp : Nat.Prime p := Nat.minFac_prime ha1
    have hp_dvd : p ∣ a := Nat.minFac_dvd a
    have ha_eq : p * a' = a := Nat.mul_div_cancel' hp_dvd
    have ha'_lt : a' < a := Nat.div_lt_self (by omega) hp.one_lt
    have h_ih : a'.totient * b.totient ≤ (a' * b).totient := ih a' ha'_lt b
    have hab_eq : a * b = p * (a' * b) := by rw [← ha_eq, mul_assoc]
    rw [hab_eq, ← ha_eq]
    by_cases hpa' : p ∣ a'
    · have hpab : p ∣ a' * b := dvd_mul_of_dvd_left hpa' b
      rw [Nat.totient_mul_of_prime_of_dvd hp hpa', Nat.totient_mul_of_prime_of_dvd hp hpab,
        mul_assoc]
      exact Nat.mul_le_mul_left p h_ih
    · have hcop_a' : Nat.Coprime p a' := hp.coprime_iff_not_dvd.mpr hpa'
      rw [Nat.totient_mul hcop_a', Nat.totient_prime hp, mul_assoc]
      by_cases hpab : p ∣ a' * b
      · rw [Nat.totient_mul_of_prime_of_dvd hp hpab]
        exact le_trans (Nat.mul_le_mul_left (p - 1) h_ih)
          (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
      · have hcop_ab : Nat.Coprime p (a' * b) := hp.coprime_iff_not_dvd.mpr hpab
        rw [Nat.totient_mul hcop_ab, Nat.totient_prime hp]
        exact Nat.mul_le_mul_left (p - 1) h_ih

/-- Pointwise squarefree-divisor majorant `q / φ(q) ≤ ∑_{d ∣ q, Squarefree d} 2^ω(d) / d` for
every `q ≥ 1`. -/
lemma div_totient_le_sum_sqfree_divisors {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) / (q.totient : ℝ)) ≤
      ∑ d ∈ q.divisors.filter Squarefree, ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
  let β : ℕ → ℝ := fun d => if Squarefree d then (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0
  have hβ_nn : ∀ d : ℕ, 0 ≤ β d := by
    intro d; dsimp [β]; split_ifs; positivity; exact le_rfl
  have hβ_mul : ∀ e₁ e₂ : ℕ, Nat.Coprime e₁ e₂ → β (e₁ * e₂) = β e₁ * β e₂ := by
    intro e₁ e₂ hc
    dsimp [β]
    by_cases h1 : Squarefree e₁
    · by_cases h2 : Squarefree e₂
      · have h12 : Squarefree (e₁ * e₂) := Nat.squarefree_mul_iff.mpr ⟨hc, h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h12, hc.primeFactors_mul,
          Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add, Nat.cast_mul]
        ring
      · have hnot12 : ¬ Squarefree (e₁ * e₂) := fun h => h2 (Nat.squarefree_mul_iff.mp h).2.2
        rw [if_pos h1, if_neg h2, if_neg hnot12, mul_zero]
    · have hnot12 : ¬ Squarefree (e₁ * e₂) := fun h => h1 (Nat.squarefree_mul_iff.mp h).2.1
      rw [if_neg h1, if_neg hnot12, zero_mul]
  suffices hmain : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) / (n.totient : ℝ)) ≤ ∑ d ∈ n.divisors, β d by
    simpa [β, Finset.sum_filter] using hmain q hq
  refine nat_pos_primePow_coprime_induction
    (P := fun n => ((n : ℝ) / (n.totient : ℝ)) ≤ ∑ d ∈ n.divisors, β d)
    ?_ ?_ ?_
  · simp [β]
  · intro p e hp he
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have h1_mem : (1 : ℕ) ∈ (p ^ e).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hpe_pos⟩
    have hp_mem : p ∈ (p ^ e).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_pow_self p (by omega), Nat.ne_of_gt hpe_pos⟩
    have hpair_sub : ({1, p} : Finset ℕ) ⊆ (p ^ e).divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxp
      · exact h1_mem
      · rw [Finset.mem_singleton.mp hxp]; exact hp_mem
    have hpair_val : (∑ d ∈ ({1, p} : Finset ℕ), β d) = 1 + 2 / (p : ℝ) := by
      rw [Finset.sum_pair hp.one_lt.ne]
      dsimp [β]
      rw [if_pos squarefree_one, if_pos hp.squarefree, Nat.primeFactors_one,
        hp.primeFactors, Finset.card_empty, Finset.card_singleton]
      norm_num
    have hrat_eq : ((p ^ e : ℕ) : ℝ) / ((p ^ e).totient : ℝ) = (p : ℝ) / ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hp he]
      have hpow_split : (p ^ e : ℕ) = p ^ (e - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
      rw [hpow_split]
      push_cast
      have hpe1_ne : ((p : ℝ) ^ (e - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      field_simp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hrat_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ hp1_pos]
      have h1 : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
        field_simp; ring
      rw [h1]
      have h2 : 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hp_ge2
      linarith
    calc ((p ^ e : ℕ) : ℝ) / ((p ^ e).totient : ℝ)
        = (p : ℝ) / ((p : ℝ) - 1) := hrat_eq
      _ ≤ 1 + 2 / (p : ℝ) := hrat_le
      _ = ∑ d ∈ ({1, p} : Finset ℕ), β d := hpair_val.symm
      _ ≤ ∑ d ∈ (p ^ e).divisors, β d :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun d _ _ => hβ_nn d)
  · intro a b ha hb hcop iha ihb
    have hconv := dirichletConv_mul_of_coprime
      (α := fun _ => (1 : ℝ)) (β := β)
      (fun _ _ _ => by ring) (fun _ _ hc => hβ_mul _ _ hc) ha hb hcop
    have hconv' :
        (∑ d ∈ (a * b).divisors, β d) =
          (∑ d ∈ a.divisors, β d) * (∑ d ∈ b.divisors, β d) := by
      simpa [one_mul] using hconv
    rw [hconv', Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact mul_le_mul iha ihb (by positivity) (Finset.sum_nonneg fun d _ => hβ_nn d)

/-- **Reciprocal Totient Sum Bound**:
For every `M ≥ 1`, `∑_{1 ≤ m ≤ M} 1 / φ(m) ≤ (1 + ln M)^3`. -/
theorem sum_one_div_totient_le_cube_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ))) ≤ (1 + Real.log (M : ℝ)) ^ 3 := by
  let S_M := (Finset.Icc 1 M).filter Squarefree
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      (1 / (m.totient : ℝ)) ≤
        ∑ d ∈ m.divisors.filter Squarefree,
          (((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit : (1 / (m.totient : ℝ)) = (1 / (m : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
      field_simp
    rw [hsplit]
    calc (1 / (m : ℝ)) * ((m : ℝ) / (m.totient : ℝ))
        ≤ (1 / (m : ℝ)) *
            (∑ d ∈ m.divisors.filter Squarefree, ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_totient_le_sum_sqfree_divisors hm1) (by positivity)
      _ = ∑ d ∈ m.divisors.filter Squarefree,
            ((1 / (m : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ m.divisors.filter Squarefree,
            (((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
          have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd_pos
          have hmul_m : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          have h1 : 1 / (m : ℝ) ≤ 1 / ((m / d : ℕ) : ℝ) := by
            rw [hmul_m]
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hq_pos)
              (le_mul_of_one_le_left (Nat.cast_nonneg _) hd_ge1)
          calc (1 / (m : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))
              = ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / (m : ℝ)) := mul_comm _ _
            _ ≤ ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
  let Sig := (Finset.Icc 1 M).sigma (fun m => m.divisors.filter Squarefree)
  let φ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  have hmaps : ∀ x ∈ Sig, φ_pair x ∈ S_M ×ˢ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hm_icc, hd_f⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmM⟩
    rcases Finset.mem_filter.mp hd_f with ⟨hd_div, hsf_d⟩
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd_div
    have hd_le : x.2 ≤ M := le_trans (Nat.le_of_dvd hm1 hd_dvd) hmM
    have hq_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd_pos
    have hq_le : x.1 / x.2 ≤ M := le_trans (Nat.div_le_self _ _) hmM
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hsf_d⟩,
       Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
  have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, φ_pair x₁ = φ_pair x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have hd1 : x₁.2 ∣ x₁.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
    have hd2 : x₂.2 ∣ x₂.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
    have heq2 : x₁.2 = x₂.2 := (Prod.mk.inj hφ).1
    have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := (Prod.mk.inj hφ).2
    have heq1 : x₁.1 = x₂.1 := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
    cases x₁; cases x₂
    dsimp at heq1 heq2
    subst heq1; subst heq2; rfl
  have hsig_le :
      (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors.filter Squarefree,
        (((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ)))) ≤
      ∑ p ∈ S_M ×ˢ Finset.Icc 1 M,
        (((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
    have hsig_eq :
        (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors.filter Squarefree,
          (((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ)))) =
        ∑ x ∈ Sig,
          (((2 : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ))) :=
      (Finset.sum_sigma (Finset.Icc 1 M) (fun m => m.divisors.filter Squarefree)
        (fun x : Σ _ : ℕ, ℕ =>
          ((2 : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ)))).symm
    rw [hsig_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun p _ => ?_
    have hcongr :
        (∑ x ∈ Sig.filter (fun x => φ_pair x = p),
          (((2 : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ)))) =
        ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) *
          (((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
      have h1 : ∀ x ∈ Sig.filter (fun x => φ_pair x = p),
          (((2 : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ))) =
            (((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
        intro x hx
        have heq : φ_pair x = p := (Finset.mem_filter.mp hx).2
        have h1_eq : x.2 = p.1 := (Prod.mk.inj heq).1
        have h2_eq : x.1 / x.2 = p.2 := (Prod.mk.inj heq).2
        rw [h2_eq, h1_eq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    have hle1 : (Sig.filter (fun x => φ_pair x = p)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
        hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
    calc ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) * _
        ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
      _ = _ := one_mul _
  calc (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ)))
      ≤ ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors.filter Squarefree,
          (((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ p ∈ S_M ×ˢ Finset.Icc 1 M,
          (((2 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := hsig_le
    _ = (∑ d ∈ S_M, ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) *
          (∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ))) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
    _ ≤ (1 + Real.log (M : ℝ)) ^ 2 * (1 + Real.log (M : ℝ)) := by
        have hsq := sum_sqfree_pow_primeFactors_div_le 2 hM
        have hcast2 : (((2 : ℕ) : ℝ)) = (2 : ℝ) := by norm_num
        rw [hcast2] at hsq
        exact mul_le_mul hsq (harmonic_Icc_le_one_add_log hM)
          (Finset.sum_nonneg fun _ _ => by positivity)
          (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM))) 2)
    _ = (1 + Real.log (M : ℝ)) ^ 3 := by ring

/-- **Exact Parseval & Primitive-Conductor Progression Variance Identity on `z`-Rough Sequences**:
Whenever `1 ≤ q ≤ z` and every `n ∈ Icc 1 N` with `c n ≠ 0` satisfies `z < n.minFac`:
`φ(q) · ∑_{a ∈ coprimeResidueFinset q} (seqAPSum c N q a - seqTotalSum c N / φ(q))^2 =
  ∑_{d ∣ q, 1 < d} ∑_{ξ mod d, ξ.IsPrimitive} ‖∑_{1 ≤ n ≤ N} c(n) · ξ(n)‖^2`. -/
theorem zRough_parseval_progression_variance {z N q : ℕ}
    (hq1 : 1 ≤ q) (hqz : q ≤ z) (c : ℕ → ℝ)
    (hrough : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → z < n.minFac) :
    (q.totient : ℝ) *
      (∑ a ∈ coprimeResidueFinset q,
        (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
    ∑ d ∈ q.divisors.filter (fun d => 1 < d),
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * ξ (n : ZMod d)‖ ^ 2 := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr hq1
  haveI : NeZero q.totient := ⟨Nat.ne_of_gt htot_pos⟩
  haveI : HasEnoughRootsOfUnity ℂ q.totient := complex_hasEnoughRootsOfUnity q.totient
  have hdvd_exp : Monoid.exponent (ZMod q)ˣ ∣ q.totient := by
    rw [← ZMod.card_units_eq_totient q]
    exact Group.exponent_dvd_card
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_dvd ℂ hdvd_exp
  have hcop_supp : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → Nat.Coprime n q := fun n hn hc =>
    (changeLevel_apply_of_minFac_gt hq1 hqz (dvd_refl q) (Finset.mem_Icc.mp hn).1
      (hrough n hn hc) 1).1
  let A_u : (ZMod q)ˣ → ℝ := fun u =>
    ∑ n ∈ Finset.Icc 1 N, if (n : ZMod q) = (u : ZMod q) then c n else 0
  let S_χ : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * χ (n : ZMod q)
  -- Step 1: Biject `coprimeResidueFinset q` onto `(ZMod q)ˣ`
  have hbij_a_u :
      (∑ a ∈ coprimeResidueFinset q,
        (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
      ∑ u : (ZMod q)ˣ, (A_u u - seqTotalSum c N / (q.totient : ℝ)) ^ 2 := by
    refine Finset.sum_bij
      (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp at heq
      have hcoe : ((ZMod.unitOfCoprime a₁ (Finset.mem_filter.mp ha₁).2 : (ZMod q)ˣ) : ZMod q) =
          ((ZMod.unitOfCoprime a₂ (Finset.mem_filter.mp ha₂).2 : (ZMod q)ˣ) : ZMod q) :=
        congrArg Units.val heq
      rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hcoe
      have hmod : a₁ % q = a₂ % q := (ZMod.natCast_eq_natCast_iff' a₁ a₂ q).mp hcoe
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1 with ⟨ha₁_1, ha₁_q⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1 with ⟨ha₂_1, ha₂_q⟩
      by_cases hq_eq1 : q = 1
      · omega
      · have ha₁_ne_q : a₁ ≠ q := by
          intro h; subst h
          have hc := (Finset.mem_filter.mp ha₁).2
          rw [Nat.coprime_self] at hc
          exact hq_eq1 hc
        have ha₂_ne_q : a₂ ≠ q := by
          intro h; subst h
          have hc := (Finset.mem_filter.mp ha₂).2
          rw [Nat.coprime_self] at hc
          exact hq_eq1 hc
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact hmod
    · intro u _
      by_cases hq_eq1 : q = 1
      · subst hq_eq1
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
          Nat.coprime_one_right 1⟩, Units.ext (Subsingleton.elim _ _)⟩
      · haveI : Fact (1 < q) := ⟨by omega⟩
        let a := (u : ZMod q).val
        have hu_ne0 : (u : ZMod q) ≠ 0 := IsUnit.ne_zero u.isUnit
        have ha_ne0 : a ≠ 0 := by
          intro h0
          apply hu_ne0
          have hval0 : (u : ZMod q).val = 0 := h0
          rw [← ZMod.natCast_zmod_val (u : ZMod q), hval0, Nat.cast_zero]
        have ha_lt : a < q := ZMod.val_lt (u : ZMod q)
        have ha_cop : Nat.Coprime a q :=
          (ZMod.isUnit_iff_coprime a q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_of_lt ha_lt⟩, ha_cop⟩,
          Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])⟩
    · intro a ha
      dsimp only
      congr 2
      unfold seqAPSum
      dsimp [A_u]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hmod : n % q = a % q
      · rw [if_pos hmod, if_pos ((ZMod.natCast_eq_natCast_iff' n a q).mpr hmod)]
      · rw [if_neg hmod, if_neg (mt (ZMod.natCast_eq_natCast_iff' n a q).mp hmod)]
  -- Step 2: Total sum and Parseval identity over `(ZMod q)ˣ`
  have hsum_Au : (∑ u : (ZMod q)ˣ, A_u u) = seqTotalSum c N := by
    dsimp [A_u, seqTotalSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hcn : c n = 0
    · simp [hcn]
    · have hcop := hcop_supp n hn hcn
      let un : (ZMod q)ˣ := ZMod.unitOfCoprime n hcop
      rw [Finset.sum_eq_single un]
      · rw [if_pos (ZMod.coe_unitOfCoprime n hcop).symm]
      · intro u _ hne
        have hnez : (n : ZMod q) ≠ (u : ZMod q) := fun hz =>
          hne (Units.ext (hz.symm.trans (ZMod.coe_unitOfCoprime n hcop).symm))
        rw [if_neg hnez]
      · intro hnot; exact absurd (Finset.mem_univ un) hnot
  have hsum_Au_sq :
      (∑ u : (ZMod q)ˣ, (A_u u) ^ 2) =
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
          if (n₁ : ZMod q) = (n₂ : ZMod q) then c n₁ * c n₂ else 0 := by
    dsimp [A_u]
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hc₁ : c n₁ = 0
    · simp [hc₁]
    · have hcop₁ := hcop_supp n₁ hn₁ hc₁
      let u₁ : (ZMod q)ˣ := ZMod.unitOfCoprime n₁ hcop₁
      have hu₁ : (u₁ : ZMod q) = (n₁ : ZMod q) := ZMod.coe_unitOfCoprime n₁ hcop₁
      rw [Finset.sum_eq_single u₁]
      · rw [if_pos hu₁.symm]
        by_cases h12 : (n₁ : ZMod q) = (n₂ : ZMod q)
        · rw [if_pos (h12.symm.trans hu₁.symm), if_pos h12]
        · rw [if_neg (fun h => h12 (hu₁.symm.trans h.symm)), if_neg h12, mul_zero]
      · intro u _ hne
        have hnez : (n₁ : ZMod q) ≠ (u : ZMod q) := fun hz =>
          hne (Units.ext (hz.symm.trans hu₁.symm))
        rw [if_neg hnez, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ u₁) hnot
  have hconj_unit : ∀ (χ : DirichletCharacter ℂ q) {x : ZMod q},
      IsUnit x → (starRingEnd ℂ) (χ x) = χ x⁻¹ := by
    intro χ x hx
    let m := Fintype.card (ZMod q)ˣ
    have hm_pos : 0 < m := Fintype.card_pos
    have hx_pow : x ^ m = 1 := by
      rw [← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hχ_pow : (χ x) ^ m = 1 := by rw [← map_pow, hx_pow, map_one]
    have hnsq1 : Complex.normSq (χ x) = 1 :=
      (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (Nat.ne_of_gt hm_pos)).mp
        (by rw [← map_pow, hχ_pow, Complex.normSq_one, one_pow])
    have hconj_mul : (starRingEnd ℂ) (χ x) * χ x = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, hnsq1, Complex.ofReal_one]
    have hinv_mul : χ x⁻¹ * χ x = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl, map_one]
    have hχ_ne : χ x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hconj_mul; exact zero_ne_one hconj_mul
    exact mul_right_cancel₀ hχ_ne (hconj_mul.trans hinv_mul.symm)
  have hparseval_C :
      (∑ χ : DirichletCharacter ℂ q, (Complex.normSq (S_χ χ) : ℂ)) =
        ((q.totient : ℝ) : ℂ) * ((∑ u : (ZMod q)ˣ, (A_u u) ^ 2 : ℝ) : ℂ) := by
    have hpt_χ : ∀ χ : DirichletCharacter ℂ q,
        (Complex.normSq (S_χ χ) : ℂ) =
          ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
            (((c n₁ * c n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q))) := by
      intro χ
      dsimp [S_χ]
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases hc₁ : c n₁ = 0
      · simp [hc₁]
      · have hu₁ : IsUnit (n₁ : ZMod q) :=
          (ZMod.isUnit_iff_coprime n₁ q).mpr (hcop_supp n₁ hn₁ hc₁)
        rw [map_mul, Complex.conj_ofReal, hconj_unit χ hu₁, Complex.ofReal_mul]
        ring
    simp_rw [hpt_χ]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ n₁ ∈ Finset.Icc 1 N, ∑ χ : DirichletCharacter ℂ q, ∑ n₂ ∈ Finset.Icc 1 N,
          (((c n₁ * c n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q)))) =
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ χ : DirichletCharacter ℂ q,
          (((c n₁ * c n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap2, hsum_Au_sq, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← Finset.mul_sum]
    by_cases hc₁ : c n₁ = 0
    · simp [hc₁]
    · have hu₁ : IsUnit (n₁ : ZMod q) :=
        (ZMod.isUnit_iff_coprime n₁ q).mpr (hcop_supp n₁ hn₁ hc₁)
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu₁ (n₂ : ZMod q)]
      by_cases h12 : (n₁ : ZMod q) = (n₂ : ZMod q)
      · rw [if_pos h12, if_pos h12, Complex.ofReal_natCast]; ring
      · rw [if_neg h12, if_neg h12, Complex.ofReal_zero, mul_zero, mul_zero]
  have hparseval :
      (q.totient : ℝ) * (∑ u : (ZMod q)ˣ, (A_u u) ^ 2) =
        ∑ χ : DirichletCharacter ℂ q, Complex.normSq (S_χ χ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← hparseval_C, Complex.ofReal_sum]
  have hprin : Complex.normSq (S_χ 1) = (seqTotalSum c N) ^ 2 := by
    have h1 : S_χ 1 = (seqTotalSum c N : ℂ) := by
      dsimp [S_χ, seqTotalSum]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hcn : c n = 0
      · simp [hcn]
      · have hu : IsUnit (n : ZMod q) :=
          (ZMod.isUnit_iff_coprime n q).mpr (hcop_supp n hn hcn)
        rw [MulChar.one_apply hu, mul_one]
    rw [h1, Complex.normSq_ofReal, ← sq]
  have herase := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => Complex.normSq (S_χ χ)) (Finset.mem_univ 1)
  have hcard_u : ((Finset.univ : Finset (ZMod q)ˣ).card : ℝ) = (q.totient : ℝ) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient q]
  have htot_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htot_pos)
  have hvar_alg :
      (q.totient : ℝ) *
        (∑ u : (ZMod q)ˣ, (A_u u - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
      (q.totient : ℝ) * (∑ u : (ZMod q)ˣ, (A_u u) ^ 2) - (seqTotalSum c N) ^ 2 := by
    have hexp :
        (∑ u : (ZMod q)ˣ, (A_u u - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
          (∑ u : (ZMod q)ˣ, (A_u u) ^ 2) -
            (2 * (seqTotalSum c N / (q.totient : ℝ)) * (∑ u : (ZMod q)ˣ, A_u u) -
              (Finset.univ : Finset (ZMod q)ˣ).card *
                (seqTotalSum c N / (q.totient : ℝ)) ^ 2) := by
      have hpt :
          (∑ u : (ZMod q)ˣ, (A_u u - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
            ∑ u : (ZMod q)ˣ,
              ((A_u u) ^ 2 -
                (2 * (seqTotalSum c N / (q.totient : ℝ)) * A_u u -
                  (seqTotalSum c N / (q.totient : ℝ)) ^ 2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
    rw [hexp, hsum_Au, hcard_u]
    field_simp
    ring
  have hnonprin_eq :
      (q.totient : ℝ) *
        (∑ a ∈ coprimeResidueFinset q,
          (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖S_χ χ‖ ^ 2 := by
    rw [hbij_a_u]
    have h1 :
        (q.totient : ℝ) *
          (∑ u : (ZMod q)ˣ, (A_u u - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          Complex.normSq (S_χ χ) := by
      dsimp only at herase
      linarith [hparseval, hprin, herase, hvar_alg]
    rw [h1, ← Finset.filter_ne']
    exact Finset.sum_congr rfl fun χ _ => Complex.normSq_eq_norm_sq (S_χ χ)
  -- Step 3: Decompose `χ ≠ 1 mod q` by primitive conductor `d ∣ q` (`1 < d`)!
  rw [hnonprin_eq, (character_sum_by_conductor (fun χ => ‖S_χ χ‖ ^ 2)).2]
  refine Finset.sum_bij (fun (d : {x // x ∈ q.divisors}) _ => d.1) ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨d.2, (Finset.mem_filter.mp hd).2⟩
  · intro d₁ _ d₂ _ h; exact Subtype.ext h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_div, he1⟩
    exact ⟨⟨e, he_div⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he1⟩, rfl⟩
  · intro d _
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp [S_χ]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hcn : c n = 0
    · simp [hcn]
    · rw [(changeLevel_apply_of_minFac_gt hq1 hqz (Nat.dvd_of_mem_divisors d.2)
        (Finset.mem_Icc.mp hn).1 (hrough n hn hcn) ξ).2]

/-- **Unconditional Barban–Davenport–Halberstam `L^2` Progression Variance up to `Q = z` for
`z`-Rough Sequences** (powered by `mellendijk_large_sieve_unconditional` with `C_LS = 10` and
zero assumed postulates):
For every `N ≥ 1`, `1 ≤ Q ≤ z`, and real sequence `c : ℕ → ℝ` supported on `z`-rough integers
in `[1, N]` (`∀ n ∈ Icc 1 N, c n ≠ 0 → z < n.minFac`),
`∑_{1 ≤ q ≤ ⌊Q⌋} ∑_{a ∈ (ℤ/qℤ)ˣ} (∑_{n ≡ a (mod q)} c(n) - (1 / φ(q)) ∑_n c(n))^2 ≤
  10 · (1 + ln Q)^3 · (N + Q^2) · ∑_{1 ≤ n ≤ N} c(n)^2`. -/
theorem zRough_barban_davenport_halberstam_variance_unconditional
    {z N : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ1 : 1 ≤ Q) (hQz : Q ≤ (z : ℝ))
    (c : ℕ → ℝ)
    (hrough : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → z < n.minFac) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      ∑ a ∈ coprimeResidueFinset q,
        (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2) ≤
    10 * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
      (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2) := by
  let M : ℕ := Nat.floor Q
  have hQ0 : 0 ≤ Q := by linarith
  have hM_le_Q : (M : ℝ) ≤ Q := Nat.floor_le hQ0
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hQ1 : ((1 : ℕ) : ℝ) ≤ Q)
  have hMz : M ≤ z := Nat.cast_le (α := ℝ).mp (le_trans hM_le_Q hQz)
  let G : ℕ → ℝ := fun d =>
    ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * ξ (n : ZMod d)‖ ^ 2
  have hG_nn : ∀ d : ℕ, 0 ≤ G d := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq_eq : ∀ q ∈ Finset.Icc 1 M,
      (∑ a ∈ coprimeResidueFinset q,
        (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2) =
      ∑ d ∈ q.divisors.filter (fun d => 1 < d), (1 / (q.totient : ℝ)) * G d := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqM⟩
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have htot_ne : (q.totient : ℝ) ≠ 0 := ne_of_gt htot_pos
    have hpv := zRough_parseval_progression_variance hq1 (le_trans hqM hMz) c hrough
    rw [← Finset.mul_sum]
    apply mul_left_cancel₀ htot_ne
    calc (q.totient : ℝ) *
            (∑ a ∈ coprimeResidueFinset q,
              (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2)
        = ∑ d ∈ q.divisors.filter (fun d => 1 < d), G d := hpv
      _ = (q.totient : ℝ) * ((1 / (q.totient : ℝ)) *
            ∑ d ∈ q.divisors.filter (fun d => 1 < d), G d) := by field_simp
  -- Reindex `(q, d)` (`1 ≤ q ≤ M`, `1 < d ∣ q`) into `(q / d, d) ∈ Icc 1 M ×ˢ Ioc 0 M`
  let Sig := (Finset.Icc 1 M).sigma (fun q => q.divisors.filter (fun d => 1 < d))
  let ψ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.1 / x.2, x.2)
  have hmaps : ∀ x ∈ Sig, ψ_pair x ∈ Finset.Icc 1 M ×ˢ Finset.Ioc 0 M := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hq_icc, hd_f⟩
    rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqM⟩
    rcases Finset.mem_filter.mp hd_f with ⟨hd_div, hd_gt1⟩
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
    have hm_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) (by omega)
    have hm_le : x.1 / x.2 ≤ M := le_trans (Nat.div_le_self _ _) hqM
    have hd_le : x.2 ≤ M := le_trans (Nat.le_of_dvd hq1 hd_dvd) hqM
    dsimp [ψ_pair]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
       Finset.mem_Ioc.mpr ⟨lt_trans zero_lt_one hd_gt1, hd_le⟩⟩
  have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, ψ_pair x₁ = ψ_pair x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hψ
    have hd1 : x₁.2 ∣ x₁.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
    have hd2 : x₂.2 ∣ x₂.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
    have heq_m : x₁.1 / x₁.2 = x₂.1 / x₂.2 := (Prod.mk.inj hψ).1
    have heq_d : x₁.2 = x₂.2 := (Prod.mk.inj hψ).2
    have heq_q : x₁.1 = x₂.1 := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_m, heq_d]
    cases x₁; cases x₂
    dsimp at heq_q heq_d
    subst heq_q; subst heq_d; rfl
  have hpt_tot : ∀ x ∈ Sig,
      (1 / (x.1.totient : ℝ)) * G x.2 ≤
        (1 / ((x.1 / x.2).totient : ℝ)) * (((x.2 : ℝ) / (x.2.totient : ℝ)) * G x.2) := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hq_icc, hd_f⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq_icc).1
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd_f).1
    have hd_gt1 : 1 < x.2 := (Finset.mem_filter.mp hd_f).2
    have hm_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) (by omega)
    have hmul_eq : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hd_dvd
    have htot_ge : x.2.totient * (x.1 / x.2).totient ≤ x.1.totient := by
      conv_rhs => rw [← hmul_eq]
      exact totient_mul_ge x.2 (x.1 / x.2)
    have hprod_pos : (0 : ℝ) < (x.2.totient : ℝ) * ((x.1 / x.2).totient : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos))
    have h1 : 1 / (x.1.totient : ℝ) ≤ 1 / ((x.2.totient : ℝ) * ((x.1 / x.2).totient : ℝ)) :=
      one_div_le_one_div_of_le hprod_pos (by exact_mod_cast htot_ge)
    have hd_ge1 : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.2)
    have h2 :
        1 / ((x.2.totient : ℝ) * ((x.1 / x.2).totient : ℝ)) ≤
          (1 / ((x.1 / x.2).totient : ℝ)) * ((x.2 : ℝ) / (x.2.totient : ℝ)) := by
      have h1_eq :
          1 / ((x.2.totient : ℝ) * ((x.1 / x.2).totient : ℝ)) =
            (1 / ((x.1 / x.2).totient : ℝ)) * (1 / (x.2.totient : ℝ)) := by ring
      rw [h1_eq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hd_ge1 (Nat.cast_nonneg _)) (by positivity)
    calc (1 / (x.1.totient : ℝ)) * G x.2
        ≤ ((1 / ((x.1 / x.2).totient : ℝ)) * ((x.2 : ℝ) / (x.2.totient : ℝ))) * G x.2 :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) (hG_nn x.2)
      _ = (1 / ((x.1 / x.2).totient : ℝ)) * (((x.2 : ℝ) / (x.2.totient : ℝ)) * G x.2) := by ring
  have hsig_le :
      (∑ q ∈ Finset.Icc 1 M, ∑ d ∈ q.divisors.filter (fun d => 1 < d),
        (1 / (q.totient : ℝ)) * G d) ≤
      (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ))) *
        (∑ d ∈ Finset.Ioc 0 M, ((d : ℝ) / (d.totient : ℝ)) * G d) := by
    have hsig_eq :
        (∑ q ∈ Finset.Icc 1 M, ∑ d ∈ q.divisors.filter (fun d => 1 < d),
          (1 / (q.totient : ℝ)) * G d) =
        ∑ x ∈ Sig, (1 / (x.1.totient : ℝ)) * G x.2 :=
      (Finset.sum_sigma (Finset.Icc 1 M) (fun q => q.divisors.filter (fun d => 1 < d))
        (fun x : Σ _ : ℕ, ℕ => (1 / (x.1.totient : ℝ)) * G x.2)).symm
    rw [hsig_eq]
    calc (∑ x ∈ Sig, (1 / (x.1.totient : ℝ)) * G x.2)
        ≤ ∑ x ∈ Sig,
            (1 / ((x.1 / x.2).totient : ℝ)) * (((x.2 : ℝ) / (x.2.totient : ℝ)) * G x.2) :=
          Finset.sum_le_sum hpt_tot
      _ ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Ioc 0 M,
            (1 / (p.1.totient : ℝ)) * (((p.2 : ℝ) / (p.2.totient : ℝ)) * G p.2) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun p _ => ?_
          have hcongr :
              (∑ x ∈ Sig.filter (fun x => ψ_pair x = p),
                (1 / ((x.1 / x.2).totient : ℝ)) * (((x.2 : ℝ) / (x.2.totient : ℝ)) * G x.2)) =
              ((Sig.filter (fun x => ψ_pair x = p)).card : ℝ) *
                ((1 / (p.1.totient : ℝ)) * (((p.2 : ℝ) / (p.2.totient : ℝ)) * G p.2)) := by
            have h1 : ∀ x ∈ Sig.filter (fun x => ψ_pair x = p),
                (1 / ((x.1 / x.2).totient : ℝ)) * (((x.2 : ℝ) / (x.2.totient : ℝ)) * G x.2) =
                  (1 / (p.1.totient : ℝ)) * (((p.2 : ℝ) / (p.2.totient : ℝ)) * G p.2) := by
              intro x hx
              have heq : ψ_pair x = p := (Finset.mem_filter.mp hx).2
              have h1_eq : x.1 / x.2 = p.1 := (Prod.mk.inj heq).1
              have h2_eq : x.2 = p.2 := (Prod.mk.inj heq).2
              rw [h1_eq, h2_eq]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hle1 : (Sig.filter (fun x => ψ_pair x = p)).card ≤ 1 :=
            Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
              hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
                ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          calc ((Sig.filter (fun x => ψ_pair x = p)).card : ℝ) * _
              ≤ 1 * _ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
                  (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hG_nn p.2)))
            _ = _ := one_mul _
      _ = (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ))) *
            (∑ d ∈ Finset.Ioc 0 M, ((d : ℝ) / (d.totient : ℝ)) * G d) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
  -- Apply `mellendijk_large_sieve_unconditional` (`C_LS = 10`)!
  let c_Z : ℤ → ℂ := fun m => if 1 ≤ m then (c m.toNat : ℂ) else 0
  have hbij_N : ∀ (d : ℕ) (ξ : DirichletCharacter ℂ d),
      (∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * ξ (n : ZMod d)) =
        ∑ m ∈ Finset.Ioc (0 : ℤ) (0 + (N : ℤ)), c_Z m * ξ (m : ZMod d) := by
    intro d ξ
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      dsimp only
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n₁ _ n₂ _ h; exact Int.ofNat.inj h
    · intro m hm
      rcases Finset.mem_Ioc.mp hm with ⟨hm0, hmN⟩
      refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · intro n hn
      dsimp only
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      dsimp [c_Z]
      rw [if_pos hn1, Int.cast_natCast]
  have hnorm_c :
      (∑ m ∈ Finset.Ioc (0 : ℤ) (0 + (N : ℤ)), ‖c_Z m‖ ^ 2) =
        ∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 := by
    symm
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
      (fun n hn => by
        dsimp only
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun m hm => by
        rcases Finset.mem_Ioc.mp hm with ⟨hm0, hmN⟩
        exact ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
      (fun n hn => by
        dsimp only
        have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        dsimp [c_Z]
        rw [if_pos hn1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have hls_match :
      (∑ d ∈ Finset.Ioc 0 M, ((d : ℝ) / (d.totient : ℝ)) * G d) =
        ∑ d ∈ Finset.Ioc 0 M,
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (d.totient : ℝ)) *
              ‖∑ m ∈ Finset.Ioc (0 : ℤ) (0 + (N : ℤ)), c_Z m * ξ (m : ZMod d)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hbij_N d ξ]
  have hls := mellendijk_large_sieve_unconditional Q hQ1 0 N (by omega) c_Z
  rw [hnorm_c] at hls
  have hls_le :
      (∑ d ∈ Finset.Ioc 0 M, ((d : ℝ) / (d.totient : ℝ)) * G d) ≤
        10 * ((N : ℝ) + Q ^ 2) * (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2) := by
    dsimp [M]
    rwa [hls_match]
  have hlog_le : (1 + Real.log (M : ℝ)) ^ 3 ≤ (1 + Real.log Q) ^ 3 :=
    pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM1)))
      (by linarith [Real.log_le_log (Nat.cast_pos.mpr hM1) hM_le_Q]) 3
  have htot_sum_le :
      (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ))) ≤ (1 + Real.log Q) ^ 3 :=
    le_trans (sum_one_div_totient_le_cube_log hM1) hlog_le
  calc (∑ q ∈ Finset.Icc 1 M,
          ∑ a ∈ coprimeResidueFinset q,
            (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2)
      = ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ q.divisors.filter (fun d => 1 < d),
          (1 / (q.totient : ℝ)) * G d := Finset.sum_congr rfl hq_eq
    _ ≤ (∑ m ∈ Finset.Icc 1 M, (1 / (m.totient : ℝ))) *
          (∑ d ∈ Finset.Ioc 0 M, ((d : ℝ) / (d.totient : ℝ)) * G d) := hsig_le
    _ ≤ (1 + Real.log Q) ^ 3 *
          (10 * ((N : ℝ) + Q ^ 2) * (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2)) :=
        mul_le_mul htot_sum_le hls_le
          (Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (hG_nn d))
          (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hQ1)) 3)
    _ = 10 * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
          (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2) := by ring

/-- **Unconditional Selected-Residue `L^1` Progression Bound on `z`-Rough Sequences**:
By Cauchy–Schwarz across `1 ≤ q ≤ ⌊Q⌋`, for any choice of coprime residue classes
`a_sel : ℕ → ℕ` (`∀ q ∈ Icc 1 ⌊Q⌋, a_sel q ∈ coprimeResidueFinset q`) and any `z`-rough sequence
`c : ℕ → ℝ` (`1 ≤ Q ≤ z`),
`∑_{1 ≤ q ≤ ⌊Q⌋} |seqAPSum c N q (a_sel q) - seqTotalSum c N / φ(q)| ≤
  √(10 · Q · (1 + ln Q)^3 · (N + Q^2) · ∑_{1 ≤ n ≤ N} c(n)^2)`. -/
theorem zRough_selectedResidue_L1_progression_bound_unconditional
    {z N : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ1 : 1 ≤ Q) (hQz : Q ≤ (z : ℝ))
    (c : ℕ → ℝ)
    (hrough : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → z < n.minFac)
    (a_sel : ℕ → ℕ)
    (ha_sel : ∀ q ∈ Finset.Icc 1 (Nat.floor Q), a_sel q ∈ coprimeResidueFinset q) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      |seqAPSum c N q (a_sel q) - seqTotalSum c N / (q.totient : ℝ)|) ≤
    Real.sqrt (10 * Q * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
      (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2)) := by
  let M := Nat.floor Q
  let f_q : ℕ → ℝ := fun q => |seqAPSum c N q (a_sel q) - seqTotalSum c N / (q.totient : ℝ)|
  have hcs :
      (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) * f_q q) ^ 2 ≤
        (∑ _q ∈ Finset.Icc 1 M, (1 : ℝ) ^ 2) * (∑ q ∈ Finset.Icc 1 M, (f_q q) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ => (1 : ℝ)) f_q
  have hcard_M : (∑ _q ∈ Finset.Icc 1 M, (1 : ℝ) ^ 2) ≤ Q := by
    rw [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact Nat.floor_le (by linarith)
  have hpt_sq : ∀ q ∈ Finset.Icc 1 M,
      (f_q q) ^ 2 ≤
        ∑ a ∈ coprimeResidueFinset q,
          (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2 := by
    intro q hq
    dsimp [f_q]
    rw [sq_abs]
    exact Finset.single_le_sum
      (f := fun a => (seqAPSum c N q a - seqTotalSum c N / (q.totient : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (ha_sel q hq)
  have hbdh := zRough_barban_davenport_halberstam_variance_unconditional hN hQ1 hQz c hrough
  have hsq_le :
      (∑ q ∈ Finset.Icc 1 M, f_q q) ^ 2 ≤
        10 * Q * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
          (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2) := by
    have h1 : (∑ q ∈ Finset.Icc 1 M, f_q q) = ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) * f_q q :=
      Finset.sum_congr rfl fun _ _ => (one_mul _).symm
    rw [h1]
    calc (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) * f_q q) ^ 2
        ≤ (∑ _q ∈ Finset.Icc 1 M, (1 : ℝ) ^ 2) * (∑ q ∈ Finset.Icc 1 M, (f_q q) ^ 2) := hcs
      _ ≤ Q * (10 * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
            (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2)) :=
          mul_le_mul hcard_M (le_trans (Finset.sum_le_sum hpt_sq) hbdh)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
      _ = 10 * Q * (1 + Real.log Q) ^ 3 * ((N : ℝ) + Q ^ 2) *
            (∑ n ∈ Finset.Icc 1 N, (c n) ^ 2) := by ring
  have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 M, f_q q :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Single-rail `z`-rough composite shtuka sequence `(n - 1) f(n) · 1_{X ≤ n ≤ 2X ∧ z < minFac n ∧ ¬ Prime n}`. -/
def singleRailRoughCompositeShtuka (X z n : ℕ) : ℝ :=
  if X ≤ n ∧ n ≤ 2 * X ∧ z < n.minFac ∧ ¬ Nat.Prime n then
    ((n : ℝ) - 1) * shtukaOrdinalf n
  else 0

/-- **Unconditional Barban–Davenport–Halberstam Progression Equidistribution of the `z`-Rough
Composite Shtuka Observable `(n - 1) f(n)` up to `Q = z`**:
For every dyadic scale `2 ≤ X`, cutoff `1 ≤ z` in the pure-semiprime regime `2 * X < (z + 1)^3`,
and progression cutoff `1 ≤ Q ≤ z` (specifically including `Q = z ≈ √X / 2`), the composite
shtuka observable `singleRailRoughCompositeShtuka X z` equidistributes across all coprime residue
classes `a (mod q)` (`1 ≤ q ≤ ⌊Q⌋`) with unconditional `L^2` variance bounded by
`10 · (1 + ln Q)^3 · (2 X + Q^2) · ((⌊2 X / (z + 1)⌋ + 1) · ln(2 X))^2 · #{z-rough composites in [X, 2 X]}`. -/
theorem roughCompositeShtuka_bdh_variance_unconditional
    {X z : ℕ} {Q : ℝ} (hX2 : 2 ≤ X) (hcube : 2 * X < (z + 1) ^ 3)
    (hQ1 : 1 ≤ Q) (hQz : Q ≤ (z : ℝ)) :
    let C_rough := (Finset.Icc X (2 * X)).filter (fun n => z < n.minFac ∧ ¬ Nat.Prime n)
    (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      ∑ a ∈ coprimeResidueFinset q,
        (seqAPSum (singleRailRoughCompositeShtuka X z) (2 * X) q a -
          seqTotalSum (singleRailRoughCompositeShtuka X z) (2 * X) / (q.totient : ℝ)) ^ 2) ≤
    10 * (1 + Real.log Q) ^ 3 * (((2 * X : ℕ) : ℝ) + Q ^ 2) *
      (((((2 * X) / (z + 1) : ℕ) : ℝ) + 1) * Real.log ((2 * X : ℕ) : ℝ)) ^ 2 *
      (C_rough.card : ℝ) := by
  intro C_rough
  have hrough : ∀ n ∈ Finset.Icc 1 (2 * X),
      singleRailRoughCompositeShtuka X z n ≠ 0 → z < n.minFac := by
    intro n _ hne
    unfold singleRailRoughCompositeShtuka at hne
    by_cases hcond : X ≤ n ∧ n ≤ 2 * X ∧ z < n.minFac ∧ ¬ Nat.Prime n
    · exact hcond.2.2.1
    · rw [if_neg hcond] at hne; exact absurd rfl hne
  have hbdh := zRough_barban_davenport_halberstam_variance_unconditional
    (N := 2 * X) (by omega) hQ1 hQz (singleRailRoughCompositeShtuka X z) hrough
  let U : ℝ := ((((2 * X) / (z + 1) : ℕ) : ℝ) + 1) * Real.log ((2 * X : ℕ) : ℝ)
  have hU_nn : 0 ≤ U := by
    dsimp [U]
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X)))
  have hL2_le :
      (∑ n ∈ Finset.Icc 1 (2 * X), (singleRailRoughCompositeShtuka X z n) ^ 2) ≤
        U ^ 2 * (C_rough.card : ℝ) := by
    have hsub : C_rough ⊆ Finset.Icc 1 (2 * X) := by
      intro n hn
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hnX, hn2X⟩
      exact Finset.mem_Icc.mpr ⟨by omega, hn2X⟩
    have hrestrict :
        (∑ n ∈ Finset.Icc 1 (2 * X), (singleRailRoughCompositeShtuka X z n) ^ 2) =
          ∑ n ∈ C_rough, (singleRailRoughCompositeShtuka X z n) ^ 2 := by
      symm
      refine Finset.sum_subset hsub fun n hn_all hn_not => ?_
      have hnot_cond : ¬ (X ≤ n ∧ n ≤ 2 * X ∧ z < n.minFac ∧ ¬ Nat.Prime n) := by
        rintro ⟨hnX, hn2X, hzn, hnp⟩
        exact hn_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnX, hn2X⟩, hzn, hnp⟩)
      unfold singleRailRoughCompositeShtuka
      rw [if_neg hnot_cond, zero_pow (by norm_num)]
    rw [hrestrict]
    have hpt : ∀ n ∈ C_rough, (singleRailRoughCompositeShtuka X z n) ^ 2 ≤ U ^ 2 := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hzn, hcomp⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hnX, hn2X⟩
      have hn2 : 2 ≤ n := le_trans hX2 hnX
      have hs := rough_composite_eq_semiprime_and_envelope_of_lt_cube hn2 hn2X hzn hcomp hcube
      have hcond : X ≤ n ∧ n ≤ 2 * X ∧ z < n.minFac ∧ ¬ Nat.Prime n := ⟨hnX, hn2X, hzn, hcomp⟩
      unfold singleRailRoughCompositeShtuka
      rw [if_pos hcond]
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hval_nn : 0 ≤ ((n : ℝ) - 1) * shtukaOrdinalf n :=
        mul_nonneg (by linarith) (le_of_lt (shtukaOrdinalf_pos hn2))
      have hval_le : ((n : ℝ) - 1) * shtukaOrdinalf n ≤ U := by
        dsimp [U]
        refine le_trans hs.2.2.2.2.2.2.2 ?_
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn2X))
          (by positivity)
      exact pow_le_pow_left₀ hval_nn hval_le 2
    calc (∑ n ∈ C_rough, (singleRailRoughCompositeShtuka X z n) ^ 2)
        ≤ ∑ _n ∈ C_rough, U ^ 2 := Finset.sum_le_sum hpt
      _ = (C_rough.card : ℝ) * U ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = U ^ 2 * (C_rough.card : ℝ) := mul_comm _ _
  have hcoeff_nn : 0 ≤ 10 * (1 + Real.log Q) ^ 3 * (((2 * X : ℕ) : ℝ) + Q ^ 2) :=
    mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hQ1)) 3))
      (add_nonneg (Nat.cast_nonneg _) (sq_nonneg Q))
  calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          ∑ a ∈ coprimeResidueFinset q,
            (seqAPSum (singleRailRoughCompositeShtuka X z) (2 * X) q a -
              seqTotalSum (singleRailRoughCompositeShtuka X z) (2 * X) / (q.totient : ℝ)) ^ 2)
      ≤ 10 * (1 + Real.log Q) ^ 3 * (((2 * X : ℕ) : ℝ) + Q ^ 2) *
          (∑ n ∈ Finset.Icc 1 (2 * X), (singleRailRoughCompositeShtuka X z n) ^ 2) := hbdh
    _ ≤ 10 * (1 + Real.log Q) ^ 3 * (((2 * X : ℕ) : ℝ) + Q ^ 2) *
          (U ^ 2 * (C_rough.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hL2_le hcoeff_nn
    _ = 10 * (1 + Real.log Q) ^ 3 * (((2 * X : ℕ) : ℝ) + Q ^ 2) *
          U ^ 2 * (C_rough.card : ℝ) := by ring

end

end F1.ThetaLinkModel
