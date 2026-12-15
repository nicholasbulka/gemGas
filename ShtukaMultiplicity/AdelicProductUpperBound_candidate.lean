import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ShtukaMultiplicity.DedekindHurwitzComparator_candidate

/-!
# Adelic product-formula valuation bounds and two-interface comparator reduction

> **STATUS: PARTIALLY NON-FRONTIER (Archived Pre-Pivot Tensor Consumer — 2026-12-14)**
> Sections 1–2 (`nat_padic_valuation_sum_le_log` and
> `gaussianInt_padic_valuation_sum_le_two_log_norm`) are pure global `ℤ` / `ℤ[i]` product-formula
> inequalities. Section 3's `AdelicTransferredDigitConstructor` (`lanes` / radix-`q` placed
> tensor schedule) is **NON-FRONTIER** and retired in favor of intrinsic shtuka / CM /
> `Λ`-ring multiplicity without arithmetic-tensor vocabulary or external radices.

This module proves the concrete integer and Gaussian-integer adelic product-formula
slope inequalities and uses them to discharge the arithmetic upper-bound step whenever
a placed tensor schedule carries an adelic Dwork transfer certificate:

1. **Global `ℤ` and `ℤ[i]` product-formula valuation bounds**:
   - `nat_prime_pow_prod_dvd_of_forall_dvd`, `nat_padic_valuation_sum_le_log`:
     for every `N > 0` and every finite set `S` of primes, `∑_{p ∈ S} v_p(N) log p ≤ log N`.
   - `gaussianInt_padic_valuation_sum_le_two_log_norm`:
     for every nonzero `γ ∈ ℤ[i]` and every finite set `S` of primes,
     `∑_{p ∈ S} v_p(|Norm(γ)|) log p ≤ 2 log ‖γ‖_ℂ`.

2. **Bost / Dwork slope contradiction on a prime-excess window**:
   - `gaussianInt_dwork_primeExcess_degree_bound`:
     if a nonzero evaluation minor `γ ∈ ℤ[i]` achieves local Dwork valuation
     `v_p(|Norm(γ)|) ≥ D * d_p` across a `PrimeExcessWindow q` (`∑ d_p log p ≥ (log q)/2 + η`)
     while `2 log ‖γ‖_ℂ ≤ D * (log q)/2 + B`, then `D * η ≤ B` (forcing `γ = 0` as soon as
     `D * η > B`).

3. **Two-interface reduction of the Dedekind–Hurwitz RH comparator**:
   - `adelicTransfer_laneExcess_upper_bound`: on any `PrimeExcessWindow q`, the adelic Dwork
     transfer inequality `J - H - Blow ≤ D * ((log q)/2 - ∑ d_p log p) + lanes * overhead`
     automatically implies `laneExcess ≤ -(D / lanes) * excessMargin + overhead ≤ overhead`.
   - `two_interface_comparator_implies_riemannHypothesis_and_betaCompletedRH`:
     reduces the Dedekind–Hurwitz RH comparator from three global interfaces to two:
     (I) `DedekindPrimeExcessProducer gaussianDedekindLFunction`, and
     (II) `AdelicTransferredDigitConstructor`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators

/-!
## 1. Global `ℤ` and `ℤ[i]` product-formula valuation bounds
-/

/-- If `S` is a finite set of primes and `p ^ (e p) ∣ N` for every `p ∈ S`, then
`(∏ p ∈ S, p ^ (e p)) ∣ N`. -/
theorem nat_prime_pow_prod_dvd_of_forall_dvd
    (S : Finset ℕ) (e : ℕ → ℕ) {N : ℕ}
    (hprimes : ∀ p ∈ S, Nat.Prime p)
    (hdvd : ∀ p ∈ S, p ^ (e p) ∣ N) :
    (∏ p ∈ S, p ^ (e p)) ∣ N := by
  induction S using Finset.cons_induction with
  | empty =>
      simp
  | cons q S hq ih =>
      rw [Finset.prod_cons]
      have hq_prime : Nat.Prime q := hprimes q (Finset.mem_cons_self q S)
      have hS_primes : ∀ p ∈ S, Nat.Prime p :=
        fun p hp => hprimes p (Finset.mem_cons_of_mem hp)
      have hS_dvd : ∀ p ∈ S, p ^ (e p) ∣ N :=
        fun p hp => hdvd p (Finset.mem_cons_of_mem hp)
      have hq_dvd : q ^ (e q) ∣ N := hdvd q (Finset.mem_cons_self q S)
      have hprod_dvd : (∏ p ∈ S, p ^ (e p)) ∣ N := ih hS_primes hS_dvd
      have hcop : Nat.Coprime (q ^ (e q)) (∏ p ∈ S, p ^ (e p)) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime : Nat.Prime p := hS_primes p hp
        have hne : q ≠ p := fun heq => hq (heq ▸ hp)
        exact ((Nat.coprime_primes hq_prime hp_prime).mpr hne).pow (e q) (e p)
      exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hprod_dvd

/-- For every `N > 0` and finite set `S` of primes with `p ^ (e p) ∣ N`,
`∑_{p ∈ S} e(p) log p ≤ log N`. -/
theorem nat_prime_exponent_sum_mul_log_le_log
    (S : Finset ℕ) (e : ℕ → ℕ) {N : ℕ} (hN : 0 < N)
    (hprimes : ∀ p ∈ S, Nat.Prime p)
    (hdvd : ∀ p ∈ S, p ^ (e p) ∣ N) :
    ∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hprod_dvd := nat_prime_pow_prod_dvd_of_forall_dvd S e hprimes hdvd
  have hprod_pos : 0 < (∏ p ∈ S, p ^ (e p) : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).pos
    exact pow_pos hp_pos (e p)
  have hle_nat : ∏ p ∈ S, p ^ (e p) ≤ N := Nat.le_of_dvd hN hprod_dvd
  have hle_real : ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
  have hlog_le : Real.log ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Nat.cast_prod] at hle_real ⊢
    exact Real.log_le_log (by simpa [Nat.cast_pow] using hprod_pos) hle_real
  have hlog_eq :
      Real.log ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) =
        ∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).pos
      exact ne_of_gt (by simpa [Nat.cast_pow] using pow_pos hp_pos (e p))
  rwa [hlog_eq] at hlog_le

/-- **Integer Adelic Product-Formula Valuation Bound**:
For every positive natural number `N > 0` and finite set `S` of primes,
`∑_{p ∈ S} v_p(N) log p ≤ log N`. -/
theorem nat_padic_valuation_sum_le_log
    (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hprimes : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (padicValNat p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  refine nat_prime_exponent_sum_mul_log_le_log S (fun p => padicValNat p N) hN hprimes ?_
  intro p hp
  haveI : Fact (Nat.Prime p) := ⟨hprimes p hp⟩
  exact pow_padicValNat_dvd

/-- **Gaussian-Integer Adelic Product-Formula Valuation Bound**:
For every nonzero Gaussian integer `γ ∈ ℤ[i]` and every finite set `S` of primes,
`∑_{p ∈ S} v_p(|Norm(γ)|) log p ≤ 2 * log ‖(γ : ℂ)‖`. -/
theorem gaussianInt_padic_valuation_sum_le_two_log_norm
    (S : Finset ℕ) {γ : GaussianInt} (hγ : γ ≠ 0)
    (hprimes : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (padicValNat p γ.norm.natAbs : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.log ‖(γ : ℂ)‖ := by
  have hnorm_eq : γ.norm = γ.re ^ 2 + γ.im ^ 2 := by
    simp only [Zsqrtd.norm]
    ring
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
  have hsum_le := nat_padic_valuation_sum_le_log S hnat_pos hprimes
  have hcast : ((γ.norm.natAbs : ℕ) : ℝ) = ‖(γ : ℂ)‖ ^ 2 := by
    have h1 : ((γ.norm.natAbs : ℕ) : ℤ) = γ.norm := Int.natAbs_of_nonneg (le_of_lt hnorm_pos)
    have h2 : ((γ.norm.natAbs : ℕ) : ℝ) = (γ.norm : ℝ) := by rw [← Int.cast_natCast, h1]
    rw [h2, hnorm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    push_cast
    ring
  rw [hcast, Real.log_pow] at hsum_le
  norm_num at hsum_le
  exact hsum_le

/-!
## 2. Bost / Dwork slope bound on any prime-excess window
-/

/-- **Gaussian-Integer Bost / Dwork Degree Bound Under Prime Excess**:
If a nonzero Gaussian-integer evaluation witness `γ ∈ ℤ[i]` at degree scale `D ≥ 0`
has local `p`-adic norm valuation `v_p(|Norm(γ)|) ≥ D * d_p` across all primes `p` in a
`PrimeExcessWindow q` (`∑ d_p log p ≥ (log q) / 2 + excessMargin`) while its archimedean
log-height satisfies `2 * log ‖γ‖_ℂ ≤ D * (log q) / 2 + B`, then
`D * W.excessMargin ≤ B` (and hence no nonzero `γ` can exist once `D * W.excessMargin > B`). -/
theorem gaussianInt_dwork_primeExcess_degree_bound
    {q : ℕ} (W : PrimeExcessWindow q)
    (hprimes : ∀ p ∈ W.primes, Nat.Prime p)
    {γ : GaussianInt} (hγ : γ ≠ 0)
    {D B : ℝ} (hD : 0 ≤ D)
    (hlocal : ∀ p ∈ W.primes,
      D * (erhPrimeSlope p : ℝ) ≤ (padicValNat p γ.norm.natAbs : ℝ))
    (harch : 2 * Real.log ‖(γ : ℂ)‖ ≤ D * (Real.log (q : ℝ) / 2) + B) :
    D * W.excessMargin ≤ B := by
  have hadelic := gaussianInt_padic_valuation_sum_le_two_log_norm W.primes hγ hprimes
  have hsum_ge :
      D * ∑ p ∈ W.primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ W.primes, (padicValNat p γ.norm.natAbs : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      le_of_lt (Real.log_pos (by exact_mod_cast (hprimes p hp).one_lt))
    have hmul := mul_le_mul_of_nonneg_right (hlocal p hp) hlog_nonneg
    simpa [mul_assoc] using hmul
  have hexcess : D * (Real.log (q : ℝ) / 2 + W.excessMargin) ≤
      D * ∑ p ∈ W.primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_left W.primeSlopeSum_ge hD
  linarith

/-!
## 3. Two-interface reduction of the Dedekind–Hurwitz RH comparator
-/

/-- **Automatic Lane-Excess Upper Bound Under Adelic Dwork Transfer**:
Whenever a placed tensor step `(J, H, Blow, lanes)` (`0 < lanes`) satisfies the adelic
Dwork transfer inequality
`J - H - Blow ≤ D * ((log q) / 2 - ∑_{p ∈ W.primes} d_p log p) + lanes * overhead`
with `0 ≤ D` on a `PrimeExcessWindow q`, its excess per lane satisfies
`excessPerLane J H Blow lanes ≤ -(D / lanes) * W.excessMargin + overhead ≤ overhead`. -/
theorem adelicTransfer_laneExcess_upper_bound
    {q : ℕ} (W : PrimeExcessWindow q)
    {J H Blow D overhead : ℝ} {lanes : ℕ} (hlanes : 0 < lanes) (hD : 0 ≤ D)
    (htransfer :
      J - H - Blow ≤
        D * (Real.log (q : ℝ) / 2 -
          ∑ p ∈ W.primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ)) +
        (lanes : ℝ) * overhead) :
    excessPerLane J H Blow lanes ≤
        -(D / (lanes : ℝ)) * W.excessMargin + overhead ∧
      excessPerLane J H Blow lanes ≤ overhead := by
  have hlanes_pos : (0 : ℝ) < (lanes : ℝ) := Nat.cast_pos.mpr hlanes
  have hlanes_ne : (lanes : ℝ) ≠ 0 := ne_of_gt hlanes_pos
  have hgap :
      Real.log (q : ℝ) / 2 -
          ∑ p ∈ W.primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ) ≤
        -W.excessMargin := by
    linarith [W.primeSlopeSum_ge]
  have hDgap :
      D * (Real.log (q : ℝ) / 2 -
          ∑ p ∈ W.primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ)) ≤
        -(D * W.excessMargin) := by
    have := mul_le_mul_of_nonneg_left hgap hD
    linarith
  have hnum : J - H - Blow ≤ -(D * W.excessMargin) + (lanes : ℝ) * overhead :=
    le_trans htransfer (by linarith)
  have h1 : excessPerLane J H Blow lanes ≤
      -(D / (lanes : ℝ)) * W.excessMargin + overhead := by
    unfold excessPerLane
    rw [div_le_iff₀ hlanes_pos]
    have hrhs : (-(D / (lanes : ℝ)) * W.excessMargin + overhead) * (lanes : ℝ) =
        -(D * W.excessMargin) + (lanes : ℝ) * overhead := by
      field_simp [hlanes_ne]
    linarith
  have hnonpos : -(D / (lanes : ℝ)) * W.excessMargin ≤ 0 := by
    have hdiv_nonneg : 0 ≤ D / (lanes : ℝ) := div_nonneg hD (le_of_lt hlanes_pos)
    have hprod_nonneg : 0 ≤ (D / (lanes : ℝ)) * W.excessMargin :=
      mul_nonneg hdiv_nonneg (le_of_lt W.excessMargin_pos)
    linarith
  exact ⟨h1, by linarith⟩

/-- Combined placed-tensor constructor carrying both its adelic Dwork transfer certificate
and its linear `A_k`-digit geometric lower bound, eliminating the separate
`ArithmeticUpperBoundConsumer` interface. -/
structure AdelicTransferredDigitConstructor where
  construct :
    ∀ (q : ℕ) (_ : 2 ≤ q) (digits : ℕ → ℕ) (window : ℕ → PrimeExcessWindow q),
      ∃ (T : AdmissiblePlacedTensorSchedule q digits)
        (D overhead rem : ℕ → ℝ) (c0 : ℝ),
        0 < c0 ∧
        (∀ k : ℕ, 0 ≤ D k) ∧
        (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → overhead k < η) ∧
        (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → rem k ≤ η * (digits k : ℝ)) ∧
        (∀ k : ℕ,
          T.J k - T.H k - T.Blow k ≤
            D k * (Real.log (q : ℝ) / 2 -
              ∑ p ∈ (window k).primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ)) +
            (T.lanes k : ℝ) * overhead k) ∧
        (∀ k : ℕ, c0 * (digits k : ℝ) - rem k ≤ T.laneExcess k)

/-- **Two-Interface Zero-Elimination Theorem**:
Pairing `DedekindPrimeExcessProducer Lfn` directly with `AdelicTransferredDigitConstructor`
eliminates all right-half-strip zeros (`1 / 2 < Re s < 1`) of `Lfn`. -/
theorem two_interface_comparator_eliminates_right_strip_zeros
    {Lfn : ℂ → ℂ}
    (producer : DedekindPrimeExcessProducer Lfn)
    (adelicConstructor : AdelicTransferredDigitConstructor) :
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → Lfn s ≠ 0 := by
  intro ρ hhalf hone hzero
  obtain ⟨q, hq, digits, window, hdigits⟩ := producer.produce ρ hhalf hone hzero
  obtain ⟨T, D, overhead, rem, c0, hc0, hD, hover, hrem, htransfer, hlower⟩ :=
    adelicConstructor.construct q hq digits window
  have hupper : ∀ k : ℕ, T.laneExcess k ≤ overhead k := fun k =>
    (adelicTransfer_laneExcess_upper_bound (window k) (T.lanes_pos k) (hD k) (htransfer k)).2
  exact excess_per_lane_asymptotic_contradiction
    T.laneExcess overhead rem digits c0 hc0 hdigits hover hrem hupper hlower

/-- **Two-Interface Dedekind–Hurwitz Master Theorem (`ζ_ℚ(i) = ζ · β`)**:
Inhabiting the two frontier obligations (`DedekindPrimeExcessProducer gaussianDedekindLFunction`
and `AdelicTransferredDigitConstructor`) discharges `GaussianDedekindRightStripFree` and proves
**both** Mathlib's `RiemannHypothesis` and `BetaCompletedRH` (`BetaStripRH`). -/
theorem two_interface_comparator_implies_riemannHypothesis_and_betaCompletedRH
    (producer : DedekindPrimeExcessProducer gaussianDedekindLFunction)
    (adelicConstructor : AdelicTransferredDigitConstructor) :
    RiemannHypothesis ∧ BetaCompletedRH := by
  rw [← gaussianDedekindRightStripFree_iff_riemannHypothesis_and_betaCompletedRH]
  exact two_interface_comparator_eliminates_right_strip_zeros producer adelicConstructor

/-- **Two-Interface General Quadratic `ℚ(√-d)` Master Theorem**:
Inhabiting `DedekindPrimeExcessProducer (quadraticDedekindLFunction χ)` and
`AdelicTransferredDigitConstructor` proves `RiemannHypothesis` and eliminates all
right-half-strip zeros of `DirichletCharacter.LFunction χ`. -/
theorem two_interface_comparator_implies_quadratic_LFunction_right_strip
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (producer : DedekindPrimeExcessProducer (quadraticDedekindLFunction χ))
    (adelicConstructor : AdelicTransferredDigitConstructor) :
    RiemannHypothesis ∧
      (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0) := by
  apply quadraticDedekindRightStripFree_implies_riemannHypothesis_and_LFunction_right_strip χ
  exact two_interface_comparator_eliminates_right_strip_zeros producer adelicConstructor

end
end F1.ThetaLinkModel
