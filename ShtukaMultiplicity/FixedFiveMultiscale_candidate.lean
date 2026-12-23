import ShtukaMultiplicity.FixedFiveBalancedPool_candidate

/-!
# Fixed five. Signed averages, sparse determinant tests and scalar Cauchy kernels

> **STATUS: ACTIVE FRONTIER (Signed Multiscale Shell Averages, Square-Prefix Chord Reduction, Prime-Free `2 × 2` Block-Determinant / Interval-LCM Tent Criterion `square_layer_test_implies_RH_and_betaGRH`, & Scalar Cleared-Cauchy Rank Ceiling Obstruction — Zero Tensor-Network Vocabulary)**

This file adds conditional reductions and unconditional comparisons. The main
asymptotic upper bounds on the centered arithmetic quantities remain open.
All original modules are used unchanged.

* The signed prefix sums (2n+1) times the original excess up to N.
  A positive-part dyadic second moment suffices for the one-sided upper bound.
* The normalized primitive of the harmonic shell introduces the Mellin factor
  1/(w+1). Theorem offLineZero_forces_signed_prefix detects every zero to
  the right of the critical line via arbitrarily large positive excursions.
* Theorem prefix_chord makes testing only square prefix lengths sufficient.
  It uses only the loss of primes through the left endpoint of the shell.
* Exchanging finite sums and controlling the endpoint floors gives an integer
  tent product. The gcd of the interval LCM and the integral determinant of
  the j+i blocks removes prime enumeration. Theorem detLayers_log_bounds
  gives the full cost of doing this, including the contribution of 2.
* Theorem square_layer_test_implies_RH_and_betaGRH unfolds the new criterion
  into an integer inequality. The implication from FactorialBound is one way.
* The last section independently treats scalar Cauchy kernels with Gaussian
  mixing. Its lower bound concerns log seed height plus spectral excess.

Build with lake build ShtukaMultiplicity.FixedFiveMultiscale.
-/

/-! ## The three signed and second moment estimates -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Sum the signed excess against the exact lengths of consecutive
square intervals. Only the upper side is constrained. -/
def SignedBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1) * excess n) ≤ C * (N : ℝ) ^ (1 + δ)

/-- Second moment of the positive part of the scaled excess. -/
def EnergyBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Icc 1 N, ((n : ℝ) * max (excess n) 0)^2) ≤ C * (N : ℝ) ^ (1 + δ)

/-- An upper second moment on each interval [N, 2N), at the scale
where the root mean square of the positive part is N^(-1+o(1)). -/
def DyadicEnergyBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Ico N (2*N), (max (excess n) 0)^2) ≤ C * (N : ℝ) ^ (-1 + δ)

theorem signed_of_energy (h : EnergyBound) : SignedBound := by
  intro δ hδ
  obtain ⟨C, hC, hsum⟩ := h δ hδ
  refine ⟨3 * (1 + C), by positivity, fun N hN => ?_⟩
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      (2 * (n : ℝ) + 1) * excess n ≤ 3 * (1 + ((n : ℝ) * max (excess n) 0)^2) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    let u := max (excess n) 0
    have hu : 0 ≤ u := le_max_right _ _
    calc
      _ ≤ (2 * (n : ℝ) + 1) * u :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ (3 * (n : ℝ)) * u := mul_le_mul_of_nonneg_right (by linarith only [hn']) hu
      _ ≤ 3 * (1 + ((n : ℝ) * u)^2) := by
        linarith only [sq_nonneg ((n : ℝ) * u - 1), sq_nonneg ((n : ℝ) * u)]
  refine (sum_le_sum hpoint).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one]
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (N : ℝ) ≤ (N : ℝ) ^ (1 + δ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn' (show (1 : ℝ) ≤ 1 + δ by linarith)
  linarith only [hpow, hsum N hN]

theorem energy_of_square (h : SquareBound) : EnergyBound := by
  intro δ hδ
  obtain ⟨C, n₀, hC, htail⟩ := h (δ/2) (by positivity)
  let a (n : ℕ) : ℝ := ((n : ℝ) * max (excess n) 0)^2
  let B := ∑ n ∈ Icc 1 n₀, a n
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => sq_nonneg _)
  let D := B + (5 * C)^2
  have hD : 0 ≤ D := add_nonneg hB (sq_nonneg _)
  refine ⟨D, hD, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hterm : ∀ n ∈ Icc 1 N, a n ≤ D * (N : ℝ)^δ := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    by_cases hlarge : n₀ ≤ n
    · have hmax : (steps n : ℝ) * max (excess n) 0 ≤ C * (n : ℝ)^(δ/2) := by
        rcases le_total 0 (excess n) with he | he
        · rw [max_eq_left he]; exact htail n hlarge
        · rw [max_eq_right he, mul_zero]; positivity
      have hbase : (n : ℝ) ≤ 5 * (steps n : ℝ) := by exact_mod_cast (lt_five_steps n).le
      have hcomp : (n : ℝ) * max (excess n) 0 ≤ (5 * C) * (N : ℝ)^(δ/2) := by
        have he := mul_le_mul_of_nonneg_right hbase (le_max_right (excess n) 0)
        have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ n)
          (by exact_mod_cast hnN : (n : ℝ) ≤ N) (by positivity : 0 ≤ δ/2)
        linarith only [he, hmax, mul_le_mul_of_nonneg_left hpow hC]
      refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
        (le_max_right (excess n) 0)) hcomp 2).trans ?_
      rw [mul_pow, sq ((N : ℝ) ^ (δ/2)), ← Real.rpow_add (zero_lt_one.trans_le hN'),
        show δ / 2 + δ / 2 = δ by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity)
    · have hm : n ∈ Icc 1 n₀ := mem_Icc.mpr ⟨hn1, by omega⟩
      have hsmall : a n ≤ B := single_le_sum (f := a) (fun _ _ => sq_nonneg _) hm
      exact (hsmall.trans (le_add_of_nonneg_right (sq_nonneg _))).trans
        (le_mul_of_one_le_right hD (Real.one_le_rpow hN' hδ.le))
  refine (sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    Real.rpow_add (zero_lt_one.trans_le hN'), Real.rpow_one]
  ring

private theorem shift_two {N : ℕ} (h : 1 ≤ N) (δ : ℝ) :
    (N : ℝ)^2 * (N : ℝ)^(-1 + δ) = (N : ℝ)^(1 + δ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  rw [← Real.rpow_two, ← Real.rpow_add hN, show (2 : ℝ) + (-1 + δ) = 1 + δ by ring]

/-- Converting between the prefix formulation and local intervals
[N, 2N) costs just a constant factor at each exponent. -/
theorem dyadicEnergyBound_iff_energyBound : DyadicEnergyBound ↔ EnergyBound := by
  let u (n : ℕ) := max (excess n) 0
  let a (n : ℕ) := ((n : ℝ) * u n)^2
  constructor
  · intro h δ hδ
    obtain ⟨C, hC, hsum⟩ := h δ hδ
    have hblock (k : ℕ) (hk : 1 ≤ k) :
        (∑ n ∈ Ico k (2*k), a n) ≤ 4 * C * (k : ℝ)^(1 + δ) := by
      calc
        _ ≤ ∑ n ∈ Ico k (2*k), (2 * (k : ℝ))^2 * u n ^ 2 := by
          refine sum_le_sum (fun n hn => ?_)
          have hn' : (n : ℝ) ≤ 2 * k := by exact_mod_cast (mem_Ico.mp hn).2.le
          dsimp only [a]
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' 2)
            (sq_nonneg _)
        _ ≤ (2 * (k : ℝ))^2 * (C * (k : ℝ)^(-1 + δ)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum k hk) (sq_nonneg _)
        _ = _ := by rw [← shift_two hk δ]; ring
    refine ⟨8 * C, by positivity, ?_⟩
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN
      let m := N / 2
      let k := m + 1
      have hmN : m < N := by unfold m; omega
      have hkN : k ≤ N := hmN
      have hsub : Icc 1 m ⊆ Icc 1 N := by
        intro n hn
        simp only [mem_Icc] at hn ⊢
        omega
      have hpart : Icc 1 N \ Icc 1 m ⊆ Ico k (2*k) := by
        intro n hn
        simp only [mem_sdiff, mem_Icc, mem_Ico] at hn ⊢
        unfold k
        unfold m at hn ⊢
        omega
      have hu : (∑ n ∈ Icc 1 N \ Icc 1 m, a n) ≤ 4 * C * (N : ℝ)^(1 + δ) := by
        refine (sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => sq_nonneg _)).trans ?_
        refine (hblock k (by unfold k; omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hkN) (by positivity)) (by positivity)
      have hl : (∑ n ∈ Icc 1 m, a n) ≤ 4 * C * (N : ℝ)^(1 + δ) := by
        by_cases hm : 1 ≤ m
        · refine (ih m hmN hm).trans ?_
          have hm' : (0 : ℝ) < m := by exact_mod_cast hm
          have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          rw [Real.rpow_add hm', Real.rpow_one, Real.rpow_add hN', Real.rpow_one]
          have h2 : 2 * (m : ℝ) ≤ N := by
            exact_mod_cast (show 2 * m ≤ N by unfold m; omega)
          have hp : (m : ℝ)^δ ≤ (N : ℝ)^δ :=
            Real.rpow_le_rpow hm'.le (by exact_mod_cast hmN.le) hδ.le
          have hc := mul_le_mul h2 hp (by positivity) hN'.le
          linarith only [mul_le_mul_of_nonneg_left hc hC]
        · rw [Icc_eq_empty_of_lt (lt_of_not_ge hm), sum_empty]
          positivity
      change (∑ n ∈ Icc 1 N, a n) ≤ _
      rw [← sum_sdiff hsub]
      linarith only [hu, hl]
  · intro h δ hδ
    obtain ⟨C, hC, hsum⟩ := h δ hδ
    refine ⟨C * (2 : ℝ)^(1 + δ), by positivity, fun N hN => ?_⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hsub : Ico N (2*N) ⊆ Icc 1 (2*N) := by
      intro n hn
      simp only [mem_Ico, mem_Icc] at hn ⊢
      omega
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (N : ℝ)^2)).mp
    calc
      _ ≤ ∑ n ∈ Ico N (2*N), a n := by
        rw [mul_sum]
        refine sum_le_sum (fun n hn => ?_)
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
        dsimp only [a]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN'.le hn' 2) (sq_nonneg _)
      _ ≤ ∑ n ∈ Icc 1 (2*N), a n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ C * ((↑(2 * N) : ℝ)^(1 + δ)) := hsum (2*N) (by omega)
      _ = _ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hN'.le,
          ← shift_two hN δ]
        ring

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Averaging the Mellin integral -/

namespace F1.ThetaLinkModel.FixedFive.Multi

noncomputable section

open MeasureTheory Set Function

/-- The normalized primitive on the original shell variable. -/
def smooth (H : ℝ → ℝ) (x : ℝ) := (∫ t in Set.Ioc (1:ℝ) x, H t) / x

private def smoothKernel (H : ℝ → ℝ) (w : ℂ) (u t : ℝ) : ℂ :=
  (Ici u).indicator (fun x => (H u : ℂ) * (x : ℂ) ^ (-(w + 1) - 1)) t

private theorem smoothKernel_bound {H : ℝ → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x)
    {w : ℂ} (hw : 1 < w.re) {u : ℝ} (hu : 1 < u) :
    ‖∫ t in Ioi (1:ℝ), ‖smoothKernel H w u t‖‖ ≤ C * u ^ (-w.re) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hw' : -(w + 1).re - 1 < -1 := by simp; linarith
  have heq :
      (∫ t in Ioi (1:ℝ), ‖smoothKernel H w u t‖) =
      |H u| * ∫ t in Ioi u, t ^ (-(w + 1).re - 1) := by
    simp only [smoothKernel, norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hu),
      integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (hu0.trans ht)]
    simp
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), heq,
    integral_Ioi_rpow_of_lt hw' hu0, sub_add_cancel, Complex.add_re, Complex.one_re,
    neg_div_neg_eq, show -(w.re + 1) = -w.re - 1 by ring, Real.rpow_sub_one hu0.ne']
  have hp : 0 ≤ u ^ (-w.re) := by positivity
  calc
    _ ≤ C * u * ((u ^ (-w.re) / u) / (w.re+1)) :=
      mul_le_mul_of_nonneg_right (hb u hu) (by positivity)
    _ ≤ C * u * (u ^ (-w.re) / u) :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith)) (by positivity)
    _ = _ := by field_simp

private theorem smoothKernel_integrable {H : ℝ → ℝ} (hm : Measurable H)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x)
    {w : ℂ} (hw : 1 < w.re) :
    Integrable (uncurry (smoothKernel H w))
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hmeas : Measurable (uncurry (smoothKernel H w)) := by
    change Measurable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator
      (fun p => (H p.1 : ℂ) * (p.2 : ℂ) ^ (-(w + 1) - 1)))
    exact ((Complex.continuous_ofReal.measurable.comp (hm.comp measurable_fst)).mul
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const _)).indicator
        (measurableSet_le measurable_fst measurable_snd)
  have hsm : AEStronglyMeasurable (uncurry (smoothKernel H w)) (μ.prod μ) :=
    hmeas.aestronglyMeasurable
  apply (integrable_prod_iff hsm).mpr
  constructor
  · refine Filter.Eventually.of_forall fun u => ?_
    have hpow := integrableOn_Ioi_cpow_of_lt
      (show (-(w + 1) - 1).re < -1 by simp; linarith) zero_lt_one
    exact (hpow.const_mul (H u : ℂ)).indicator measurableSet_Ici
  · have hdom : IntegrableOn (fun u : ℝ => C * u ^ (-w.re)) (Ioi (1:ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (show -w.re < -1 by linarith) zero_lt_one).const_mul C
    exact hdom.mono' hsm.norm.integral_prod_right'
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => smoothKernel_bound hc hb hw hu)

/-- First integrate over the prefix, recovering the normalized primitive. -/
private theorem smoothKernel_prefix (H : ℝ → ℝ) (w : ℂ) {t : ℝ} (ht : 1 < t) :
    ∫ u in Ioi (1:ℝ), smoothKernel H w u t =
      (smooth H t : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  have hkernel : (fun u => smoothKernel H w u t) =
      (Iic t).indicator (fun u => (H u : ℂ) * (t : ℂ) ^ (-(w+1)-1)) := by
    ext u
    simp only [smoothKernel, indicator, mem_Ici, mem_Iic]
  rw [hkernel, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_mul_const,
    integral_complex_ofReal, smooth, Complex.ofReal_div,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'),
    Complex.cpow_one]
  ring

/-- First integrate over the tail, which supplies the smoothing multiplier. -/
private theorem smoothKernel_tail {H : ℝ → ℝ} {w : ℂ} (hw : 1 < w.re)
    {u : ℝ} (hu : 1 < u) :
    ∫ t in Ioi (1:ℝ), smoothKernel H w u t =
      (H u : ℂ) * (u : ℂ) ^ (-(w + 1)) / (w + 1) := by
  unfold smoothKernel
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hu),
    integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_Ioi_cpow_of_lt (show (-(w + 1) - 1).re < -1 by simp; linarith)
      (zero_lt_one.trans hu), sub_add_cancel, neg_div_neg_eq, mul_div_assoc]

theorem smooth_integrable {H : ℝ → ℝ} (hm : Measurable H) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x) {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn (fun t : ℝ => (smooth H t : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
  (smoothKernel_integrable hm hc hb hw).integral_prod_right.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => smoothKernel_prefix H w ht)

/-- Averaging once introduces division by w + 1 in the Mellin variable. -/
theorem smooth_mellin {H : ℝ → ℝ} (hm : Measurable H) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x) {w : ℂ} (hw : 1 < w.re) :
    (∫ t in Set.Ioi (1 : ℝ), (smooth H t : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      (∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-(w + 1))) / (w+1) := by
  calc
    _ = ∫ t in Ioi (1:ℝ), ∫ u in Ioi (1:ℝ), smoothKernel H w u t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht => (smoothKernel_prefix H w ht).symm
    _ = ∫ u in Ioi (1:ℝ), ∫ t in Ioi (1:ℝ), smoothKernel H w u t :=
      (integral_integral_swap (smoothKernel_integrable hm hc hb hw)).symm
    _ = _ := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hu => smoothKernel_tail hw hu

end

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open MeasureTheory
noncomputable section

/-- Linear growth on the right of one gives integrability over every finite prefix. -/
theorem local_integrable {H : ℝ → ℝ} (hm : Measurable H) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x) (x : ℝ) : IntegrableOn H (Set.Ioc (1:ℝ) x) := by
  have hdom : IntegrableOn (fun _ => C*x) (Set.Ioc (1:ℝ) x) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  refine hdom.mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact (hb t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hc)

/-- Use the indicator of the triangle 1 < t ≤ x. The varying upper endpoint
is measurable even without invoking the linear growth estimate. -/
theorem smooth_measurable {H : ℝ → ℝ} (hm : Measurable H) {C : ℝ} (_hc : 0 ≤ C)
    (_hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x) : Measurable (smooth H) := by
  let S : Set (ℝ × ℝ) := {p | 1 < p.2 ∧ p.2 ≤ p.1}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have hf := ((hm.comp measurable_snd).indicator hs).stronglyMeasurable
  have hnum : Measurable (fun x : ℝ => ∫ t in Set.Ioc (1:ℝ) x, H t) := by
    have heq (x : ℝ) : (∫ t in Set.Ioc (1:ℝ) x, H t) =
        ∫ t, S.indicator (H ∘ Prod.snd) (x,t) := by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    simp_rw [heq]
    exact hf.integral_prod_right'.measurable
  exact hnum.div measurable_id

/-- A constant lower bound is preserved by the normalized prefix integral. -/
theorem smooth_lower {H : ℝ → ℝ} (hm : Measurable H) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x : ℝ, 1 < x → |H x| ≤ C*x) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ x : ℝ, 1 < x → -B ≤ H x) {x : ℝ} (hx : 1 < x) : -B ≤ smooth H x := by
  have hcst : IntegrableOn (fun _ => -B) (Set.Ioc (1:ℝ) x) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hlo := setIntegral_mono_on hcst (local_integrable hm hc hb x)
    measurableSet_Ioc (fun t ht => hl t ht.1)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hx.le, smul_eq_mul] at hlo
  apply (le_div_iff₀ (zero_lt_one.trans hx)).mpr
  linarith only [hlo, hB]

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Passage from square shells to an averaged bound -/

namespace F1.ThetaLinkModel.FixedFive.Multi

open MeasureTheory

private theorem split_prefix_integral {H : ℝ → ℝ}
    (hint : ∀ x : ℝ, IntegrableOn H (Set.Ioc (1:ℝ) x))
    {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    (∫ t in Set.Ioc (1:ℝ) y, H t) =
      (∫ t in Set.Ioc (1:ℝ) x, H t) + ∫ t in Set.Ioc x y, H t := by
  have htail := (hint y).mono_set (Set.Ioc_subset_Ioc_left hx)
  have hdisj : Disjoint (Set.Ioc (1:ℝ) x) (Set.Ioc x y) :=
    Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [← setIntegral_union hdisj measurableSet_Ioc (hint x) htail,
    Set.Ioc_union_Ioc_eq_Ioc hx hy]

/-- Integrate the pointwise upper bounds on successive square intervals.
The interval from n² to (n+1)² contributes its exact length 2n+1. -/
theorem integral_blocks {H : ℝ → ℝ} {b : ℕ → ℝ}
    (hint : ∀ x : ℝ, IntegrableOn H (Set.Ioc (1:ℝ) x))
    (hp : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (n : ℝ)^2 ≤ x → x < ((n:ℝ)+1)^2 → H x ≤ b n)
    (N : ℕ) :
    (∫ x in Set.Ioc (1 : ℝ) (((N:ℝ)+1)^2), H x) ≤
      ∑ n ∈ Finset.Icc 1 N, (2*(n:ℝ)+1)*b n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hx : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ)^2 := by nlinarith
    have hy : ((N+1 : ℕ) : ℝ)^2 ≤ (((N+1 : ℕ) : ℝ)+1)^2 := by nlinarith
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), split_prefix_integral hint hx hy]
    apply add_le_add
    · simpa only [Nat.cast_add, Nat.cast_one] using ih
    · rw [integral_Ioc_eq_integral_Ioo]
      have htail := (hint ((((N+1 : ℕ) : ℝ)+1)^2)).mono_set ((Set.Ioo_subset_Ioc_self).trans
        (Set.Ioc_subset_Ioc_left hx))
      refine le_trans (setIntegral_mono_on htail (integrableOn_const (C := b (N+1)) (by simp [Real.volume_Ioo]))
        measurableSet_Ioo (fun t ht => hp (N+1) (Nat.succ_pos _) t ht.1.le ht.2)) ?_
      rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hy), smul_eq_mul]
      exact le_of_eq (by ring)

/-- Extend a prefix to the next square using only a lower bound on H.
This preserves the signed sum and charges the short final interval. -/
theorem extend_integral {H : ℝ → ℝ}
    (hint : ∀ x : ℝ, IntegrableOn H (Set.Ioc (1:ℝ) x))
    {B : ℝ} (hl : ∀ x : ℝ, 1 < x → -B ≤ H x)
    {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    (∫ t in Set.Ioc (1:ℝ) x, H t) ≤ (∫ t in Set.Ioc (1:ℝ) y, H t) + (y-x)*B := by
  have htail := (hint y).mono_set (Set.Ioc_subset_Ioc_left hx)
  have h := setIntegral_mono_on (integrableOn_const (C := -B) (by simp [Real.volume_Ioc])) htail measurableSet_Ioc
    (fun t ht => hl t (hx.trans_lt ht.1))
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hy), smul_eq_mul] at h
  rw [split_prefix_integral hint hx hy]
  linarith only [h]

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

private lemma harmonic_diff {a b : ℕ} (hab : a ≤ b) :
    harmonicGaussianPsi b - harmonicGaussianPsi a =
      ∑ j ∈ Ioc a b, harmonicGaussianVonMangoldt j := by
  have hsub : Icc 1 a ⊆ Icc 1 b := fun j hj =>
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hab⟩
  have hs : Icc 1 b \ Icc 1 a = Ioc a b := by
    ext j
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  unfold harmonicGaussianPsi
  rw [← sum_sdiff hsub, hs, add_sub_cancel_right]

private noncomputable def residual (j : ℕ) : ℝ :=
  gaussianVonMangoldt j - if Nat.Prime j ∧ j % 4 = 1 then 2 * Real.log (j : ℝ) else 0

private lemma residual_nonneg (j : ℕ) : 0 ≤ residual j := by
  unfold residual
  split
  · next h => rw [gaussianVonMangoldt_prime_dichotomy.1 j h.1 h.2, sub_self]
  · rw [sub_zero]
    exact (gaussianVonMangoldt_nonneg_and_le j).1

private lemma harmonic_discrete {N : ℕ} (hN : 1 ≤ N) :
    harmonicGaussianPsi (5 * N) - harmonicGaussianPsi N ≤ 2 * mass N +
      (Real.log 2 + 4 * Real.sqrt (5 * (N : ℝ)) * Real.log (5 * (N : ℝ)) ^ 2 +
        8 * Real.log (20 * (N : ℝ))) / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  let L := Real.log (20 * (N : ℝ))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hres : ∑ j ∈ Ioc N (5 * N), residual j ≤
      Real.log 2 + 4 * Real.sqrt (5 * (N : ℝ)) * Real.log (5 * (N : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Icc 1 (5 * N), residual j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => residual_nonneg j
        intro j hj
        exact mem_Icc.mpr ⟨hN.trans (mem_Ioc.mp hj).1.le, (mem_Ioc.mp hj).2⟩
      _ = gaussianChebyshevPsi (5 * N) - splitPrimeTheta (5 * N) := by
        unfold residual gaussianChebyshevPsi splitPrimeTheta
        rw [sum_sub_distrib, sum_filter]
      _ ≤ _ := by
        have hm := (gaussianChebyshevPsi_sub_splitPrimeTheta_bounds
          (show 1 ≤ 5 * N by omega)).2
        push_cast at hm
        exact hm
  rw [harmonic_diff (by omega)]
  calc
    _ ≤ ∑ j ∈ Ioc N (5 * N), ((if Nat.Prime j ∧ j % 4 = 1 then 2 * weight j else 0)
        + residual j / N + 2 * L / (N : ℝ) ^ 2) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj, hj'⟩ := mem_Ioc.mp hj
      have hj0 : j ≠ 0 := by omega
      have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj.le
      have hjp : (0 : ℝ) < j := hN0.trans_le hNj
      unfold harmonicGaussianVonMangoldt residual
      rw [if_neg hj0]
      split
      · next h =>
        rw [gaussianVonMangoldt_prime_dichotomy.1 j h.1 h.2, sub_self, zero_div, add_zero,
          ← sub_le_iff_le_add']
        have heq : 2 * Real.log (j : ℝ) / (j : ℝ) - 2 * weight j =
            2 * Real.log (j : ℝ) / (j : ℝ) ^ 2 := by
          unfold weight dworkSecondGhostSlope
          field_simp
          ring
        rw [heq]
        have hlog : Real.log (j : ℝ) ≤ L :=
          Real.log_le_log hjp (by exact_mod_cast (show j ≤ 20 * N by omega))
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by gcongr)
      · rw [sub_zero, zero_add]
        exact (div_le_div_of_nonneg_left (gaussianVonMangoldt_nonneg_and_le j).1 hN0 hNj).trans
          (le_add_of_nonneg_right (by positivity))
    _ = 2 * mass N + (∑ j ∈ Ioc N (5 * N), residual j) / (N : ℝ) +
        4 * (N : ℝ) * (2 * L / (N : ℝ) ^ 2) := by
      have hc : (Ioc N (5 * N)).card = 4 * N := by rw [Nat.card_Ioc]; omega
      unfold mass shell
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← mul_sum, ← sum_div,
        sum_const, nsmul_eq_mul, hc]
      push_cast
      rfl
    _ ≤ _ := by
      refine (add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right hres hN0.le) _) _).trans_eq ?_
      dsimp [L]
      field_simp
      ring

private lemma harmonic_cell {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ)^2 ≤ x)
    (hx' : x < ((n : ℝ)+1)^2) :
    harmonicGaussianPsi ⌊(5 : ℝ)*x⌋₊ - harmonicGaussianPsi ⌊x⌋₊ ≤
      harmonicGaussianPsi (5 * n^2) - harmonicGaussianPsi (n^2) +
        30 * Real.log (20 * (n : ℝ)^2) / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha : n^2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hb : 5 * n^2 ≤ ⌊(5 : ℝ)*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hc : ⌊(5 : ℝ)*x⌋₊ ≤ 5 * n^2 + 15 * n := by
    have h := Nat.floor_le (show 0 ≤ 5*x by nlinarith)
    have h' : (⌊(5 : ℝ)*x⌋₊ : ℝ) ≤ 5 * (n : ℝ)^2 + 15 * (n : ℝ) := by nlinarith
    exact_mod_cast h'
  have hlower : harmonicGaussianPsi (n^2) ≤ harmonicGaussianPsi ⌊x⌋₊ := by
    rw [← sub_nonneg, harmonic_diff ha]
    refine sum_nonneg fun j _ => ?_
    unfold harmonicGaussianVonMangoldt
    split
    · exact le_rfl
    · exact div_nonneg (gaussianVonMangoldt_nonneg_and_le j).1 (by positivity)
  let L := Real.log (20 * (n : ℝ)^2)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hupper : harmonicGaussianPsi ⌊(5 : ℝ)*x⌋₊ - harmonicGaussianPsi (5 * n^2) ≤
      30 * L / n := by
    rw [harmonic_diff hb]
    calc
      _ ≤ ∑ _j ∈ Ioc (5 * n^2) ⌊(5 : ℝ)*x⌋₊, 2 * L / (n : ℝ)^2 := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj, hj'⟩ := mem_Ioc.mp hj
        have hj0 : j ≠ 0 := by omega
        have hnj : (n : ℝ)^2 ≤ j := by exact_mod_cast (show n^2 ≤ j by omega)
        have hjp : (0 : ℝ) < j := by positivity
        have hlog : Real.log (j : ℝ) ≤ L :=
          Real.log_le_log hjp (by exact_mod_cast (show j ≤ 20 * n^2 by nlinarith))
        unfold harmonicGaussianVonMangoldt
        rw [if_neg hj0]
        exact div_le_div₀ (by positivity) ((gaussianVonMangoldt_nonneg_and_le j).2.trans
          (mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hlog)
            zero_le_two)) (by positivity) hnj
      _ ≤ 15 * (n : ℝ) * (2 * L / (n : ℝ)^2) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show ⌊(5 : ℝ)*x⌋₊ - 5 * n^2 ≤ 15 * n by omega)) (by positivity)
      _ = _ := by field_simp; ring
  dsimp [L] at hupper
  linarith

/-- On a complete square cell, harmonic shell excess is controlled by the split-prime
Dwork excess at the left endpoint with a uniform, explicit interpolation cost. -/
theorem harmonic_to_square_log {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (n : ℝ)^2 ≤ x) (hx' : x < ((n : ℝ)+1)^2) :
    harmonicGaussianPsi ⌊(5 : ℝ)*x⌋₊ - harmonicGaussianPsi ⌊x⌋₊ - Real.log 5 ≤
      2 * excess n + (20 + 31 * Real.log (20 * (n : ℝ)^2)^2) / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hdisc := harmonic_discrete (N := n^2) (by nlinarith)
  push_cast at hdisc
  have hcell := harmonic_cell hn hx hx'
  let L := Real.log (20 * (n : ℝ)^2)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hsqrt : Real.sqrt (5 * (n : ℝ)^2) ≤ 3 * (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlog : Real.log (5 * (n : ℝ)^2) ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog0 : 0 ≤ Real.log (5 * (n : ℝ)^2) := Real.log_nonneg (by nlinarith)
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hcost :
      (Real.log 2 + 4 * Real.sqrt (5 * (n : ℝ)^2) * Real.log (5 * (n : ℝ)^2)^2 + 8 * L) /
          (n : ℝ)^2 + 30 * L / n ≤ (20 + 31 * L^2) / n := by
    calc
      _ ≤ (1 + 4 * (3 * (n : ℝ)) * L^2 + 8 * L) / (n : ℝ)^2 + 30 * L / n := by gcongr
      _ ≤ (1 + 12 * L^2 + 38 * L) / n := by
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L - 1)]) hn0.le
  dsimp [L] at hcost
  unfold excess
  linarith only [hcell, hdisc, hcost]

/-- A convenient power majorant for the uniform logarithmic interpolation cost. -/
theorem harmonic_to_square {σ : ℝ} (hs : 1/2 < σ) (hs1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (n : ℝ)^2 ≤ x → x < ((n : ℝ)+1)^2 →
      harmonicGaussianPsi ⌊(5 : ℝ)*x⌋₊ - harmonicGaussianPsi ⌊x⌋₊ - Real.log 5 ≤
        2 * excess n + C * ((n : ℝ)^2) ^ (σ-1) := by
  let δ := (σ - 1/2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  refine ⟨20 + 31 * (20 / δ)^2, by positivity, ?_⟩
  intro n hn x hx hx'
  refine (harmonic_to_square_log hn hx hx').trans (add_le_add_right ?_ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN1 : 1 ≤ (n : ℝ)^2 := by nlinarith
  have hN0 : 0 < (n : ℝ)^2 := by positivity
  have hlog : Real.log (20 * (n : ℝ)^2) ≤ (20 / δ) * ((n : ℝ)^2)^δ := by
    calc
      _ ≤ (20 * (n : ℝ)^2)^δ / δ := Real.log_le_rpow_div (by positivity) hδ
      _ = (20 : ℝ)^δ * ((n : ℝ)^2)^δ / δ := by rw [Real.mul_rpow (by norm_num) hN0.le]
      _ ≤ 20 * ((n : ℝ)^2)^δ / δ := by
        have h20 : (20 : ℝ)^δ ≤ 20 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20) hδ1).trans_eq
            (Real.rpow_one 20)
        gcongr
      _ = _ := by ring
  have hlog0 : 0 ≤ Real.log (20 * (n : ℝ)^2) := Real.log_nonneg (by linarith)
  have hunit : 1 ≤ ((n : ℝ)^2)^δ := Real.one_le_rpow hN1 hδ.le
  have heq : ((n : ℝ)^2) ^ (σ-1) * (n : ℝ) = (((n : ℝ)^2)^δ)^2 := by
    have hsqrt : ((n : ℝ)^2) ^ (1/2 : ℝ) = n := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hn0.le]
    calc
      _ = ((n : ℝ)^2) ^ (σ-1) * ((n : ℝ)^2) ^ (1/2 : ℝ) := by rw [hsqrt]
      _ = _ := by
        rw [← Real.rpow_add hN0, sq (((n : ℝ)^2)^δ), ← Real.rpow_add hN0]
        congr 1
        dsimp [δ]
        ring
  rw [div_le_iff₀ hn0, mul_assoc, heq]
  calc
    _ ≤ 20 * (((n : ℝ)^2)^δ)^2 + 31 * ((20 / δ) * ((n : ℝ)^2)^δ)^2 := by
      refine add_le_add (by nlinarith) ?_
      gcongr
    _ = _ := by ring

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open MeasureTheory
noncomputable section

/-- The loss incurred by interpolating on the entire set of square intervals.
After multiplying by the length of an interval, the new exponent is nonnegative. -/
private theorem square_error_sum {σ : ℝ} (hs : 1/2 < σ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (2*(n:ℝ)+1)*((n:ℝ)^2)^(σ-1)) ≤
      3 * (N:ℝ)^(1+(2*σ-1)) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  refine le_trans (Finset.sum_le_card_nsmul _ _ (3*(N:ℝ)^(2*σ-1)) ?_) ?_
  · intro n hn
    obtain ⟨hnl, hnr⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hnl
    have hn0 := zero_lt_one.trans_le hn1
    calc
      _ ≤ (3*(n:ℝ))*((n:ℝ)^2)^(σ-1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hn1]) (by positivity)
      _ = 3 * (n:ℝ)^(2*σ-1) := by
        rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_mul hn0.le,
          show 2*σ-1 = 1+2*(σ-1) by ring, Real.rpow_add hn0, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn0.le (by exact_mod_cast hnr) (by linarith only [hs])) (by norm_num)
  · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Real.rpow_add hpos, Real.rpow_one]
    exact le_of_eq (by ring)

/-- A one-sided estimate of the signed weighted sums suffices to bound the normalized
integrals at all real scales. Completing the last interval uses only the lower bound. -/
theorem averaged_bound {σ : ℝ} (hs : 1/2 < σ) (_hs1 : σ < 1)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (2*(n:ℝ)+1)*excess n) ≤ C*(N:ℝ)^(1+(2*σ-1)))
    {H : ℝ → ℝ} (hi : ∀ x : ℝ, IntegrableOn H (Set.Ioc (1:ℝ) x))
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x : ℝ, 1 < x → -L ≤ H x)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (n:ℝ)^2 ≤ x →
      x < ((n:ℝ)+1)^2 → H x ≤ 2*excess n + C*((n:ℝ)^2)^(σ-1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 < x → smooth H x ≤ B*x^(σ-1) := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨C, hC, hp⟩ := hp
  refine ⟨2*A+3*C+3*L, by positivity, ?_⟩
  intro x hx
  let N := ⌊Real.sqrt x⌋₊
  have hx0 := zero_lt_one.trans hx
  have hN : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hx.le)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hleft : (N:ℝ)^2 ≤ x := (Real.le_sqrt (by positivity) hx0.le).mp
    (Nat.floor_le (Real.sqrt_nonneg x))
  have hright : x ≤ ((N:ℝ)+1)^2 := by
    calc
      x = (Real.sqrt x)^2 := (Real.sq_sqrt hx0.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg x) (Nat.lt_floor_add_one _).le 2
  have hpow : (N:ℝ)^(1+(2*σ-1)) ≤ x^σ := by
    rw [show 1+(2*σ-1) = 2*σ by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) hleft (by linarith only [hs])
  have hlen : ((N:ℝ)+1)^2-x ≤ 3*x^σ := by
    have hn : (N:ℝ) ≤ (N:ℝ)^(1+(2*σ-1)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
        (show (1:ℝ) ≤ 1+(2*σ-1) by linarith only [hs])
    linarith only [hleft, hN1, hn.trans hpow]
  have hfull : (∫ t in Set.Ioc (1:ℝ) (((N:ℝ)+1)^2), H t) ≤ (2*A+3*C)*x^σ := by
    calc
      _ ≤ _ := integral_blocks (b := fun n => 2*excess n + C*((n:ℝ)^2)^(σ-1)) hi hp N
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, (2*(n:ℝ)+1)*excess n) +
          C * (∑ n ∈ Finset.Icc 1 N, (2*(n:ℝ)+1)*((n:ℝ)^2)^(σ-1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ 2 * (A*(N:ℝ)^(1+(2*σ-1))) + C * (3*(N:ℝ)^(1+(2*σ-1))) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha N hN) (by norm_num))
          (mul_le_mul_of_nonneg_left (square_error_sum hs hN) hC)
      _ = (2*A+3*C)*(N:ℝ)^(1+(2*σ-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [smooth, Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hx0.le
  refine (extend_integral hi hl hx.le hright).trans ?_
  linarith only [hfull, mul_le_mul_of_nonneg_right hlen hL]

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Zero detection -/

namespace F1.ThetaLinkModel.FixedFive.Multi
noncomputable section
open Complex Filter Topology MeasureTheory Set Finset Matrix

/-!
### A one-sided Landau argument for the averaged error

The local analytic lemmas and the zero-order argument below adapt the private
parts of FrobeniusShellArakelov_candidate. The new transform of the centered
shell is Ψ_q(w)/(w+1). Multiplication by w+1 restores the original identity
before taking the order at the zero. No estimate on a sum over zeros is used.
-/

private lemma isOpen_re_gt_local (r : ℝ) : IsOpen {s : ℂ | r < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_re_gt_local (r : ℝ) : IsPreconnected {s : ℂ | r < s.re} := by
  have hconv : Convex ℝ {s : ℂ | r < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc r = (a + b) * r := by rw [hab, one_mul]
      _ = a * r + b * r := by ring
      _ < a * x.re + b * y.re := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hy
          · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  exact hconv.isPreconnected

private lemma aestronglyMeasurable_ofReal_cpow_on (s : Set ℝ) (hs : MeasurableSet s)
    (hpos : ∀ t ∈ s, 0 < t) (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c) (volume.restrict s) := by
  have hm : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * c)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul measurable_const)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  have ht0 : 0 < t := hpos t ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht0.le]

private lemma harmonicGaussianVonMangoldt_bounds (n : ℕ) :
    0 ≤ harmonicGaussianVonMangoldt n ∧ harmonicGaussianVonMangoldt n ≤ 2 := by
  unfold harmonicGaussianVonMangoldt
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rcases gaussianVonMangoldt_nonneg_and_le n with ⟨h0, hle⟩
    refine ⟨div_nonneg h0 hn_pos.le, ?_⟩
    rw [div_le_iff₀ hn_pos]
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hlog : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    linarith

private lemma ofReal_mul_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℂ) :
    (((a * b : ℝ) : ℂ)) ^ c = (a : ℂ) ^ c * (b : ℂ) ^ c := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hab_ne : (((a * b : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero hab_ne, Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log (mul_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne']
  push_cast; ring

/-- Parametric entireness of the finite-interval step integral
`w ↦ ∫_{u ∈ (1, q]} S_hm(⌊u⌋) u^(-(w + 1)) du` on all of `ℂ` (`q ≥ 2`). -/
private lemma differentiable_harmonicFiniteRemainder {q : ℕ} (hq : 2 ≤ q) :
    Differentiable ℂ (fun w : ℂ =>
      ∫ u in Set.Ioc (1 : ℝ) (q : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))) := by
  intro w₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) (q : ℝ))
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq)
  let S : ℝ → ℂ := fun u => (harmonicGaussianPsi ⌊u⌋₊ : ℂ)
  let F : ℂ → ℝ → ℂ := fun w u => S u * (u : ℂ) ^ (-(w + 1))
  let F' : ℂ → ℝ → ℂ := fun w u =>
    S u * (((u : ℂ) ^ (-(w + 1)) * (Real.log u : ℂ)) * (-1 : ℂ))
  let M_exp : ℝ := |w₀.re| + 3
  let B_const : ℝ := (2 * (q : ℝ)) * ((q : ℝ) ^ M_exp * Real.log (q : ℝ))
  let B : ℝ → ℝ := fun _ => B_const
  have hae : ∀ᵐ u ∂μ, u ∈ Set.Ioc (1 : ℝ) (q : ℝ) := ae_restrict_mem measurableSet_Ioc
  have hS_meas : Measurable S :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable harmonicGaussianPsi).comp measurable_id.nat_floor)
  have hS_bound : ∀ u ∈ Set.Ioc (1 : ℝ) (q : ℝ), ‖S u‖ ≤ 2 * (q : ℝ) := by
    intro u hu
    have hu0 : 0 ≤ u := (zero_lt_one.trans hu.1).le
    have hnn : 0 ≤ harmonicGaussianPsi ⌊u⌋₊ :=
      Finset.sum_nonneg fun k _ => (harmonicGaussianVonMangoldt_bounds k).1
    have hle : harmonicGaussianPsi ⌊u⌋₊ ≤ 2 * (⌊u⌋₊ : ℝ) := by
      calc harmonicGaussianPsi ⌊u⌋₊
          ≤ ∑ _k ∈ Finset.Icc 1 ⌊u⌋₊, (2 : ℝ) :=
            Finset.sum_le_sum fun k _ => (harmonicGaussianVonMangoldt_bounds k).2
        _ = 2 * (⌊u⌋₊ : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    dsimp [S]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact hle.trans (mul_le_mul_of_nonneg_left ((Nat.floor_le hu0).trans hu.2) zero_le_two)
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) μ := fun w =>
    hS_meas.aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_on _ measurableSet_Ioc
        (fun _ hu => zero_lt_one.trans hu.1) (-(w + 1)))
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
    hS_meas.aestronglyMeasurable.mul
      (((aestronglyMeasurable_ofReal_cpow_on _ measurableSet_Ioc
          (fun _ hu => zero_lt_one.trans hu.1) (-(w₀ + 1))).mul
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
  have hF_int : Integrable (F w₀) μ := by
    have hdom : Integrable (fun _ : ℝ => (2 * (q : ℝ)) * (q : ℝ) ^ M_exp) μ :=
      integrableOn_const (by simp)
    refine hdom.mono' (hF_meas w₀) (hae.mono fun u hu => ?_)
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    dsimp [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (-(w₀ + 1)).re = -(w₀.re + 1) := by simp
    rw [hre]
    have hexp_le : -(w₀.re + 1) ≤ M_exp := by
      dsimp [M_exp]
      have := neg_abs_le w₀.re
      linarith
    have hu_pow : u ^ (-(w₀.re + 1)) ≤ (q : ℝ) ^ M_exp := by
      calc u ^ (-(w₀.re + 1))
          ≤ u ^ M_exp := Real.rpow_le_rpow_of_exponent_le hu.1.le hexp_le
        _ ≤ (q : ℝ) ^ M_exp :=
            Real.rpow_le_rpow hu0.le hu.2 (by dsimp [M_exp]; positivity)
    exact mul_le_mul (hS_bound u hu) hu_pow (Real.rpow_nonneg hu0.le _) (by positivity)
  have hB_int : Integrable B μ := integrableOn_const (by simp)
  have h_bound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball w₀ (1 : ℝ), ‖F' w u‖ ≤ B u := by
    refine hae.mono fun u hu w hw => ?_
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    have hw_dist : |w.re - w₀.re| < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (Complex.abs_re_le_norm (w - w₀)).trans_lt (by simpa [Complex.sub_re] using hw)
    have hexp_le : -(w.re + 1) ≤ M_exp := by
      dsimp [M_exp]
      have h1 := (abs_lt.mp hw_dist).1
      have h2 := neg_abs_le w₀.re
      linarith
    have hu_pow : u ^ (-(w.re + 1)) ≤ (q : ℝ) ^ M_exp := by
      calc u ^ (-(w.re + 1))
          ≤ u ^ M_exp := Real.rpow_le_rpow_of_exponent_le hu.1.le hexp_le
        _ ≤ (q : ℝ) ^ M_exp :=
            Real.rpow_le_rpow hu0.le hu.2 (by dsimp [M_exp]; positivity)
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu.1.le
    have hlog_le : Real.log u ≤ Real.log (q : ℝ) := Real.log_le_log hu0 hu.2
    have hF'_eq : F' w u = S u * (((u : ℂ) ^ (-(w + 1)) * (Real.log u : ℂ)) * (-1 : ℂ)) := rfl
    have hB_eq : B u = (2 * (q : ℝ)) * ((q : ℝ) ^ M_exp * Real.log (q : ℝ)) := rfl
    have hnorm_log : ‖(Real.log u : ℂ)‖ = Real.log u := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    rw [hF'_eq, hB_eq, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0, hnorm_log]
    have hre : (-(w + 1)).re = -(w.re + 1) := by simp
    rw [hre]
    exact mul_le_mul (hS_bound u hu)
      (mul_le_mul hu_pow hlog_le hlog_nn (by positivity))
      (by positivity) (by positivity)
  have h_diff : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball w₀ (1 : ℝ), HasDerivAt (F · u) (F' w u) w := by
    refine hae.mono fun u hu w _ => ?_
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hg1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1 : ℂ) w :=
      ((hasDerivAt_id w).add_const (1 : ℂ)).neg
    have hh1 : HasDerivAt (fun y : ℂ => (u : ℂ) ^ y)
        ((u : ℂ) ^ (-(w + 1)) * Complex.log (u : ℂ)) (-(w + 1)) :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hu_ne)).hasDerivAt
    rw [(Complex.ofReal_log hu0.le).symm] at hh1
    exact (hh1.comp w hg1).const_mul (S u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound hB_int h_diff).2.differentiableAt

/-- Shifted L-series identity `L(Λ_ℚ(i)(n) / n, w) = L(Λ_ℚ(i), 1 + w)`. -/
private lemma LSeries_harmonicGaussianVonMangoldt_eq (w : ℂ) :
    LSeries (fun n => (harmonicGaussianVonMangoldt n : ℂ)) w =
      LSeries (fun n => (gaussianVonMangoldt n : ℂ)) (1 + w) := by
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, if_neg hn, harmonicGaussianVonMangoldt]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    rw [div_div, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]

private lemma differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (differentiableOn_univ.mpr hf))

def harmonicError (q : ℕ) (x : ℝ) : ℝ :=
  harmonicGaussianPsi ⌊(q : ℝ) * x⌋₊ - harmonicGaussianPsi ⌊x⌋₊ - Real.log (q : ℝ)

theorem harmonic_data {q : ℕ} (hq : 2 ≤ q) :
    Measurable (harmonicError q) ∧
    (∀ x : ℝ, 1 < x → |harmonicError q x| ≤ (2*(q : ℝ)+Real.log (q : ℝ))*x) ∧
    ∀ x : ℝ, 1 < x → -Real.log (q : ℝ) ≤ harmonicError q x := by
  have hq_pos_nat : 0 < q := lt_of_lt_of_le zero_lt_two hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq)
  let D : ℝ → ℝ := fun t => harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ - harmonicGaussianPsi ⌊t⌋₊
  have hD_bounds : ∀ t : ℝ, 1 < t → 0 ≤ D t ∧ D t ≤ 2 * (q : ℝ) * t := by
    intro t ht
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
    have hle_t : t ≤ (q : ℝ) * t := by nlinarith
    have hfl_le : ⌊t⌋₊ ≤ ⌊(q : ℝ) * t⌋₊ := Nat.floor_mono hle_t
    have hsub_Icc : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊(q : ℝ) * t⌋₊ :=
      fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hfl_le⟩
    have h0 : 0 ≤ D t := by
      dsimp [D, harmonicGaussianPsi]
      rw [sub_nonneg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc
        fun k _ _ => (harmonicGaussianVonMangoldt_bounds k).1
    have hle_psi : D t ≤ harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ := by
      have hnn : 0 ≤ harmonicGaussianPsi ⌊t⌋₊ :=
        Finset.sum_nonneg fun k _ => (harmonicGaussianVonMangoldt_bounds k).1
      dsimp [D]; linarith
    have hpsi_le : harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ ≤ 2 * (q : ℝ) * t := by
      calc harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊
          ≤ ∑ _k ∈ Finset.Icc 1 ⌊(q : ℝ) * t⌋₊, (2 : ℝ) :=
            Finset.sum_le_sum fun k _ => (harmonicGaussianVonMangoldt_bounds k).2
        _ = 2 * (⌊(q : ℝ) * t⌋₊ : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ 2 * ((q : ℝ) * t) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two
        _ = 2 * (q : ℝ) * t := by ring
    exact ⟨h0, hle_psi.trans hpsi_le⟩
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
  constructor
  · have hD_meas : Measurable D :=
      (((measurable_of_countable harmonicGaussianPsi).comp
          (measurable_const.mul measurable_id).nat_floor).sub
        ((measurable_of_countable harmonicGaussianPsi).comp measurable_id.nat_floor))
    exact hD_meas.sub measurable_const
  constructor
  · intro x hx
    change |D x - Real.log (q : ℝ)| ≤ _
    obtain ⟨h1,h2⟩ := hD_bounds x hx
    rw [abs_le]
    constructor <;> nlinarith
  · intro x hx
    change _ ≤ D x - Real.log (q : ℝ)
    linarith [(hD_bounds x hx).1]

set_option maxHeartbeats 3000000 in
/-- The averaged centered harmonic shell still detects any zero strictly to
the right of σ₁. This only needs an upper bound on the average. -/
theorem smooth_incompatible
    {ρ₀ : ℂ} (hone : ρ₀.re < 1) (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0)
    {q : ℕ} (hq : 2 ≤ q) {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (B : ℝ) (hB : 0 ≤ B)
    (hD_upper : ∀ t : ℝ, 1 < t → smooth (harmonicError q) t ≤ B * t ^ (σ₁-1)) : False := by
  have hq_pos_nat : 0 < q := lt_of_lt_of_le zero_lt_two hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq)
  have hq_ne0_C : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hσ₁_lt1 : σ₁ < 1 := hσ₁_high.trans hone
  let u₀ : ℝ := σ₁ - 1
  have hu₀_neg : u₀ < 0 := by dsimp [u₀]; linarith
  have hu₀_gt_neg1 : -1 < u₀ := by dsimp [u₀]; linarith
  let D : ℝ → ℝ := fun t => harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ - harmonicGaussianPsi ⌊t⌋₊
  obtain ⟨hHm, hHb, hHl⟩ := harmonic_data hq
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
  have hHc : 0 ≤ 2*(q : ℝ) + Real.log (q : ℝ) := by positivity
  let g : ℝ → ℝ := fun t => B * t ^ u₀ - smooth (harmonicError q) t
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_id.pow_const u₀)).sub (smooth_measurable hHm hHc hHb)
  have hg_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hD_upper t ht)
  have hg_le : ∀ t : ℝ, 1 < t → g t ≤ (B + Real.log (q : ℝ)) * t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hpow_le1 : t ^ u₀ ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht.le hu₀_neg.le
    have hmin := smooth_lower hHm hHc hHb hlog_nn hHl ht
    have hmul := mul_le_mul_of_nonneg_left hpow_le1 hB
    dsimp [g]
    nlinarith
  let qPow : ℂ → ℂ := fun z => ((q : ℝ) : ℂ) ^ z
  let Q₁ : ℂ → ℂ := dslope qPow 0
  let Q₂ : ℂ → ℂ := dslope Q₁ 0
  let H₁ : ℂ → ℂ := fun w => entireGaussianDedekindZeta (1 + w)
  let E_rem : ℂ → ℂ := fun w =>
    ∫ u in Set.Ioc (1 : ℝ) (q : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))
  let Ψ_q : ℂ → ℂ := fun w => Q₂ w - Q₁ w * (deriv H₁ w / H₁ w) - qPow w * E_rem w
  let Φ : ℂ → ℂ := fun w => (B : ℂ) / (w - (u₀ : ℂ)) - Ψ_q w / (w+1)
  have hqPow_diff : Differentiable ℂ qPow := fun z =>
    ((Complex.hasStrictDerivAt_const_cpow (Or.inl hq_ne0_C)).hasDerivAt).differentiableAt
  have hQ₁_diff : Differentiable ℂ Q₁ := differentiable_dslope_entire hqPow_diff 0
  have hQ₂_diff : Differentiable ℂ Q₂ := differentiable_dslope_entire hQ₁_diff 0
  have hE_diff : Differentiable ℂ entireGaussianDedekindZeta :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul
      (DirichletCharacter.differentiable_LFunction (by
        intro h
        have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
        have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
          change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
        rw [h] at h3
        have hu : IsUnit (3 : ZMod 4) := by decide
        rw [MulChar.one_apply hu] at h3; norm_num at h3))
  have hH₁_diff : Differentiable ℂ H₁ := fun w =>
    (hE_diff.differentiableAt).comp w ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)
  have hErem_diff : Differentiable ℂ E_rem := differentiable_harmonicFiniteRemainder hq
  -- Verify `Q₁ 0 = log q`
  have hQ₁_zero : Q₁ 0 = (Real.log (q : ℝ) : ℂ) := by
    dsimp [Q₁]
    rw [dslope_same]
    have hd : HasDerivAt qPow (((q : ℝ) : ℂ) ^ (0 : ℂ) * Complex.log ((q : ℝ) : ℂ)) 0 :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hq_ne0_C)).hasDerivAt
    rw [Complex.cpow_zero, one_mul, ← Complex.ofReal_log hq_pos.le] at hd
    exact hd.deriv
  -- Verify `Φ w = ∫_{t > 1} g(t) t^(-(w + 1)) dt` for all `1 < w.re`
  have hΦ_eq_gt1 : ∀ w : ℂ, 1 < w.re →
      Φ w = ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
    intro w hw1
    have hw0 : 0 < w.re := zero_lt_one.trans hw1
    have hw_ne0 : w ≠ 0 := by intro h; rw [h] at hw0; norm_num at hw0
    have h1w_gt2 : 2 < (1 + w).re := by simp; linarith
    have h1w_gt1 : 1 < (1 + w).re := by linarith
    have h1w_ne1 : 1 + w ≠ 1 := by intro h; apply hw_ne0; linear_combination h
    -- Integrability of each piece on `Set.Ioi 1`
    have hS_meas : Measurable (fun u : ℝ => (harmonicGaussianPsi ⌊u⌋₊ : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_of_countable harmonicGaussianPsi).comp measurable_id.nat_floor)
    have hint_S1 : IntegrableOn
        (fun u : ℝ => (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) * u ^ (-w.re)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -w.re < -1) zero_lt_one).const_mul 2
      have hm := hS_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_on _ measurableSet_Ioi
          (fun _ hu => zero_lt_one.trans hu) (-(w + 1)))
      refine hdom.mono' hm ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hnn : 0 ≤ harmonicGaussianPsi ⌊u⌋₊ :=
        Finset.sum_nonneg fun k _ => (harmonicGaussianVonMangoldt_bounds k).1
      have hle : harmonicGaussianPsi ⌊u⌋₊ ≤ 2 * u := by
        calc harmonicGaussianPsi ⌊u⌋₊
            ≤ ∑ _k ∈ Finset.Icc 1 ⌊u⌋₊, (2 : ℝ) :=
              Finset.sum_le_sum fun k _ => (harmonicGaussianVonMangoldt_bounds k).2
          _ = 2 * (⌊u⌋₊ : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ 2 * u := mul_le_mul_of_nonneg_left (Nat.floor_le hu0.le) zero_le_two
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (-(w + 1)).re = -(w.re + 1) := by simp
      rw [hre]
      calc harmonicGaussianPsi ⌊u⌋₊ * u ^ (-(w.re + 1))
          ≤ (2 * u) * u ^ (-(w.re + 1)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu0.le _)
        _ = 2 * (u ^ (1 : ℝ) * u ^ (-(w.re + 1))) := by rw [Real.rpow_one]; ring
        _ = 2 * u ^ (-w.re) := by congr 1; rw [← Real.rpow_add hu0]; congr 1; ring
    have hint_Sq : IntegrableOn
        (fun t : ℝ => (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (Set.Ioi (1 : ℝ)) := by
      have hcomp_int : IntegrableOn
          (fun t : ℝ => (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) *
            (((q : ℝ) * t : ℝ) : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) := by
        rw [integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ => (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))) 1 hq_pos, mul_one]
        exact hint_S1.mono_set (Set.Ioi_subset_Ioi hq_gt1.le)
      have hmul := hcomp_int.const_mul (((q : ℝ) : ℂ) ^ (w + 1))
      refine IntegrableOn.congr_fun hmul (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [ofReal_mul_cpow hq_pos ht0 (-(w + 1))]
      have hq_cancel : ((q : ℝ) : ℂ) ^ (w + 1) * ((q : ℝ) : ℂ) ^ (-(w + 1)) = 1 := by
        rw [← Complex.cpow_add _ _ hq_ne0_C, add_neg_cancel, Complex.cpow_zero]
      calc ((q : ℝ) : ℂ) ^ (w + 1) *
            ((harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) *
              (((q : ℝ) : ℂ) ^ (-(w + 1)) * (t : ℂ) ^ (-(w + 1))))
          = (((q : ℝ) : ℂ) ^ (w + 1) * ((q : ℝ) : ℂ) ^ (-(w + 1))) *
              ((harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) := by ring
        _ = (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
            rw [hq_cancel, one_mul]
    have hint_logq : IntegrableOn
        (fun t : ℝ => (Real.log (q : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-(w + 1)).re < -1) zero_lt_one).const_mul _
    have hBu_eq : Set.EqOn
        (fun t : ℝ => ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (fun t : ℝ => (B : ℂ) * (t : ℂ) ^ (u₀ - (w + 1))) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0.le, mul_assoc, ← Complex.cpow_add _ _ ht_ne,
        sub_eq_add_neg]
    have hint_Bu : IntegrableOn
        (fun t : ℝ => ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun
        ((integrableOn_Ioi_cpow_of_lt (by simp; linarith : ((u₀ : ℂ) - (w + 1)).re < -1)
          zero_lt_one).const_mul (B : ℂ))
        (fun t ht => (hBu_eq ht).symm) measurableSet_Ioi
    -- Value of `∫_{t > 1} B t^u₀ t^(-(w + 1)) dt` and `∫_{t > 1} log q * t^(-(w + 1)) dt`
    have hval_Bu : ∫ t in Set.Ioi (1 : ℝ), ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        (B : ℂ) / (w - (u₀ : ℂ)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hBu_eq, integral_const_mul,
        integral_Ioi_cpow_of_lt (by simp; linarith : ((u₀ : ℂ) - (w + 1)).re < -1) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have hsub_ne : w - (u₀ : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      have hden_ne : (u₀ : ℂ) - (w + 1) + 1 ≠ 0 := by
        intro h; apply hsub_ne; linear_combination -h
      field_simp [hsub_ne, hden_ne]
      ring
    have hval_logq : ∫ t in Set.Ioi (1 : ℝ), (Real.log (q : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        (Real.log (q : ℝ) : ℂ) / w := by
      rw [integral_const_mul,
        integral_Ioi_cpow_of_lt (by simp; linarith : (-(w + 1)).re < -1) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have hden_ne : -(w + 1) + 1 ≠ 0 := by
        intro h; apply hw_ne0; linear_combination -h
      field_simp [hw_ne0, hden_ne]
      ring
    -- Value of `∫_{u > 1} S_hm(u) u^(-(w + 1)) du` via `LSeries_eq_mul_integral_of_nonneg`
    have hhm_bigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, harmonicGaussianVonMangoldt k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, Eventually.of_forall fun n => ?_⟩
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, harmonicGaussianVonMangoldt k :=
        Finset.sum_nonneg fun k _ => (harmonicGaussianVonMangoldt_bounds k).1
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.rpow_one]
      calc ∑ k ∈ Finset.Icc 1 n, harmonicGaussianVonMangoldt k
          ≤ ∑ _k ∈ Finset.Icc 1 n, (2 : ℝ) :=
            Finset.sum_le_sum fun k _ => (harmonicGaussianVonMangoldt_bounds k).2
        _ = 2 * (n : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hL_S1 : LSeries (fun n => (harmonicGaussianVonMangoldt n : ℂ)) w =
        w * ∫ u in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1)) := by
      rw [LSeries_eq_mul_integral_of_nonneg harmonicGaussianVonMangoldt zero_le_one hw1 hhm_bigO
        (fun n => (harmonicGaussianVonMangoldt_bounds n).1)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      congr 1
      unfold harmonicGaussianPsi
      push_cast; rfl
    have hval_S1 : ∫ u in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1)) =
        (1 / w) * (1 / w - deriv H₁ w / H₁ w) := by
      have hlogD : LSeries (fun n => (harmonicGaussianVonMangoldt n : ℂ)) w =
          1 / w - deriv H₁ w / H₁ w := by
        rw [LSeries_harmonicGaussianVonMangoldt_eq w,
          LSeries_gaussianVonMangoldt_eq_neg_logDeriv h1w_gt1]
        have hH₁_val : H₁ w = w * riemannZeta (1 + w) * intrinsicBetaL (1 + w) := by
          dsimp [H₁]
          rw [entireGaussianDedekindZeta, DirichletCharacter.LFunctionTrivChar₁,
            Function.update_of_ne h1w_ne1, DirichletCharacter.LFunctionTrivChar,
            DirichletCharacter.LFunction_modOne_eq]
          ring
        have hH₁_deriv : deriv H₁ w =
            (w * deriv riemannZeta (1 + w) + riemannZeta (1 + w)) * intrinsicBetaL (1 + w) +
              (w * riemannZeta (1 + w)) * deriv intrinsicBetaL (1 + w) := by
          have hd_shift : HasDerivAt (fun z : ℂ => 1 + z) 1 w :=
            (hasDerivAt_id w).const_add (1 : ℂ)
          have hne : intrinsicChi4 ≠ 1 := by
            intro h
            have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
            have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
              change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
            rw [h] at h3
            rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3; norm_num at h3
          have hcomp : HasDerivAt H₁ (deriv entireGaussianDedekindZeta (1 + w) * 1) w :=
            (hE_diff.differentiableAt.hasDerivAt).comp w hd_shift
          rw [mul_one] at hcomp
          rw [hcomp.deriv]
          have hprod : entireGaussianDedekindZeta =
              DirichletCharacter.LFunctionTrivChar₁ 1 * DirichletCharacter.LFunction intrinsicChi4 := rfl
          have hd1 := (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableAt
            (x := 1 + w)
          have hd2 := (DirichletCharacter.differentiable_LFunction hne).differentiableAt
            (x := 1 + w)
          rw [hprod, deriv_mul hd1 hd2,
            DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 h1w_ne1,
            DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1w_ne1]
          unfold intrinsicBetaL
          simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
          ring
        have hζ_ne0 : riemannZeta (1 + w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1w_gt1
        have hβ_ne0 : intrinsicBetaL (1 + w) ≠ 0 := by
          have hne : intrinsicChi4 ≠ 1 := by
            intro h
            have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
            have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
              change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
            rw [h] at h3
            rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3; norm_num at h3
          exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4 (.inl hne) h1w_gt1.le
        rw [hH₁_val, hH₁_deriv]
        field_simp [hw_ne0, hζ_ne0, hβ_ne0]
        ring
      apply mul_left_cancel₀ hw_ne0
      rw [← hL_S1, hlogD]
      field_simp [hw_ne0]
    -- Value of `∫_{t > 1} S_hm(q t) t^(-(w + 1)) dt` via `integral_comp_mul_left_Ioi`
    have hval_Sq :
        ∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        qPow w * ((∫ u in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))) -
          E_rem w) := by
      have hrew :
          ∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)) =
          ((q : ℝ) : ℂ) ^ (w + 1) * ∫ t in Set.Ioi (1 : ℝ),
            (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (((q : ℝ) * t : ℝ) : ℂ) ^ (-(w + 1)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [ofReal_mul_cpow hq_pos ht0 (-(w + 1))]
        have hq_cancel : ((q : ℝ) : ℂ) ^ (w + 1) * ((q : ℝ) : ℂ) ^ (-(w + 1)) = 1 := by
          rw [← Complex.cpow_add _ _ hq_ne0_C, add_neg_cancel, Complex.cpow_zero]
        calc (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))
            = (((q : ℝ) : ℂ) ^ (w + 1) * ((q : ℝ) : ℂ) ^ (-(w + 1))) *
                ((harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) := by
                rw [hq_cancel, one_mul]
          _ = ((q : ℝ) : ℂ) ^ (w + 1) *
                ((harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) *
                  (((q : ℝ) : ℂ) ^ (-(w + 1)) * (t : ℂ) ^ (-(w + 1)))) := by ring
      rw [hrew]
      have hchg := integral_comp_mul_left_Ioi
        (fun u : ℝ => (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))) (1 : ℝ) hq_pos
      simp only [mul_one] at hchg
      rw [hchg, Complex.real_smul, Complex.ofReal_inv]
      have hq_pow_split : ((q : ℝ) : ℂ) ^ (w + 1) * (((q : ℝ) : ℂ))⁻¹ = qPow w := by
        change ((q : ℝ) : ℂ) ^ (w + 1) * (((q : ℝ) : ℂ))⁻¹ = ((q : ℝ) : ℂ) ^ w
        rw [Complex.cpow_add w 1 hq_ne0_C, Complex.cpow_one, mul_assoc,
          mul_inv_cancel₀ hq_ne0_C, mul_one]
      rw [← mul_assoc, hq_pow_split]
      congr 1
      have hunion : Set.Ioc (1 : ℝ) (q : ℝ) ∪ Set.Ioi (q : ℝ) = Set.Ioi (1 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi hq_gt1.le
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) (q : ℝ)) (Set.Ioi (q : ℝ)) :=
        Set.Ioc_disjoint_Ioi le_rfl
      have hint_union := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_S1.mono_set Set.Ioc_subset_Ioi_self)
        (hint_S1.mono_set (Set.Ioi_subset_Ioi hq_gt1.le))
      rw [hunion] at hint_union
      dsimp [E_rem]
      linear_combination -hint_union
    -- Combine all four pieces and match `dslope` definitions at `w ≠ 0`
    have hsplit_g :
        ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) -
          (∫ t in Set.Ioi (1 : ℝ), (harmonicError q t : ℂ) * (t : ℂ) ^ (-(w + 1))) / (w+1) := by
      rw [← smooth_mellin hHm hHc hHb hw1,
        ← integral_sub hint_Bu (smooth_integrable hHm hHc hHb hw1)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [g]; push_cast; ring
    have h2 :
        ∫ t in Set.Ioi (1 : ℝ), (harmonicError q t : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) -
          (∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) -
          (∫ t in Set.Ioi (1 : ℝ), (Real.log (q : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) := by
      have h2a :
          (∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) =
          ∫ t in Set.Ioi (1 : ℝ),
            ((harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)) -
              (harmonicGaussianPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) :=
        (integral_sub hint_Sq hint_S1).symm
      have hint_diff : IntegrableOn
          (fun t : ℝ => (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)) -
            (harmonicGaussianPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
        hint_Sq.sub hint_S1
      rw [h2a, ← integral_sub hint_diff hint_logq]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [harmonicError]; push_cast; ring
    rw [hsplit_g, h2, hval_Bu, hval_Sq, hval_S1, hval_logq]
    have hQ₁_w : Q₁ w = (qPow w - 1) / w := by
      dsimp [Q₁]
      rw [dslope_of_ne _ hw_ne0, slope_def_field]
      simp [qPow]
    have hQ₂_w : Q₂ w = ((qPow w - 1) / w - (Real.log (q : ℝ) : ℂ)) / w := by
      dsimp [Q₂]
      rw [dslope_of_ne _ hw_ne0, slope_def_field, hQ₁_w, hQ₁_zero, sub_zero]
    dsimp [Φ, Ψ_q]
    rw [hQ₂_w, hQ₁_w]
    have hwadd : w + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    field_simp [hw_ne0, hwadd]
    ring
  -- Nonvanishing of `H₁(x)` for every real `x > -1` (hence every `x > u₀`)
  have hH₁_real_ne0 : ∀ x : ℝ, -1 < x → H₁ (x : ℂ) ≠ 0 := by
    intro x hx
    dsimp [H₁]
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have h1x_ne1 : (1 : ℂ) + (x : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hcast : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, entireGaussianDedekindZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne (by rwa [← hcast]), DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq]
      have hsub_ne : ((1 + x : ℝ) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [← hcast])
      have hded_ne :=
        (intrinsicGaussianDedekindZeta_real_neg_on_Ioo (by linarith : 0 < 1 + x) (by linarith : 1 + x < 1)).2.2
      unfold intrinsicGaussianDedekindZeta at hded_ne
      intro h0
      apply hded_ne
      have h1 : (((1 + x : ℝ) : ℂ) - 1) *
          (riemannZeta ((1 + x : ℝ) : ℂ) * intrinsicBetaL ((1 + x : ℝ) : ℂ)) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp h1).resolve_left hsub_ne
    · simp only [Complex.ofReal_zero, add_zero]
      exact mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
          (.inl (by
            intro h
            have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
            have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
              change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
            rw [h] at h3
            rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3; norm_num at h3)) le_rfl)
    · have h1x_gt1 : 1 < ((1 : ℂ) + (x : ℂ)).re := by simp; linarith
      have h1x_ne1 : (1 : ℂ) + (x : ℂ) ≠ 1 := by
        intro h; rw [h] at h1x_gt1; norm_num at h1x_gt1
      rw [entireGaussianDedekindZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne h1x_ne1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq]
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1x_ne1)
        (riemannZeta_ne_zero_of_one_lt_re h1x_gt1)) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
        (.inl (by
          intro h
          have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
          have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
            change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
          rw [h] at h3
          rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3; norm_num at h3)) h1x_gt1.le
  have hΦ_real_anal : ∀ x : ℝ, u₀ < x → AnalyticAt ℂ Φ (x : ℂ) := by
    intro x hx
    have hsub_ne : (x : ℂ) - (u₀ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hH_ne : H₁ (x : ℂ) ≠ 0 := hH₁_real_ne0 x (hu₀_gt_neg1.trans hx)
    have hH₁_anal : AnalyticAt ℂ H₁ (x : ℂ) :=
      (hH₁_diff.differentiableOn.analyticOnNhd isOpen_univ) (x : ℂ) (Set.mem_univ _)
    have hQ₁_anal : AnalyticAt ℂ Q₁ (x : ℂ) :=
      (hQ₁_diff.differentiableOn.analyticOnNhd isOpen_univ) (x : ℂ) (Set.mem_univ _)
    have hQ₂_anal : AnalyticAt ℂ Q₂ (x : ℂ) :=
      (hQ₂_diff.differentiableOn.analyticOnNhd isOpen_univ) (x : ℂ) (Set.mem_univ _)
    have hqPow_anal : AnalyticAt ℂ qPow (x : ℂ) :=
      (hqPow_diff.differentiableOn.analyticOnNhd isOpen_univ) (x : ℂ) (Set.mem_univ _)
    have hErem_anal : AnalyticAt ℂ E_rem (x : ℂ) :=
      (hErem_diff.differentiableOn.analyticOnNhd isOpen_univ) (x : ℂ) (Set.mem_univ _)
    have hdiv1 : AnalyticAt ℂ (fun w : ℂ => (B : ℂ) / (w - (u₀ : ℂ))) (x : ℂ) :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) hsub_ne
    have hdiv2 : AnalyticAt ℂ (fun w : ℂ => deriv H₁ w / H₁ w) (x : ℂ) :=
      hH₁_anal.deriv.div hH₁_anal hH_ne
    have hne : (x : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact hdiv1.sub (((hQ₂_anal.sub (hQ₁_anal.mul hdiv2)).sub
      (hqPow_anal.mul hErem_anal)).div (analyticAt_id.add analyticAt_const) hne)
  -- Apply Landau's analytic propagation theorem down to `{w : ℂ | u₀ < w.re}`
  have hM_diff : DifferentiableOn ℂ
      (fun w : ℂ => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)))
      {w : ℂ | u₀ < w.re} :=
    (landau_mellin_nonneg_differentiableOn hg_meas (by positivity) hg_nonneg hg_le hu₀_neg
      hΦ_eq_gt1 hΦ_real_anal).2
  let M_g : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1))
  let LHS : ℂ → ℂ := fun w =>
    H₁ w * (((B : ℂ) / (w - (u₀ : ℂ)) - M_g w) * (w+1) - Q₂ w + qPow w * E_rem w)
  let RHS : ℂ → ℂ := fun w => -Q₁ w * deriv H₁ w
  have hU_open : IsOpen {w : ℂ | u₀ < w.re} := isOpen_re_gt_local u₀
  have hH₁_entire : AnalyticOnNhd ℂ H₁ Set.univ :=
    hH₁_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hLHS_anal : AnalyticOnNhd ℂ LHS {w : ℂ | u₀ < w.re} := by
    refine ((hH₁_diff.differentiableOn).mul ?_).analyticOnNhd hU_open
    have hdiv_diff : DifferentiableOn ℂ (fun w : ℂ => (B : ℂ) / (w - (u₀ : ℂ)))
        {w : ℂ | u₀ < w.re} := by
      refine differentiableOn_const _ |>.div (differentiableOn_id.sub (differentiableOn_const _)) ?_
      intro w hw h0
      have hre := congrArg Complex.re h0
      simp at hre
      rw [Set.mem_setOf_eq] at hw
      linarith
    exact (((hdiv_diff.sub hM_diff).mul
      (differentiableOn_id.add (differentiableOn_const _))).sub hQ₂_diff.differentiableOn).add
      (hqPow_diff.differentiableOn.mul hErem_diff.differentiableOn)
  have hRHS_anal : AnalyticOnNhd ℂ RHS {w : ℂ | u₀ < w.re} :=
    ((hQ₁_diff.differentiableOn.neg).mul
      (hH₁_entire.deriv.differentiableOn.mono (Set.subset_univ _))).analyticOnNhd hU_open
  have hev_LHS_RHS : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [(isOpen_re_gt_local 1).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw1
    have hH_ne : H₁ w ≠ 0 := by
      dsimp [H₁]
      have h1w_gt2 : 2 < (1 + w).re := by simp at hw1 ⊢; linarith
      have h1w_gt1 : 1 < (1 + w).re := by linarith
      have h1w_ne1 : 1 + w ≠ 1 := by intro h; rw [h] at h1w_gt1; norm_num at h1w_gt1
      rw [entireGaussianDedekindZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne h1w_ne1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq]
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1w_ne1)
        (riemannZeta_ne_zero_of_one_lt_re h1w_gt1)) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
        (.inl (by
          intro h
          have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
          have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
            change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; simp [hv]
          rw [h] at h3
          rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3; norm_num at h3)) h1w_gt1.le
    have hM_eq : M_g w = Φ w := (hΦ_eq_gt1 w hw1).symm
    dsimp [LHS, RHS]
    rw [hM_eq]
    dsimp [Φ, Ψ_q]
    have hwadd : w + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this hw1; linarith
    field_simp [hH_ne, hwadd]
    ring
  have heq_U := hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal
    (isPreconnected_re_gt_local u₀)
    (by simp; linarith : (2 : ℂ) ∈ {w : ℂ | u₀ < w.re}) hev_LHS_RHS
  -- Isolate zero order at `w₀ = ρ₀ - 1 ∈ {w | u₀ < w.re}` (`Q₁ w₀ ≠ 0`)
  let w₀ : ℂ := ρ₀ - 1
  have hw₀_mem : w₀ ∈ {w : ℂ | u₀ < w.re} := by
    simp only [Set.mem_setOf_eq, w₀, u₀, Complex.sub_re, Complex.one_re]
    linarith
  have hw₀_re_neg : w₀.re < 0 := by
    simp only [w₀, Complex.sub_re, Complex.one_re]; linarith
  have hw₀_ne0 : w₀ ≠ 0 := by
    intro h; rw [h] at hw₀_re_neg; norm_num at hw₀_re_neg
  have hQ₁_w₀_ne0 : Q₁ w₀ ≠ 0 := by
    dsimp [Q₁]
    rw [dslope_of_ne _ hw₀_ne0, slope_def_field, sub_zero]
    refine div_ne_zero (sub_ne_zero.mpr ?_) hw₀_ne0
    intro hpow1
    have hnorm : ‖((q : ℝ) : ℂ) ^ w₀‖ = ‖((q : ℝ) : ℂ) ^ (0 : ℂ)‖ := congrArg (‖·‖) hpow1
    rw [Complex.cpow_zero, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, norm_one] at hnorm
    have hlt1 : (q : ℝ) ^ w₀.re < 1 := by
      calc (q : ℝ) ^ w₀.re
          < (q : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hw₀_re_neg
        _ = 1 := Real.rpow_zero _
    linarith
  have hH₁_w₀ : H₁ w₀ = 0 := by
    dsimp [H₁, w₀]
    have h1w₀ : 1 + (ρ₀ - 1) = ρ₀ := by ring
    rw [h1w₀]
    have hρ_ne1 : ρ₀ ≠ 1 := by intro h; rw [h] at hone; norm_num at hone
    unfold entireGaussianDedekindZeta intrinsicGaussianDedekindZeta at *
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      mul_assoc, hzero, mul_zero]
  have hneBot : (𝓝[≠] w₀).NeBot := by
    let zseq : ℕ → ℂ := fun n => w₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hz_ne : ∀ n : ℕ, zseq n ≠ w₀ := by
      intro n h
      have h1 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by linear_combination h
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hz_tend : Tendsto zseq atTop (𝓝 w₀) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Complex.ofReal_zero] at h0
      have hadd := (tendsto_const_nhds (x := w₀)).add h0
      rw [add_zero] at hadd; exact hadd
    exact (tendsto_nhdsWithin_iff.mpr
      ⟨hz_tend, Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hz_ne n)⟩).neBot
  haveI : (𝓝[≠] w₀).NeBot := hneBot
  have hH₁_at : AnalyticAt ℂ H₁ w₀ := hH₁_entire w₀ (Set.mem_univ w₀)
  have hnot_ev0 : ¬(H₁ =ᶠ[𝓝 w₀] 0) := by
    intro hev0
    have hfreq : ∃ᶠ z in 𝓝[≠] w₀, H₁ z = 0 :=
      ((hev0.mono fun z hz => by simpa using hz).filter_mono nhdsWithin_le_nhds).frequently
    have hall0 := hH₁_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ w₀) hfreq
    exact hH₁_real_ne0 0 neg_one_lt_zero (by simpa using hall0 (Set.mem_univ 0))
  obtain ⟨m, G, hG_at, hG_ne0, hH₁_pow⟩ :=
    (hH₁_at.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot_ev0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hval := Filter.Eventually.self_of_nhds hH₁_pow
    simp only [h0, pow_zero, one_smul] at hval
    rw [hH₁_w₀] at hval
    exact hG_ne0 hval.symm
  have hH₁_pow_mul : H₁ =ᶠ[𝓝 w₀] fun z : ℂ => (z - w₀) ^ m * G z := by
    simpa only [smul_eq_mul] using hH₁_pow
  have hderiv_pow : deriv H₁ =ᶠ[𝓝 w₀]
      fun z : ℂ => (m : ℂ) * (z - w₀) ^ (m - 1) * G z + (z - w₀) ^ m * deriv G z := by
    refine hH₁_pow_mul.deriv.trans ?_
    filter_upwards [hG_at.eventually_analyticAt] with z hz
    have hd1 : HasDerivAt (fun w : ℂ => (w - w₀) ^ m) ((m : ℂ) * (z - w₀) ^ (m - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const w₀).pow m
    have hd2 : HasDerivAt G (deriv G z) z := hz.differentiableAt.hasDerivAt
    exact (hd1.mul hd2).deriv
  let K : ℂ → ℂ := fun w => ((B : ℂ) / (w - (u₀ : ℂ)) - M_g w) * (w+1) - Q₂ w + qPow w * E_rem w
  have hK_cont : ContinuousAt K w₀ := by
    have hsub_ne : w₀ - (u₀ : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
      rw [Set.mem_setOf_eq] at hw₀_mem; linarith
    have hMg_cont : ContinuousAt M_g w₀ :=
      (hM_diff.analyticOnNhd hU_open w₀ hw₀_mem).continuousAt
    exact ((((continuousAt_const.div (continuousAt_id.sub continuousAt_const) hsub_ne).sub
      hMg_cont).mul (continuousAt_id.add continuousAt_const)).sub
      hQ₂_diff.continuous.continuousAt).add
      (hqPow_diff.continuous.continuousAt.mul hErem_diff.continuous.continuousAt)
  have hU_nhds : {w : ℂ | u₀ < w.re} ∈ 𝓝 w₀ := hU_open.mem_nhds hw₀_mem
  have hcancel_ev : ∀ᶠ z in 𝓝[≠] w₀,
      Q₁ z * ((m : ℂ) * G z) =
        -(z - w₀) * (Q₁ z * deriv G z + G z * K z) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU_nhds, hH₁_pow_mul, hderiv_pow] with z hzU hzH hzH' hzne
    have hode : LHS z = RHS z := heq_U hzU
    dsimp [LHS, RHS] at hode
    change H₁ z * K z = -Q₁ z * deriv H₁ z at hode
    rw [hzH, hzH'] at hode
    have hpow_split : (z - w₀) ^ m = (z - w₀) ^ (m - 1) * (z - w₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hpow_ne0 : (z - w₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzne)
    rw [hpow_split] at hode
    apply mul_left_cancel₀ hpow_ne0
    linear_combination hode
  have htend_lhs : Tendsto (fun z : ℂ => Q₁ z * ((m : ℂ) * G z))
      (𝓝[≠] w₀) (𝓝 (Q₁ w₀ * ((m : ℂ) * G w₀))) :=
    (hQ₁_diff.continuous.continuousAt.mul (continuousAt_const.mul hG_at.continuousAt)).mono_left
      inf_le_left
  have htend_rhs : Tendsto
      (fun z : ℂ => -(z - w₀) * (Q₁ z * deriv G z + G z * K z))
      (𝓝[≠] w₀) (𝓝 0) := by
    have hc : ContinuousAt
        (fun z : ℂ => -(z - w₀) * (Q₁ z * deriv G z + G z * K z)) w₀ :=
      ((continuousAt_id.sub continuousAt_const).neg).mul
        ((hQ₁_diff.continuous.continuousAt.mul hG_at.deriv.continuousAt).add
          (hG_at.continuousAt.mul hK_cont))
    have hval0 : -(w₀ - w₀) * (Q₁ w₀ * deriv G w₀ + G w₀ * K w₀) = 0 := by ring
    rw [← hval0]
    exact hc.mono_left inf_le_left
  have hprod0 : Q₁ w₀ * ((m : ℂ) * G w₀) = 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (EventuallyEq.symm hcancel_ev))
  have hm_ne0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hQ₁_w₀_ne0 (mul_ne_zero hm_ne0 hG_ne0) hprod0

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset
noncomputable section

/-- Off-line zeros force positive signed prefix excursions of every order
strictly below twice the real part. The starting index and constant are arbitrary. -/
theorem offLineZero_forces_signed_prefix {ρ : ℂ} (hone : ρ.re < 1)
    (hz : intrinsicGaussianDedekindZeta ρ = 0) {σ : ℝ}
    (hs : 1 / 2 < σ) (hsρ : σ < ρ.re) (C : ℝ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ (2*σ) <
      ∑ n ∈ Icc 1 N, (2*(n:ℝ)+1)*excess n := by
  by_contra hfalse
  push_neg at hfalse
  let S (N : ℕ) := ∑ n ∈ Icc 1 N, (2*(n:ℝ)+1)*excess n
  let A := ∑ n ∈ range N₀, |S n|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hsum : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Icc 1 N, (2*(n:ℝ)+1)*excess n) ≤ K * (N:ℝ)^(1+(2*σ-1)) := by
    refine ⟨max C A, hA.trans (le_max_right _ _), fun N hN => ?_⟩
    rw [show 1+(2*σ-1) = 2*σ by ring]
    by_cases h : N₀ ≤ N
    · exact (hfalse N h hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
      calc
        S N ≤ |S N| := le_abs_self _
        _ ≤ A := single_le_sum (f := fun n => |S n|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr (lt_of_not_ge h))
        _ ≤ max C A := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (hA.trans (le_max_right _ _))
          (Real.one_le_rpow hn (by linarith))
  have hs1 := hsρ.trans hone
  obtain ⟨hm,hb,hl⟩ := harmonic_data (by decide : 2 ≤ (5:ℕ))
  have hlog : 0 ≤ Real.log ((5:ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ 2*((5:ℕ):ℝ) + Real.log ((5:ℕ):ℝ) := by positivity
  obtain ⟨B,hB,havg⟩ := averaged_bound hs hs1 hsum (local_integrable hm hc hb) hlog hl
    (by simpa only [harmonicError, Nat.cast_ofNat] using harmonic_to_square hs hs1)
  exact smooth_incompatible hone hz (by decide : 2 ≤ (5:ℕ)) hs hsρ B hB havg

/-- A one-sided estimate on signed averages suffices. No pointwise bound
on a single excess and no assumption about the sign of the other terms. -/
theorem signedBound_implies_RH_and_betaGRH (H : SignedBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  have hf : ¬IntrinsicGaussianDedekindRightStripFree :=
    mt intrinsicGaussianDedekindRightStripFree_iff.mp hnot
  unfold IntrinsicGaussianDedekindRightStripFree at hf
  push_neg at hf
  obtain ⟨ρ, hlo, hhi, hz⟩ := hf
  obtain ⟨σ, hσ, hσρ⟩ := exists_between hlo
  obtain ⟨C, _, hu⟩ := H (2*σ-1) (by linarith)
  obtain ⟨N, _, hN, hlarge⟩ := offLineZero_forces_signed_prefix hhi hz hσ hσρ C 1
  exact hlarge.not_ge (by simpa only [show 1+(2*σ-1) = 2*σ by ring] using hu N hN)

theorem dyadicEnergyBound_implies_RH_and_betaGRH (h : DyadicEnergyBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  signedBound_implies_RH_and_betaGRH (signed_of_energy (dyadicEnergyBound_iff_energyBound.mp h))

theorem factorialBound_implies_signedBound (h : FactorialBound) : SignedBound :=
  signed_of_energy (energy_of_square (squareBound_iff_factorialBound.mpr h))

theorem signedBound_implies_Weil (h : SignedBound) :
    WeilExplicitZetaPositivity ∧ WeilExplicitBetaPositivity := by
  obtain ⟨hr,hb⟩ := signedBound_implies_RH_and_betaGRH h
  obtain ⟨hz,hβ,_⟩ := weilExplicitPositivity_and_hilbertPolya_symbiosis_bridge
  exact ⟨hz.mpr hr,hβ.mpr hb⟩

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Testing at square prefix lengths -/

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

/-- Only the primes that leave at the lower endpoint can decrease the excess. -/
theorem excess_drop {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    excess a - excess b ≤
      (((b:ℝ)^2 - (a:ℝ)^2) * Real.log ((b:ℝ)^2)) / (a:ℝ)^2 := by
  have ha2 : 1 ≤ a^2 := Nat.pow_pos ha
  have hab2 : a^2 ≤ b^2 := Nat.pow_le_pow_left hab _
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  let T := Ioc (a^2) (b^2)
  have hs : shell (a^2) ⊆ shell (b^2) ∪ T := by
    intro p hp
    obtain ⟨⟨hl, hu⟩, hpr, hm⟩ := shell_spec hp
    apply mem_union.mpr
    rcases le_or_gt p (b^2) with h | h
    · exact Or.inr (mem_Ioc.mpr ⟨hl,h⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨h,hu.trans (Nat.mul_le_mul_left 5 hab2)⟩, hpr, hm⟩)
  have hd : Disjoint (shell (b^2)) T := disjoint_left.mpr fun _ hp ht =>
    (not_lt_of_ge (mem_Ioc.mp ht).2) (shell_spec hp).1.1
  have hmain : mass (a^2) ≤ mass (b^2) + ∑ p ∈ T, weight p := by
    rw [mass, mass, ← sum_union hd]
    refine sum_le_sum_of_subset_of_nonneg hs fun p hp _ => ?_
    have hp2 : 2 ≤ p := by
      rcases mem_union.mp hp with h | h
      · exact (shell_spec h).2.1.two_le
      · exact Nat.succ_le_succ ha2 |>.trans (mem_Ioc.mp h).1
    exact mul_nonneg (dwork_artinHasse_second_ghost_slope hp2).1.1.le
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
  have hbound : (∑ p ∈ T, weight p) ≤
      ∑ _p ∈ T, (1 / (a:ℝ)^2) * Real.log ((b:ℝ)^2) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
    have hp2 : 2 ≤ p := by omega
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hpl : (a:ℝ)^2 ≤ p := by exact_mod_cast hl.le
    have hpu : (p:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast hu
    exact mul_le_mul ((dwork_artinHasse_second_ghost_slope hp2).1.2.le.trans
      (one_div_le_one_div_of_le (by positivity) hpl))
      (Real.log_le_log (zero_lt_one.trans_le hp1) hpu) (Real.log_nonneg hp1) (by positivity)
  unfold excess
  rw [sub_sub_sub_cancel_right]
  refine (sub_le_iff_le_add'.mpr hmain).trans (hbound.trans_eq ?_)
  dsimp [T]
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab2]
  push_cast
  ring

/-- Throughout one block between consecutive squares, a decrease in excess costs
at most O(log(m+1)/m), including both endpoints. -/
theorem excess_drop_block {m a b : ℕ} (hm : 1 ≤ m) (ha : m^2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (m+1)^2) :
    excess a - excess b ≤ 15 * Real.log (((m:ℝ)+1)^4) / (m:ℝ) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  have ha1 : 1 ≤ a := (show 1 ≤ m^2 from Nat.pow_pos hm).trans ha
  have hal : (m:ℝ)^4 ≤ (a:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left ha 2
  have hbu : (b:ℝ)^2 ≤ ((m:ℝ)+1)^4 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hb 2
  have hd : (b:ℝ)^2 - (a:ℝ)^2 ≤ 15*(m:ℝ)^3 := by
    have h₂ : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
    have h₃ : (m:ℝ)^2 ≤ (m:ℝ)^3 := by nlinarith
    linarith only [h₂, h₃, hal, hbu, hm1]
  have hb1 : (1:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast (show 1 ≤ b^2 from Nat.pow_pos (ha1.trans hab))
  have hlog := Real.log_nonneg hb1
  have hlog' := Real.log_nonneg (hb1.trans hbu)
  refine (excess_drop ha1 hab).trans ?_
  calc
    _ ≤ (15*(m:ℝ)^3 * Real.log (((m:ℝ)+1)^4)) / (m:ℝ)^4 :=
      div_le_div₀ (by positivity) (mul_le_mul hd
        (Real.log_le_log (zero_lt_one.trans_le hb1) hbu) hlog (by positivity))
        (by positivity) hal
    _ = _ := by field_simp

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

/-- The signed shell prefix, weighted by the gap between consecutive squares. -/
noncomputable def signedPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1) * excess n

theorem signedPrefix_step {a b : ℕ} (hab : a ≤ b) :
    signedPrefix b = signedPrefix a + ∑ n ∈ Ioc a b, (2 * (n : ℝ) + 1) * excess n := by
  have h : Icc 1 a ∪ Ioc a b = Icc 1 b := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := disjoint_left.mpr fun _ h1 h2 =>
    (not_lt.mpr (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
  unfold signedPrefix
  rw [← h, sum_union hd]

/-- If some summand in the first part of a block has large positive excess,
all summands in the remaining part have nonnegative excess. Otherwise the
initial part costs at most the block length times a uniform bound. -/
theorem prefix_chord {m N : ℕ} (hm : 1 ≤ m) (hl : m^2 ≤ N) (hu : N ≤ (m+1)^2) :
    signedPrefix N ≤ max (signedPrefix (m^2)) (signedPrefix ((m+1)^2)) +
      405 * (N : ℝ) * Real.log (((m : ℝ)+1)^4) := by
  let D := 15 * Real.log (((m : ℝ)+1)^4) / (m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (((m : ℝ)+1)^4) :=
    Real.log_nonneg (one_le_pow₀ (by linarith))
  have hD : 0 ≤ D := by unfold D; positivity
  by_cases h : ∀ a ∈ Ioc (m^2) N, excess a ≤ D
  · rw [signedPrefix_step hl]
    refine add_le_add (le_max_left _ _) ?_
    have hcard : ((Ioc (m^2) N).card : ℝ) ≤ 3 * (m : ℝ) := by
      rw [Nat.card_Ioc]
      exact_mod_cast (show N - m^2 ≤ 3 * m by
        have : N ≤ m^2 + 3*m := by nlinarith
        omega)
    calc
      _ ≤ (Ioc (m^2) N).card • (9 * (N : ℝ) * D) := by
        apply sum_le_card_nsmul
        intro a ha
        have hw : 2 * (a : ℝ) + 1 ≤ 9 * N := by
          obtain ⟨ha', haN⟩ := mem_Ioc.mp ha
          exact_mod_cast (show 2 * a + 1 ≤ 9 * N by omega)
        exact (mul_le_mul_of_nonneg_left (h a ha) (by positivity : 0 ≤ 2 * (a : ℝ) + 1)).trans
          (mul_le_mul_of_nonneg_right hw hD)
      _ ≤ (3 * (m : ℝ)) * (9 * N * D) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
        unfold D
        field_simp
        ring
  · push Not at h
    obtain ⟨a, ha, hlarge⟩ := h
    have hnonneg : 0 ≤ ∑ b ∈ Ioc N ((m+1)^2), (2 * (b : ℝ) + 1) * excess b := by
      apply sum_nonneg
      intro b hb
      obtain ⟨ha', haN⟩ := mem_Ioc.mp ha
      obtain ⟨hNb, hb'⟩ := mem_Ioc.mp hb
      have hdiff : excess a - excess b ≤ D := excess_drop_block hm ha'.le (haN.trans hNb.le) hb'
      exact mul_nonneg (by positivity) (by linarith)
    have hle : signedPrefix N ≤ signedPrefix ((m+1)^2) := by
      rw [signedPrefix_step hu]
      exact le_add_of_nonneg_right hnonneg
    exact (hle.trans (le_max_right _ _)).trans (le_add_of_nonneg_right (by positivity))

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

/-- Test the signed prefix only at square indices. Equivalently its last
shell has lower endpoint m⁴. -/
def SparseSignedBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∃ m : ℕ, N = m^2) → signedPrefix N ≤ C * (N : ℝ) ^ (1 + δ)

private theorem chord_error_growth {δ : ℝ} (hδ : 0 < δ) {m N : ℕ}
    (hN : 1 ≤ N) (hl : m^2 ≤ N) :
    405 * (N : ℝ) * Real.log (((m : ℝ)+1)^4) ≤
      1620 * (Real.log 2 + 1/δ) * (N : ℝ) ^ (1 + δ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans_le hn
  have hm : (m : ℝ) + 1 ≤ 2 * N := by
    have h : m ≤ N := (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) m).trans hl
    exact_mod_cast (show m + 1 ≤ 2 * N by omega)
  have hlog : Real.log (((m : ℝ)+1)^4) ≤
      4 * ((Real.log 2 + 1/δ) * (N : ℝ)^δ) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) hm).trans ?_)
      (by norm_num)
    rw [Real.log_mul (by norm_num) hn₀.ne']
    have h₁ := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (Real.one_le_rpow hn hδ.le)
    have h₂ := Real.log_le_rpow_div hn₀.le hδ
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 405 * (N : ℝ))).trans_eq ?_
  rw [Real.rpow_add hn₀, Real.rpow_one]
  ring

/-- Square-index testing and full signed-prefix testing have the same
exponent threshold. The one-sided chord inequality controls each gap. -/
theorem sparseSignedBound_iff_signedBound : SparseSignedBound ↔ SignedBound := by
  constructor
  · intro h δ hδ
    obtain ⟨C,hC,hs⟩ := h δ hδ
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    refine ⟨C * 4^(1 + δ) + 1620 * (Real.log 2 + 1/δ), by positivity, fun N hN => ?_⟩
    let m := Nat.sqrt N
    have hm : 1 ≤ m := Nat.sqrt_pos.mpr hN
    have hl : m^2 ≤ N := Nat.sqrt_le' N
    have hu : N ≤ (m+1)^2 := (Nat.lt_succ_sqrt' N).le
    have h4 : (m + 1)^2 ≤ 4*N := by
      calc
        _ ≤ (2*m)^2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * m^2 := by ring
        _ ≤ 4*N := Nat.mul_le_mul_left _ hl
    have hend (a : ℕ) (ha : 1 ≤ a) (ha' : a^2 ≤ 4*N) :
        signedPrefix (a^2) ≤ C * 4^(1 + δ) * (N : ℝ)^(1 + δ) := by
      have hs' := hs (a^2) (Nat.one_le_pow _ _ ha) ⟨a,rfl⟩
      refine hs'.trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha') (by positivity)) hC
    rw [add_mul]
    refine (prefix_chord hm hl hu).trans (add_le_add ?_ (chord_error_growth hδ hN hl))
    exact max_le (hend _ hm (by omega)) (hend _ (by omega) h4)
  · intro h δ hδ
    obtain ⟨C,hC,hs⟩ := h δ hδ
    exact ⟨C,hC,fun N hN _ => hs N hN⟩

end F1.ThetaLinkModel.FixedFive.Multi

/-! ## The exact prime kernel and its continuous approximation -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- The union of possible split prime supports for the first N square shells. -/
def prefixPrimes (N : ℕ) : Finset ℕ :=
  (Icc 1 (5 * N^2)).filter fun p => p.Prime ∧ p % 4 = 1

/-- Total length of square intervals at scales n ≤ N with n² < p ≤ 5 n².
Natural subtraction gives zero if the two endpoint constraints do not overlap. -/
def prefixKernel (N p : ℕ) : ℕ :=
  (min N (Nat.sqrt (p - 1)) + 1)^2 - (Nat.sqrt ((p - 1) / 5) + 1)^2

noncomputable section

private theorem sum_square_lengths (a b : ℕ) :
    (∑ n ∈ Ico a b, (2 * (n : ℝ) + 1)) = ((b^2 - a^2 : ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.cast_sub (Nat.pow_le_pow_left h 2), Nat.cast_pow, Nat.cast_pow,
      ← sum_Ico_sub (fun n : ℕ => (n : ℝ)^2) h]
    refine sum_congr rfl (fun n _ => ?_)
    push_cast
    ring
  · rw [Ico_eq_empty_of_le h, sum_empty, Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2),
      Nat.cast_zero]

/-- The coefficient of p in a weighted sum over the first N square shells. -/
theorem prefixKernel_eq_sum (N p : ℕ) (hp : 0 < p) :
    (prefixKernel N p : ℝ) =
      ∑ n ∈ Icc 1 N with n^2 < p ∧ p ≤ 5 * n^2, (2 * (n : ℝ) + 1) := by
  have hi :
      (Icc 1 N).filter (fun n => n^2 < p ∧ p ≤ 5 * n^2) =
        Ico (Nat.sqrt ((p - 1) / 5) + 1) (min N (Nat.sqrt (p - 1)) + 1) := by
    ext n
    have hz : n = 0 → n^2 = 0 := by intro h; simp [h]
    simp only [mem_filter, mem_Icc, mem_Ico, Nat.succ_le_iff,
      Nat.lt_succ_iff, le_min_iff, Nat.le_sqrt', Nat.sqrt_lt']
    omega
  rw [hi, sum_square_lengths]
  rfl

private theorem mass_prefix {n N : ℕ} (hn : n ≤ N) :
    mass (n^2) =
      ∑ p ∈ prefixPrimes N, if n^2 < p ∧ p ≤ 5*n^2 then weight p else 0 := by
  have hset : shell (n^2) =
      (prefixPrimes N).filter (fun p => n^2 < p ∧ p ≤ 5*n^2) := by
    have hs := Nat.pow_le_pow_left hn 2
    ext p
    simp only [shell, prefixPrimes, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨hl, hu⟩, hp⟩
      exact ⟨⟨⟨by omega, by omega⟩, hp⟩, hl, hu⟩
    · rintro ⟨⟨_, hp⟩, h⟩
      exact ⟨h, hp⟩
  rw [mass, hset, sum_filter]

/-- Exact finite transform of the signed prefix, including both endpoints
and the full contribution of the base-five main term. -/
theorem signed_prefix_identity (N : ℕ) :
    (∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1) * excess n) =
      (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) -
        (((N : ℝ) + 1)^2 - 1) * (Real.log 5 / 2) := by
  have hmain : (∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1)) = ((N : ℝ) + 1)^2 - 1 := by
    have hI : Icc 1 N = Ico 1 (N + 1) := by
      ext n
      simp only [mem_Icc, mem_Ico, Nat.lt_succ_iff]
    rw [hI, sum_square_lengths, Nat.cast_sub (Nat.pow_le_pow_left (by omega : 1 ≤ N + 1) 2), Nat.cast_pow, Nat.cast_pow]
    push_cast
    ring
  simp only [excess, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hmain]
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ prefixPrimes N,
        (2 * (n : ℝ) + 1) * (if n^2 < p ∧ p ≤ 5*n^2 then weight p else 0) := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [mass_prefix (mem_Icc.mp hn).2, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun p hp => ?_)
      have hp' : 0 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
      rw [prefixKernel_eq_sum N p hp', sum_filter, mul_sum]
      refine sum_congr rfl (fun n _ => ?_)
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_comm (weight p)]

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

/-- Split rational primes that can contribute to a shell with left endpoint at most a. -/
def tentPrimes (a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (5 * a)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)

/-- Length of the interval of left endpoints t in [0,a] with t < p ≤ 5t. -/
noncomputable def tentLength (a p : ℕ) : ℝ :=
  max 0 (min (p : ℝ) (a : ℝ) - (p : ℝ) / 5)

/-- The integral of split-shell mass from zero to a, written as a finite sum. -/
noncomputable def tent (a : ℕ) : ℝ :=
  ∑ p ∈ tentPrimes a, tentLength a p * weight p

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

/-- Integer quotient for the integrated Dwork weight, scaled by 5N. -/
def tentExponent (N a p : ℕ) : ℕ :=
  N * (5 * min p a - p) * (p - 1) / p ^ 2

/-- An integer retaining the rounded integral of split-prime weights up to (N+1)². -/
def tentProduct (N : ℕ) : ℕ :=
  ∏ p ∈ tentPrimes ((N+1)^2), p ^ tentExponent N ((N+1)^2) p

theorem tentProduct_pos (N : ℕ) : 0 < tentProduct N :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.1.pos _

theorem log_tentProduct (N : ℕ) :
    Real.log (tentProduct N : ℝ) = ∑ p ∈ tentPrimes ((N+1)^2),
      (tentExponent N ((N+1)^2) p : ℝ) * Real.log (p : ℝ) := by
  unfold tentProduct
  rw [Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.1.ne_zero)

/-- The natural quotient implements the exact floor, including the ghost correction. -/
theorem tentExponent_error (N : ℕ) {a p : ℕ} (hp : p ∈ tentPrimes a) :
    (tentExponent N a p : ℝ) ≤ 5 * (N : ℝ) * tentLength a p * dworkSecondGhostSlope p ∧
      5 * (N : ℝ) * tentLength a p * dworkSecondGhostSlope p < (tentExponent N a p : ℝ) + 1 := by
  obtain ⟨hp1, hpa⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have hmin : p ≤ 5 * min p a := by omega
  have hminR : (p : ℝ) ≤ 5 * min (p : ℝ) (a : ℝ) := by exact_mod_cast hmin
  let m := N * (5 * min p a - p) * (p - 1)
  have heq : 5 * (N : ℝ) * tentLength a p * dworkSecondGhostSlope p =
      (m : ℝ) / ((p^2 : ℕ) : ℝ) := by
    unfold tentLength dworkSecondGhostSlope
    rw [max_eq_right (by linarith : 0 ≤ min (p : ℝ) (a : ℝ) - (p : ℝ) / 5)]
    dsimp [m]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmin, Nat.cast_sub hp1]
    push_cast
    ring
  have hp2 : 0 < p^2 := pow_pos hp1 _
  have hp2R : (0 : ℝ) < ((p^2 : ℕ) : ℝ) := by exact_mod_cast hp2
  rw [heq, le_div_iff₀ hp2R, div_lt_iff₀ hp2R]
  constructor
  · exact_mod_cast Nat.div_mul_le_self m (p^2)
  · have h : m < (m / p^2 + 1) * p^2 := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (m / p^2) (p^2)]
      have hrem := Nat.mod_lt m hp2
      have hdecomp := Nat.div_add_mod m (p^2)
      omega
    exact_mod_cast h

/-- Elementary Chebyshev estimate on any finite subset of the primes.
The upper half of the product divides a single central binomial coefficient. -/
private theorem prime_product_half (m : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ m) : (∏ p ∈ s, p) ≤ 4^m := by
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hm : m < 2
    · have hempty : s = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        exact hm.not_ge ((hs p hp).1.two_le.trans (hs p hp).2)
      rw [hempty, prod_empty]
      exact Nat.one_le_pow _ _ (by norm_num)
    let b := m / 2
    let a := m - b
    have hab : a + b = m := by dsimp [a,b]; omega
    have hba : b ≤ a := by dsimp [a,b]; omega
    have ha : a < m := by dsimp [a,b]; omega
    have hu : (∏ p ∈ s.filter (fun p => ¬ p ≤ a), p) ∣ (a+b).choose b := by
      refine prod_primes_dvd _ (fun p hp => (hs p (mem_filter.mp hp).1).1.prime) ?_
      intro p hp
      obtain ⟨hp,hpa⟩ := mem_filter.mp hp
      obtain ⟨hpr,hpm⟩ := hs p hp
      have hdiv := Nat.dvd_factorial hpr.pos (hpm.trans_eq hab.symm)
      have hn : ∀ c ≤ a, ¬ p ∣ Nat.factorial c := by
        intro c hc hd
        exact (Nat.factorization_factorial_eq_zero_of_lt (hc.trans_lt (lt_of_not_ge hpa))).not_gt
          (hpr.factorization_pos_of_dvd (Nat.factorial_ne_zero c) hd)
      rw [← Nat.add_choose_mul_factorial_mul_factorial, hpr.dvd_mul, hpr.dvd_mul] at hdiv
      exact (hdiv.resolve_right (hn b hba)).resolve_right (hn a le_rfl)
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ a) (fun p => p)]
    calc
      _ ≤ 4^a * (a+b).choose b := by
        refine Nat.mul_le_mul (ih a ha _ ?_) (Nat.le_of_dvd (Nat.choose_pos (by omega)) hu)
        intro p hp
        exact ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      _ ≤ 4^a * 4^b := by
        have hhalf : a+b ≤ 2*b+1 := by dsimp [b] at *; omega
        exact Nat.mul_le_mul_left _ ((Nat.choose_le_choose b hhalf).trans (Nat.choose_middle_le_pow b))
      _ = 4^m := by rw [← pow_add, hab]

/-- Chebyshev's logarithmic bound for an arbitrary subset of the primes. -/
theorem prime_log_half (m : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ p ≤ m) :
    ∑ p ∈ s, Real.log (p : ℝ) ≤ (m : ℝ) * Real.log 4 := by
  have hp0 : 0 < (∏ p ∈ s, p : ℕ) := prod_pos fun p h => (hp p h).1.pos
  have hprod := prime_product_half m s hp
  have hlog := Real.log_le_log (by exact_mod_cast hp0 : (0 : ℝ) < ((∏ p ∈ s, p : ℕ) : ℝ))
    (by exact_mod_cast hprod : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ m)
  rw [Nat.cast_prod, Real.log_prod, Real.log_pow] at hlog
  · exact hlog
  · exact fun p h => Nat.cast_ne_zero.mpr (hp p h).1.ne_zero

/-- The endpoint N=1 is allowed. The total cost is at most one logarithm
per admissible prime before dividing by 5N. -/
theorem tentProduct_error_linear {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ tent ((N+1)^2) - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) ∧
    tent ((N+1)^2) - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) ≤
      2 * ((N : ℝ)+1) * Real.log 4 := by
  let a := (N+1)^2
  let L := Real.log 4
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  let err := fun p : ℕ => 5 * (N : ℝ) * (tentLength a p * weight p) -
      (tentExponent N a p : ℝ) * Real.log (p : ℝ)
  have hterm : ∀ p ∈ tentPrimes a, 0 ≤ err p ∧ err p ≤ Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hp1,_⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hlog0 := Real.log_nonneg hp1R
    obtain ⟨he0, he1⟩ := tentExponent_error N hp
    dsimp [err, weight]
    rw [← mul_assoc (tentLength a p), ← mul_assoc, ← mul_assoc, ← sub_mul]
    exact ⟨mul_nonneg (sub_nonneg.mpr he0) hlog0,
      mul_le_of_le_one_left hlog0 (by linarith only [he1])⟩
  have heq : tent a - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) =
      (∑ p ∈ tentPrimes a, err p) / (5 * (N : ℝ)) := by
    rw [log_tentProduct, tent, ← mul_div_cancel_left₀
      (∑ p ∈ tentPrimes a, tentLength a p * weight p) (by positivity : 5 * (N : ℝ) ≠ 0),
      ← sub_div, mul_sum, ← sum_sub_distrib]
  change 0 ≤ tent a - _ ∧ tent a - _ ≤ _
  rw [heq]
  refine ⟨div_nonneg (sum_nonneg (fun p hp => (hterm p hp).1)) (by positivity), ?_⟩
  have htheta : ∑ p ∈ tentPrimes a, Real.log (p : ℝ) ≤ 5 * ((N : ℝ)+1)^2 * L := by
    have hp : ∀ p ∈ tentPrimes a, Nat.Prime p ∧ p ≤ 5*a := by
      intro p hp
      obtain ⟨hm,hpr,_⟩ := mem_filter.mp hp
      exact ⟨hpr, (mem_Icc.mp hm).2⟩
    simpa [a, L] using prime_log_half (5*a) (tentPrimes a) hp
  calc
    _ ≤ (∑ p ∈ tentPrimes a, Real.log (p : ℝ)) / (5 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun p hp => (hterm p hp).2)) (by positivity)
    _ ≤ 5 * ((N : ℝ)+1)^2 * L / (5 * (N : ℝ)) := div_le_div_of_nonneg_right htheta (by positivity)
    _ ≤ 2 * ((N : ℝ)+1) * L := by
      rw [div_le_iff₀ (by positivity : 0 < 5 * (N : ℝ))]
      have h := mul_le_mul_of_nonneg_right
        (show 5 * ((N : ℝ)+1)^2 ≤ 2 * ((N : ℝ)+1) * (5 * (N : ℝ)) by nlinarith) hL
      linarith only [h]

/-- Convenient common logarithmic bound for the discretization errors. -/
theorem tentProduct_error {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ tent ((N+1)^2) - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) ∧
    tent ((N+1)^2) - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) ≤
      2 * ((N : ℝ)+1) * Real.log (5 * ((N : ℝ)+1)^2) := by
  obtain ⟨hl, hu⟩ := tentProduct_error_linear hN
  refine ⟨hl, hu.trans ?_⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by nlinarith)) (by positivity)

theorem tentProduct_factorization (N p : ℕ) :
    (tentProduct N).factorization p = if p ∈ tentPrimes ((N+1)^2) then
      tentExponent N ((N+1)^2) p else 0 := by
  rw [tentProduct, Nat.factorization_prod_apply]
  · by_cases hp : p ∈ tentPrimes ((N+1)^2)
    · rw [if_pos hp, sum_eq_single_of_mem p hp]
      · exact Nat.factorization_pow_self (mem_filter.mp hp).2.1
      · intro q hq hqp
        rw [(mem_filter.mp hq).2.1.factorization_pow, Finsupp.single_apply, if_neg hqp]
    · rw [if_neg hp]
      apply sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun he => hp (he ▸ hq)
      rw [(mem_filter.mp hq).2.1.factorization_pow, Finsupp.single_apply, if_neg hqp]
  · intro q hq
    exact pow_ne_zero _ (mem_filter.mp hq).2.1.ne_zero

/-- The first term of Legendre's formula alone pays every prescribed exponent. -/
theorem tentExponent_le_div (N a : ℕ) {p : ℕ} (hp : 0 < p) :
    tentExponent N a p ≤ 4 * N * a / p := by
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  refine le_of_mul_le_mul_right ?_ hp
  rw [mul_assoc, ← pow_two]
  have hlen : 5 * min p a - p ≤ 4 * a := by omega
  calc
    _ ≤ N * (5 * min p a - p) * (p - 1) := Nat.div_mul_le_self _ _
    _ ≤ N * (4 * a) * p := by gcongr; omega
    _ = _ := by ring

/-- A genuine factorial divisor, with the same cubic scale for all primes. -/
theorem tentProduct_dvd_factorial (N : ℕ) :
    tentProduct N ∣ Nat.factorial (4 * N * (N+1)^2) := by
  apply (Nat.factorization_le_iff_dvd (tentProduct_pos N).ne' (Nat.factorial_ne_zero _)).mp
  intro p
  rw [tentProduct_factorization]
  split
  · next hp =>
    have hpr := (mem_filter.mp hp).2.1
    let m := 4 * N * (N+1)^2
    refine (tentExponent_le_div N ((N+1)^2) hpr.pos).trans ?_
    rw [Nat.factorization_factorial hpr (show Nat.log p m < Nat.log p m + 2 by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p m + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa only [pow_one] using
      (single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) hmem)
  · exact Nat.zero_le _

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- The discrete upper endpoint can overshoot p by at most 2√p.
The lower endpoint has the favorable rounding direction. -/
theorem prefixKernel_le_tentLength (N p : ℕ) (hp : 1 ≤ p) :
    (prefixKernel N p : ℝ) ≤ tentLength ((N+1)^2) p + 2 * Real.sqrt p := by
  let u := min N (Nat.sqrt (p - 1))
  let v := Nat.sqrt ((p - 1) / 5)
  have hU : u^2 ≤ p - 1 := Nat.le_sqrt'.mp (min_le_right _ _)
  have hU' : (u : ℝ)^2 + 1 ≤ (p : ℝ) := by exact_mod_cast (show u^2+1 ≤ p by omega)
  have hs : (u : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith only [hU'])
  have hupper : (((u+1)^2 : ℕ) : ℝ) ≤
      min (p : ℝ) (((N+1)^2 : ℕ) : ℝ) + 2 * Real.sqrt p := by
    conv_rhs => rw [← min_add_add_right]
    apply le_min
    · push_cast
      linarith only [hU', hs]
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right (min_le_left _ _) 1) 2
  have hv : (p-1)/5 < (v+1)^2 := Nat.lt_succ_sqrt' _
  have hlower : (p : ℝ) / 5 ≤ (((v+1)^2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    exact_mod_cast (show p ≤ (v+1)^2 * 5 by omega)
  change ((((u+1)^2 - (v+1)^2 : ℕ)) : ℝ) ≤ _
  unfold tentLength
  rcases le_total ((v+1)^2) ((u+1)^2) with h | h
  · rw [Nat.cast_sub h]
    apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    linarith only [hlower, hupper]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact add_nonneg (le_max_left _ _) (by positivity)

private theorem telescoping_sqrt (m : ℕ) :
    (∑ p ∈ Icc 1 m, (Real.sqrt p - Real.sqrt ((p-1 : ℕ) : ℝ))) = Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), ih, Nat.add_sub_cancel]
    ring

private theorem root_weight_le {p : ℕ} (hp : 2 ≤ p) {z : ℝ} (hz : (p : ℝ) ≤ z) :
    weight p * (2 * Real.sqrt p) ≤
      4 * Real.log z * (Real.sqrt p - Real.sqrt ((p-1 : ℕ) : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpos := zero_lt_one.trans_le hp1
  have hw : weight p ≤ (1 / p) * Real.log z :=
    mul_le_mul (dwork_artinHasse_second_ghost_slope hp).1.2.le
      (Real.log_le_log hpos hz) (Real.log_nonneg hp1) (by positivity)
  have hdiff : 1 ≤ 2 * Real.sqrt p * (Real.sqrt p - Real.sqrt ((p-1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    nlinarith only [Real.sq_sqrt hpos.le, Real.sq_sqrt (sub_nonneg.mpr hp1),
      sq_nonneg (Real.sqrt p - Real.sqrt ((p : ℝ) - 1))]
  have hroot : 0 < Real.sqrt p := by positivity
  calc
    _ ≤ (1 / p * Real.log z) * (2 * Real.sqrt p) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (2 * Real.log z / Real.sqrt p) * 1 := by
      field_simp
      rw [Real.sq_sqrt hpos.le, mul_comm]
    _ ≤ (2 * Real.log z / Real.sqrt p) *
          (2 * Real.sqrt p * (Real.sqrt p - Real.sqrt ((p-1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiff (div_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg (hp1.trans hz))) hroot.le)
    _ = _ := by field_simp; ring

/-- The rounding errors telescope over the integers, without any estimate
for the distribution of the primes. -/
theorem weight_root_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ tentPrimes (N^2), weight p * (2 * Real.sqrt p)) ≤
      12 * (N : ℝ) * Real.log (5*(N : ℝ)^2) := by
  let z := 5 * (N : ℝ)^2
  have hz : 1 ≤ z := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold z
    nlinarith
  let f (p : ℕ) := 4 * Real.log z * (Real.sqrt p - Real.sqrt ((p-1 : ℕ) : ℝ))
  calc
    _ ≤ ∑ p ∈ tentPrimes (N^2), f p := by
      refine sum_le_sum (fun p hp => ?_)
      obtain ⟨hpI,hp',_⟩ := mem_filter.mp hp
      have hzp : (p : ℝ) ≤ z := by unfold z; exact_mod_cast (mem_Icc.mp hpI).2
      exact root_weight_le hp'.two_le hzp
    _ ≤ ∑ p ∈ Icc 1 (5*N^2), f p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => ?_)
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hz))
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)))
    _ ≤ _ := by
      unfold f
      rw [← mul_sum, telescoping_sqrt]
      have hs : Real.sqrt ((5*N^2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        push_cast
        exact ⟨by positivity, by nlinarith [sq_nonneg (N : ℝ)]⟩
      refine (mul_le_mul_of_nonneg_left hs
        (mul_nonneg (by norm_num) (Real.log_nonneg hz))).trans_eq ?_
      unfold z
      ring

/-- Summing the rounding errors costs O(N log N), by telescoping square roots
over the integers. No prime counting estimate is needed. -/
theorem discrete_le_tent (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) ≤
      tent ((N+1)^2) + 12 * (N : ℝ) * Real.log (5*(N : ℝ)^2) := by
  have hw (p : ℕ) (hp : p.Prime) : 0 ≤ weight p :=
    mul_nonneg (dwork_artinHasse_second_ghost_slope hp.two_le).1.1.le
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have ht : prefixPrimes N ⊆ tentPrimes ((N+1)^2) := by
    have hsq : N^2 ≤ (N+1)^2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
    intro p hp
    obtain ⟨hpI,hp'⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hpI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,hp'⟩
  calc
    _ ≤ ∑ p ∈ prefixPrimes N, (tentLength ((N+1)^2) p * weight p +
          weight p * (2 * Real.sqrt p)) := by
      refine sum_le_sum (fun p hp => ?_)
      have hp' := (mem_filter.mp hp).2.1
      have h := mul_le_mul_of_nonneg_left (prefixKernel_le_tentLength N p hp'.one_le)
        (hw p hp')
      rw [mul_add, mul_comm (weight p) (tentLength _ _)] at h
      exact h
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add ?_ (weight_root_sum N hN)
      refine sum_le_sum_of_subset_of_nonneg ht (fun p hp _ => ?_)
      exact mul_nonneg (le_max_left _ _) (hw p (mem_filter.mp hp).2.1)

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- For the reverse estimate, rounding the upper endpoint is favorable.
The lower endpoint is at most p/5 + 2√p, even for primes beyond 5N². -/
theorem tentLength_le_prefixKernel (N p : ℕ) (hp : 1 ≤ p) :
    tentLength ((N+1)^2) p ≤ (prefixKernel N p : ℝ) + 2 * Real.sqrt p := by
  let u := min N (Nat.sqrt (p - 1))
  let v := Nat.sqrt ((p - 1) / 5)
  have hupper : min (p : ℝ) (((N+1)^2 : ℕ) : ℝ) ≤ (((u+1)^2 : ℕ) : ℝ) := by
    unfold u
    rcases le_total N (Nat.sqrt (p - 1)) with h | h
    · rw [min_eq_left h]
      exact min_le_right _ _
    · rw [min_eq_right h]
      apply min_le_of_left_le
      have h1 : p - 1 < (Nat.sqrt (p - 1) + 1)^2 := Nat.lt_succ_sqrt' _
      exact_mod_cast (show p ≤ (Nat.sqrt (p - 1) + 1)^2 by omega)
  have hv : v^2 ≤ (p - 1) / 5 := Nat.sqrt_le' _
  have hv' : 5 * (v : ℝ)^2 ≤ (p : ℝ) := by exact_mod_cast (show 5*v^2 ≤ p by omega)
  have hroot : 2 * (v : ℝ) ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by linarith only [hv', sq_nonneg (v : ℝ)])
  have hp' : (1 : ℝ) ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast hp)
  have hlower : (((v+1)^2 : ℕ) : ℝ) ≤ (p : ℝ) / 5 + 2 * Real.sqrt p := by
    push_cast
    linarith only [hv', hroot, hp']
  have hsub : (((u+1)^2 : ℕ) : ℝ) ≤ (prefixKernel N p : ℝ) + (((v+1)^2 : ℕ) : ℝ) := by
    exact_mod_cast (show (u+1)^2 ≤ (u+1)^2 - (v+1)^2 + (v+1)^2 by omega)
  exact max_le (by positivity) (by linarith only [hupper, hlower, hsub])

/-- Extending the discrete sum to all primes at the continuous cutoff adds
zero, because no n ≤ N can reach a prime above 5N². -/
theorem prefix_sum_extend (N : ℕ) :
    (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) =
      ∑ p ∈ tentPrimes ((N+1)^2), weight p * (prefixKernel N p : ℝ) := by
  have hsub : prefixPrimes N ⊆ tentPrimes ((N+1)^2) := by
    intro p hp
    obtain ⟨hpI, hp'⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Icc.mp hpI
    have hsq : N^2 ≤ (N + 1)^2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, by omega⟩, hp'⟩
  refine sum_subset hsub (fun p hp hnp => ?_)
  obtain ⟨hpI, hp'⟩ := mem_filter.mp hp
  have hp1 : 1 ≤ p := (mem_Icc.mp hpI).1
  have hlarge : 5*N^2 < p := lt_of_not_ge (fun h =>
    hnp (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, h⟩, hp'⟩))
  rw [prefixKernel_eq_sum N p hp1]
  have hz : (Icc 1 N).filter (fun n => n^2 < p ∧ p ≤ 5*n^2) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun n hn => ?_)
    obtain ⟨hnI, _, hn'⟩ := mem_filter.mp hn
    have hs := Nat.pow_le_pow_left (mem_Icc.mp hnI).2 2
    omega
  rw [hz, sum_empty, mul_zero]

/-- The exact tent integral differs from the discrete mass by at most
O(N log N) in the reverse direction as well. -/
theorem tent_le_discrete (N : ℕ) (hN : 1 ≤ N) :
    tent ((N+1)^2) ≤ (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) +
      24 * (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2) := by
  rw [prefix_sum_extend]
  calc
    _ ≤ ∑ p ∈ tentPrimes ((N+1)^2),
        (weight p * (prefixKernel N p : ℝ) + weight p * (2 * Real.sqrt p)) := by
      refine sum_le_sum (fun p hp => ?_)
      have hpr := (mem_filter.mp hp).2.1
      have hw : 0 ≤ weight p := mul_nonneg
        (dwork_artinHasse_second_ghost_slope hpr.two_le).1.1.le
        (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      rw [← mul_add, mul_comm (tentLength _ _)]
      exact mul_le_mul_of_nonneg_left (tentLength_le_prefixKernel N p hpr.one_le) hw
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add le_rfl ((weight_root_sum (N+1) (by omega)).trans ?_)
      rw [Nat.cast_add, Nat.cast_one]
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_right (by linarith only [hN'])
        (Real.log_nonneg (by nlinarith [sq_nonneg (N : ℝ)]))

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- One integer product controls all square shells through N. -/
def TentProductBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    Real.log (tentProduct N : ℝ) ≤
      5 * (N : ℝ) * ((((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) + C * (N : ℝ) ^ (2 + δ)

/-- The two rounding operations together cost at most O(N log N) in the
normalized product. The upper estimate uses the favorable sign of the
lower-endpoint error. -/
theorem signed_tentProduct_error {N : ℕ} (hN : 1 ≤ N) :
    -(24 * (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2)) ≤
      (∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1) * excess n) -
        (Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) -
          (((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) ∧
    (∑ n ∈ Icc 1 N, (2 * (n : ℝ) + 1) * excess n) -
      (Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) -
        (((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) ≤
      16 * (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos := zero_lt_one.trans_le hn
  obtain ⟨hl,hu⟩ := tentProduct_error hN
  rw [signed_prefix_identity]
  constructor
  · linarith only [hl, tent_le_discrete N hN]
  · have hlog : Real.log (5 * (N : ℝ)^2) ≤ Real.log (5 * ((N : ℝ)+1)^2) :=
      Real.log_le_log (by positivity) (by nlinarith only [hn])
    have hlog₀ : 0 ≤ Real.log (5 * ((N : ℝ)+1)^2) := Real.log_nonneg (by nlinarith)
    linarith only [hu, discrete_le_tent N hN, mul_le_mul_of_nonneg_left hlog hpos.le,
      mul_le_mul_of_nonneg_right hn hlog₀]

theorem tent_log_growth {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2) ≤
      (Real.log 20 + 2/δ) * (N : ℝ) ^ (1 + δ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans_le hn
  have hlog : Real.log (5 * ((N : ℝ)+1)^2) ≤ (Real.log 20 + 2/δ) * (N : ℝ)^δ := by
    calc
      _ ≤ Real.log (20 * (N : ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 20 + 2 * Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        have h₁ := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20))
          (Real.one_le_rpow hn hδ.le)
        have h₂ := Real.log_le_rpow_div hn₀.le hδ
        simp only [div_eq_mul_inv] at h₂ ⊢
        linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left hlog hn₀.le).trans_eq ?_
  rw [Real.rpow_add hn₀, Real.rpow_one]
  ring

private theorem tent_normalize {N : ℕ} (hN : 1 ≤ N) (δ C : ℝ) :
    Real.log (tentProduct N : ℝ) ≤
      5 * (N : ℝ) * ((((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) + C * (N : ℝ) ^ (2 + δ) ↔
    Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) -
      (((N : ℝ)+1)^2 - 1) * Real.log 5 / 2 ≤ C/5 * (N : ℝ) ^ (1 + δ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity),
    show (2 : ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add hn (1 + δ), Real.rpow_one]
  ring_nf

theorem tentProductBound_implies_signed (h : TentProductBound) : SignedBound := by
  intro δ hδ
  obtain ⟨C,hC,hs⟩ := h δ hδ
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20)
  refine ⟨C/5 + 16 * (Real.log 20 + 2/δ), by positivity, fun N hN => ?_⟩
  have hb := (tent_normalize hN δ C).mp (hs N hN)
  linarith only [hb, (signed_tentProduct_error hN).2, tent_log_growth hδ hN]

theorem signed_implies_tentProductBound (h : SignedBound) : TentProductBound := by
  intro δ hδ
  obtain ⟨C,hC,hs⟩ := h δ hδ
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20)
  refine ⟨5 * (C + 24 * (Real.log 20 + 2/δ)), by positivity, fun N hN => ?_⟩
  apply (tent_normalize hN δ _).mpr
  linarith only [hs N hN, (signed_tentProduct_error hN).1, tent_log_growth hδ hN]

theorem tentProductBound_iff_signedBound : TentProductBound ↔ SignedBound :=
  ⟨tentProductBound_implies_signed, signed_implies_tentProductBound⟩

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Prime detection by integral determinants and interval LCMs -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- A cutoff depending only on the scale and the layer index. -/
def layerCut (N j : ℕ) := 5 * N * (N+1)^2 / j

/-- Number of layers whose cutoff includes the prime p. -/
def layerExponent (N p : ℕ) := min (4*N) (5*N*(N+1)^2 / p - N)

theorem layerCut_le {N j : ℕ} (hj : j ∈ Ioc N (5*N)) :
    layerCut N j ≤ 5 * (N+1)^2 := by
  apply Nat.div_le_of_le_mul
  calc
    _ = N * (5 * (N+1)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (mem_Ioc.mp hj).1.le

/-- Counting the lattice points under jp ≤ 5N(N+1)² includes equality at the cutoff. -/
theorem layer_count {N p : ℕ} (hp : 0 < p) :
    ((Ioc N (5*N)).filter (fun j => p ≤ layerCut N j)).card = layerExponent N p := by
  have he : (Ioc N (5*N)).filter (fun j => p ≤ layerCut N j) =
      Ioc N (min (5*N) (5*N*(N+1)^2 / p)) := by
    ext j
    simp only [mem_filter, mem_Ioc, le_min_iff, layerCut, Nat.le_div_iff_mul_le hp]
    by_cases hj : N < j
    · rw [Nat.le_div_iff_mul_le (show 0 < j by omega), Nat.mul_comm p j]
      tauto
    · simp [hj]
  rw [he, Nat.card_Ioc, layerExponent]
  omega

/-- Exchange the cutoff and prime sums. No rounding estimate enters this identity. -/
theorem layer_identity {N : ℕ} (_hN : 1 ≤ N) :
    (∑ j ∈ Ioc N (5*N), ∑ p ∈ (Icc 1 (layerCut N j)).filter
      (fun p => Nat.Prime p ∧ p%4 = 1), Real.log (p:ℝ)) =
      ∑ p ∈ tentPrimes ((N+1)^2), (layerExponent N p : ℝ) * Real.log (p:ℝ) := by
  calc
    _ = ∑ j ∈ Ioc N (5*N), ∑ p ∈ tentPrimes ((N+1)^2),
        if p ≤ layerCut N j then Real.log (p:ℝ) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have hcut := layerCut_le hj
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_Icc, tentPrimes]
      exact ⟨fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨⟨h₁,h₂.trans hcut⟩,h₃⟩,h₂⟩,
        fun ⟨⟨⟨h₁,_⟩,h₃⟩,h₂⟩ => ⟨⟨h₁,h₂⟩,h₃⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp0 : 0 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
      rw [← sum_filter, sum_const, layer_count hp0, nsmul_eq_mul]

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- Dropping the Dwork correction gives this ordinary truncated quotient. -/
theorem layerExponent_eq_quotient {N p : ℕ} (hp : p ∈ tentPrimes ((N+1)^2)) :
    layerExponent N p = N * (5 * min p ((N+1)^2) - p) / p := by
  have hp' := (mem_filter.mp hp).2.1.pos
  rw [layerExponent, Nat.mul_sub, Nat.mul_comm N p, Nat.sub_mul_div]
  have he (a : ℕ) : N * (5 * a) = 5 * N * a := by ring
  rw [he]
  rcases le_total p ((N+1)^2) with h | h
  · rw [min_eq_left h, Nat.mul_div_cancel _ hp']
    have hd : 5*N ≤ 5*N*(N+1)^2 / p :=
      (Nat.le_div_iff_mul_le hp').mpr (Nat.mul_le_mul_left _ h)
    omega
  · rw [min_eq_right h]
    have hd : 5*N*(N+1)^2 / p ≤ 5*N := by
      have := Nat.div_le_div_right (c := p) (Nat.mul_le_mul_left (5*N) h)
      rwa [Nat.mul_div_cancel _ hp'] at this
    omega

/-- For p > N the quotient before correction falls by at most four units.
For smaller p the elementary bound 4N always suffices. -/
theorem layer_exponent_gap {N p : ℕ} (hp : p ∈ tentPrimes ((N+1)^2)) :
    tentExponent N ((N+1)^2) p ≤ layerExponent N p ∧
    layerExponent N p ≤ tentExponent N ((N+1)^2) p + (if p ≤ N then 4*N else 4) := by
  have hp' := (mem_filter.mp hp).2.1.pos
  let m := N * (5 * min p ((N+1)^2) - p)
  let g := m * (p-1) / p^2
  have hm : m ≤ 4*N*p := by
    calc
      _ ≤ N * (4*p) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hg : g * p^2 ≤ m * (p-1) := Nat.div_mul_le_self _ _
  have hless : m * (p-1) < p^2 * (g+1) :=
    Nat.lt_mul_div_succ _ (pow_pos hp' _)
  rw [layerExponent_eq_quotient hp]
  change g ≤ m / p ∧ m / p ≤ g + _
  constructor
  · apply (Nat.le_div_iff_mul_le hp').mpr
    apply le_of_mul_le_mul_right _ hp'
    rw [mul_assoc, ← pow_two]
    exact hg.trans (Nat.mul_le_mul_left m (Nat.sub_le p 1))
  · split
    · have hquot := Nat.div_le_div_right (c := p) hm
      rw [Nat.mul_div_cancel _ hp'] at hquot
      exact hquot.trans (Nat.le_add_left _ _)
    · next h =>
      have hm' : m ≤ 4*p^2 := hm.trans (by
        rw [pow_two, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have hmul : m * p = m * (p-1) + m := by
        rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
      have hquo : m / p < g + 4 + 1 := by
        apply (Nat.div_lt_iff_lt_mul hp').mpr
        apply lt_of_mul_lt_mul_right _ hp'.le
        linarith only [hmul, hm', hless]
      omega

/-- Chebyshev's estimate gives quadratic cost for passing to uncorrected layers. -/
theorem layer_log_bounds_quadratic {N : ℕ} (hN : 1 ≤ N) :
    Real.log (tentProduct N : ℝ) ≤
      (∑ p ∈ tentPrimes ((N+1)^2), (layerExponent N p : ℝ) * Real.log (p : ℝ)) ∧
    (∑ p ∈ tentPrimes ((N+1)^2), (layerExponent N p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log (tentProduct N : ℝ) + 100 * (N : ℝ)^2 * Real.log 4 := by
  let S := tentPrimes ((N+1)^2)
  let L := Real.log 4
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hp1 (p : ℕ) (hp : p ∈ S) : (1 : ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp hp).2.1.one_le
  have hsmall : (∑ p ∈ S.filter (fun p => p ≤ N), Real.log (p : ℝ)) ≤ (N : ℝ) * L := by
    apply prime_log_half
    intro p hp
    obtain ⟨hm,hle⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hm).2.1, hle⟩
  have hbig : (∑ p ∈ S.filter (fun p => ¬ p ≤ N), Real.log (p : ℝ)) ≤ 5 * ((N : ℝ)+1)^2 * L := by
    have h := prime_log_half (5 * (N+1)^2) (S.filter (fun p => ¬ p ≤ N)) (by
      intro p hp
      obtain ⟨hm,hpr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact ⟨hpr, (mem_Icc.mp hm).2⟩)
    push_cast at h
    exact h
  rw [log_tentProduct]
  constructor
  · refine sum_le_sum (fun p hp => ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (layer_exponent_gap hp).1)
      (Real.log_nonneg (hp1 p hp))
  · rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ S, if p ≤ N then 4 * (N : ℝ) * Real.log (p : ℝ) else 4 * Real.log (p : ℝ) := by
        refine sum_le_sum (fun p hp => ?_)
        have hgap := (layer_exponent_gap hp).2
        rw [← sub_mul]
        split
        · next h =>
          rw [if_pos h] at hgap
          exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (by exact_mod_cast hgap))
            (Real.log_nonneg (hp1 p hp))
        · next h =>
          rw [if_neg h] at hgap
          exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (by exact_mod_cast hgap))
            (Real.log_nonneg (hp1 p hp))
      _ ≤ 4 * (N : ℝ) * ((N : ℝ) * L) + 4 * (5 * ((N : ℝ)+1)^2 * L) := by
        rw [sum_ite, ← mul_sum, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (mul_le_mul_of_nonneg_left hbig (by positivity))
      _ ≤ _ := by
        have hcomp : 4 * (N : ℝ)^2 + 20 * ((N : ℝ)+1)^2 ≤ 100 * (N : ℝ)^2 := by
          nlinarith [sq_nonneg ((N : ℝ)-1)]
        change _ ≤ 100 * (N : ℝ)^2 * L
        linarith only [mul_le_mul_of_nonneg_right hcomp hL]

/-- Convenience bound with a common logarithm for subsequent estimates. -/
theorem layer_log_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (tentProduct N : ℝ) ≤
      (∑ p ∈ tentPrimes ((N+1)^2), (layerExponent N p : ℝ) * Real.log (p : ℝ)) ∧
    (∑ p ∈ tentPrimes ((N+1)^2), (layerExponent N p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log (tentProduct N : ℝ) + 100 * (N : ℝ)^2 * Real.log (5 * ((N : ℝ)+1)^2) := by
  obtain ⟨hl, hh⟩ := layer_log_bounds_quadratic hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨hl, hh.trans (add_le_add_right ?_ _)⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by nlinarith)) (by positivity)

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- Intersect the interval LCM with the product of the integral norms j²+1.
This integer uses no primality test or list of split primes. -/
def splitLCM (m : ℕ) : ℕ :=
  Nat.gcd ((Icc 1 m).lcm id) (Ratios.rootProduct m)

theorem splitLCM_pos (m : ℕ) : 0 < splitLCM m :=
  Nat.gcd_pos_of_pos_right _ (Ratios.rootProduct_pos m)

/-- All odd primes up to m are detected exactly, including the right endpoint. -/
theorem dvd_splitLCM_iff {m p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpm : p ≤ m) :
    p ∣ splitLCM m ↔ p % 4 = 1 := by
  have hl : p ∣ (Icc 1 m).lcm id := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.one_le, hpm⟩)
  rw [splitLCM, Nat.dvd_gcd_iff, and_iff_right hl, Ratios.dvd_rootProduct_iff hp hp2 hpm]

noncomputable section

private theorem splitLCM_log_sum (m : ℕ) :
    Real.log (splitLCM m : ℝ) =
      ∑ p ∈ (splitLCM m).primeFactors, Real.log ((p ^ (splitLCM m).factorization p : ℕ) : ℝ) := by
  have hprod : (∏ p ∈ (splitLCM m).primeFactors, p ^ (splitLCM m).factorization p) =
      splitLCM m := Nat.factorization_prod_pow_eq_self (splitLCM_pos m).ne'
  rw [← Real.log_prod, ← Nat.cast_prod, hprod]
  intro p hp
  exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem splitLCM_log_lower (m : ℕ) :
    (∑ p ∈ (Icc 1 m).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) ≤
      Real.log (splitLCM m : ℝ) := by
  have hsub : (Icc 1 m).filter (fun p => p.Prime ∧ p % 4 = 1) ⊆
      (splitLCM m).primeFactors := by
    intro p hp
    obtain ⟨hi,hpr,hmod⟩ := mem_filter.mp hp
    have h2 := hpr.two_le
    have hdiv := (dvd_splitLCM_iff hpr (by omega) (mem_Icc.mp hi).2).mpr hmod
    exact Nat.mem_primeFactors.mpr ⟨hpr,hdiv,(splitLCM_pos _).ne'⟩
  rw [splitLCM_log_sum]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)).trans ?_
  · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  refine sum_le_sum (fun p hp => ?_)
  obtain ⟨hpr,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
  have hpow := Nat.pow_le_pow_right hpr.pos ((hpr.dvd_iff_one_le_factorization hne).mp hdiv)
  rw [pow_one] at hpow
  exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpow)

/-- Every prime power in an interval LCM divides one of its entries. -/
private theorem interval_lcm_power {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 m) :
    p ^ (s.lcm id).factorization p ≤ m := by
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | @insert a s _ ih =>
    have ha := mem_Icc.mp (hs (mem_insert_self a s))
    have hs' : s ⊆ Icc 1 m := fun x hx => hs (mem_insert_of_mem hx)
    have hl : s.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
      (fun x hx => Nat.ne_of_gt (mem_Icc.mp (hs' hx)).1)
    have ha' : a ≠ 0 := Nat.ne_of_gt ha.1
    rw [lcm_insert]
    change p ^ (Nat.lcm a (s.lcm id)).factorization p ≤ m
    rw [Nat.factorization_lcm ha' hl, Finsupp.sup_apply]
    rcases le_total (a.factorization p) ((s.lcm id).factorization p) with h|h
    · rw [sup_eq_right.mpr h]
      exact ih hs'
    · rw [sup_eq_left.mpr h]
      exact (Nat.le_of_dvd ha.1 ((hp.pow_dvd_iff_le_factorization ha').mpr le_rfl)).trans ha.2

private theorem splitLCM_power_le {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    p ^ (splitLCM m).factorization p ≤ m := by
  have hl : (Icc 1 m).lcm id ≠ 0 := lcm_ne_zero_iff.mpr
    (fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1)
  have hd : splitLCM m ∣ (Icc 1 m).lcm id := Nat.gcd_dvd_left _ _
  have he := (Nat.factorization_le_iff_dvd (splitLCM_pos m).ne' hl).mpr hd p
  exact (Nat.pow_le_pow_right hp.pos he).trans (interval_lcm_power hm hp _ (Subset.refl _))

/-- Only 2 and primes at most √m can contribute any extra multiplicity.
Each contributes at most log m, even counting its entire prime power. -/
theorem splitLCM_log_bounds (m : ℕ) :
    (∑ p ∈ (Icc 1 m).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) ≤
      Real.log (splitLCM m : ℝ) ∧
    Real.log (splitLCM m : ℝ) ≤
      (∑ p ∈ (Icc 1 m).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) +
        (Real.sqrt (m : ℝ) + 1) * Real.log (m : ℝ) := by
  refine ⟨splitLCM_log_lower m, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    simp [splitLCM, Ratios.rootProduct]
  let F := (splitLCM m).primeFactors
  let small := insert 2 (Icc 1 (Nat.sqrt m))
  let A := F ∩ small
  have hA : A ⊆ F := inter_subset_left
  have hbig (p : ℕ) (hp : p ∈ F \ A) :
      (p.Prime ∧ p ≤ m ∧ p % 4 = 1) ∧ (splitLCM m).factorization p = 1 := by
    obtain ⟨hF,hnot⟩ := mem_sdiff.mp hp
    have hs : p ∉ small := fun h => hnot (mem_inter.mpr ⟨hF,h⟩)
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hF
    have h2 := hpr.two_le
    simp only [small, mem_insert, mem_Icc, Nat.le_sqrt'] at hs
    have he : 1 ≤ (splitLCM m).factorization p := (hpr.dvd_iff_one_le_factorization hne).mp hd
    have hpow := splitLCM_power_le hm hpr
    have he1 : (splitLCM m).factorization p = 1 := by
      by_contra h
      have hsq := (Nat.pow_le_pow_right hpr.pos
        (by omega : 2 ≤ (splitLCM m).factorization p)).trans hpow
      omega
    rw [he1, pow_one] at hpow
    exact ⟨⟨hpr,hpow,(dvd_splitLCM_iff hpr (by omega) hpow).mp hd⟩,he1⟩
  rw [splitLCM_log_sum, ← sum_sdiff hA]
  apply add_le_add
  · calc
      _ = ∑ p ∈ F \ A, Real.log (p : ℝ) := by
        refine sum_congr rfl (fun p hp => ?_)
        rw [(hbig p hp).2, pow_one]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
        · intro p hp
          obtain ⟨hpr,hpm,hmod⟩ := (hbig p hp).1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,hpm⟩,hpr,hmod⟩
        · exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
  · refine (sum_le_card_nsmul _ _ (Real.log (m : ℝ)) (fun p hp => ?_)).trans ?_
    · have hpr := Nat.prime_of_mem_primeFactors (hA hp)
      exact Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _)
        (by exact_mod_cast splitLCM_power_le hm hpr)
    rw [nsmul_eq_mul]
    have hcount : A.card ≤ Nat.sqrt m + 1 := by
      refine (card_le_card (show A ⊆ small from inter_subset_right)).trans ?_
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_insert_le 2 (Icc 1 (Nat.sqrt m))
    have hsqrt : (Nat.sqrt m : ℝ) ≤ Real.sqrt m :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' m)
    have hc : (A.card : ℝ) ≤ (Nat.sqrt m : ℝ) + 1 := by exact_mod_cast hcount
    exact mul_le_mul_of_nonneg_right (hc.trans (by linarith only [hsqrt]))
      (Real.log_nonneg (by exact_mod_cast hm))

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset Filter

/-- The logarithmic estimate for a positive integer sequence at the integrated scale. -/
def LayerBound (U : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    Real.log (U N : ℝ) ≤
      5 * (N : ℝ) * ((((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) + C * (N : ℝ) ^ (2 + δ)

/-- An integer test for the same growth condition. For fixed d and N it suffices
to test the least natural b with N ≤ b^d. -/
def IntegerBound (U : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ A : ℕ, ∀ N : ℕ, A ≤ N → ∀ b : ℕ, N ≤ b^d →
    U N ^ 2 ≤ 5 ^ (5 * N * ((N+1)^2 - 1) + b * N^2)

/-- Logarithmic estimate restricted to the scales selected by Q. -/
def LayerBoundOn (Q : ℕ → Prop) (U : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → Q N →
    Real.log (U N : ℝ) ≤
      5 * (N : ℝ) * ((((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) + C * (N : ℝ) ^ (2 + δ)

/-- Integer test on the same selection of scales. -/
def IntegerBoundOn (Q : ℕ → Prop) (U : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ A : ℕ, ∀ N : ℕ, A ≤ N → Q N → ∀ b : ℕ, N ≤ b^d →
    U N ^ 2 ≤ 5 ^ (5 * N * ((N+1)^2 - 1) + b * N^2)

/-- Exact finite comparison, before taking any asymptotic limits. -/
theorem layer_integer_test_iff {U : ℕ → ℕ} (hu : ∀ N, 0 < U N) (N b : ℕ) :
    U N ^ 2 ≤ 5 ^ (5 * N * ((N+1)^2 - 1) + b * N^2) ↔
    Real.log (U N : ℝ) ≤ 5 * (N : ℝ) * ((((N : ℝ)+1)^2 - 1) * Real.log 5 / 2) +
      (b : ℝ) * (N : ℝ)^2 * (Real.log 5 / 2) := by
  have hp : (0 : ℝ) < U N := Nat.cast_pos.mpr (hu N)
  have hs : 1 ≤ (N+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast [Nat.cast_sub hs]
  constructor <;> intro h <;> linarith only [h]

private theorem layer_root_le_of_le_pow {N b d : ℕ} (hd : 1 ≤ d) (h : N ≤ b^d) :
    (N : ℝ) ^ (d : ℝ)⁻¹ ≤ (b : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h' : (N : ℝ) ≤ (b : ℝ) ^ d := by exact_mod_cast h
  refine (Real.rpow_le_rpow (by positivity) h' (inv_pos.mpr hd').le).trans_eq ?_
  rw [← Real.rpow_natCast, Real.rpow_rpow_inv (by positivity) hd'.ne']

private theorem layer_le_ceil_root_pow (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    N ≤ ⌈(N : ℝ) ^ (d : ℝ)⁻¹⌉₊ ^ d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((N : ℝ) ^ (d : ℝ)⁻¹)) d
  rw [← Real.rpow_mul_natCast (by positivity), inv_mul_cancel₀ hd'.ne', Real.rpow_one] at h
  exact_mod_cast h

theorem integerBoundOn_iff_layerBoundOn {Q : ℕ → Prop} {U : ℕ → ℕ} (hu : ∀ N, 0 < U N) :
    IntegerBoundOn Q U ↔ LayerBoundOn Q U := by
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  constructor
  · intro H δ hδ
    obtain ⟨e, he⟩ := exists_nat_one_div_lt hδ
    let d := e + 1
    have hd : 1 ≤ d := Nat.succ_pos e
    have hdδ : (d : ℝ)⁻¹ ≤ δ := by simpa [d, one_div] using he.le
    obtain ⟨A, hA⟩ := H d hd
    let B := ∑ j ∈ range A, |Real.log (U j : ℝ)|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨B + Real.log 5, by positivity, fun N hN hQ => ?_⟩
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hn₀ := zero_lt_one.trans_le hn
    by_cases ha : A ≤ N
    · let b := ⌈(N : ℝ) ^ (d : ℝ)⁻¹⌉₊
      have hb : (b : ℝ) ≤ 2 * (N : ℝ)^δ := by
        refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ (d : ℝ)⁻¹)).le.trans ?_
        linarith only [Real.rpow_le_rpow_of_exponent_le hn hdδ, Real.one_le_rpow hn hδ.le]
      refine ((layer_integer_test_iff hu N b).mp
        (hA N ha hQ b (layer_le_ceil_root_pow N hd))).trans (add_le_add_right ?_ _)
      rw [Real.rpow_add hn₀, Real.rpow_two]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hB) (by positivity))
      linarith only [mul_le_mul_of_nonneg_right hb
        (by positivity : 0 ≤ (N : ℝ)^2 * Real.log 5)]
    · have hsmall : Real.log (U N : ℝ) ≤ B :=
        (le_abs_self _).trans (single_le_sum (f := fun j => |Real.log (U j : ℝ)|)
          (fun _ _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge ha)))
      have hs : 0 ≤ ((N : ℝ)+1)^2 - 1 := by nlinarith
      exact hsmall.trans ((le_add_of_nonneg_right hl.le).trans
        ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn (by positivity))).trans
          (le_add_of_nonneg_left (by positivity))))
  · intro H d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    let ε := (d : ℝ)⁻¹ / 2
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨C, _, hC⟩ := H ε he
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
    obtain ⟨A, hA⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (2*C / Real.log 5)))
    refine ⟨max A 1, fun N hN hQ b hb => ?_⟩
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hc : 2 * C ≤ (N : ℝ)^ε * Real.log 5 := (div_le_iff₀ hl).mp (hA N (by omega))
    have hr : (N : ℝ)^ε * (N : ℝ)^ε ≤ (b : ℝ) := by
      rw [← Real.rpow_add hn, show ε + ε = (d : ℝ)⁻¹ by unfold ε; ring]
      exact layer_root_le_of_le_pow hd hb
    apply (layer_integer_test_iff hu N b).mpr
    refine (hC N (by omega) hQ).trans (add_le_add_right ?_ _)
    rw [Real.rpow_add hn, Real.rpow_two]
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N : ℝ)^2 * (N : ℝ)^ε),
      mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (N : ℝ)^2 * Real.log 5)]

theorem integerBound_iff_layerBound {U : ℕ → ℕ} (hu : ∀ N, 0 < U N) :
    IntegerBound U ↔ LayerBound U := by
  simpa [IntegerBoundOn, LayerBoundOn, IntegerBound, LayerBound] using
    (integerBoundOn_iff_layerBoundOn (Q := fun _ => True) hu)

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

/-- A product of 4N integers. Each is computed by an interval LCM, a determinant
of integral two by two blocks and a gcd. The indices never refer to primes. -/
def detLayers (N : ℕ) : ℕ :=
  ∏ j ∈ Ioc N (5*N), splitLCM (layerCut N j)

theorem detLayers_pos (N : ℕ) : 0 < detLayers N := prod_pos fun _ _ => splitLCM_pos _

theorem splitLCM_eq_det (m : ℕ) : splitLCM m =
    Nat.gcd ((Icc 1 m).lcm id) (Ratios.rootMatrix m).det.natAbs := by
  rw [Ratios.det_rootMatrix, Int.natAbs_natCast]
  rfl

private theorem layer_error {N j : ℕ} (hN : 1 ≤ N) (hj : j ∈ Ioc N (5*N)) :
    (Real.sqrt (layerCut N j : ℝ) + 1) * Real.log (layerCut N j : ℝ) ≤
      6 * (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hj₁ := (mem_Ioc.mp hj).1
  have hp : 1 ≤ layerCut N j := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
    rw [one_mul]
    exact (mem_Ioc.mp hj).2.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hm : 0 < (layerCut N j : ℝ) := by exact_mod_cast hp
  have hm' : (layerCut N j : ℝ) ≤ 5 * ((N : ℝ)+1)^2 := by exact_mod_cast layerCut_le hj
  have hs : Real.sqrt (layerCut N j : ℝ) ≤ 5 * (N : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hlog := Real.log_le_log hm hm'
  exact mul_le_mul (by linarith only [hs,hn]) hlog (Real.log_nonneg (by exact_mod_cast hp))
    (by positivity)

/-- Explicit cost of removing the list of split primes. Both integer products
have exactly the same admissible leading term at precision N^(2+δ). -/
theorem detLayers_log_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (tentProduct N : ℝ) ≤ Real.log (detLayers N : ℝ) ∧
    Real.log (detLayers N : ℝ) ≤ Real.log (tentProduct N : ℝ) +
      124 * (N:ℝ)^2 * Real.log (5 * ((N:ℝ)+1)^2) := by
  unfold detLayers
  rw [Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (splitLCM_pos _).ne')]
  obtain ⟨hl, hu⟩ := layer_log_bounds hN
  rw [← layer_identity hN] at hl hu
  refine ⟨hl.trans (sum_le_sum fun j _ => (splitLCM_log_bounds _).1), ?_⟩
  let B := 6 * (N : ℝ) * Real.log (5 * ((N : ℝ)+1)^2)
  have hcomp (j : ℕ) (hj : j ∈ Ioc N (5*N)) :
      Real.log (splitLCM (layerCut N j) : ℝ) ≤
        (∑ p ∈ (Icc 1 (layerCut N j)).filter (fun p => p.Prime ∧ p % 4 = 1),
          Real.log (p : ℝ)) + B :=
    (splitLCM_log_bounds _).2.trans (add_le_add le_rfl (layer_error hN hj))
  apply (sum_le_sum hcomp).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, show 5*N-N = 4*N by omega]
  apply (add_le_add_left hu _).trans
  dsimp [B]
  push_cast
  exact le_of_eq (by ring)

/-- The determinant statistic has the correct leading term precisely when
the signed estimate holds. Its upper comparison includes all prime powers. -/
theorem detLayers_iff_signedBound : LayerBound detLayers ↔ SignedBound := by
  rw [← tentProductBound_iff_signedBound]
  constructor
  · intro h δ hδ
    obtain ⟨C,hC,hb⟩ := h δ hδ
    exact ⟨C,hC,fun N hn => (detLayers_log_bounds hn).1.trans (hb N hn)⟩
  · intro h δ hδ
    obtain ⟨C,hC,hb⟩ := h δ hδ
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20)
    refine ⟨C + 124 * (Real.log 20 + 2/δ), by positivity, fun N hn => ?_⟩
    have hp : (0 : ℝ) < N := by exact_mod_cast hn
    have he := mul_le_mul_of_nonneg_left (tent_log_growth hδ hn) hp.le
    have hbN := hb N hn
    have hpow : (N:ℝ) ^ (2+δ) = (N:ℝ) * (N:ℝ)^(1+δ) := by
      rw [show (2 : ℝ)+δ = 1+(1+δ) by ring, Real.rpow_add hp 1, Real.rpow_one]
    rw [hpow] at hbN ⊢
    linarith only [hbN, (detLayers_log_bounds hn).2, he]

theorem detLayers_integer_iff_signedBound : IntegerBound detLayers ↔ SignedBound :=
  (integerBound_iff_layerBound detLayers_pos).trans detLayers_iff_signedBound

theorem detLayers_integer_implies_RH_and_betaGRH (h : IntegerBound detLayers) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  signedBound_implies_RH_and_betaGRH (detLayers_integer_iff_signedBound.mp h)

end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Divisibility by a single factorial -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- The number of layers reaching d never exceeds the d-th quotient of the
common dividend. This holds for prime powers as well as for primes. -/
theorem layerExponent_le_div (N : ℕ) {d : ℕ} (hd : 0 < d) :
    layerExponent N d ≤ 4 * N * (N+1)^2 / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  unfold layerExponent
  rcases le_total d ((N+1)^2) with h|h
  · exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.mul_le_mul_left _ h)
  · refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans ?_
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr ((Nat.div_mul_le_self _ _).trans (by
      linarith only [Nat.mul_le_mul_left N h]))

/-- Even the extra prime powers in the determinant layers fit inside a single
factorial. Count the layers containing p^i, then sum Legendre's formula. -/
theorem detLayers_dvd_factorial (N : ℕ) :
    detLayers N ∣ Nat.factorial (4 * N * (N+1)^2) := by
  apply (Nat.factorization_le_iff_dvd (detLayers_pos N).ne' (Nat.factorial_ne_zero _)).mp
  intro p
  by_cases hp : Nat.Prime p
  · let m := 4 * N * (N+1)^2
    let e (j : ℕ) := (splitLCM (layerCut N j)).factorization p
    let b := Nat.log p m + (∑ j ∈ Ioc N (5*N), e j) + 1
    have hb : Nat.log p m < b := by unfold b; omega
    have hterm (j : ℕ) (hj : j ∈ Ioc N (5*N)) :
        e j ≤ ∑ i ∈ Ico 1 b, if p^i ≤ layerCut N j then 1 else 0 := by
      have heb : e j < b := by
        have h := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hj
        unfold b
        omega
      have hc : 1 ≤ layerCut N j := by
        apply (Nat.le_div_iff_mul_le (Nat.zero_le N |>.trans_lt (mem_Ioc.mp hj).1)).mpr
        rw [one_mul]
        exact (mem_Ioc.mp hj).2.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hpow : p^(e j) ≤ layerCut N j := splitLCM_power_le hc hp
      have hsub : Icc 1 (e j) ⊆ (Ico 1 b).filter (fun i => p^i ≤ layerCut N j) := by
        intro i hi
        obtain ⟨hi1, hie⟩ := mem_Icc.mp hi
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi1,hie.trans_lt heb⟩,
          (Nat.pow_le_pow_right hp.pos hie).trans hpow⟩
      rw [sum_boole]
      simpa only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_id] using card_le_card hsub
    rw [detLayers, Nat.factorization_prod_apply (fun _ _ => (splitLCM_pos _).ne'),
      Nat.factorization_factorial hp hb]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have hpi := pow_pos hp.pos i
    rw [sum_boole, layer_count hpi]
    exact layerExponent_le_div N hpi
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end F1.ThetaLinkModel.FixedFive.Multi

/-! ## The sparse integer criterion -/

namespace F1.ThetaLinkModel.FixedFive.Multi

/-- A prime-free integer inequality. Only perfect square prefix lengths are tested.
For each d, the threshold can depend on d. All matrix entries and all cutoffs
are fixed before any inequalities are posed. -/
def SparseDeterminantBound : Prop :=
  IntegerBoundOn (fun N => ∃ m : ℕ, N = m^2) detLayers

theorem sparseDeterminantBound_iff_signedBound : SparseDeterminantBound ↔ SignedBound := by
  unfold SparseDeterminantBound
  rw [integerBoundOn_iff_layerBoundOn detLayers_pos]
  constructor
  · intro h
    apply sparseSignedBound_iff_signedBound.mp
    intro δ hδ
    obtain ⟨C,hC,hb⟩ := h δ hδ
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20)
    refine ⟨C/5 + 16 * (Real.log 20 + 2/δ), by positivity, fun N hn hsq => ?_⟩
    have htest := (tent_normalize hn δ C).mp ((detLayers_log_bounds hn).1.trans (hb N hn hsq))
    unfold signedPrefix
    linarith only [htest, (signed_tentProduct_error hn).2, tent_log_growth hδ hn]
  · intro h δ hδ
    obtain ⟨C,hC,hb⟩ := detLayers_iff_signedBound.mpr h δ hδ
    exact ⟨C,hC,fun N hn _ => hb N hn⟩

/-- The new condition follows from the old pointwise factorial estimate. -/
theorem factorialBound_implies_sparseDeterminantBound (h : FactorialBound) :
    SparseDeterminantBound :=
  sparseDeterminantBound_iff_signedBound.mpr (factorialBound_implies_signedBound h)

theorem sparseDeterminantBound_implies_RH_and_betaGRH (h : SparseDeterminantBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  signedBound_implies_RH_and_betaGRH (sparseDeterminantBound_iff_signedBound.mp h)

/-- Fully expanded criterion. The assumption is the remaining arithmetic problem. -/
theorem square_layer_test_implies_RH_and_betaGRH
    (test : ∀ d : ℕ, 1 ≤ d → ∃ A : ℕ, ∀ N : ℕ, A ≤ N → (∃ m : ℕ, N = m^2) →
      ∀ b : ℕ, N ≤ b^d →
        (∏ j ∈ Finset.Ioc N (5*N), Nat.gcd
          ((Finset.Icc 1 (5*N*(N+1)^2 / j)).lcm id)
          (∏ i ∈ Finset.range (5*N*(N+1)^2 / j), (i^2 + 1))) ^ 2 ≤
          5 ^ (5 * N * ((N+1)^2 - 1) + b * N^2)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  sparseDeterminantBound_implies_RH_and_betaGRH test

end F1.ThetaLinkModel.FixedFive.Multi

/-!
# Cauchy evaluation and rank after reduction

The arguments work in all characteristics. In the cleared square kernel, cross
collisions are harmless provided each parameter list is separately injective.
For the rational kernel, disjointness ensures the denominators are units.
-/

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset Matrix Polynomial
variable {K : Type*} [Field K] {r L : ℕ}

/-- The polynomial kernel obtained by clearing the Cauchy denominators rowwise. -/
def clearedCauchy {R : Type*} [CommRing R] (x : Fin r → R) (y : Fin L → R) :
    Matrix (Fin r) (Fin L) R :=
  Matrix.of fun i j => ∏ t ∈ univ.erase j, (x i - y t)

/-- Cauchy evaluation, used with disjoint parameter lists. -/
def cauchy (x : Fin r → K) (y : Fin L → K) : Matrix (Fin r) (Fin L) K :=
  Matrix.of fun i j => (x i - y j)⁻¹

/-- Separate injectivity suffices. Even a collision between a row node
and a column node does not itself cause a rank drop after clearing. -/
theorem clearedCauchy_isUnit (x y : Fin r → K)
    (hx : Function.Injective x) (hy : Function.Injective y) : IsUnit (clearedCauchy x y) := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, injective_iff_map_eq_zero]
  intro v hv
  funext j
  let P : K[X] := ∑ a, C (v a) * ∏ t ∈ univ.erase a, (X - C (y t))
  have degP : P.natDegree ≤ r - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finset_prod_X_sub_C_eq_card, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
  have evalP (z : K) :
      P.eval z = ∑ a, (∏ t ∈ univ.erase a, (z - y t)) * v a := by
    simp only [P, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have hP : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx (fun i => ?_) ?_
    · rw [evalP]
      exact congrFun hv i
    · rw [Fintype.card_fin]
      have := j.isLt
      omega
  have he : P.eval (y j) = 0 := by rw [hP, eval_zero]
  rw [evalP, sum_eq_single_of_mem j (mem_univ j)] at he
  · have hprod : (∏ t ∈ univ.erase j, (y j - y t)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr (hy.ne (mem_erase.mp ht).1.symm)
    exact (mul_eq_zero.mp he).resolve_left hprod
  · intro a _ ha
    rw [prod_eq_zero (mem_erase.mpr ⟨ha.symm, mem_univ j⟩) (sub_self (y j)), zero_mul]

/-- A disjoint Cauchy sample with no repeated parameters has full square rank. -/
theorem cauchy_isUnit (x y : Fin r → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) : IsUnit (cauchy x y) := by
  have h : diagonal (fun i => ∏ j, (x i - y j)) * cauchy x y = clearedCauchy x y := by
    ext i j
    rw [diagonal_mul, ← prod_erase_mul univ (fun t => x i - y t) (mem_univ j)]
    exact mul_inv_cancel_right₀ (sub_ne_zero.mpr (hxy i j)) _
  have hu := clearedCauchy_isUnit x y hx hy
  rw [← h, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff] at hu
  exact (isUnit_iff_isUnit_det _).mpr hu.2

/-- For an arbitrary bivariate kernel, row and column parameter counts bound
the rank even after arbitrary (possibly zero) diagonal scalings. -/
theorem scaledKernel_rank_le (f : K → K → K) (x a : Fin r → K) (y b : Fin L → K) :
    Module.finrank K (matrixRowSpanSubmodule
      (Matrix.of fun i j => a i * (b j * f (x i) (y j)))) ≤
        min (Nat.card (Set.range x)) (Nat.card (Set.range y)) := by
  classical
  letI := Fintype.ofFinite (Set.range x)
  letI := Fintype.ofFinite (Set.range y)
  rw [matrixRowSpanSubmodule_eq_span_rows, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine le_min ?_ ?_
  · let v : Set.range x → Fin L → K := fun z j => b j * f z (y j)
    refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := K) v)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ (a i)
      (Submodule.subset_span (Set.mem_range_self (f := v) (Set.rangeFactorization x i)))
  · let T : (Set.range y → K) →ₗ[K] (Fin L → K) :=
      LinearMap.pi fun j => b j • LinearMap.proj (Set.rangeFactorization y j)
    refine le_trans (Submodule.finrank_mono ?_) ((LinearMap.finrank_range_le T).trans ?_)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ (a i)
        (LinearMap.mem_range_self T (fun z => f (x i) z))
    · rw [Module.finrank_pi]

/-- The project's row rank is at least the size of any nonsingular square sample. -/
theorem rank_ge_of_isUnit_submatrix (A : Matrix (Fin r) (Fin L) K)
    {m : ℕ} (u : Fin m → Fin r) (v : Fin m → Fin L)
    (h : IsUnit (A.submatrix u v)) :
    m ≤ Module.finrank K (matrixRowSpanSubmodule A) := by
  have hi : LinearIndependent K (fun i => A (u i)) := by
    apply LinearIndependent.of_comp (LinearMap.funLeft K K v)
    exact linearIndependent_rows_iff_isUnit.mpr h
  have he := finrank_span_eq_card hi
  rw [Fintype.card_fin] at he
  rw [← he, matrixRowSpanSubmodule_eq_span_rows]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨u i, rfl⟩

omit [Field K] in
private theorem distinctSample (x : Fin r → K) {m : ℕ} (hm : m ≤ Nat.card (Set.range x)) :
    ∃ u : Fin m → Fin r, Function.Injective (x ∘ u) := by
  classical
  letI := Fintype.ofFinite (Set.range x)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Set.range x)
    (by simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using hm)
  choose u hu using fun i => (e i).property
  refine ⟨u, ?_⟩
  intro i j hij
  apply e.injective
  exact Subtype.ext ((hu i).symm.trans (hij.trans (hu j)))

/-- Sharp rank for rectangular Cauchy samples with repetitions and nonzero
diagonal weights. Rank loss comes exactly from repeated parameter values. -/
theorem scaledCauchy_rank (x a : Fin r → K) (y b : Fin L → K)
    (hxy : ∀ i j, x i ≠ y j) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    Module.finrank K (matrixRowSpanSubmodule
      (Matrix.of fun i j => a i * (b j * (x i - y j)⁻¹))) =
        min (Nat.card (Set.range x)) (Nat.card (Set.range y)) := by
  refine le_antisymm (scaledKernel_rank_le (fun z w => (z - w)⁻¹) x a y b) ?_
  obtain ⟨u, hu⟩ := distinctSample x (min_le_left _ (Nat.card (Set.range y)))
  obtain ⟨v, hv⟩ := distinctSample y (min_le_right (Nat.card (Set.range x)) _)
  apply rank_ge_of_isUnit_submatrix _ u v
  have hu' : IsUnit (diagonal (a ∘ u)) := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun i _ => ha (u i)
  have hv' : IsUnit (diagonal (b ∘ v)) := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun j _ => hb (v j)
  have h := hu'.mul ((cauchy_isUnit (x ∘ u) (y ∘ v) hu hv
    (fun i j => hxy (u i) (v j))).mul hv')
  convert h using 1
  ext i j
  simp only [submatrix_apply, of_apply, diagonal_mul, mul_diagonal, Function.comp_apply, cauchy]
  rw [mul_comm (b (v j))]

/-- In particular this gives the exact unweighted Cauchy rank. -/
theorem cauchy_rank (x : Fin r → K) (y : Fin L → K) (hxy : ∀ i j, x i ≠ y j) :
    Module.finrank K (matrixRowSpanSubmodule (cauchy x y)) =
      min (Nat.card (Set.range x)) (Nat.card (Set.range y)) := by
  have he : cauchy x y = Matrix.of (fun i j => 1 * (1 * (x i - y j)⁻¹)) := by
    ext i j
    simp [cauchy]
  rw [he]
  exact scaledCauchy_rank x (fun _ => 1) y (fun _ => 1)
    hxy (fun _ => one_ne_zero) (fun _ => one_ne_zero)

/-- Disjoint nodes allow rowwise clearing without loss of rank. -/
theorem clearedCauchy_rank_of_disjoint (x : Fin r → K) (y : Fin L → K)
    (hxy : ∀ i j, x i ≠ y j) :
    Module.finrank K (matrixRowSpanSubmodule (clearedCauchy x y)) =
      min (Nat.card (Set.range x)) (Nat.card (Set.range y)) := by
  let d := fun i => ∏ j, (x i - y j)
  have hd : ∀ i, d i ≠ 0 := fun i =>
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hxy i j)
  have he : clearedCauchy x y = Matrix.of (fun i j => d i * (1 * (x i - y j)⁻¹)) := by
    ext i j
    simp only [clearedCauchy, of_apply, d, _root_.one_mul]
    rw [← prod_erase_mul univ (fun t => x i - y t) (mem_univ j),
      mul_inv_cancel_right₀ (sub_ne_zero.mpr (hxy i j))]
  rw [he]
  exact scaledCauchy_rank x d y (fun _ => 1) hxy hd (fun _ => one_ne_zero)

/-- Clearing before specialization produces a matrix over the original ring.
This includes both residue maps out of the Gaussian integers. -/
theorem clearedCauchy_map {R : Type*} [CommRing R] (θ : R →+* K)
    (x : Fin r → R) (y : Fin L → R) :
    (clearedCauchy x y).map θ = clearedCauchy (θ ∘ x) (θ ∘ y) := by
  ext i j
  simp [clearedCauchy, map_prod]

/-- Exact rank of an integral cleared Cauchy matrix after any field
specialization whose two parameter images are disjoint. -/
theorem clearedCauchy_map_rank {R : Type*} [CommRing R] (θ : R →+* K)
    (x : Fin r → R) (y : Fin L → R) (hxy : ∀ i j, θ (x i) ≠ θ (y j)) :
    Module.finrank K (matrixRowSpanSubmodule ((clearedCauchy x y).map θ)) =
      min (Nat.card (Set.range (θ ∘ x))) (Nat.card (Set.range (θ ∘ y))) := by
  rw [clearedCauchy_map]
  exact clearedCauchy_rank_of_disjoint _ _ hxy

/-! ## The opposite obstruction at large rank -/

/-- An evaluation depending on just one residue per row has rank at most
the field cardinality, even with arbitrary left and right linear mixing. -/
theorem scalar_mixing_rank_le [Fintype K] {s t : ℕ} (x : Fin s → K) (f : K → Fin t → K)
    (B : Matrix (Fin r) (Fin s) K) (D : Matrix (Fin t) (Fin L) K) :
    Module.finrank K (matrixRowSpanSubmodule (B * (Matrix.of fun i => f (x i)) * D)) ≤
      Fintype.card K := by
  let v : K → Fin L → K := fun z j => ∑ k, f z k * D k j
  rw [matrixRowSpanSubmodule_eq_span_rows, Matrix.mul_assoc]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := K) v)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h : (B * (Matrix.of (fun a => f (x a)) * D)) i = ∑ a, B i a • v (x a) := by
    ext j
    simp only [Matrix.mul_apply, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
  dsimp only
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (B i a)
    (Submodule.subset_span (Set.mem_range_self _))

/-- In particular the integral cleared kernel, even surrounded by two
arbitrary Gaussian matrices, cannot avoid this bound at a split prime. -/
theorem clearedCauchy_mixing_rank_le {p : ℕ} [Fact p.Prime] (θ : GaussianInt →+* ZMod p)
    {s t : ℕ} (x : Fin s → GaussianInt) (y : Fin t → GaussianInt)
    (B : Matrix (Fin r) (Fin s) GaussianInt) (D : Matrix (Fin t) (Fin L) GaussianInt) :
    Module.finrank (ZMod p) (matrixRowSpanSubmodule ((B * clearedCauchy x y * D).map θ)) ≤ p := by
  rw [Matrix.map_mul, Matrix.map_mul, clearedCauchy_map]
  have h := scalar_mixing_rank_le (θ ∘ x)
    (fun z j => ∏ k ∈ univ.erase j, (z - θ (y k))) (B.map θ) (D.map θ)
  rw [ZMod.card] at h
  exact h

/-- A rank ceiling at both conjugate places leaves at least half the
target rank missing whenever the target is at least twice that ceiling. -/
private theorem half_slope {n p R a b : ℕ} (hp : Nat.Prime p)
    (hnp : n ^ 2 < p) (hR : 2 * p ≤ R) (ha : a ≤ p) (hb : b ≤ p) :
    (n : ℝ)^2 / 2 * dworkSecondGhostSlope p ≤
      (((R - a) + (R - b) : ℕ) : ℝ) / (2 * (R : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by have := hp.pos; omega)
  calc
    _ ≤ (n : ℝ)^2 / 2 * (1 / p) :=
      mul_le_mul_of_nonneg_left (dwork_artinHasse_second_ghost_slope hp.two_le).1.2.le
        (by positivity)
    _ ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hp']
      linarith [show (n : ℝ)^2 < p by exact_mod_cast hnp]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (R : ℝ))]
      have h : (R : ℝ) ≤ (((R - a) + (R - b) : ℕ) : ℝ) :=
        by exact_mod_cast (show R ≤ (R - a) + (R - b) by omega)
      linarith

/-- A positive square shell forces large archimedean expenditure if every
split residue matrix has rank at most p. This applies in particular for
the target rank n³ when n ≥ 10. No assumption on the slope deficit is needed. -/
theorem scalar_seed_cost {n : ℕ} {hn : 5 ≤ n} {he : 0 < excess n}
    (P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n))
    (hr : 10 * n^2 ≤ P.r_rank)
    (h : ∀ p ∈ shell (n^2), ∀ [Fact (Nat.Prime p)] (θ : GaussianInt →+* ZMod p),
      Module.finrank (ZMod p)
        (matrixRowSpanSubmodule ((rawShtukaChainEval P.M_pool P.g).map θ)) ≤ p) :
    ((n : ℝ)^2 / 2 - (steps n : ℝ)) * (Real.log 5 / 2) ≤
      Real.log P.H_seed + P.spectralExcess := by
  let W := window n hn he
  let d : ℝ := ((steps n : ℝ) - (n : ℝ)^2 / 2) * mass (n^2)
  let P' : CMPaleyZygmundCodimPoolChainWitness W (Nat.log 5 n) :=
    { P with
      slopeDeficit := d
      codim_slope_lower := by
        dsimp only
        have hl : ((W.q ^ Nat.log 5 n : ℕ) : ℝ) *
            (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) - d =
            (n : ℝ)^2 / 2 * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) := by
          change (steps n : ℝ) * mass (n^2) - d = (n : ℝ)^2 / 2 * mass (n^2)
          unfold d
          ring
        rw [hl, ← Finset.sum_attach W.primes
          (fun p => dworkSecondGhostSlope p * Real.log (p : ℝ)), Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        obtain ⟨⟨hlp, hpu⟩, hp, hm⟩ := shell_spec (N := n^2) p.2
        haveI : Fact (Nat.Prime p.val) := ⟨hp⟩
        have hp2 : p.val ≠ 2 := by omega
        have hnorm := P.α_shell_norm _ p.2
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp.pos))
        exact half_slope hp hlp (by omega)
          (h _ p.2 (cmModAlphaRingHom hp hp2 hnorm))
          (h _ p.2 (cmModStarAlphaRingHom hp hp2 hnorm)) }
  have hbound := cmPaleyZygmundCodimPoolChain_margin_bound P'
  change (steps n : ℝ) * excess n ≤ Real.log P.H_seed + d + P.spectralExcess at hbound
  unfold d at hbound
  unfold excess at hbound he
  linarith [mul_nonneg (sq_nonneg (n : ℝ)) he.le]

/-- Specialization to the balanced target n³, with arbitrary Gaussian
mixing on both sides. Even allowing cross collisions cannot repair the cost. -/
theorem clearedCauchy_seed_cost {n : ℕ} {hn : 5 ≤ n} {he : 0 < excess n}
    (P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n))
    (h10 : 10 ≤ n) (hr : P.r_rank = rankSize n)
    {s t : ℕ} (x : Fin s → GaussianInt) (y : Fin t → GaussianInt)
    (B : Matrix (Fin P.N_pool) (Fin s) GaussianInt)
    (D : Matrix (Fin t) (Fin (P.L (Fin.last (steps n)))) GaussianInt)
    (h : rawShtukaChainEval P.M_pool P.g = B * clearedCauchy x y * D) :
    ((n : ℝ)^2 / 2 - (steps n : ℝ)) * (Real.log 5 / 2) ≤
      Real.log P.H_seed + P.spectralExcess := by
  apply scalar_seed_cost P
  · rw [hr, rankSize, show n ^ 3 = n * n ^ 2 by ring]
    exact Nat.mul_le_mul_right (n^2) h10
  · intro p _ _ θ
    rw [h]
    exact clearedCauchy_mixing_rank_le θ x y B D

end F1.ThetaLinkModel.FixedFive.Multi
