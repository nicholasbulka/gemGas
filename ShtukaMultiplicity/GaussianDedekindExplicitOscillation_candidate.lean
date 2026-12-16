import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import ShtukaMultiplicity.PolyaLambdaRingMultiplicity_candidate

/-!
# Unconditional Explicit Prime Oscillation & Real-Interval Sign Theorem for `ζ_ℚ(i)(s) = ζ(s) β(s)`

This active-frontier module discharges the **analytic zero-to-prime-oscillation producer** natively
and **100% unconditionally** in Lean 4.27 for the Hurwitz-decomposed Gaussian Dedekind zeta
function

`ζ_ℚ(i)(s) = ζ(s) · β(s) = ζ(0, s) · 4^(-s) (ζ(1/4, s) - ζ(3/4, s))`,

using **zero** arithmetic-tensor vocabulary, **zero** external auxiliary radix parameters, and
**zero** custom axioms.

## Main Results

1. **Intrinsic Gaussian von Mangoldt L-Series & Nonnegativity**
   (`gaussianVonMangoldt_nonneg`, `gaussianVonMangoldt_prime_dichotomy`,
   `LSeries_gaussianVonMangoldt_eq_neg_logDeriv`):
   The Gaussian von Mangoldt function `Λ_ℚ(i)(n) = (1 + χ₄(n)) Λ(n)` satisfies `Λ_ℚ(i)(n) ≥ 0`
   for **every** `n ∈ ℕ`, vanishes on all first-power inert primes `p ≡ 3 (mod 4)`, equals
   `2 log p` on all split primes `p ≡ 1 (mod 4)` (and on inert squares `p^2`), equals `log 2` at
   the ramified CM prime `2 = -i (1 + i)^2`, and satisfies
   `L(Λ_ℚ(i), s) = -ζ_ℚ(i)'(s) / ζ_ℚ(i)(s) = -ζ'(s)/ζ(s) - β'(s)/β(s)` for all `Re s > 1`.

2. **Unconditional No-Real-Zero / Strict Sign Theorem on `(0, 1)`**
   (`intrinsicBetaL_real_pos`, `riemannZeta_real_neg_on_Ioo`,
   `intrinsicGaussianDedekindZeta_real_neg_on_Ioo`):
   For every real `σ ∈ (0, 1)`, `β(σ) > 0`, `ζ(σ) < 0`, and `ζ_ℚ(i)(σ) = ζ(σ) β(σ) < 0`
   (with zero imaginary part). Consequently, `ζ_ℚ(i)` has **no real zeros** (no Siegel zeros)
   anywhere on `(0, 1)`: every hypothetical off-line zero `ρ₀` in `0 < Re ρ₀ < 1` has
   `Im ρ₀ ≠ 0` and occurs in a conjugate pair `(ρ₀, ρ̄₀)` matching the `x`-axis conjugate
   symmetry of the Absolute Shtuka.

3. **Unconditional Off-Line Zero `⟹` Chebyshev & First-Power Split-Prime Oscillation**
   (`offLineZero_forces_gaussianChebyshev_oscillation`,
   `offLineZero_forces_firstPower_splitPrime_oscillation`):
   If `ρ₀ ∈ ℂ` satisfies `1 / 2 < Re ρ₀ < 1` and `ζ_ℚ(i)(ρ₀) = 0`, then for **every**
   `σ₁ ∈ (1 / 2, Re ρ₀)` and **every** `N₀ ∈ ℕ`, there exists `N ≥ N₀` such that both the full
   Gaussian Chebyshev sum `Ψ_ℚ(i)(N) = ∑_{1 ≤ n ≤ N} Λ_ℚ(i)(n)` and the **pure first-power
   split-prime logarithmic sum** `Θ_split(N) = ∑_{p ≤ N, p prime, p ≡ 1 (4)} 2 log p` satisfy
   `|Ψ_ℚ(i)(N) - N| > N^σ₁` and `|Θ_split(N) - N| > N^σ₁`.
-/

namespace F1.ThetaLinkModel

open Complex Filter Topology MeasureTheory Set Finset ArithmeticFunction

noncomputable section

/-! ## Section 1. Parametric Mellin–Dirichlet Step-Integral Analyticity -/

private lemma aestronglyMeasurable_ofReal_cpow_Ioi (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * c)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul measurable_const)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht0.le]

/-- Master analyticity theorem for Mellin integrals `∫_{t > 1} S(t) t^(-(s + 1)) dt` of
measurable functions satisfying `‖S(t)‖ ≤ C · t^r` on `(1, ∞)`. -/
theorem differentiableOn_mellin_Ioi_of_norm_le_rpow
    {S : ℝ → ℂ} (hS_meas : Measurable S) {r C : ℝ} (hC : 0 ≤ C)
    (hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ C * t ^ r) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | r < s.re} := by
  intro s₀ hs₀
  rw [Set.mem_setOf_eq] at hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let ε : ℝ := (s₀.re - r) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℂ → ℝ → ℂ := fun s t => S t * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    S t * (((t : ℂ) ^ (-(s + 1)) * (Real.log t : ℂ)) * (-1 : ℂ))
  let B : ℝ → ℝ := fun t => ((C + 1) / ε) * t ^ (-1 - ε)
  have hae : ∀ᵐ t ∂μ, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    hS_meas.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    hS_meas.aestronglyMeasurable.mul
      (((aestronglyMeasurable_ofReal_cpow_Ioi (-(s₀ + 1))).mul
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
  have hF_int : Integrable (F s₀) μ := by
    have hint_dom : Integrable (fun t : ℝ => C * t ^ (r - (s₀.re + 1))) μ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
    refine hint_dom.mono' (hF_meas s₀) (hae.mono fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s₀ + 1)).re = -(s₀.re + 1) := by simp
    rw [hre]
    calc ‖S t‖ * t ^ (-(s₀.re + 1))
        ≤ (C * t ^ r) * t ^ (-(s₀.re + 1)) :=
          mul_le_mul_of_nonneg_right (hS_bound t ht) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ r * t ^ (-(s₀.re + 1))) := by ring
      _ = C * t ^ (r - (s₀.re + 1)) := by
          rw [← Real.rpow_add ht0, sub_eq_add_neg]
  have hB_int : Integrable B μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) zero_lt_one).const_mul ((C + 1) / ε)
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ ε, ‖F' s t‖ ≤ B t := by
    refine hae.mono fun t ht s hs => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hs_dist : |s.re - s₀.re| < ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      exact (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [Complex.sub_re] using hs)
    have hs_re : r + 2 * ε ≤ s.re := by
      have h1 := (abs_lt.mp hs_dist).1
      dsimp [ε] at h1 ⊢
      linarith
    have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht0.le hε
    dsimp [F', B]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg hlog_pos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hpow_mono : t ^ (-(s.re + 1)) ≤ t ^ (-(r + 2 * ε + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    have hC1 : C ≤ C + 1 := by linarith
    calc ‖S t‖ * (t ^ (-(s.re + 1)) * Real.log t)
        ≤ (C * t ^ r) * (t ^ (-(r + 2 * ε + 1)) * (t ^ ε / ε)) := by
          refine mul_le_mul (hS_bound t ht) ?_ (by positivity) (by positivity)
          exact mul_le_mul hpow_mono hlog_le hlog_pos (Real.rpow_nonneg ht0.le _)
      _ ≤ ((C + 1) * t ^ r) * (t ^ (-(r + 2 * ε + 1)) * (t ^ ε / ε)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht0.le _)
      _ = ((C + 1) / ε) * (t ^ r * t ^ ε * t ^ (-(r + 2 * ε + 1))) := by ring
      _ = ((C + 1) / ε) * t ^ (-1 - ε) := by
          congr 1
          rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
          congr 1; ring
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (F · t) (F' s t) s := by
    refine hae.mono fun t ht s _ => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hg : HasDerivAt (fun w : ℂ => -(w + 1)) (-1 : ℂ) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hh : HasDerivAt (fun y : ℂ => (t : ℂ) ^ y)
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ)) (-(s + 1)) :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl ht_ne)).hasDerivAt
    have hlog_eq : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
      (Complex.ofReal_log ht0.le).symm
    rw [hlog_eq] at hh
    exact (hh.comp s hg).const_mul (S t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hε) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound hB_int h_diff).2.differentiableAt

private lemma isOpen_re_gt (r : ℝ) : IsOpen {s : ℂ | r < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_re_gt (r : ℝ) : IsPreconnected {s : ℂ | r < s.re} := by
  have hconv : Convex ℝ {s : ℂ | r < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc r = (a + b) * r := by rw [hab, one_mul]
      _ = a * r + b * r := by ring
      _ < a * x.re + b * y.re := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [ zero_mul, zero_add ] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hy
          · have h1 : a * r < a * x.re := mul_lt_mul_of_pos_left hx ha'
            have h2 : b * r ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
            linarith
  exact hconv.isPreconnected

/-! ## Section 2. Unconditional No-Real-Zero / Strict Sign Theorem on `(0, 1)` -/

/-- Partial sums of `χ₄(k)` over `1 ≤ k ≤ n`. -/
def chi4PartialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (ZMod.χ₄ (k : ZMod 4) : ℝ)

private lemma chi4PartialSum_add_four (n : ℕ) :
    chi4PartialSum (n + 4) = chi4PartialSum n := by
  unfold chi4PartialSum
  have hsplit : Finset.Icc 1 (n + 4) =
      Finset.Icc 1 n ∪ {n + 1, n + 2, n + 3, n + 4} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1, n + 2, n + 3, n + 4} : Finset ℕ) := by
    rw [Finset.disjoint_right]
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk ⊢
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hfour : ∑ k ∈ ({n + 1, n + 2, n + 3, n + 4} : Finset ℕ),
      (ZMod.χ₄ (k : ZMod 4) : ℝ) = 0 := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    have hcast : ∀ m : ℕ, ((m : ℕ) : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := fun m => by
      have hm := (Nat.div_add_mod m 4).symm
      conv_lhs => rw [hm]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      simp [h4]
    rw [hcast (n + 1), hcast (n + 2), hcast (n + 3), hcast (n + 4)]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have e1 : (n + 1) % 4 = 1 := by omega
      have e2 : (n + 2) % 4 = 2 := by omega
      have e3 : (n + 3) % 4 = 3 := by omega
      have e4 : (n + 4) % 4 = 0 := by omega
      rw [e1, e2, e3, e4]
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      push_cast [v0, v1, v2, v3]; norm_num
    · have e1 : (n + 1) % 4 = 2 := by omega
      have e2 : (n + 2) % 4 = 3 := by omega
      have e3 : (n + 3) % 4 = 0 := by omega
      have e4 : (n + 4) % 4 = 1 := by omega
      rw [e1, e2, e3, e4]
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      push_cast [v0, v1, v2, v3]; norm_num
    · have e1 : (n + 1) % 4 = 3 := by omega
      have e2 : (n + 2) % 4 = 0 := by omega
      have e3 : (n + 3) % 4 = 1 := by omega
      have e4 : (n + 4) % 4 = 2 := by omega
      rw [e1, e2, e3, e4]
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      push_cast [v0, v1, v2, v3]; norm_num
    · have e1 : (n + 1) % 4 = 0 := by omega
      have e2 : (n + 2) % 4 = 1 := by omega
      have e3 : (n + 3) % 4 = 2 := by omega
      have e4 : (n + 4) % 4 = 3 := by omega
      rw [e1, e2, e3, e4]
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      push_cast [v0, v1, v2, v3]; norm_num
  linarith

private lemma chi4PartialSum_bounds (n : ℕ) :
    0 ≤ chi4PartialSum n ∧ chi4PartialSum n ≤ 1 := by
  have hmod : chi4PartialSum n = chi4PartialSum (n % 4) := by
    have hdiv : ∀ q r : ℕ, chi4PartialSum (r + 4 * q) = chi4PartialSum r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
          rw [show r + 4 * (q + 1) = (r + 4 * q) + 4 by omega, chi4PartialSum_add_four, ih]
    conv_lhs => rw [← Nat.mod_add_div n 4]
    exact hdiv (n / 4) (n % 4)
  rw [hmod]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rcases hcases with h | h | h | h <;> rw [h]
  · unfold chi4PartialSum; simp
  · unfold chi4PartialSum
    rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    push_cast [v1]; norm_num
  · unfold chi4PartialSum
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    push_cast [v1, v2]; norm_num
  · unfold chi4PartialSum
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast [v1, v2, v3]; norm_num

private lemma intrinsicChi4_ne_one_local : intrinsicChi4 ≠ 1 := by
  intro h
  have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
    have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
    simp [hv]
  rw [h] at h3
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h3
  norm_num at h3

/-- **Strict Positivity of the Dirichlet Beta Function on `(0, ∞)`**:
For every real `σ > 0`, `intrinsicBetaL (σ : ℂ)` is real (`im = 0`) and strictly positive (`re > 0`). -/
theorem intrinsicBetaL_real_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (intrinsicBetaL (σ : ℂ)).re ∧ (intrinsicBetaL (σ : ℂ)).im = 0 := by
  let S : ℝ → ℂ := fun t => (chi4PartialSum ⌊t⌋₊ : ℂ)
  let M : ℂ → ℂ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1))
  have hS_meas : Measurable S :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable chi4PartialSum).comp measurable_id.nat_floor)
  have hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t _
    rcases chi4PartialSum_bounds ⌊t⌋₊ with ⟨h0, h1⟩
    dsimp [S]
    rw [Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_zero, mul_one]
    exact h1
  have hM_diff : DifferentiableOn ℂ M {s : ℂ | 0 < s.re} :=
    differentiableOn_id.mul (differentiableOn_mellin_Ioi_of_norm_le_rpow hS_meas zero_le_one hS_bound)
  have hM_anal : AnalyticOnNhd ℂ M {s : ℂ | 0 < s.re} :=
    hM_diff.analyticOnNhd (isOpen_re_gt 0)
  have hBeta_anal : AnalyticOnNhd ℂ intrinsicBetaL {s : ℂ | 0 < s.re} :=
    ((DirichletCharacter.differentiable_LFunction intrinsicChi4_ne_one_local).differentiableOn).analyticOnNhd
      (isOpen_re_gt 0)
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → intrinsicBetaL s = M s := by
    intro s hs
    unfold intrinsicBetaL
    rw [DirichletCharacter.LFunction_eq_LSeries intrinsicChi4 hs]
    have hsum : LSeriesSummable (fun n => intrinsicChi4 n) s :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re intrinsicChi4 hs
    have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (intrinsicChi4 k : ℂ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_of_le atTop fun n => ?_
      have hcast : ∑ k ∈ Finset.Icc 1 n, (intrinsicChi4 k : ℂ) = (chi4PartialSum n : ℂ) := by
        unfold chi4PartialSum intrinsicChi4
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hcast]
      rcases chi4PartialSum_bounds n with ⟨h0, h1⟩
      rw [Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_zero, Real.norm_of_nonneg zero_le_one]
      exact h1
    rw [LSeries_eq_mul_integral (fun n => (intrinsicChi4 n : ℂ)) le_rfl (zero_lt_one.trans hs) hsum hbigO]
    dsimp [M, S]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 1
    unfold chi4PartialSum intrinsicChi4
    push_cast
    refine Finset.sum_congr rfl fun k _ => by simp
  have hev : intrinsicBetaL =ᶠ[𝓝 (2 : ℂ)] M := by
    filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact heq_gt1 s hs
  have heq_all := hBeta_anal.eqOn_of_preconnected_of_eventuallyEq hM_anal
    (isPreconnected_re_gt 0) (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev
  have hσ_eq : intrinsicBetaL (σ : ℂ) = M (σ : ℂ) :=
    heq_all (by simpa using hσ)
  let g : ℝ → ℝ := fun t => chi4PartialSum ⌊t⌋₊ * t ^ (-(σ + 1))
  have hM_real : M (σ : ℂ) = ((σ * ∫ t in Set.Ioi (1 : ℝ), g t : ℝ) : ℂ) := by
    dsimp [M, S, g]
    rw [Complex.ofReal_mul]
    congr 1
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), (chi4PartialSum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
      have hexp : -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) := by push_cast; ring
      dsimp [g]
      rw [hexp, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_mul]
    rw [hcongr]
    exact integral_ofReal
  rw [hσ_eq, hM_real, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨mul_pos hσ ?_, rfl⟩
  have hg_int : IntegrableOn g (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one).const_mul 1
    have hg_meas : Measurable g :=
      ((measurable_of_countable chi4PartialSum).comp measurable_id.nat_floor).mul
        (measurable_id.pow_const _)
    refine hdom.mono' hg_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rcases chi4PartialSum_bounds ⌊t⌋₊ with ⟨h0, h1⟩
    dsimp [g]
    rw [abs_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg ht0.le _))]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
  have hsub_le : ∫ t in Set.Ioo (1 : ℝ) 2, g t ≤ ∫ t in Set.Ioi (1 : ℝ), g t := by
    refine setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      (HasSubset.Subset.eventuallyLE Set.Ioo_subset_Ioi_self)
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (chi4PartialSum_bounds ⌊t⌋₊).1 (Real.rpow_nonneg ht0.le _)
  have hconst_le : ∫ _t in Set.Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) ≤
      ∫ t in Set.Ioo (1 : ℝ) 2, g t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hg_int.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo fun t ht => ?_
    have hfl : ⌊t⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith [ht.1])).mpr
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
    have hc1 : chi4PartialSum 1 = 1 := by
      unfold chi4PartialSum
      rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      push_cast [v1]; norm_num
    dsimp [g]
    rw [hfl, hc1, one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2.le (by linarith)
  have hconst_pos : 0 < ∫ _t in Set.Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  linarith

/-- Alternating partial sums `∑_{1 ≤ k ≤ n} (-1)^(k - 1) ∈ {0, 1}`. -/
def altPartialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1)

private lemma altPartialSum_bounds (n : ℕ) :
    0 ≤ altPartialSum n ∧ altPartialSum n ≤ 1 := by
  have hstep : ∀ m : ℕ, altPartialSum (m + 2) = altPartialSum m := by
    intro m
    unfold altPartialSum
    have hsplit : Finset.Icc 1 (m + 2) = Finset.Icc 1 m ∪ {m + 1, m + 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 m) ({m + 1, m + 2} : Finset ℕ) := by
      rw [Finset.disjoint_right]; intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk ⊢; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    ring
  have hmod : altPartialSum n = altPartialSum (n % 2) := by
    have hdiv : ∀ q r : ℕ, altPartialSum (r + 2 * q) = altPartialSum r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih => rw [show r + 2 * (q + 1) = (r + 2 * q) + 2 by omega, hstep, ih]
    conv_lhs => rw [← Nat.mod_add_div n 2]
    exact hdiv (n / 2) (n % 2)
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  · unfold altPartialSum; simp
  · unfold altPartialSum
    rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    norm_num

/-- **Strict Negativity of `riemannZeta` on `(0, 1)`**:
For every real `σ ∈ (0, 1)`, `riemannZeta (σ : ℂ)` is real (`im = 0`) and strictly negative (`re < 0`). -/
theorem riemannZeta_real_neg_on_Ioo {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ (riemannZeta (σ : ℂ)).im = 0 := by
  let altCoeff : ℕ → ℂ := fun n => if n = 0 then 0 else (-1 : ℂ) ^ (n - 1)
  let S : ℝ → ℂ := fun t => (altPartialSum ⌊t⌋₊ : ℂ)
  let M : ℂ → ℂ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1))
  let L : ℂ → ℂ := fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * DirichletCharacter.LFunctionTrivChar₁ 1 s
  let R : ℂ → ℂ := fun s => (s - 1) * M s
  have hS_meas : Measurable S :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable altPartialSum).comp measurable_id.nat_floor)
  have hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t _
    rcases altPartialSum_bounds ⌊t⌋₊ with ⟨h0, h1⟩
    dsimp [S]
    rw [Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_zero, mul_one]
    exact h1
  have hR_anal : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re} := by
    refine ((differentiableOn_id.sub (differentiableOn_const 1)).mul ?_).analyticOnNhd
      (isOpen_re_gt 0)
    exact differentiableOn_id.mul
      (differentiableOn_mellin_Ioi_of_norm_le_rpow hS_meas zero_le_one hS_bound)
  have hL_anal : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re} := by
    have h2_diff : Differentiable ℂ (fun s : ℂ => 1 - 2 * (2 : ℂ) ^ (-s)) := by
      intro s
      have hc : HasDerivAt (fun w : ℂ => (2 : ℂ) ^ (-w))
          (((2 : ℂ) ^ (-s) * Complex.log (2 : ℂ)) * (-1 : ℂ)) s :=
        ((Complex.hasStrictDerivAt_const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).hasDerivAt).comp
          s (hasDerivAt_id s).neg
      exact ((hc.const_mul 2).const_sub 1).differentiableAt
    exact ((h2_diff.mul (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).differentiableOn).analyticOnNhd
      (isOpen_re_gt 0)
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → L s = R s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
    have htriv1 : DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have htriv2 : DirichletCharacter.LFunctionTrivChar 2 s =
        (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
      have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
      rw [hpf, Finset.prod_singleton]
      push_cast; rfl
    let χ₂ : DirichletCharacter ℂ 2 := 1
    have hχ₂_sum : LSeriesSummable (fun n => (χ₂ n : ℂ)) s :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ₂ hs
    have hone_sum : LSeriesSummable (1 : ℕ → ℂ) s :=
      LSeriesSummable_one_iff.mpr hs
    have halt_eq : altCoeff = fun n : ℕ =>
        if n = 0 then 0 else ((χ₂ n : ℂ) + (χ₂ n : ℂ)) - (1 : ℕ → ℂ) n := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [altCoeff]
      · simp only [altCoeff, if_neg hn, Pi.one_apply]
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm1 : 1 ≤ m := by omega
          have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
          have hpow : (-1 : ℂ) ^ (2 * m - 1) = -1 := by
            rw [hsub, pow_succ, pow_mul]; norm_num
          have hcast : ((2 * m : ℕ) : ZMod 2) = 0 := by
            have h2 : (2 : ZMod 2) = 0 := rfl
            simp [Nat.cast_mul, h2]
          have hχ0 : (χ₂ : ZMod 2 → ℂ) ((2 * m : ℕ) : ZMod 2) = 0 := by
            rw [hcast]; exact MulChar.map_nonunit χ₂ not_isUnit_zero
          rw [hpow]
          change (-1 : ℂ) =
            ((χ₂ : ZMod 2 → ℂ) ((2 * m : ℕ) : ZMod 2) +
              (χ₂ : ZMod 2 → ℂ) ((2 * m : ℕ) : ZMod 2)) - 1
          rw [hχ0]; ring
        · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
          have hpow : (-1 : ℂ) ^ (2 * m + 1 - 1) = 1 := by
            rw [hsub, pow_mul]; norm_num
          have hcast : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
            have h2 : (2 : ZMod 2) = 0 := rfl
            simp [Nat.cast_add, Nat.cast_mul, h2]
          have hχ1 : (χ₂ : ZMod 2 → ℂ) ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
            rw [hcast]; exact MulChar.one_apply isUnit_one
          rw [hpow]
          change (1 : ℂ) =
            ((χ₂ : ZMod 2 → ℂ) ((2 * m + 1 : ℕ) : ZMod 2) +
              (χ₂ : ZMod 2 → ℂ) ((2 * m + 1 : ℕ) : ZMod 2)) - 1
          rw [hχ1]; ring
    let fχ₂ : ℕ → ℂ := fun n => (χ₂ n : ℂ)
    have halt_sum : LSeriesSummable altCoeff s := by
      have hdiff : LSeriesSummable ((fχ₂ + fχ₂) - (1 : ℕ → ℂ)) s :=
        (hχ₂_sum.add hχ₂_sum).sub hone_sum
      refine (LSeriesSummable_congr' s ?_).mpr hdiff
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [halt_eq]; simp [fχ₂, hn]
    have hLSeries_alt : LSeries altCoeff s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
      have hcongr : LSeries altCoeff s = LSeries ((fχ₂ + fχ₂) - (1 : ℕ → ℂ)) s :=
        LSeries_congr (fun {n} hn => by rw [halt_eq]; simp [fχ₂, hn]) s
      rw [hcongr, LSeries_sub (hχ₂_sum.add hχ₂_sum) hone_sum, LSeries_add hχ₂_sum hχ₂_sum]
      have hχ₂_L : LSeries fχ₂ s = DirichletCharacter.LFunctionTrivChar 2 s :=
        (DirichletCharacter.LFunction_eq_LSeries χ₂ hs).symm
      rw [hχ₂_L, LSeries_one_eq_riemannZeta hs, htriv2]; ring
    have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, altCoeff k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_of_le atTop fun n => ?_
      have hcast : ∑ k ∈ Finset.Icc 1 n, altCoeff k = (altPartialSum n : ℂ) := by
        unfold altPartialSum altCoeff
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by linarith [(Finset.mem_Icc.mp hk).1]
        simp [hk0]
      rw [hcast]
      rcases altPartialSum_bounds n with ⟨h0, h1⟩
      rw [Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_zero, Real.norm_of_nonneg zero_le_one]
      exact h1
    have hint_alt : LSeries altCoeff s = M s := by
      rw [LSeries_eq_mul_integral altCoeff le_rfl (zero_lt_one.trans hs) halt_sum hbigO]
      dsimp [M, S]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1
      unfold altPartialSum altCoeff
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by linarith [(Finset.mem_Icc.mp hk).1]
      simp [hk0]
    dsimp [L, R]
    rw [htriv1, ← hint_alt, hLSeries_alt]
    ring
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact heq_gt1 s hs
  have heq_all := hL_anal.eqOn_of_preconnected_of_eventuallyEq hR_anal
    (isPreconnected_re_gt 0) (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev
  have hσ_eq : L (σ : ℂ) = R (σ : ℂ) := heq_all (by simpa using hσ0)
  have hσ_ne1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have htriv1_σ : DirichletCharacter.LFunctionTrivChar₁ 1 (σ : ℂ) =
      ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) := by
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hσ_ne1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  dsimp [L, R] at hσ_eq
  rw [htriv1_σ] at hσ_eq
  have hcancel : (1 - 2 * (2 : ℂ) ^ (-(σ : ℂ))) * riemannZeta (σ : ℂ) = M (σ : ℂ) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hσ_ne1)
    linear_combination hσ_eq
  let g : ℝ → ℝ := fun t => altPartialSum ⌊t⌋₊ * t ^ (-(σ + 1))
  have hM_real : M (σ : ℂ) = ((σ * ∫ t in Set.Ioi (1 : ℝ), g t : ℝ) : ℂ) := by
    dsimp [M, S, g]
    rw [Complex.ofReal_mul]
    congr 1
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), (altPartialSum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
      have hexp : -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) := by push_cast; ring
      dsimp [g]
      rw [hexp, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_mul]
    rw [hcongr]
    exact integral_ofReal
  have hInt_pos : 0 < ∫ t in Set.Ioi (1 : ℝ), g t := by
    have hg_int : IntegrableOn g (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one).const_mul 1
      have hg_meas : Measurable g :=
        ((measurable_of_countable altPartialSum).comp measurable_id.nat_floor).mul
          (measurable_id.pow_const _)
      refine hdom.mono' hg_meas.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rcases altPartialSum_bounds ⌊t⌋₊ with ⟨h0, h1⟩
      dsimp [g]
      rw [abs_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg ht0.le _))]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
    have hsub_le : ∫ t in Set.Ioo (1 : ℝ) 2, g t ≤ ∫ t in Set.Ioi (1 : ℝ), g t := by
      refine setIntegral_mono_set hg_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
        (HasSubset.Subset.eventuallyLE Set.Ioo_subset_Ioi_self)
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_nonneg (altPartialSum_bounds ⌊t⌋₊).1 (Real.rpow_nonneg ht0.le _)
    have hconst_le : ∫ _t in Set.Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) ≤
        ∫ t in Set.Ioo (1 : ℝ) 2, g t := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hg_int.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo fun t ht => ?_
      have hfl : ⌊t⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith [ht.1])).mpr
          ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      have ha1 : altPartialSum 1 = 1 := by
        unfold altPartialSum
        rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]; norm_num
      dsimp [g]
      rw [hfl, ha1, one_mul]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2.le (by linarith)
    have hconst_pos : 0 < ∫ _t in Set.Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
    linarith
  let factor : ℝ := 1 - 2 * (2 : ℝ) ^ (-σ)
  have hfac_cast : (factor : ℂ) = 1 - 2 * (2 : ℂ) ^ (-(σ : ℂ)) := by
    dsimp [factor]
    have hexp : -(σ : ℂ) = ((-σ : ℝ) : ℂ) := by push_cast; rfl
    have h2_cast : (2 : ℂ) ^ ((-σ : ℝ) : ℂ) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (x := (2 : ℝ)) two_pos.le (-σ)).symm
    rw [hexp, h2_cast]
    push_cast; rfl
  have hfac_neg : factor < 0 := by
    dsimp [factor]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (1 - σ) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (-σ)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-σ) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 - σ) := by rw [← Real.rpow_add two_pos, sub_eq_add_neg]
    rw [hpow]
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - σ) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  have hfac_ne0 : (factor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfac_neg.ne
  rw [← hfac_cast, hM_real] at hcancel
  have hzeta_eq : riemannZeta (σ : ℂ) =
      (((σ * ∫ t in Set.Ioi (1 : ℝ), g t) / factor : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    apply mul_left_cancel₀ hfac_ne0
    rw [hcancel, mul_div_cancel₀ _ hfac_ne0]
  rw [hzeta_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_neg_of_pos_of_neg (mul_pos hσ0 hInt_pos) hfac_neg, rfl⟩

/-- **Unconditional No-Real-Zero / Strict Negativity Theorem for `ζ_ℚ(i)(s)` on `(0, 1)`**:
For every real `σ ∈ (0, 1)`, `ζ_ℚ(i)(σ) = ζ(σ) β(σ)` is real (`im = 0`) and strictly negative
(`re < 0`, hence nonzero). Every hypothetical zero `ρ₀` of `ζ_ℚ(i)` in `0 < Re ρ₀ < 1` is
strictly non-real (`Im ρ₀ ≠ 0`). -/
theorem intrinsicGaussianDedekindZeta_real_neg_on_Ioo {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (intrinsicGaussianDedekindZeta (σ : ℂ)).re < 0 ∧
      (intrinsicGaussianDedekindZeta (σ : ℂ)).im = 0 ∧
      intrinsicGaussianDedekindZeta (σ : ℂ) ≠ 0 := by
  rcases riemannZeta_real_neg_on_Ioo hσ0 hσ1 with ⟨hz_re, hz_im⟩
  rcases intrinsicBetaL_real_pos hσ0 with ⟨hb_re, hb_im⟩
  unfold intrinsicGaussianDedekindZeta
  have hre : (riemannZeta (σ : ℂ) * intrinsicBetaL (σ : ℂ)).re < 0 := by
    rw [Complex.mul_re, hz_im, hb_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos hz_re hb_re
  have him : (riemannZeta (σ : ℂ) * intrinsicBetaL (σ : ℂ)).im = 0 := by
    rw [Complex.mul_im, hz_im, hb_im, mul_zero, zero_mul, add_zero]
  refine ⟨hre, him, ?_⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Every zero `ρ₀` of `ζ_ℚ(i)(s)` in the open right half-strip `1 / 2 < Re ρ₀ < 1` has
`Im ρ₀ ≠ 0`. -/
theorem intrinsicGaussianDedekindZeta_offLineZero_im_ne_zero
    {ρ₀ : ℂ} (hhalf : 1 / 2 < ρ₀.re) (hone : ρ₀.re < 1)
    (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0) :
    ρ₀.im ≠ 0 := by
  intro him
  have hreal : (ρ₀.re : ℂ) = ρ₀ := by
    apply Complex.ext <;> simp [him]
  have hne := (intrinsicGaussianDedekindZeta_real_neg_on_Ioo (by linarith) hone).2.2
  rw [hreal] at hne
  exact hne hzero

/-! ## Section 3. Gaussian von Mangoldt L-Series & Unconditional Explicit Oscillation -/

/-- The intrinsic Gaussian von Mangoldt function `Λ_ℚ(i)(n) = (1 + χ₄(n)) Λ(n)`. -/
def gaussianVonMangoldt (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 + (ZMod.χ₄ (n : ZMod 4) : ℝ)) * ArithmeticFunction.vonMangoldt n

/-- The Gaussian Chebyshev prime-power counting function `Ψ_ℚ(i)(N) = ∑_{1 ≤ n ≤ N} Λ_ℚ(i)(n)`. -/
def gaussianChebyshevPsi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, gaussianVonMangoldt n

/-- The pure first-power split-prime logarithmic sum
`Θ_split(N) = ∑_{p ≤ N, p prime, p ≡ 1 (mod 4)} 2 log p`. -/
def splitPrimeTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1), 2 * Real.log (p : ℝ)

private lemma chi4_int_ge_neg_one (a : ZMod 4) : (-1 : ℝ) ≤ (ZMod.χ₄ a : ℝ) := by
  have huniv_eq : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have huniv : a ∈ ({0, 1, 2, 3} : Finset (ZMod 4)) := huniv_eq ▸ Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at huniv
  have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
  have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rcases huniv with rfl | rfl | rfl | rfl <;> push_cast [v0, v1, v2, v3] <;> norm_num

private lemma chi4_int_le_one (a : ZMod 4) : (ZMod.χ₄ a : ℝ) ≤ 1 := by
  have huniv_eq : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have huniv : a ∈ ({0, 1, 2, 3} : Finset (ZMod 4)) := huniv_eq ▸ Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at huniv
  have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
  have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rcases huniv with rfl | rfl | rfl | rfl <;> push_cast [v0, v1, v2, v3] <;> norm_num

/-- **Universal Nonnegativity & Upper Bound of `gaussianVonMangoldt`**:
`0 ≤ Λ_ℚ(i)(n) ≤ 2 Λ(n)` for every `n ∈ ℕ`. -/
theorem gaussianVonMangoldt_nonneg_and_le (n : ℕ) :
    0 ≤ gaussianVonMangoldt n ∧ gaussianVonMangoldt n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  unfold gaussianVonMangoldt
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn]
    have h1 := chi4_int_ge_neg_one (n : ZMod 4)
    have h2 := chi4_int_le_one (n : ZMod 4)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    exact ⟨mul_nonneg (by linarith) hΛ, mul_le_mul_of_nonneg_right (by linarith) hΛ⟩

/-- **CM Prime-Splitting Dichotomy of `gaussianVonMangoldt`**:
1. Split prime `p ≡ 1 (mod 4)`: `Λ_ℚ(i)(p) = 2 log p`;
2. First-power inert prime `p ≡ 3 (mod 4)`: `Λ_ℚ(i)(p) = 0`;
3. Inert prime square `p^2` (`p ≡ 3 (mod 4)`): `Λ_ℚ(i)(p^2) = 2 log p`;
4. Ramified CM prime `p = 2`: `Λ_ℚ(i)(2) = log 2`. -/
theorem gaussianVonMangoldt_prime_dichotomy :
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → gaussianVonMangoldt p = 2 * Real.log (p : ℝ)) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 3 → gaussianVonMangoldt p = 0) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 3 → gaussianVonMangoldt (p ^ 2) = 2 * Real.log (p : ℝ)) ∧
    gaussianVonMangoldt 2 = Real.log 2 := by
  have hcast4 : ∀ m : ℕ, ((m : ℕ) : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := fun m => by
    have hm := (Nat.div_add_mod m 4).symm
    conv_lhs => rw [hm]
    push_cast
    have h4 : (4 : ZMod 4) = 0 := rfl
    simp [h4]
  have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp1
    unfold gaussianVonMangoldt
    rw [if_neg hp.ne_zero, hcast4 p, hp1, ArithmeticFunction.vonMangoldt_apply_prime hp]
    push_cast [v1]; ring
  · intro p hp hp3
    unfold gaussianVonMangoldt
    rw [if_neg hp.ne_zero, hcast4 p, hp3]
    push_cast [v3]; ring
  · intro p hp hp3
    unfold gaussianVonMangoldt
    have hp2_ne0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have hmod_sq : p ^ 2 % 4 = 1 := by
      have hp_eq := (Nat.div_add_mod p 4).symm
      rw [hp3] at hp_eq
      have hsq : p ^ 2 = 4 * (4 * (p / 4) ^ 2 + 6 * (p / 4) + 2) + 1 := by
        calc p ^ 2 = (4 * (p / 4) + 3) ^ 2 := by rw [← hp_eq]
          _ = 4 * (4 * (p / 4) ^ 2 + 6 * (p / 4) + 2) + 1 := by ring
      omega
    rw [if_neg hp2_ne0, hcast4 (p ^ 2), hmod_sq,
      ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    push_cast [v1]; ring
  · unfold gaussianVonMangoldt
    rw [if_neg (by decide : (2 : ℕ) ≠ 0), ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast [v2]; norm_num

/-- **Exact Logarithmic Derivative Identity for `gaussianVonMangoldt`**:
For every `s ∈ ℂ` with `1 < Re s`,
`L(Λ_ℚ(i), s) = -deriv riemannZeta s / riemannZeta s - deriv intrinsicBetaL s / intrinsicBetaL s`. -/
theorem LSeries_gaussianVonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (gaussianVonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s - deriv intrinsicBetaL s / intrinsicBetaL s := by
  let fΛ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let fχ : ℕ → ℂ := fun n => (intrinsicChi4 n : ℂ)
  have hΛ_sum : LSeriesSummable fΛ s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hχΛ_sum : LSeriesSummable (fχ * fΛ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt intrinsicChi4 hs
  have hcongr : LSeries (fun n => (gaussianVonMangoldt n : ℂ)) s =
      LSeries (fΛ + fχ * fΛ) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp only [Pi.add_apply, Pi.mul_apply, fΛ, fχ, gaussianVonMangoldt, intrinsicChi4, if_neg hn]
    push_cast; simp [add_mul]
  rw [hcongr, LSeries_add hΛ_sum hχΛ_sum]
  dsimp only [fΛ]
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have htwist := DirichletCharacter.LSeries_twist_vonMangoldt_eq intrinsicChi4 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries intrinsicChi4 hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries intrinsicChi4 hs] at htwist
  change -deriv riemannZeta s / riemannZeta s +
    LSeries (fχ * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) s = _
  rw [htwist]
  unfold intrinsicBetaL
  ring

/-- The entire pole-cleared Gaussian Dedekind zeta function
`E_ℚ(i)(s) = ((s - 1) ζ(s))_entire · β(s)`. -/
def entireGaussianDedekindZeta (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1 s * intrinsicBetaL s

private lemma differentiable_entireGaussianDedekindZeta :
    Differentiable ℂ entireGaussianDedekindZeta :=
  (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul
    (DirichletCharacter.differentiable_LFunction intrinsicChi4_ne_one_local)

private lemma entireGaussianDedekindZeta_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    entireGaussianDedekindZeta s = (s - 1) * intrinsicGaussianDedekindZeta s := by
  unfold entireGaussianDedekindZeta intrinsicGaussianDedekindZeta
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq, mul_assoc]

private lemma entireGaussianDedekindZeta_one_ne_zero :
    entireGaussianDedekindZeta 1 ≠ 0 :=
  mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
      (.inl intrinsicChi4_ne_one_local) le_rfl)

/-- **Unconditional Explicit Chebyshev Oscillation Theorem for `ζ_ℚ(i)(s) = ζ(s) β(s)`**:
If `ρ₀ ∈ ℂ` satisfies `1 / 2 < Re ρ₀ < 1` and `intrinsicGaussianDedekindZeta ρ₀ = 0`, then for
**every** `σ₁ ∈ (1 / 2, Re ρ₀)`, **every** constant `C ≥ 0`, and **every** `N₀ ∈ ℕ`, there
exists `N ≥ N₀` (`N ≥ 1`) such that
`|gaussianChebyshevPsi N - (N : ℝ)| > C * (N : ℝ) ^ σ₁`. -/
theorem offLineZero_forces_gaussianChebyshev_oscillation
    {ρ₀ : ℂ} (hone : ρ₀.re < 1)
    (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |gaussianChebyshevPsi N - (N : ℝ)| := by
  by_contra hnot
  push_neg at hnot
  have hσ₁_pos : 0 ≤ σ₁ := by linarith
  -- Uniform global bound `|Ψ(n) - n| ≤ B * n^σ₁` for all `n ≥ 1`
  let B_fin : ℝ := ∑ n ∈ Finset.Icc 1 (max N₀ 1), |gaussianChebyshevPsi n - (n : ℝ)|
  let B : ℝ := C + B_fin + 1
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; linarith
  have hall_bound : ∀ n : ℕ, 1 ≤ n → |gaussianChebyshevPsi n - (n : ℝ)| ≤ B * (n : ℝ) ^ σ₁ := by
    intro n hn1
    by_cases hnN : N₀ ≤ n
    · have hle := hnot n hnN hn1
      have hCB : C ≤ B := by
        have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [B]; linarith
      exact hle.trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · have hmem : n ∈ Finset.Icc 1 (max N₀ 1) := by
        rw [Finset.mem_Icc]; exact ⟨hn1, le_trans (by omega : n ≤ N₀) (le_max_left _ _)⟩
      have hle_sum : |gaussianChebyshevPsi n - (n : ℝ)| ≤ B_fin :=
        Finset.single_le_sum (f := fun k : ℕ => |gaussianChebyshevPsi k - (k : ℝ)|)
          (fun _ _ => abs_nonneg _) hmem
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ σ₁ :=
        Real.one_le_rpow (by exact_mod_cast hn1) hσ₁_pos
      calc |gaussianChebyshevPsi n - (n : ℝ)|
          ≤ B_fin := hle_sum
        _ ≤ B * 1 := by dsimp [B]; linarith
        _ ≤ B * (n : ℝ) ^ σ₁ := mul_le_mul_of_nonneg_left hpow_ge1 hB_nonneg
  let S : ℝ → ℂ := fun t => ((gaussianChebyshevPsi ⌊t⌋₊ - t : ℝ) : ℂ)
  let I : ℂ → ℂ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1))
  have hS_meas : Measurable S := by
    refine Complex.continuous_ofReal.measurable.comp ?_
    exact (((measurable_of_countable gaussianChebyshevPsi).comp measurable_id.nat_floor).sub measurable_id)
  have hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ (B + 1) * t ^ σ₁ := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.le)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1 := hall_bound ⌊t⌋₊ hfl1
    have htri : |gaussianChebyshevPsi ⌊t⌋₊ - t| ≤
        |gaussianChebyshevPsi ⌊t⌋₊ - (⌊t⌋₊ : ℝ)| + |(⌊t⌋₊ : ℝ) - t| := by
      have : gaussianChebyshevPsi ⌊t⌋₊ - t =
          (gaussianChebyshevPsi ⌊t⌋₊ - (⌊t⌋₊ : ℝ)) + ((⌊t⌋₊ : ℝ) - t) := by ring
      rw [this]; exact abs_add_le _ _
    have hfrac : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hpow_le : (⌊t⌋₊ : ℝ) ^ σ₁ ≤ t ^ σ₁ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hσ₁_pos
    have hpow_ge1 : (1 : ℝ) ≤ t ^ σ₁ := Real.one_le_rpow ht.le hσ₁_pos
    dsimp [S]
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |gaussianChebyshevPsi ⌊t⌋₊ - t|
        ≤ B * (⌊t⌋₊ : ℝ) ^ σ₁ + 1 := by linarith
      _ ≤ B * t ^ σ₁ + t ^ σ₁ := add_le_add (mul_le_mul_of_nonneg_left hpow_le hB_nonneg) hpow_ge1
      _ = (B + 1) * t ^ σ₁ := by ring
  have hI_anal : AnalyticOnNhd ℂ I {s : ℂ | σ₁ < s.re} :=
    (differentiableOn_id.mul (differentiableOn_mellin_Ioi_of_norm_le_rpow hS_meas
      (by linarith) hS_bound)).analyticOnNhd (isOpen_re_gt σ₁)
  have hE_entire : AnalyticOnNhd ℂ entireGaussianDedekindZeta Set.univ :=
    (differentiable_entireGaussianDedekindZeta.differentiableOn).analyticOnNhd isOpen_univ
  have hE_anal : AnalyticOnNhd ℂ entireGaussianDedekindZeta {s : ℂ | σ₁ < s.re} :=
    hE_entire.mono (Set.subset_univ _)
  have hE'_anal : AnalyticOnNhd ℂ (deriv entireGaussianDedekindZeta) {s : ℂ | σ₁ < s.re} :=
    hE_entire.deriv.mono (Set.subset_univ _)
  let LHS : ℂ → ℂ := fun s => -deriv entireGaussianDedekindZeta s - entireGaussianDedekindZeta s
  let RHS : ℂ → ℂ := fun s => I s * entireGaussianDedekindZeta s
  have hLHS_anal : AnalyticOnNhd ℂ LHS {s : ℂ | σ₁ < s.re} :=
    (hE'_anal.differentiableOn.neg.sub hE_anal.differentiableOn).analyticOnNhd (isOpen_re_gt σ₁)
  have hRHS_anal : AnalyticOnNhd ℂ RHS {s : ℂ | σ₁ < s.re} :=
    (hI_anal.differentiableOn.mul hE_anal.differentiableOn).analyticOnNhd (isOpen_re_gt σ₁)
  -- Identity on `2 < s.re`
  have heq_gt2 : ∀ s : ℂ, 2 < s.re → LHS s = RHS s := by
    intro s hs2
    have hs1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs1; norm_num at hs1
    have hψ_bigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, Eventually.of_forall fun n => ?_⟩
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k :=
        Finset.sum_nonneg fun k _ => (gaussianVonMangoldt_nonneg_and_le k).1
      rw [Real.norm_of_nonneg hsum_nonneg,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      have hterm_le : ∀ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k ≤ 2 * (n : ℝ) := by
        intro k hk
        have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
        have h1 := (gaussianVonMangoldt_nonneg_and_le k).2
        have h2 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := by
          by_cases hk0 : (k : ℝ) ≤ 0
          · have hkeq : k = 0 := by exact_mod_cast le_antisymm hk0 (Nat.cast_nonneg k)
            simp [hkeq]
          · exact (Real.log_le_sub_one_of_pos (lt_of_not_ge hk0)).trans (by linarith)
        have h4 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        linarith
      calc ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k
          ≤ ∑ _k ∈ Finset.Icc 1 n, 2 * (n : ℝ) := Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * (2 * (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = 2 * (n : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hL_int : LSeries (fun n => (gaussianVonMangoldt n : ℂ)) s =
        s * ∫ t in Set.Ioi (1 : ℝ), (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [LSeries_eq_mul_integral_of_nonneg gaussianVonMangoldt (by norm_num : (0 : ℝ) ≤ 2)
        hs2 hψ_bigO (fun n => (gaussianVonMangoldt_nonneg_and_le n).1)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1
      unfold gaussianChebyshevPsi
      push_cast; rfl
    have hf1_int : IntegrableOn
        (fun t : ℝ => (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (2 - (s.re + 1))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - (s.re + 1) < -1) zero_lt_one).const_mul 2
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_of_countable gaussianChebyshevPsi).comp
            measurable_id.nat_floor)).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      refine hdom.mono' hmeas
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hψ_nonneg : 0 ≤ gaussianChebyshevPsi ⌊t⌋₊ :=
        Finset.sum_nonneg fun k _ => (gaussianVonMangoldt_nonneg_and_le k).1
      have hψ_le : gaussianChebyshevPsi ⌊t⌋₊ ≤ 2 * t ^ (2 : ℝ) := by
        have hterm : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, gaussianVonMangoldt k ≤ 2 * (⌊t⌋₊ : ℝ) := by
          intro k hk
          have h1 := (gaussianVonMangoldt_nonneg_and_le k).2
          have h2 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
          have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
            (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
          have h4 : (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          linarith
        have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
        calc gaussianChebyshevPsi ⌊t⌋₊
            ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, 2 * (⌊t⌋₊ : ℝ) := Finset.sum_le_sum hterm
          _ = 2 * (⌊t⌋₊ : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ 2 * t ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le 2) zero_le_two
          _ = 2 * t ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ_nonneg,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-(s + 1)).re = -(s.re + 1) := by simp
      rw [hre]
      calc gaussianChebyshevPsi ⌊t⌋₊ * t ^ (-(s.re + 1))
          ≤ (2 * t ^ (2 : ℝ)) * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right hψ_le (Real.rpow_nonneg ht0.le _)
        _ = 2 * (t ^ (2 : ℝ) * t ^ (-(s.re + 1))) := by ring
        _ = 2 * t ^ (2 - (s.re + 1)) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]
    have hf2_eq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
          = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (-s) := by rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
    have hf2_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one).congr_fun
        (fun t ht => (hf2_eq ht).symm) measurableSet_Ioi
    have hf2_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hf2_eq,
        integral_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have hne : -s + 1 ≠ 0 := by
        intro h; apply hs_ne1; linear_combination -h
      have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hne, hsub]
      ring
    have hI_eq : I s =
        -deriv riemannZeta s / riemannZeta s - deriv intrinsicBetaL s / intrinsicBetaL s -
          s / (s - 1) := by
      dsimp [I, S]
      have hsplit : ∫ t in Set.Ioi (1 : ℝ),
          ((gaussianChebyshevPsi ⌊t⌋₊ - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (∫ t in Set.Ioi (1 : ℝ), (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
        rw [← integral_sub hf1_int hf2_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        push_cast; ring
      rw [hsplit, mul_sub, ← hL_int, LSeries_gaussianVonMangoldt_eq_neg_logDeriv hs1, hf2_val]
      ring
    have hE_eq : entireGaussianDedekindZeta s = (s - 1) * riemannZeta s * intrinsicBetaL s := by
      rw [entireGaussianDedekindZeta_apply_of_ne_one hs_ne1]
      unfold intrinsicGaussianDedekindZeta; ring
    have hE'_eq : deriv entireGaussianDedekindZeta s =
        ((s - 1) * deriv riemannZeta s + riemannZeta s) * intrinsicBetaL s +
          ((s - 1) * riemannZeta s) * deriv intrinsicBetaL s := by
      have hprod : entireGaussianDedekindZeta =
          DirichletCharacter.LFunctionTrivChar₁ 1 * DirichletCharacter.LFunction intrinsicChi4 := rfl
      have hd1 := (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableAt (x := s)
      have hd2 := (DirichletCharacter.differentiable_LFunction
        intrinsicChi4_ne_one_local).differentiableAt (x := s)
      rw [hprod, deriv_mul hd1 hd2,
        DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs_ne1]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1]
      simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
      rfl
    have hζ_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
    have hβ_ne0 : intrinsicBetaL s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
        (.inl intrinsicChi4_ne_one_local) hs1.le
    have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    dsimp [LHS, RHS]
    rw [hE'_eq, hE_eq, hI_eq]
    field_simp [hζ_ne0, hβ_ne0, hs1_ne0]
    ring
  have hev3 : LHS =ᶠ[𝓝 (3 : ℂ)] RHS := by
    filter_upwards [(isOpen_re_gt 2).mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
    exact heq_gt2 s hs
  have heq_U := hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal
    (isPreconnected_re_gt σ₁) (by simp; linarith : (3 : ℂ) ∈ {s : ℂ | σ₁ < s.re}) hev3
  -- Contradiction from isolated zero order at `ρ₀`
  have hneBot : (𝓝[≠] ρ₀).NeBot := by
    let zseq : ℕ → ℂ := fun n => ρ₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hz_ne : ∀ n : ℕ, zseq n ≠ ρ₀ := by
      intro n h
      have h1 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by linear_combination h
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hz_tend : Tendsto zseq atTop (𝓝 ρ₀) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Complex.ofReal_zero] at h0
      have hadd := (tendsto_const_nhds (x := ρ₀)).add h0
      rw [add_zero] at hadd
      exact hadd
    have hz_within : Tendsto zseq atTop (𝓝[≠] ρ₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hz_tend, Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hz_ne n)⟩
    exact hz_within.neBot
  haveI : (𝓝[≠] ρ₀).NeBot := hneBot
  have hρ_ne1 : ρ₀ ≠ 1 := by intro h; rw [h] at hone; norm_num at hone
  have hE_ρ0 : entireGaussianDedekindZeta ρ₀ = 0 := by
    rw [entireGaussianDedekindZeta_apply_of_ne_one hρ_ne1, hzero, mul_zero]
  have hE_at : AnalyticAt ℂ entireGaussianDedekindZeta ρ₀ := hE_entire ρ₀ (Set.mem_univ ρ₀)
  have hnot_ev0 : ¬(entireGaussianDedekindZeta =ᶠ[𝓝 ρ₀] 0) := by
    intro hev0
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ₀, entireGaussianDedekindZeta z = 0 :=
      ((hev0.mono fun z hz => by simpa using hz).filter_mono nhdsWithin_le_nhds).frequently
    have hall0 := hE_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ ρ₀) hfreq
    exact entireGaussianDedekindZeta_one_ne_zero (hall0 (Set.mem_univ 1))
  obtain ⟨m, G, hG_at, hG_ne0, hE_pow⟩ :=
    (hE_at.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot_ev0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hval := Filter.Eventually.self_of_nhds hE_pow
    simp only [h0, pow_zero, one_smul] at hval
    rw [hE_ρ0] at hval
    exact hG_ne0 hval.symm
  have hE_pow_mul : entireGaussianDedekindZeta =ᶠ[𝓝 ρ₀] fun z : ℂ => (z - ρ₀) ^ m * G z := by
    simpa only [smul_eq_mul] using hE_pow
  have hderiv_pow : deriv entireGaussianDedekindZeta =ᶠ[𝓝 ρ₀]
      fun z : ℂ => (m : ℂ) * (z - ρ₀) ^ (m - 1) * G z + (z - ρ₀) ^ m * deriv G z := by
    refine hE_pow_mul.deriv.trans ?_
    filter_upwards [hG_at.eventually_analyticAt] with z hz
    have hd1 : HasDerivAt (fun w : ℂ => (w - ρ₀) ^ m) ((m : ℂ) * (z - ρ₀) ^ (m - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ₀).pow m
    have hd2 : HasDerivAt G (deriv G z) z := hz.differentiableAt.hasDerivAt
    exact (hd1.mul hd2).deriv
  have hU_nhds : {s : ℂ | σ₁ < s.re} ∈ 𝓝 ρ₀ := (isOpen_re_gt σ₁).mem_nhds hσ₁_high
  have hcancel_ev : ∀ᶠ z in 𝓝[≠] ρ₀,
      (m : ℂ) * G z = -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU_nhds, hE_pow_mul, hderiv_pow] with z hzU hzE hzE' hzne
    have hode : LHS z = RHS z := heq_U hzU
    dsimp [LHS, RHS] at hode
    rw [hzE, hzE'] at hode
    have hpow_split : (z - ρ₀) ^ m = (z - ρ₀) ^ (m - 1) * (z - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hpow_ne0 : (z - ρ₀) ^ (m - 1) ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hzne)
    apply mul_left_cancel₀ hpow_ne0
    linear_combination -hode - (1 + I z) * G z * hpow_split - deriv G z * hpow_split
  have hG_cont : ContinuousAt G ρ₀ := hG_at.continuousAt
  have hG'_cont : ContinuousAt (deriv G) ρ₀ := hG_at.deriv.continuousAt
  have hI_cont : ContinuousAt I ρ₀ := (hI_anal ρ₀ hσ₁_high).continuousAt
  have htend_lhs : Tendsto (fun z : ℂ => (m : ℂ) * G z) (𝓝[≠] ρ₀) (𝓝 ((m : ℂ) * G ρ₀)) :=
    (continuousAt_const.mul hG_cont).mono_left inf_le_left
  have htend_rhs : Tendsto
      (fun z : ℂ => -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z)
      (𝓝[≠] ρ₀) (𝓝 0) := by
    have hc : ContinuousAt
        (fun z : ℂ => -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z) ρ₀ := by
      refine (((continuousAt_id.sub continuousAt_const).neg.mul hG'_cont).sub ?_)
      exact (((continuousAt_const.add hI_cont).mul
        (continuousAt_id.sub continuousAt_const)).mul hG_cont)
    have hval0 : -(ρ₀ - ρ₀) * deriv G ρ₀ - (1 + I ρ₀) * (ρ₀ - ρ₀) * G ρ₀ = 0 := by ring
    rw [← hval0]
    exact hc.mono_left inf_le_left
  have hmG_zero : (m : ℂ) * G ρ₀ = 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (EventuallyEq.symm hcancel_ev))
  have hm_ne0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hm_ne0 hG_ne0 hmG_zero

/-! ## Section 4. Prime-Power Stripping to Pure First-Power Split Primes -/

/-- Explicit prime-power & ramified-prime remainder bound between `gaussianChebyshevPsi N`
and `splitPrimeTheta N`:
`0 ≤ gaussianChebyshevPsi N - splitPrimeTheta N ≤ Real.log 2 + 4 * Real.sqrt N * (Real.log N)^2`
for every `N ≥ 1`. -/
theorem gaussianChebyshevPsi_sub_splitPrimeTheta_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ gaussianChebyshevPsi N - splitPrimeTheta N ∧
      gaussianChebyshevPsi N - splitPrimeTheta N ≤
        Real.log 2 + 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hsplit_primes : gaussianChebyshevPsi N =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, gaussianVonMangoldt p) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) := by
    unfold gaussianChebyshevPsi
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime gaussianVonMangoldt).symm
  -- Prime part: split primes give `splitPrimeTheta N`, inert primes give `0`, `p = 2` gives at most `log 2`
  have hprime_part :
      splitPrimeTheta N ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, gaussianVonMangoldt p ∧
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, gaussianVonMangoldt p) - splitPrimeTheta N ≤
          Real.log 2 := by
    let P_all := (Finset.Icc 1 N).filter Nat.Prime
    let P_split := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    have hsub : P_split ⊆ P_all := fun p hp => by
      simp only [P_split, P_all, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    have hsplit_eq : splitPrimeTheta N = ∑ p ∈ P_split, gaussianVonMangoldt p := by
      unfold splitPrimeTheta
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [P_split, Finset.mem_filter] at hp
      exact (gaussianVonMangoldt_prime_dichotomy.1 p hp.2.1 hp.2.2).symm
    rw [hsplit_eq]
    have hge : ∑ p ∈ P_split, gaussianVonMangoldt p ≤ ∑ p ∈ P_all, gaussianVonMangoldt p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => (gaussianVonMangoldt_nonneg_and_le p).1
    refine ⟨hge, ?_⟩
    rw [← Finset.sum_sdiff hsub]
    have hsdiff_le : ∑ p ∈ P_all \ P_split, gaussianVonMangoldt p ≤ Real.log 2 := by
      have hcongr : ∑ p ∈ P_all \ P_split, gaussianVonMangoldt p =
          ∑ p ∈ P_all \ P_split, (if p = 2 then Real.log 2 else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_sdiff, P_all, P_split, Finset.mem_filter] at hp
        have hp_prime : Nat.Prime p := hp.1.2
        have hnot1 : p % 4 ≠ 1 := fun h1 => hp.2 ⟨hp.1.1, hp_prime, h1⟩
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · simp [gaussianVonMangoldt_prime_dichotomy.2.2.2]
        · have hp3 : p % 4 = 3 := by omega
          have hp_ne2 : p ≠ 2 := by omega
          simp [hp_ne2, gaussianVonMangoldt_prime_dichotomy.2.1 p hp_prime hp3]
      rw [hcongr, Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact Real.log_nonneg (by norm_num)
    linarith
  -- Non-prime part: higher prime powers `p^k` (`k ≥ 2`, `p ≤ √N`, `k ≤ log₂ N`)
  have hnonprime_nonneg :
      0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n :=
    Finset.sum_nonneg fun n _ => (gaussianVonMangoldt_nonneg_and_le n).1
  have hnonprime_le :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) ≤
        4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    let S_np := (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n ∧ gaussianVonMangoldt n ≠ 0)
    have hsum_eq : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) =
        ∑ n ∈ S_np, gaussianVonMangoldt n := by
      symm
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
      · simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
      · simp only [S_np, Finset.mem_filter] at hn hnot
        by_contra hne
        exact hnot ⟨hn.1, hn.2, hne⟩
    rw [hsum_eq]
    -- Bound `S_np.card` via the prime-power image of `Icc 2 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)`
    let Grid := Finset.Icc 2 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)
    have hsub_img : S_np ⊆ Grid.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro n hn
      simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnN⟩, hnot_prime, hgv_ne⟩
      have hΛ_ne : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0
        unfold gaussianVonMangoldt at hgv_ne
        simp [h0] at hgv_ne
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ_ne
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, _, hpk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hpk; subst hpk; exact hnot_prime hp
      have hp_sq_le : p * p ≤ N := by
        have h2k : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        rw [sq] at h2k; linarith
      have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq_le
      have hk_le_log2 : k ≤ Nat.log 2 N := by
        have h2pow : 2 ^ k ≤ N := by
          calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            _ = n := hpk
            _ ≤ N := hnN
        exact Nat.le_log_of_pow_le (by decide : 1 < 2) h2pow
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_sqrt⟩,
          Finset.mem_Icc.mpr ⟨hk2, hk_le_log2⟩⟩, hpk⟩
    have hcard_le : S_np.card ≤ Grid.card :=
      (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have hterm_le : ∀ n ∈ S_np, gaussianVonMangoldt n ≤ 2 * Real.log (N : ℝ) := by
      intro n hn
      simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
      have h1 := (gaussianVonMangoldt_nonneg_and_le n).2
      have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h3 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2)
      linarith
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hgrid_card : (Grid.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      dsimp [Grid]
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.cast_mul]
      have hc1 : ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hsq : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le N
        have hsub : Nat.sqrt N + 1 - 2 ≤ Nat.sqrt N := by omega
        exact (by exact_mod_cast hsub : ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ)).trans hsq
      have hc2 : ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        by_cases hN2 : N < 2
        · have hN1 : N = 1 := by omega
          subst hN1; simp
        · have hpow2 : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
          have hlog_pow := Real.log_le_log (pow_pos two_pos _) hpow2
          rw [Real.log_pow] at hlog_pow
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
            have := Real.log_two_gt_d9
            linarith
          have hlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
            have hm : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg _)
            linarith
          have hsub : Nat.log 2 N + 1 - 2 ≤ Nat.log 2 N := by omega
          exact (by exact_mod_cast hsub : ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ) ≤ _).trans hlog_le
      calc ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) * ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ)
          ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
    calc ∑ n ∈ S_np, gaussianVonMangoldt n
        ≤ ∑ _n ∈ S_np, 2 * Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
      _ = (S_np.card : ℝ) * (2 * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Grid.card : ℝ) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hgrid_card (by positivity)
      _ = 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  rw [hsplit_primes]
  constructor
  · linarith [hprime_part.1, hnonprime_nonneg]
  · linarith [hprime_part.2, hnonprime_le]

/-- **Unconditional First-Power Split-Prime Oscillation Theorem for `ζ_ℚ(i)(s) = ζ(s) β(s)`**:
If `ρ₀ ∈ ℂ` satisfies `1 / 2 < Re ρ₀ < 1` and `intrinsicGaussianDedekindZeta ρ₀ = 0`, then for
**every** `σ₁ ∈ (1 / 2, Re ρ₀)`, **every** constant `C ≥ 0`, and **every** `N₀ ∈ ℕ`, there
exists `N ≥ N₀` (`N ≥ 1`) such that the **pure first-power split-prime logarithmic sum**
`Θ_split(N) = ∑_{p ≤ N, p prime, p ≡ 1 (mod 4)} 2 log p` satisfies
`C * (N : ℝ) ^ σ₁ < |splitPrimeTheta N - (N : ℝ)|`. -/
theorem offLineZero_forces_firstPower_splitPrime_oscillation
    {ρ₀ : ℂ} (hone : ρ₀.re < 1)
    (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |splitPrimeTheta N - (N : ℝ)| := by
  let δ : ℝ := (σ₁ - 1 / 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_big : ℝ := C + 4 / δ ^ 2 + 2
  have hC_big : 0 ≤ C_big := by
    have : 0 ≤ 4 / δ ^ 2 := by positivity
    dsimp [C_big]; linarith
  obtain ⟨N, hNN₀, hN1, hosc⟩ := offLineZero_forces_gaussianChebyshev_oscillation
    hone hzero hσ₁_low hσ₁_high C_big hC_big N₀
  refine ⟨N, hNN₀, hN1, ?_⟩
  rcases gaussianChebyshevPsi_sub_splitPrimeTheta_bounds hN1 with ⟨hrem_nonneg, hrem_le⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlog_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ :=
    Real.log_le_rpow_div hN_pos.le hδ
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by
    have hmul := mul_le_mul hlog_rpow hlog_rpow hlogN_nonneg (by positivity)
    calc (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
      _ ≤ ((N : ℝ) ^ δ / δ) * ((N : ℝ) ^ δ / δ) := hmul
      _ = ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by ring
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
  have hrpow_comb : (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ δ) ^ 2 = (N : ℝ) ^ (1 / 2 + 2 * δ) := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; ring
  have hexp_le : (N : ℝ) ^ (1 / 2 + 2 * δ) ≤ (N : ℝ) ^ σ₁ :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ]; linarith)
  have hlog2_le : Real.log 2 ≤ (N : ℝ) ^ σ₁ := by
    have h1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    exact h1.trans (Real.one_le_rpow hN_ge1 (by linarith))
  have hrem_rpow : gaussianChebyshevPsi N - splitPrimeTheta N ≤
      (4 / δ ^ 2 + 1) * (N : ℝ) ^ σ₁ := by
    calc gaussianChebyshevPsi N - splitPrimeTheta N
        ≤ Real.log 2 + 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hrem_le
      _ ≤ (N : ℝ) ^ σ₁ + 4 * (N : ℝ) ^ (1 / 2 : ℝ) * (((N : ℝ) ^ δ) ^ 2 / δ ^ 2) := by
          rw [← hsqrt_eq]
          refine add_le_add hlog2_le ?_
          exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = (N : ℝ) ^ σ₁ + (4 / δ ^ 2) * ((N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ δ) ^ 2) := by ring
      _ = (N : ℝ) ^ σ₁ + (4 / δ ^ 2) * (N : ℝ) ^ (1 / 2 + 2 * δ) := by rw [hrpow_comb]
      _ ≤ (N : ℝ) ^ σ₁ + (4 / δ ^ 2) * (N : ℝ) ^ σ₁ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = (4 / δ ^ 2 + 1) * (N : ℝ) ^ σ₁ := by ring
  have htri : |gaussianChebyshevPsi N - (N : ℝ)| ≤
      |splitPrimeTheta N - (N : ℝ)| + (gaussianChebyshevPsi N - splitPrimeTheta N) := by
    have heq : gaussianChebyshevPsi N - (N : ℝ) =
        (splitPrimeTheta N - (N : ℝ)) + (gaussianChebyshevPsi N - splitPrimeTheta N) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hrem_nonneg])
  have hpow_pos : 0 < (N : ℝ) ^ σ₁ := Real.rpow_pos_of_pos hN_pos _
  have hsplit_C : C_big * (N : ℝ) ^ σ₁ =
      C * (N : ℝ) ^ σ₁ + (4 / δ ^ 2 + 1) * (N : ℝ) ^ σ₁ + (N : ℝ) ^ σ₁ := by
    dsimp [C_big]; ring
  linarith

end
end F1.ThetaLinkModel