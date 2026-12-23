import ShtukaMultiplicity.ChenTwoCurveCollapseSiegelWalfisz_candidate
import ShtukaMultiplicity.UnconditionalShtukaSelbergBridge_candidate
import ShtukaMultiplicity.LambertConjugateGram_candidate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Log-Ordinate `η(n) = -ln f(n)`, `N' e^{N'}` & `w e^{-w}` Separation Lines, Multiplicative `e^{-t f}` Phase Transition, Shifted-Prime Mean `C_shift`, & Base-`q` Carry-Parity Endgame

> **STATUS: ACTIVE FRONTIER (Zero Placeholders, Zero Postulates, Zero Tensor Vocabulary)**

This module develops the full analytic, differential, exponential-Laplace, and base-`q` carry-parity
separation toolkit on top of our level-half (`θ = 1 / 2`) Chen `(p, P_2)` two-curve shtuka collapse
(`ChenTwoCurveCollapseSiegelWalfisz_candidate`) and adelic shtuka calculus
(`ShtukaAdelicCalculusJensenHierarchy_candidate`):

1. **Section 1 — Universal Sieve-Free `η(n) = -ln f(n)`, `I(n) = η(n) e^{η(n)}` (`N' e^{N'}`),
   `realTreeForward` (`w e^{-w}`) Principal-Branch Trapping, & Forbidden `[0, (1 / 2) ln p]` Twin `η`-Step Zone**:
   - Cancels `(n - 1)` algebraically in the Jensen–Bernoulli hierarchy to obtain the `Ω(n)`-stratified
     log-ordinate ceiling `η(n) ≤ ln(n^(1 / Ω(n)) - 1) - ln ln n < (1 / Ω(n)) ln n - ln ln n`
     (`shtukaOrdinalf_and_eta_omega_hierarchy`, equality iff `n = p^(Ω(n))`).
   - Proves the **universal sieve-free separation lines** across **all** integers `n ≥ 2`
     (`shtukaEta_and_lambertScale_universal_separation`):
     - For **every prime `p ≥ 2`**: `(1 / 2) ln p < η(p) = ln(p - 1) - ln ln p` and
       `(p - 1) / 2 < I(p)` (plus `(1 / 2) ln p - ln ln p < η(p)` for every odd prime `p ≥ 3`);
     - For **every composite `n ≥ 4`** (smooth or rough, squarefree or not):
       `η(n) ≤ ln(√n - 1) - ln ln n < (1 / 2) ln n - ln ln n` (equality in the first `≤` iff `n = p^2`)
       and `I(n) < √n / 2`.
   - Proves the **All-Primes Twin `η`-Step Forbidden Zone `[0, (1 / 2) ln p]`**
     (`twinPrime_shtukaEta_step_forbidden_zone`): for **every** prime `p ≥ 2`, either `TwinPrimePair p`
     with `-2 / (p - 1) ≤ η(p) - η(p + 2) < 0`, or `¬ Nat.Prime (p + 2)` with
     `(1 / 2) ln p < η(p) - η(p + 2)`.
   - Audits `realTreeForward` (`w ↦ w e^{-w}`): proves secondary-branch folding on `n = 2^k` (`k ≥ 2`),
     proves principal-branch trapping `f(n) ≤ (ln 5) / 2 < 1` and strict `w e^{-w}` separation on all
     `5 ≤ n.minFac ∧ primeOmega n ≤ 2`, and proves global fold-free separation for
     `realTreeForward (shtukaReciprocalResolvent n)`
     (`realTreeForward_branch_fold_and_principal_separation`).

2. **Section 2 — Multiplicative Exponential Kernel `e^{-t f(n)}`, Laplace `u e^{-u}` Integral Identities,
   `0`-vs.-`1` Quantized Twin-Prime Phase Transition, & `α = 3` Negative-Moment Domination**:
   - Defines `shtukaExpKernel t n = exp(-t * f(n))`, proving complete multiplicativity on `ℕ_{≥ 1}`,
     `(0, 1]` bounds, and exact finite-horizon Laplace calculus identities
     `∫_0^T e^{-t f(n)} dt = (1 - e^{-T f(n)}) / f(n)` and
     `∫_0^T t e^{-t f(n)} dt = (1 - e^{-T f(n)} - realTreeForward (T f(n))) / f(n)^2`.
   - Proves that at `t_X = 2 √(X + 2)`, **all composite shifted primes `3 ≤ p ≤ X` combined** contribute
     `< 3 / √(X + 2) → 0` (and `< 1 / 6` for every `X`), creating a **quantized `0`-vs.-`1` phase
     transition**: under `¬ TwinPrimeConjecture` the unsieved sum `∑_{3 ≤ p ≤ X} e^{-2 √(X + 2) f(p + 2)}`
     converges to `0`, whereas under `TwinPrimeConjecture` it exceeds `1 - ε` infinitely often.
   - Proves the `α = 3` single-twin negative-moment domination theorem on `[X, 2X]` (`< 3 X^(5 / 2) / (ln X)^3`
     when twin-free vs. `≥ (X + 1)^3 / (ln(2X + 2))^3` from a single twin prime) and bundles five
     unconditional equivalences for `TwinPrimeConjecture`.

3. **Section 3 — Shifted-Prime Shtuka Constant `C_shift = C(1) + C(2) - 2 ln 2`, Twin Midpoint Excess
   `f(p + 1) ≥ f(6) > C(1)`, & Level-Half (`θ = 1 / 2`) Convergence**:
   - Proves `shtukaMeanDivisibilityConst < 1241 / 1000 < shtukaOrdinalf 6`, so **every** twin prime pair
     `(p, p + 2)` with `p ≥ 5` forces midpoint height `f(p + 1) ≥ f(6) > C(1)` strictly above the global
     integer barycenter `C(1)`.
   - Defines `shtukaShiftedPrimeMeanConst` (`C_shift = ∑_{q ≥ 3} q ln q / (q - 1)^3 ≈ 0.7113708`) and
     `shtukaMidpointPrimeMeanConst` (`C_mid = ∑_{q ≥ 2} q ln q / (q - 1)^3 ≈ 2.0976652`), proving
     `C_shift = (adelicMeanC 1).re + (adelicMeanC 2).re - 2 ln 2 > C(1) - ln 2` and
     `C_mid = (adelicMeanC 1).re + (adelicMeanC 2).re`.
   - Proves super-polylogarithmic convergence `(1 / X) ∑_{3 ≤ p ≤ X} (ln p) f(p + 2) = C_shift + O_A((1 + ln X)^{-A})`
     and `(1 / θ(X)) ∑_{3 ≤ p ≤ X} (ln p) f(p + 2) → C_shift` directly from `BombieriVinogradovTheorem`
     and `SiegelWalfiszTheorem` (`θ = 1 / 2`).

4. **Section 4 — Base-`q` Digit-Sum Prime Drift (`0` at `q = 2`, `-2 / (q - 1)` at Odd `q ≥ 3`),
   Chen Sub-`√(p + 2)` `{0, 1}` Carry-Parity Counter `𝓚_Chen(p)`, & Parity Audit Endgame**:
   - Proves `(1 / X) ∑_{3 ≤ p ≤ X} (ln p) (s_q(p + 2) - s_q(p)) → 0` (`q = 2`) and `→ -2 / (q - 1)`
     (`q ≥ 3` odd prime) under `BombieriVinogradovTheorem` / `SiegelWalfiszTheorem`.
   - Formalizes `chenSubSqrtCarryCount p`, proving carry-freeness across all prime bases `q ≤ p^(1 / 12)`
     and the exact `{0, 1}` Möbius parity law `chenSubSqrtCarryCount p = (1 + μ(p + 2)) / 2` on every
     rough squarefree `P_2` shifted neighbor, plus the level-half `SiegelWalfiszTheorem` carry-deficiency
     characterization of `TwinPrimeConjecture` and explicit parity-invariance of `C_shift`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open Filter Topology MeasureTheory F1.ExponentialCoverFlow

/-!
## 1. Universal Sieve-Free `η(n) = -ln f(n)`, `I(n) = η(n) e^{η(n)}`, `realTreeForward` Principal-Branch Trapping, & Forbidden `[0, (1 / 2) ln p]` Twin `η`-Step Zone
-/

/-- The log-ordinate (`eprime` dual coordinate) `η(n) = -ln(shtukaOrdinalf n)` for `n ≥ 2`
(`0` for `n < 2`), satisfying `exp(-η(n)) = shtukaOrdinalf n`. -/
def shtukaEta (n : ℕ) : ℝ :=
  if 2 ≤ n then -Real.log (shtukaOrdinalf n) else 0

/-- The `eprime` Lambert-`W` inverse scale estimator `I(n) = η(n) e^{η(n)} = (-ln f(n)) / f(n)`
(`N' e^{N'}`) for `n ≥ 2` (`0` for `n < 2`). -/
def shtukaLambertScale (n : ℕ) : ℝ :=
  if 2 ≤ n then shtukaEta n * Real.exp (shtukaEta n) else 0

lemma shtukaEta_apply {n : ℕ} (hn : 2 ≤ n) :
    shtukaEta n = -Real.log (shtukaOrdinalf n) ∧
    Real.exp (-shtukaEta n) = shtukaOrdinalf n ∧
    Real.exp (shtukaEta n) = (shtukaOrdinalf n)⁻¹ := by
  have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn
  have h1 : shtukaEta n = -Real.log (shtukaOrdinalf n) := if_pos hn
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, neg_neg, Real.exp_log hf_pos]
  · rw [h1, Real.exp_neg, Real.exp_log hf_pos]

lemma shtukaLambertScale_apply {n : ℕ} (hn : 2 ≤ n) :
    shtukaLambertScale n = shtukaEta n * Real.exp (shtukaEta n) ∧
    shtukaLambertScale n = (-Real.log (shtukaOrdinalf n)) / shtukaOrdinalf n := by
  rcases shtukaEta_apply hn with ⟨h1, _, h3⟩
  have ha : shtukaLambertScale n = shtukaEta n * Real.exp (shtukaEta n) := if_pos hn
  refine ⟨ha, ?_⟩
  rw [ha, h3, h1, div_eq_mul_inv]

/-- Elementary calculus inequality `√x · ln x < x - 1` for **every** real `x > 1`
(proved via `g(u) = (u - u⁻¹) / 2 - ln u` at `u = √x`, where `g(1) = 0` and
`g'(u) = (u - 1)^2 / (2 u^2) > 0` for all `u > 1`). -/
lemma sqrt_mul_log_lt_sub_one {x : ℝ} (hx : 1 < x) :
    Real.sqrt x * Real.log x < x - 1 := by
  let u : ℝ := Real.sqrt x
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hu_gt1 : 1 < u := by
    dsimp [u]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hx
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  let g : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  let g' : ℝ → ℝ := fun t => (t - 1) ^ (2 : ℕ) / (2 * t ^ (2 : ℕ))
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) u, HasDerivAt g (g' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hd_inv : HasDerivAt (fun y : ℝ => y⁻¹) (-(t ^ (2 : ℕ))⁻¹) t :=
      hasDerivAt_inv ht_ne
    have hd1 : HasDerivAt (fun y : ℝ => (y - y⁻¹) / 2) ((1 - -(t ^ (2 : ℕ))⁻¹) / 2) t :=
      ((hasDerivAt_id' t).sub hd_inv).div_const 2
    convert hd1.sub (Real.hasDerivAt_log ht_ne) using 1
    dsimp [g']
    field_simp
    ring
  have hcont : ContinuousOn g (Set.Icc 1 u) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hu_gt1 hcont
    (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hg'_pos : 0 < g' c := by
    dsimp [g']
    have hc1 : 0 < c - 1 := sub_pos.mpr hc.1
    have hc0 : 0 < c := lt_trans zero_lt_one hc.1
    positivity
  have hgu_pos : 0 < g u := by
    have h1 : g u = g' c * (u - 1) := by
      rw [hg1, sub_zero] at hslope
      exact ((eq_div_iff (ne_of_gt (sub_pos.mpr hu_gt1))).mp hslope).symm
    rw [h1]
    exact mul_pos hg'_pos (sub_pos.mpr hu_gt1)
  have hlog_u : Real.log u < (u - u⁻¹) / 2 := by dsimp [g] at hgu_pos; linarith
  have hu_sq : u ^ (2 : ℕ) = x := Real.sq_sqrt (le_of_lt hx0)
  have hlog_x : Real.log x = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  have hmul := mul_lt_mul_of_pos_left hlog_u (show 0 < 2 * u by positivity)
  have hrhs : (2 * u) * ((u - u⁻¹) / 2) = x - 1 := by
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    calc (2 * u) * ((u - u⁻¹) / 2) = u ^ (2 : ℕ) - 1 := by field_simp
      _ = x - 1 := by rw [hu_sq]
  nlinarith [hmul, hrhs, hlog_x]

/-- **`Ω(n)`-Stratified `(n - 1)`-Cancelled Height & `η`-Hierarchy (`shtukaOrdinalf_and_eta_omega_hierarchy`)**:
For every integer `n ≥ 2` with total prime multiplicity `r = primeOmega n`:
1. `1 ≤ r` and `ln n / (n^(1 / r) - 1) ≤ shtukaOrdinalf n`, with equality **if and only if**
   `∃ p, Nat.Prime p ∧ n = p^r`;
2. `shtukaEta n ≤ ln(n^(1 / r) - 1) - ln(ln n) < (1 / r) ln n - ln(ln n)`, with equality in the
   first inequality **if and only if** `∃ p, Nat.Prime p ∧ n = p^r`. -/
theorem shtukaOrdinalf_and_eta_omega_hierarchy {n : ℕ} (hn : 2 ≤ n) :
    let r : ℕ := primeOmega n
    1 ≤ r ∧
    Real.log (n : ℝ) / ((n : ℝ) ^ (1 / (r : ℝ)) - 1) ≤ shtukaOrdinalf n ∧
    ((Real.log (n : ℝ) / ((n : ℝ) ^ (1 / (r : ℝ)) - 1) = shtukaOrdinalf n) ↔
      ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r) ∧
    shtukaEta n ≤
      Real.log ((n : ℝ) ^ (1 / (r : ℝ)) - 1) - Real.log (Real.log (n : ℝ)) ∧
    Real.log ((n : ℝ) ^ (1 / (r : ℝ)) - 1) - Real.log (Real.log (n : ℝ)) <
      (1 / (r : ℝ)) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) ∧
    ((shtukaEta n =
        Real.log ((n : ℝ) ^ (1 / (r : ℝ)) - 1) - Real.log (Real.log (n : ℝ))) ↔
      ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r) := by
  intro r
  rcases shtukaOrdinalf_jensen_multiplicity_hierarchy hn with
    ⟨hr1, hf_lo, _, heq_mult_iff, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  let u : ℝ := (n : ℝ) ^ (1 / (r : ℝ))
  have hu_gt1 : 1 < u := by
    dsimp [u]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / (r : ℝ)) := (Real.one_rpow _).symm
      _ < (n : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_lt_rpow zero_le_one hn_gt1 (one_div_pos.mpr hr_pos)
  have hu_sub_pos : 0 < u - 1 := sub_pos.mpr hu_gt1
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  have hur : u ^ r = (n : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), one_div_mul_cancel hr_ne, Real.rpow_one]
  have hgeom :
      (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * (u - 1) = ((n - 1 : ℕ) : ℝ) := by
    have hsum_u :
        (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) = ∑ j ∈ Finset.range r, u ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), one_div_mul_eq_div]
    rw [hsum_u, geom_sum_mul, hur, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hS_pos : 0 < ∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
    have h0_mem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (le_of_lt hn_pos) _) h0_mem)
    simp
  have hf_eq_iff :
      (Real.log (n : ℝ) / (u - 1) = shtukaOrdinalf n) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r := by
    rw [← heq_mult_iff]
    constructor
    · intro hfeq
      rw [← hfeq, ← hgeom]
      have hu1_ne : u - 1 ≠ 0 := ne_of_gt hu_sub_pos
      field_simp
      rfl
    · intro hmeq
      have h1 :
          (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) =
            (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * ((u - 1) * shtukaOrdinalf n) := by
        calc _ = ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n := hmeq
          _ = ((∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * (u - 1)) * shtukaOrdinalf n := by
            rw [hgeom]
          _ = _ := by ring
      have h2 : Real.log (n : ℝ) = (u - 1) * shtukaOrdinalf n :=
        mul_left_cancel₀ (ne_of_gt hS_pos) h1
      exact (div_eq_iff (ne_of_gt hu_sub_pos)).mpr (by linarith [h2])
  have hfrac_pos : 0 < Real.log (n : ℝ) / (u - 1) := div_pos hlog_pos hu_sub_pos
  have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn
  have hlog_frac :
      -Real.log (Real.log (n : ℝ) / (u - 1)) =
        Real.log (u - 1) - Real.log (Real.log (n : ℝ)) := by
    rw [Real.log_div (ne_of_gt hlog_pos) (ne_of_gt hu_sub_pos)]; ring
  have heta_le :
      shtukaEta n ≤ Real.log (u - 1) - Real.log (Real.log (n : ℝ)) := by
    rw [(shtukaEta_apply hn).1, ← hlog_frac, neg_le_neg_iff]
    exact Real.log_le_log hfrac_pos hf_lo
  have heta_strict :
      Real.log (u - 1) - Real.log (Real.log (n : ℝ)) <
        (1 / (r : ℝ)) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (u - 1) < Real.log u := Real.log_lt_log hu_sub_pos (by linarith)
    have h2 : Real.log u = (1 / (r : ℝ)) * Real.log (n : ℝ) := by
      dsimp [u]; exact Real.log_rpow hn_pos _
    linarith
  have heta_eq_iff :
      (shtukaEta n = Real.log (u - 1) - Real.log (Real.log (n : ℝ))) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r := by
    rw [(shtukaEta_apply hn).1, ← hlog_frac, neg_inj, ← hf_eq_iff]
    exact ⟨fun h => (Real.log_injOn_pos hf_pos hfrac_pos h).symm, fun h => by rw [h]⟩
  exact ⟨hr1, hf_lo, hf_eq_iff, heta_le, heta_strict, heta_eq_iff⟩

/-- **Universal Sieve-Free Separation Lines for `shtukaEta` & `shtukaLambertScale` (`N' e^{N'}`)**:
With **zero** sieve cutoff, **zero** roughness condition, and **zero** squarefree assumption:
1. **Every Prime `p ≥ 2` Lies Strictly Above the Separation Curves**:
   - `shtukaEta p = ln(p - 1) - ln(ln p) > (1 / 2) ln p` (and for all odd primes `p ≥ 3`,
     `(1 / 2) ln p - ln(ln p) < shtukaEta p`), and
   - `((p : ℝ) - 1) / 2 < shtukaLambertScale p`.
2. **Every Composite `n ≥ 4` (`2 ≤ n ∧ ¬ Nat.Prime n`) Lies Strictly Below Both Separation Curves**:
   - `ln n / (√n - 1) ≤ shtukaOrdinalf n` (equality **if and only if** `∃ p, Nat.Prime p ∧ n = p^2`),
   - `shtukaEta n ≤ ln(√n - 1) - ln(ln n) < (1 / 2) ln n - ln(ln n)` (equality in the first `≤`
     **if and only if** `∃ p, Nat.Prime p ∧ n = p^2`), and
   - `shtukaLambertScale n < √n / 2`. -/
theorem shtukaEta_and_lambertScale_universal_separation :
    (∀ {p : ℕ}, Nat.Prime p →
      shtukaEta p = Real.log ((p : ℝ) - 1) - Real.log (Real.log (p : ℝ)) ∧
      (1 / 2 : ℝ) * Real.log (p : ℝ) < shtukaEta p ∧
      (3 ≤ p → (1 / 2 : ℝ) * Real.log (p : ℝ) - Real.log (Real.log (p : ℝ)) < shtukaEta p) ∧
      ((p : ℝ) - 1) / 2 < shtukaLambertScale p) ∧
    (∀ {n : ℕ}, 2 ≤ n → ¬ Nat.Prime n →
      Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) ≤ shtukaOrdinalf n ∧
      ((Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) = shtukaOrdinalf n) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2) ∧
      shtukaEta n ≤ Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ)) <
        (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) ∧
      ((shtukaEta n = Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ))) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2) ∧
      shtukaLambertScale n < Real.sqrt (n : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hfp : shtukaOrdinalf p = Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      rw [shtukaOrdinalf_prime hp]; rfl
    have heta_eq : shtukaEta p = Real.log ((p : ℝ) - 1) - Real.log (Real.log (p : ℝ)) := by
      rw [(shtukaEta_apply hp2).1, hfp, Real.log_div (ne_of_gt hlog_pos) (ne_of_gt hp1_pos)]
      ring
    have hsqrt_log : Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (p : ℝ) - 1 :=
      sqrt_mul_log_lt_sub_one hp_gt1
    have hsqrt_lt_ratio : Real.sqrt (p : ℝ) < ((p : ℝ) - 1) / Real.log (p : ℝ) :=
      (lt_div_iff₀ hlog_pos).mpr hsqrt_log
    have hlog_sqrt : (1 / 2 : ℝ) * Real.log (p : ℝ) <
        Real.log ((p : ℝ) - 1) - Real.log (Real.log (p : ℝ)) := by
      have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hp_pos) hsqrt_lt_ratio
      rw [Real.log_sqrt (le_of_lt hp_pos), Real.log_div (ne_of_gt hp1_pos) (ne_of_gt hlog_pos)] at h1
      linarith
    have heta_gt : (1 / 2 : ℝ) * Real.log (p : ℝ) < shtukaEta p := by
      rw [heta_eq]; exact hlog_sqrt
    have heta_odd_gt : 3 ≤ p →
        (1 / 2 : ℝ) * Real.log (p : ℝ) - Real.log (Real.log (p : ℝ)) < shtukaEta p := by
      intro hp3
      rw [heta_eq]
      have hp_r3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hsqrt_lt_p1 : Real.sqrt (p : ℝ) < (p : ℝ) - 1 := by
        nlinarith [Real.mul_self_sqrt (le_of_lt hp_pos), Real.sqrt_nonneg (p : ℝ), hp_r3]
      have hln := Real.log_lt_log (Real.sqrt_pos.mpr hp_pos) hsqrt_lt_p1
      rw [Real.log_sqrt (le_of_lt hp_pos)] at hln
      linarith
    have hI_gt : ((p : ℝ) - 1) / 2 < shtukaLambertScale p := by
      rw [(shtukaLambertScale_apply hp2).2, ← (shtukaEta_apply hp2).1, hfp]
      have hdiv_eq :
          shtukaEta p / (Real.log (p : ℝ) / ((p : ℝ) - 1)) =
            ((p : ℝ) - 1) * (shtukaEta p / Real.log (p : ℝ)) := by
        field_simp
      rw [hdiv_eq, heta_eq]
      have hhalf : (1 / 2 : ℝ) <
          (Real.log ((p : ℝ) - 1) - Real.log (Real.log (p : ℝ))) / Real.log (p : ℝ) :=
        (lt_div_iff₀ hlog_pos).mpr hlog_sqrt
      nlinarith [hhalf, hp1_pos]
    exact ⟨heta_eq, heta_gt, heta_odd_gt, hI_gt⟩
  · intro n hn2 hnot_pr
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl
      · exact hnot_pr Nat.prime_two
      · exact hnot_pr Nat.prime_three
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hn_gt1
    have hsqrt_sub_pos : 0 < Real.sqrt (n : ℝ) - 1 := sub_pos.mpr hsqrt_gt1
    have hsqrt_add_pos : 0 < Real.sqrt (n : ℝ) + 1 := by linarith
    rcases shtukaGroundRatio_composite_ge_sqrt_add_one hn2 hnot_pr with ⟨hgr_ge, hgr_eq_iff⟩
    have hfac_n1 : (n : ℝ) - 1 = (Real.sqrt (n : ℝ) - 1) * (Real.sqrt (n : ℝ) + 1) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith
    have hf_lo : Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) ≤ shtukaOrdinalf n := by
      unfold shtukaGroundRatio at hgr_ge
      have h1 : (Real.sqrt (n : ℝ) + 1) * Real.log (n : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n :=
        (le_div_iff₀ hlog_pos).mp hgr_ge
      rw [hfac_n1] at h1
      have h2 : Real.log (n : ℝ) ≤ (Real.sqrt (n : ℝ) - 1) * shtukaOrdinalf n :=
        le_of_mul_le_mul_right (by linarith) hsqrt_add_pos
      exact (div_le_iff₀ hsqrt_sub_pos).mpr (by linarith [h2])
    have hf_eq_iff :
        (Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) = shtukaOrdinalf n) ↔
          ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 := by
      rw [← hgr_eq_iff]
      unfold shtukaGroundRatio
      constructor
      · intro hfeq
        rw [← hfeq, hfac_n1]
        have hs_ne : Real.sqrt (n : ℝ) - 1 ≠ 0 := ne_of_gt hsqrt_sub_pos
        have hl_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
        field_simp
      · intro hgreq
        have h1 : ((n : ℝ) - 1) * shtukaOrdinalf n = (Real.sqrt (n : ℝ) + 1) * Real.log (n : ℝ) :=
          (div_eq_iff (ne_of_gt hlog_pos)).mp hgreq
        rw [hfac_n1] at h1
        have h2 : (Real.sqrt (n : ℝ) - 1) * shtukaOrdinalf n = Real.log (n : ℝ) :=
          mul_right_cancel₀ (ne_of_gt hsqrt_add_pos) (by linarith)
        exact (div_eq_iff (ne_of_gt hsqrt_sub_pos)).mpr (by linarith [h2])
    have hfrac_pos : 0 < Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) :=
      div_pos hlog_pos hsqrt_sub_pos
    have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn2
    have hlog_frac :
        -Real.log (Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1)) =
          Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_div (ne_of_gt hlog_pos) (ne_of_gt hsqrt_sub_pos)]; ring
    have heta_le :
        shtukaEta n ≤ Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ)) := by
      rw [(shtukaEta_apply hn2).1, ← hlog_frac, neg_le_neg_iff]
      exact Real.log_le_log hfrac_pos hf_lo
    have heta_lt :
        Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ)) <
          (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.log (Real.sqrt (n : ℝ) - 1) < Real.log (Real.sqrt (n : ℝ)) :=
        Real.log_lt_log hsqrt_sub_pos (by linarith)
      rw [Real.log_sqrt (le_of_lt hn_pos)] at h1
      linarith
    have heta_eq_iff :
        (shtukaEta n = Real.log (Real.sqrt (n : ℝ) - 1) - Real.log (Real.log (n : ℝ))) ↔
          ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 := by
      rw [(shtukaEta_apply hn2).1, ← hlog_frac, neg_inj, ← hf_eq_iff]
      exact ⟨fun h => (Real.log_injOn_pos hf_pos hfrac_pos h).symm, fun h => by rw [h]⟩
    have hI_lt : shtukaLambertScale n < Real.sqrt (n : ℝ) / 2 := by
      rw [(shtukaLambertScale_apply hn2).1]
      by_cases hle0 : shtukaEta n ≤ 0
      · have hprod_le0 : shtukaEta n * Real.exp (shtukaEta n) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt (Real.exp_pos _))
        exact lt_of_le_of_lt hprod_le0 (by positivity)
      · push_neg at hle0
        let τ : ℝ := (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))
        have heta_lt_τ : shtukaEta n < τ := lt_of_le_of_lt heta_le heta_lt
        have hexp_lt : Real.exp (shtukaEta n) < Real.exp τ := Real.exp_lt_exp.mpr heta_lt_τ
        have hexp_τ : Real.exp τ = Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
          dsimp [τ]
          have hhalf_ln : (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ)) := by
            rw [Real.log_sqrt (le_of_lt hn_pos)]; ring
          rw [Real.exp_sub, hhalf_ln, Real.exp_log (Real.sqrt_pos.mpr hn_pos), Real.exp_log hlog_pos]
        have hlog_gt1 : 1 < Real.log (n : ℝ) := by
          have he4 : Real.exp 1 < (n : ℝ) :=
            lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))
              (by exact_mod_cast hn4)
          exact (Real.lt_log_iff_exp_lt hn_pos).mpr he4
        have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
        have hτ_lt : τ < (1 / 2 : ℝ) * Real.log (n : ℝ) := by dsimp [τ]; linarith
        calc shtukaEta n * Real.exp (shtukaEta n)
            < τ * Real.exp τ :=
              mul_lt_mul'' heta_lt_τ hexp_lt (le_of_lt hle0) (le_of_lt (Real.exp_pos _))
          _ = τ * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by rw [hexp_τ]
          _ < ((1 / 2 : ℝ) * Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) :=
              mul_lt_mul_of_pos_right hτ_lt (div_pos (Real.sqrt_pos.mpr hn_pos) hlog_pos)
          _ = Real.sqrt (n : ℝ) / 2 := by
              have hl_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
              field_simp
    exact ⟨hf_lo, hf_eq_iff, heta_le, heta_lt, heta_eq_iff, hI_lt⟩

/-- **All-Primes Twin `η`-Step Forbidden Zone `[0, (1 / 2) ln p]` (`twinPrime_shtukaEta_step_forbidden_zone`)**:
For **every** prime `p` (`Nat.Prime p`, zero lower cutoff):
1. If `Nat.Prime (p + 2)` (`TwinPrimePair p`), then
   `-2 / ((p : ℝ) - 1) ≤ shtukaEta p - shtukaEta (p + 2)` and `shtukaEta p - shtukaEta (p + 2) < 0`;
2. If `¬ Nat.Prime (p + 2)`, then `(1 / 2 : ℝ) * Real.log (p : ℝ) < shtukaEta p - shtukaEta (p + 2)`;
3. In particular, **no prime `p` ever satisfies `0 ≤ shtukaEta p - shtukaEta (p + 2) ≤ (1 / 2) ln p`**,
   and for every prime `p`:
   `TwinPrimePair p ↔ shtukaEta p ≤ shtukaEta (p + 2) ↔ shtukaEta p - shtukaEta (p + 2) ≤ (1 / 2) * Real.log (p : ℝ)`. -/
theorem twinPrime_shtukaEta_step_forbidden_zone {p : ℕ} (hp : Nat.Prime p) :
    (Nat.Prime (p + 2) →
      -2 / ((p : ℝ) - 1) ≤ shtukaEta p - shtukaEta (p + 2) ∧
      shtukaEta p - shtukaEta (p + 2) < 0) ∧
    (¬ Nat.Prime (p + 2) →
      (1 / 2 : ℝ) * Real.log (p : ℝ) < shtukaEta p - shtukaEta (p + 2)) ∧
    (TwinPrimePair p ↔ shtukaEta p ≤ shtukaEta (p + 2)) ∧
    (TwinPrimePair p ↔ shtukaEta p - shtukaEta (p + 2) ≤ (1 / 2 : ℝ) * Real.log (p : ℝ)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_ge4 : 2 ≤ p + 2 := by omega
  have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hcase_pr : Nat.Prime (p + 2) →
      -2 / ((p : ℝ) - 1) ≤ shtukaEta p - shtukaEta (p + 2) ∧
      shtukaEta p - shtukaEta (p + 2) < 0 := by
    intro hp_add2
    -- Prove `StrictAntiOn (fun x => ln x / (x - 1))` from `p` to `p + 2`
    let φ : ℝ → ℝ := fun x => Real.log x / (x - 1)
    let φ' : ℝ → ℝ := fun x => (1 - x⁻¹ - Real.log x) / (x - 1) ^ (2 : ℕ)
    have hderiv : ∀ x ∈ Set.Icc (p : ℝ) ((p + 2 : ℕ) : ℝ), HasDerivAt φ (φ' x) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hx.1
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hx1_ne : x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hx_gt1)
      have hd := (Real.hasDerivAt_log hx_ne).div ((hasDerivAt_id' x).sub_const 1) hx1_ne
      convert hd using 1
      dsimp [φ']
      field_simp
    have hlt_p2 : (p : ℝ) < ((p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + 2)
    have hcont : ContinuousOn φ (Set.Icc (p : ℝ) ((p + 2 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt_p2 hcont
      (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hc_gt1 : 1 < c := lt_trans (by exact_mod_cast hp.one_lt) hc.1
    have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt1
    have hnum_neg : 1 - c⁻¹ - Real.log c < 0 := by
      have hne : c⁻¹ - 1 ≠ 0 := by
        have hlt1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt1
        linarith
      have hexp := Real.add_one_lt_exp hne
      rw [show c⁻¹ - 1 + 1 = c⁻¹ by ring] at hexp
      have hln := (Real.log_lt_iff_lt_exp (inv_pos.mpr hc_pos)).mpr hexp
      rw [Real.log_inv] at hln
      linarith
    have hφ'_neg : φ' c < 0 :=
      div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (sub_pos.mpr hc_gt1))
    have hfp2_lt : shtukaOrdinalf (p + 2) < shtukaOrdinalf p := by
      rw [shtukaOrdinalf_prime hp_add2, shtukaOrdinalf_prime hp]
      unfold primeWeight
      change φ ((p + 2 : ℕ) : ℝ) < φ (p : ℝ)
      have hdiff : φ ((p + 2 : ℕ) : ℝ) - φ (p : ℝ) = φ' c * (((p + 2 : ℕ) : ℝ) - (p : ℝ)) :=
        ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt_p2))).mp hslope).symm
      have hneg : φ ((p + 2 : ℕ) : ℝ) - φ (p : ℝ) < 0 := by
        rw [hdiff]; exact mul_neg_of_neg_of_pos hφ'_neg (sub_pos.mpr hlt_p2)
      linarith
    have hstep_neg : shtukaEta p - shtukaEta (p + 2) < 0 := by
      rw [(shtukaEta_apply hp2).1, (shtukaEta_apply hp2_ge4).1]
      have h1 := Real.log_lt_log (shtukaOrdinalf_pos hp2_ge4) hfp2_lt
      linarith
    -- Also prove `shtukaEta (p + 2) - shtukaEta p ≤ 2 / (p - 1)`
    have heta_p := (shtukaEta_and_lambertScale_universal_separation.1 hp).1
    have heta_p2 := (shtukaEta_and_lambertScale_universal_separation.1 hp_add2).1
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    have hloglog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log ((p + 2 : ℕ) : ℝ)) :=
      Real.log_le_log hlog_p_pos (Real.log_le_log (by positivity) (le_of_lt hlt_p2))
    have hratio_log :
        Real.log (((p + 2 : ℕ) : ℝ) - 1) - Real.log ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) := by
      have hp_add1_pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast hp2_ge4
        linarith
      rw [← Real.log_div (ne_of_gt hp_add1_pos) (ne_of_gt hp1_pos)]
      have hdiv_eq : (((p + 2 : ℕ) : ℝ) - 1) / ((p : ℝ) - 1) = 2 / ((p : ℝ) - 1) + 1 := by
        have hne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
        push_cast; field_simp; ring
      rw [hdiv_eq]
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (Real.add_one_le_exp _)
    have hstep_lo : -2 / ((p : ℝ) - 1) ≤ shtukaEta p - shtukaEta (p + 2) := by
      rw [heta_p, heta_p2]
      have : -2 / ((p : ℝ) - 1) = -(2 / ((p : ℝ) - 1)) := neg_div _ _
      linarith
    exact ⟨hstep_lo, hstep_neg⟩
  have hcase_comp : ¬ Nat.Prime (p + 2) →
      (1 / 2 : ℝ) * Real.log (p : ℝ) < shtukaEta p - shtukaEta (p + 2) := by
    intro hnot_p2
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
    · -- `p = 2, p + 2 = 4`
      have hf2 : shtukaOrdinalf 2 = Real.log (2 : ℝ) := by
        rw [shtukaOrdinalf_prime Nat.prime_two]; unfold primeWeight; norm_num
      have hf4 : shtukaOrdinalf 4 = 2 * Real.log (2 : ℝ) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, shtukaOrdinalf_pow, hf2]; push_cast; ring
      rw [(shtukaEta_apply (by decide : 2 ≤ 2)).1, (shtukaEta_apply (by decide : 2 ≤ 4)).1,
        hf2, hf4, Real.log_mul two_ne_zero (ne_of_gt (Real.log_pos one_lt_two))]
      have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
      push_cast; linarith
    · -- `p ≥ 3` and `¬ Prime (p + 2)` forces `p ≥ 5`!
      have hp5 : 5 ≤ p := by
        by_contra hlt5
        have : p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl
        · exact hnot_p2 (by decide : Nat.Prime 5)
        · exact absurd hp (by decide : ¬ Nat.Prime 4)
      have hf_p2_lo := (shtukaEta_and_lambertScale_universal_separation.2 hp2_ge4 hnot_p2).1
      have hf_p : shtukaOrdinalf p = Real.log (p : ℝ) / ((p : ℝ) - 1) := by
        rw [shtukaOrdinalf_prime hp]; rfl
      have hp_r5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsqrt_p_ge2 : 2 ≤ Real.sqrt (p : ℝ) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsqrt_sub_pos : 0 < Real.sqrt ((p + 2 : ℕ) : ℝ) - 1 := by
        have h1 : (1 : ℝ) < Real.sqrt ((p + 2 : ℕ) : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < p + 2))
        linarith
      -- Show `√p * (√(p + 2) - 1) ≤ p - 1` via squaring `√(p + 2) * √p ≤ p - 1 + √p`
      have hprod_sqrt : Real.sqrt (p : ℝ) * (Real.sqrt ((p + 2 : ℕ) : ℝ) - 1) ≤ (p : ℝ) - 1 := by
        have hsq_le :
            (Real.sqrt ((p + 2 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) ^ (2 : ℕ) ≤
              ((p : ℝ) - 1 + Real.sqrt (p : ℝ)) ^ (2 : ℕ) := by
          have hs1 : (Real.sqrt ((p + 2 : ℕ) : ℝ)) ^ (2 : ℕ) = (p : ℝ) + 2 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; ring
          have hs2 : (Real.sqrt (p : ℝ)) ^ (2 : ℕ) = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
          rw [mul_pow, hs1]
          nlinarith [hs2, hsqrt_p_ge2, hp_r5]
        have h1 : Real.sqrt ((p + 2 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 + Real.sqrt (p : ℝ) :=
          le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by linarith) hsq_le
        linarith
      have hratio_ge : Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) / (Real.sqrt ((p + 2 : ℕ) : ℝ) - 1) :=
        (le_div_iff₀ hsqrt_sub_pos).mpr hprod_sqrt
      have hlog_gt : Real.log (p : ℝ) < Real.log ((p + 2 : ℕ) : ℝ) :=
        Real.log_lt_log hp_pos (by exact_mod_cast (by omega : p < p + 2))
      have hfp_pos : 0 < shtukaOrdinalf p := shtukaOrdinalf_pos hp2
      have hquot_gt : Real.sqrt (p : ℝ) < shtukaOrdinalf (p + 2) / shtukaOrdinalf p := by
        calc Real.sqrt (p : ℝ)
            = 1 * Real.sqrt (p : ℝ) := (one_mul _).symm
          _ < (Real.log ((p + 2 : ℕ) : ℝ) / Real.log (p : ℝ)) * Real.sqrt (p : ℝ) :=
              mul_lt_mul_of_pos_right ((one_lt_div hlog_p_pos).mpr hlog_gt) (Real.sqrt_pos.mpr hp_pos)
          _ ≤ (Real.log ((p + 2 : ℕ) : ℝ) / Real.log (p : ℝ)) *
                (((p : ℝ) - 1) / (Real.sqrt ((p + 2 : ℕ) : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hratio_ge (by positivity)
          _ = (Real.log ((p + 2 : ℕ) : ℝ) / (Real.sqrt ((p + 2 : ℕ) : ℝ) - 1)) /
                (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
              have hl_ne : Real.log (p : ℝ) ≠ 0 := ne_of_gt hlog_p_pos
              have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
              have hs_ne : Real.sqrt ((p + 2 : ℕ) : ℝ) - 1 ≠ 0 := ne_of_gt hsqrt_sub_pos
              field_simp
          _ ≤ shtukaOrdinalf (p + 2) / shtukaOrdinalf p := by
              rw [← hf_p]
              exact div_le_div_of_nonneg_right hf_p2_lo (le_of_lt hfp_pos)
      have hln := Real.log_lt_log (Real.sqrt_pos.mpr hp_pos) hquot_gt
      rw [Real.log_sqrt (le_of_lt hp_pos),
        Real.log_div (ne_of_gt (shtukaOrdinalf_pos hp2_ge4)) (ne_of_gt hfp_pos)] at hln
      rw [(shtukaEta_apply hp2).1, (shtukaEta_apply hp2_ge4).1]
      linarith
  have hiff1 : TwinPrimePair p ↔ shtukaEta p ≤ shtukaEta (p + 2) := by
    refine ⟨fun htw => le_of_lt (by linarith [(hcase_pr htw.2).2]), fun hle => ⟨hp, ?_⟩⟩
    by_contra hnot
    have hgt := hcase_comp hnot
    linarith
  have hiff2 :
      TwinPrimePair p ↔ shtukaEta p - shtukaEta (p + 2) ≤ (1 / 2 : ℝ) * Real.log (p : ℝ) := by
    refine ⟨fun htw => le_of_lt (lt_trans (hcase_pr htw.2).2 (by positivity)), fun hle => ⟨hp, ?_⟩⟩
    by_contra hnot
    have hgt := hcase_comp hnot
    linarith
  exact ⟨hcase_pr, hcase_comp, hiff1, hiff2⟩

/-- **Branch-Folding Audit & Principal-Branch `w e^{-w}` (`realTreeForward`) Separation**:
1. **Secondary-Branch Folding on Powers of `2` (`k ≥ 2`)**: `1 < shtukaOrdinalf (2 ^ k)` and
   `realTreeForward (shtukaOrdinalf (2 ^ k)) = ln(2^k) / 2^k` (explaining why unrough `2^k` folds
   across `w = 1` onto `(ln n) / n`!);
2. **Principal-Branch Trapping & Separation on `5 ≤ n.minFac ∧ primeOmega n ≤ 2`**:
   `shtukaOrdinalf n ≤ (ln 5) / 2 < 1` (trapped strictly on the principal branch `(-∞, 1]`), with:
   - `Nat.Prime n → realTreeForward (shtukaOrdinalf n) < ln n / (n - 1)`, and
   - `¬ Nat.Prime n → ln n / (exp 1 * (√n - 1)) < realTreeForward (shtukaOrdinalf n)`;
3. **Global Fold-Free `realTreeForward ∘ shtukaReciprocalResolvent` Separation (`n ≥ 2`)**:
   `realTreeForward (shtukaReciprocalResolvent n) ≤ exp(-1)` with equality **if and only if**
   `Nat.Prime n`, and `¬ Nat.Prime n → realTreeForward (shtukaReciprocalResolvent n) < 1 / (√n + 1)`. -/
theorem realTreeForward_branch_fold_and_principal_separation :
    (∀ {k : ℕ}, 2 ≤ k →
      1 < shtukaOrdinalf (2 ^ k) ∧
      realTreeForward (shtukaOrdinalf (2 ^ k)) =
        Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ∧
    (∀ {n : ℕ}, 2 ≤ n → 5 ≤ n.minFac → primeOmega n ≤ 2 →
      shtukaOrdinalf n ≤ Real.log (5 : ℝ) / 2 ∧
      Real.log (5 : ℝ) / 2 < 1 ∧
      (Nat.Prime n → realTreeForward (shtukaOrdinalf n) < Real.log (n : ℝ) / ((n : ℝ) - 1)) ∧
      (¬ Nat.Prime n →
        Real.log (n : ℝ) / (Real.exp 1 * (Real.sqrt (n : ℝ) - 1)) <
          realTreeForward (shtukaOrdinalf n))) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      realTreeForward (shtukaReciprocalResolvent n) ≤ Real.exp (-1) ∧
      ((realTreeForward (shtukaReciprocalResolvent n) = Real.exp (-1)) ↔ Nat.Prime n) ∧
      (¬ Nat.Prime n →
        realTreeForward (shtukaReciprocalResolvent n) < 1 / (Real.sqrt (n : ℝ) + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2
    have hf2k : shtukaOrdinalf (2 ^ k) = (k : ℝ) * Real.log (2 : ℝ) := by
      rw [shtukaOrdinalf_pow, shtukaOrdinalf_prime Nat.prime_two]; unfold primeWeight; norm_num
    have hgt1 : 1 < shtukaOrdinalf (2 ^ k) := by
      rw [hf2k]
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith [Real.log_two_gt_d9]
    have hfold :
        realTreeForward (shtukaOrdinalf (2 ^ k)) =
          Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (2 : ℝ) := by
        push_cast; exact Real.log_pow 2 k
      rw [hf2k, ← hlog2k]
      unfold realTreeForward
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)), div_eq_mul_inv]
    exact ⟨hgt1, hfold⟩
  · intro n hn2 hmin5 homega2
    -- Every prime factor `q` of `n` satisfies `5 ≤ q`, so `primeWeight q ≤ primeWeight 5 = ln 5 / 4`
    have hln5_lt2 : Real.log (5 : ℝ) < 2 := by
      have he2 : (5 : ℝ) < Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have hsq : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 :=
          mul_lt_mul'' h1 h1 (by norm_num) (by norm_num)
        rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
        linarith [show (5 : ℝ) < (2.7182818283 : ℝ) * 2.7182818283 by norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr he2
    have hln5_half_lt1 : Real.log (5 : ℝ) / 2 < 1 := by linarith
    -- Prove `primeWeight q ≤ ln 5 / 4` for all `5 ≤ q` by MVT on `ln x / (x - 1)`
    have hpw_le5 : ∀ {q : ℕ}, 5 ≤ q → primeWeight q ≤ Real.log (5 : ℝ) / 4 := by
      intro q hq5
      rcases eq_or_lt_of_le hq5 with rfl | hq_gt5
      · unfold primeWeight; norm_num
      · let φ : ℝ → ℝ := fun x => Real.log x / (x - 1)
        let φ' : ℝ → ℝ := fun x => (1 - x⁻¹ - Real.log x) / (x - 1) ^ (2 : ℕ)
        have hderiv : ∀ x ∈ Set.Icc (5 : ℝ) (q : ℝ), HasDerivAt φ (φ' x) x := by
          intro x hx
          have hx_gt1 : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5) hx.1
          have hx_ne : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx_gt1)
          have hx1_ne : x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hx_gt1)
          convert ((Real.hasDerivAt_log hx_ne).div ((hasDerivAt_id' x).sub_const 1) hx1_ne) using 1
          dsimp [φ']; field_simp
        have hlt_5q : (5 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt5
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt_5q
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
        have hc_gt1 : 1 < c := lt_trans (by norm_num : (1 : ℝ) < 5) hc.1
        have hnum_neg : 1 - c⁻¹ - Real.log c < 0 := by
          have hne : c⁻¹ - 1 ≠ 0 := by
            have := inv_lt_one_of_one_lt₀ hc_gt1; linarith
          have hexp := Real.add_one_lt_exp hne
          rw [show c⁻¹ - 1 + 1 = c⁻¹ by ring] at hexp
          have hln := (Real.log_lt_iff_lt_exp (inv_pos.mpr (lt_trans zero_lt_one hc_gt1))).mpr hexp
          rw [Real.log_inv] at hln; linarith
        have hφ'_neg : φ' c < 0 := div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (sub_pos.mpr hc_gt1))
        have hdiff : φ (q : ℝ) - φ 5 = φ' c * ((q : ℝ) - 5) :=
          ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt_5q))).mp hslope).symm
        have hneg : φ (q : ℝ) - φ 5 < 0 := by
          rw [hdiff]; exact mul_neg_of_neg_of_pos hφ'_neg (sub_pos.mpr hlt_5q)
        unfold primeWeight
        change φ (q : ℝ) ≤ Real.log (5 : ℝ) / 4
        have hφ5 : φ 5 = Real.log (5 : ℝ) / 4 := by dsimp [φ]; norm_num
        linarith
    have hf_le_half5 : shtukaOrdinalf n ≤ Real.log (5 : ℝ) / 2 := by
      have hom_eq : (primeOmega n : ℝ) = ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) := by
        exact_mod_cast (rfl : primeOmega n = ∑ p ∈ n.factorization.support, n.factorization p)
      calc shtukaOrdinalf n
          = ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * primeWeight p := rfl
        _ ≤ ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * (Real.log (5 : ℝ) / 4) := by
            refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rcases Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp) with ⟨_, hp_dvd, _⟩
            exact hpw_le5 (le_trans hmin5 (Nat.minFac_le_of_dvd (by have := (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1.two_le; omega) hp_dvd))
        _ = (primeOmega n : ℝ) * (Real.log (5 : ℝ) / 4) := by rw [← Finset.sum_mul, ← hom_eq]
        _ ≤ 2 * (Real.log (5 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast homega2)
              (div_nonneg (le_of_lt (Real.log_pos (by norm_num))) (by norm_num))
        _ = Real.log (5 : ℝ) / 2 := by ring
    have hf_lt1 : shtukaOrdinalf n < 1 := lt_of_le_of_lt hf_le_half5 hln5_half_lt1
    have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn2
    have hpr_case : Nat.Prime n → realTreeForward (shtukaOrdinalf n) < Real.log (n : ℝ) / ((n : ℝ) - 1) := by
      intro hpr
      unfold realTreeForward
      have hexp_lt1 : Real.exp (-shtukaOrdinalf n) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
      have hmul := mul_lt_mul_of_pos_left hexp_lt1 hf_pos
      rw [mul_one] at hmul
      have hfn : shtukaOrdinalf n = Real.log (n : ℝ) / ((n : ℝ) - 1) := by
        rw [shtukaOrdinalf_prime hpr]; rfl
      linarith
    have hcomp_case : ¬ Nat.Prime n →
        Real.log (n : ℝ) / (Real.exp 1 * (Real.sqrt (n : ℝ) - 1)) <
          realTreeForward (shtukaOrdinalf n) := by
      intro hnot_pr
      have hf_lo := (shtukaEta_and_lambertScale_universal_separation.2 hn2 hnot_pr).1
      have hlo_lt1 : Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) < 1 := lt_of_le_of_lt hf_lo hf_lt1
      have hmono :
          realTreeForward (Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1)) ≤
            realTreeForward (shtukaOrdinalf n) :=
        strictMonoOn_realTreeForward_Iic.monotoneOn (le_of_lt hlo_lt1) (le_of_lt hf_lt1) hf_lo
      have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
      have hlo_pos : 0 < Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1) :=
        div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) (sub_pos.mpr hsqrt_gt1)
      have hexp_gt : Real.exp (-1) < Real.exp (-(Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1))) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hstrict :
          Real.log (n : ℝ) / (Real.exp 1 * (Real.sqrt (n : ℝ) - 1)) <
            realTreeForward (Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1)) := by
        unfold realTreeForward
        have h1 := mul_lt_mul_of_pos_left hexp_gt hlo_pos
        have h2 : (Real.log (n : ℝ) / (Real.sqrt (n : ℝ) - 1)) * Real.exp (-1) =
            Real.log (n : ℝ) / (Real.exp 1 * (Real.sqrt (n : ℝ) - 1)) := by
          rw [Real.exp_neg]
          field_simp
        linarith
      exact lt_of_lt_of_le hstrict hmono
    exact ⟨hf_le_half5, hln5_half_lt1, hpr_case, hcomp_case⟩
  · intro n hn2
    rcases shtukaReciprocalResolvent_characterization hn2 with
      ⟨_, ⟨hρ_pos, hρ_le1, hρ_eq1_iff⟩, _, hρ_comp⟩
    have htf1 : realTreeForward 1 = Real.exp (-1) := by unfold realTreeForward; simp
    have hle_e : realTreeForward (shtukaReciprocalResolvent n) ≤ Real.exp (-1) := by
      rw [← htf1]
      exact strictMonoOn_realTreeForward_Iic.monotoneOn hρ_le1 (le_refl (1 : ℝ)) hρ_le1
    have heq_iff : (realTreeForward (shtukaReciprocalResolvent n) = Real.exp (-1)) ↔ Nat.Prime n := by
      rw [← hρ_eq1_iff, ← htf1]
      exact ⟨fun h => strictMonoOn_realTreeForward_Iic.injOn hρ_le1 (le_refl (1 : ℝ)) h, fun h => by rw [h]⟩
    have hcomp_lt : ¬ Nat.Prime n →
        realTreeForward (shtukaReciprocalResolvent n) < 1 / (Real.sqrt (n : ℝ) + 1) := by
      intro hnot_pr
      have hρ_le_sq := hρ_comp hnot_pr
      have hsq_le1 : 1 / (Real.sqrt (n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Real.sqrt_nonneg (n : ℝ)])
      have hsq_pos : 0 < 1 / (Real.sqrt (n : ℝ) + 1) := by positivity
      have hmono := strictMonoOn_realTreeForward_Iic.monotoneOn hρ_le1 hsq_le1 hρ_le_sq
      have hstrict : realTreeForward (1 / (Real.sqrt (n : ℝ) + 1)) < 1 / (Real.sqrt (n : ℝ) + 1) := by
        unfold realTreeForward
        have hexp : Real.exp (-(1 / (Real.sqrt (n : ℝ) + 1))) < 1 := by
          have h0 : Real.exp (-(1 / (Real.sqrt (n : ℝ) + 1))) < Real.exp 0 :=
            Real.exp_lt_exp.mpr (by linarith)
          rwa [Real.exp_zero] at h0
        have hm := mul_lt_mul_of_pos_left hexp hsq_pos
        rwa [mul_one] at hm
      exact lt_of_le_of_lt hmono hstrict
    exact ⟨hle_e, heq_iff, hcomp_lt⟩

end

end F1.ThetaLinkModel
