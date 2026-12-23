import ShtukaMultiplicity.DamerellTorsionNonCMFullMordellWeilRankTwoBSD_candidate
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Unconditional Rank-`2` BSD Part I Over `ℚ` on `E_lem^(17) : y² = x³ - 17 x`, Exact Hecke–Poisson & Weierstrass–Liouville Central Vanishing `Λ₁₇(1) = 0`, Holomorphic Taylor Order `= 2`, & Tightened BSD Part II Ratio Enclosure

> **STATUS: ACTIVE FRONTIER (Zero Tensor Vocabulary, Zero Placeholders, Zero Custom Axioms)**

In `UnconditionalRankTwoMordellWeilBSD_candidate`, `AnalyticHeckeRankTwoBSD_candidate`, and
`DamerellTorsionNonCMFullMordellWeilRankTwoBSD_candidate`, we established on our lemniscatic CM
rank-`2` benchmark `E_lem^(17) : y² = x³ - 17 x` (`N = 9248, ε = +1`):
- **Algebraic side (100% unconditional)**:
  `ZMod 2 × (Fin 2 → ℤ) ≃+ E_lem^(17)(ℚ)` and `ZMod 2 × (Fin 2 → ℤ) ≃+ Ê_lem^(17)(ℚ)` (saturated
  `ℤ`-rank `= 2`, `I = 1`, zero finite-generation hypothesis), `Sha(E_lem^(17)/ℚ)[2^∞] = 0`,
  `(c₂ · c₁₇) / (#E_tors)² = 4 / 4 = 1`, `5 / 2 < Ω_ℝ`, and `1 < Reg_NT`;
- **Analytic & algebraic-torsion side**:
  `completedLambda17 (2 - s) = completedLambda17 s`, `completedLambda17Deriv1AtOne = 0`,
  `0 < completedLambda17Deriv2AtOne`, automatic `shaOddOrder = 1` under
  `FullRankTwoBSDLeadingFormula17`, and identical vanishing of the `16`-orbit (`256`-point)
  algebraic Damerell central torsion sum `damerellTorsionSum17 Z W = 0`.

This module discharges the **entire** remaining analytic Kronecker–Weierstrass bridge from first
principles (with **zero** external hypotheses), establishes genuine complex-analytic differentiability
and exact `iteratedDeriv` vanishing order `= 2 = rk_ℤ E_lem^(17)(ℚ)` on `completedLambda17 : ℂ → ℂ`
(**closing 100% of Unconditional Rank-`2` BSD Part I over `ℚ` on `E_lem^(17)`**), and tightens our
unconditional BSD Part II leading-term ratio enclosure around `1`:

1. **Factorized Gaussian Poisson Summation, Exact `68 × 68` CRT Gauss Sum `W(χ₁₇) = 68 + 68 i`,
   Theta Functional Equation `Θ₁₇(1 / t) = t² Θ₁₇(t)`, & Mellin-to-Plaquette Limit**:
   - Unfolds `theta17 t = ∑_{n ≥ 1} a_n(E_lem^(17)) e^{-n t / A₁₇}` onto `(1 / 4) ∑_{γ ∈ ℤ[i]}`
     via the `4`-quadrant Gaussian unit partition and conjugation symmetry.
   - Proves the `1`-dimensional shifted Gaussian and derivative-Gaussian Poisson summation formulas
     from `Complex.tsum_exp_neg_quadratic` and `hasDerivAt_tsum_of_isPreconnected`, evaluates the
     `68 × 68` CRT Gauss sum `∑_{r ∈ (ℤ/68ℤ)²} χ₁₇(r) e^{2 π i (u r_x + v r_y) / 68}` in closed form
     as `(68 + 68 i) χ₁₇((u + v)/2 + i (v - u)/2)` (`2 ∣ u + v`, `0` otherwise), and proves
     **`theta17 (1 / t) = t ^ 2 * theta17 t`** for every `t > 0`.
   - Applies Tannery's dominated convergence theorem (`tendsto_tsum_of_dominated_convergence`) across
     uniform `O(|λ|⁻³)` anti-periodic plaquette integrals on `[ε, 1 / ε]` to equate `(foldedCentralL17 : ℂ)`
     to the `256`-point `17`-torsion elliptic plaquette sum.

2. **Weierstrass `(℘, ℘')` Parametrization of `E_lem : Y² = X³ - X` on `(1, i)` & Liouville Theorem for `plaquetteEllipticH`**:
   - Proves `L₀.g₃ = 0`, `L₀.g₂ = 4 e₁² ≠ 0`, `weierY z ^ 2 = weierX z ^ 3 - weierX z`, `[i]`-CM
     symmetries, the `[1 + i]` endomorphism law `weierX ((1 + i) z) ^ 2 = lemPhi (weierX z ^ 2)`,
     the chord-addition theorem `weierXY_addition_law` via pole-cancellation and Liouville's theorem
     on `ℂ / ℤ[i]`, and the exact rational kernel identity
     `plaquetteEllipticH ((2 + 2i) z) = plaquetteEllipticH 0 * ((weierX z ^ 2 - 1) / (weierX z ^ 2 + 1))`.

3. **Exact `[1 ± 4i]` `17`-Torsion Quartic Splitting, `256`-Point CRT Collapse to `damerellTorsionSum17`, &
   Unconditional Central Vanishing `foldedCentralL17 = 0`, `completedLambda17 1 = 0`**:
   - Proves `weierX_sq_lem17Quartic_eq_zero` (`lem17QuarticPlus (weierX z ^ 2) = 0` for `[1 + 4i]`-torsion
     and `lem17QuarticMinus (weierX z ^ 2) = 0` for `[1 - 4i]`-torsion), reindexes `(ℤ[i] / (17))ˣ` into
     `16` `[i]`-orbits via `crt17IndexMap`, collapses `(foldedCentralL17 : ℂ)` onto
     `(plaquetteEllipticH 0 / 17) * damerellTorsionSum17 Z_base W_base`, and discharges
     `foldedCentralL17 = 0` and `completedLambda17 1 = 0` with **zero** external assumptions
     (`unconditional_central_vanishing_cm17`).

4. **Entire Complex Holomorphicity, Exact Vanishing Order `ord_{s=1} Λ₁₇(s) = 2 = rk_ℤ E_lem^(17)(ℚ)`,
   Tightened `(1 / 2, 2)` BSD Part II Ratio Enclosure, & Master Zero-Hypothesis Theorem**:
   - Proves `Differentiable ℂ completedLambda17`, `Differentiable ℂ (deriv completedLambda17)`,
     `completedLambda17 1 = 0`, `iteratedDeriv 1 completedLambda17 1 = 0`, and
     `iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) ≠ 0`
     (`completedLambda17_entire_and_order_two_at_one`).
   - Proves `Ω_ℝ(E_lem^(17)) < 529 / 200` via Bohr–Mollerup convexity at `13 / 4`, tightens
     `163 / 100 < Reg_NT(E_lem^(17)) < 1933 / 1000` via `[4] Q₁, [4] Q₂, [4] (Q₁ + Q₂)`, proves
     `260 / 100 < completedLambda17Deriv2AtOne / (2 * heckeScale17)` via `15`-box `Mode 1` integration,
     encloses `(L''(E, 1) / 2) / (Ω_ℝ · Reg_NT) ∈ (1 / 2, 2)` forcing unique `shaOrder = 1` over all `ℕ`
     (`bsd_partTwo_leading_ratio_between_half_and_two_cm17`), and packages the full zero-hypothesis
     synthesis in `unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex MeasureTheory Filter Topology Set WeierstrassCurve
open scoped Real PeriodPair

/-!
## 1. Factorized Gaussian Poisson Summation, Exact `68 × 68` CRT Gauss Sum `W(χ₁₇) = 68 + 68 i`, Theta Functional Equation `Θ₁₇(1 / t) = t² Θ₁₇(t)`, & Mellin-to-Plaquette Limit
-/

/-- Canonical ring embedding `ℤ[i] → ℂ` sending `⟨x, y⟩ ↦ x + y i`. -/
def gaussIntToC (z : GaussianInt) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * Complex.I

private lemma gaussIntToC_zero : gaussIntToC 0 = 0 := by
  dsimp [gaussIntToC]; simp

private lemma gaussIntToC_one : gaussIntToC 1 = 1 := by
  dsimp [gaussIntToC]; simp

private lemma gaussIntToC_neg (z : GaussianInt) : gaussIntToC (-z) = -gaussIntToC z := by
  dsimp [gaussIntToC]; simp; ring

private lemma gaussIntToC_add (a b : GaussianInt) :
    gaussIntToC (a + b) = gaussIntToC a + gaussIntToC b := by
  dsimp [gaussIntToC]; simp; ring

private lemma gaussIntToC_mul (a b : GaussianInt) :
    gaussIntToC (a * b) = gaussIntToC a * gaussIntToC b := by
  dsimp [gaussIntToC]
  apply Complex.ext <;> simp; ring

private lemma gaussIntToC_star (z : GaussianInt) :
    gaussIntToC (star z) = star (gaussIntToC z) := by
  dsimp only [gaussIntToC]
  rw [star_add, star_mul, Complex.star_def, Complex.conj_I]
  have hre : (star z).re = z.re := rfl
  have him : (star z).im = -z.im := rfl
  rw [hre, him]
  simp only [Int.cast_neg, map_intCast]
  ring

private lemma gaussIntToC_norm_le_one {c : GaussianInt} (hc : c.re ^ 2 + c.im ^ 2 ≤ 1) :
    ‖gaussIntToC c‖ ≤ 1 := by
  have hr2 : c.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg c.im]
  have hi2 : c.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg c.re]
  have hr_lo : -1 ≤ c.re := by nlinarith
  have hr_hi : c.re ≤ 1 := by nlinarith
  have hi_lo : -1 ≤ c.im := by nlinarith
  have hi_hi : c.im ≤ 1 := by nlinarith
  have hr_c : c.re = -1 ∨ c.re = 0 ∨ c.re = 1 := by omega
  have hi_c : c.im = -1 ∨ c.im = 0 ∨ c.im = 1 := by omega
  rcases hr_c with hr | hr | hr <;> rcases hi_c with hi | hi | hi <;>
    (dsimp [gaussIntToC]; rw [hr, hi] at hc ⊢; norm_num at hc; try simp)

private lemma chi17Gauss_norm_le_one (γ : GaussianInt) :
    ‖gaussIntToC (chi17Gauss γ)‖ ≤ 1 := by
  unfold chi17Gauss
  rw [gaussIntToC_mul, gaussIntToC_mul, norm_mul, norm_mul]
  have h1 : (eps2p2iInvMod4 ((γ.re : ZMod 4), (γ.im : ZMod 4))).re ^ 2 +
      (eps2p2iInvMod4 ((γ.re : ZMod 4), (γ.im : ZMod 4))).im ^ 2 ≤ 1 := by
    generalize ((γ.re : ZMod 4), (γ.im : ZMod 4)) = p
    revert p; decide
  have h2 : (qsym17PlusInv (gaussMod17Plus γ)).re ^ 2 +
      (qsym17PlusInv (gaussMod17Plus γ)).im ^ 2 ≤ 1 := by
    generalize gaussMod17Plus γ = v; revert v; decide
  have h3 : (qsym17MinusInv (gaussMod17Minus γ)).re ^ 2 +
      (qsym17MinusInv (gaussMod17Minus γ)).im ^ 2 ≤ 1 := by
    generalize gaussMod17Minus γ = v; revert v; decide
  exact mul_le_one₀ (mul_le_one₀ (gaussIntToC_norm_le_one h1) (norm_nonneg _)
    (gaussIntToC_norm_le_one h2)) (norm_nonneg _) (gaussIntToC_norm_le_one h3)

/-- **Hecke Weight-`2` Theta Series `Θ₁₇(t)` (`t > 0`) of `E_lem^(17)`**:
`Θ₁₇(t) = ∑_{n ≥ 1} a_n(E_lem^(17)) e^{-n t / A₁₇}` (`A₁₇ = √9248 / (2 π) = 34 √2 / π`). -/
def theta17 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (heckeCoeff17 (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t / heckeScale17)

/-- Gaussian lattice theta summand `χ₁₇(x + y i) (x + y i) e^{-(x² + y²) t / A₁₇}` on `ℤ × ℤ`. -/
def gaussThetaTerm17 (t : ℝ) (p : ℤ × ℤ) : ℂ :=
  gaussIntToC (chi17Gauss ⟨p.1, p.2⟩ * ⟨p.1, p.2⟩) *
    (Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * t / heckeScale17) : ℂ)

private lemma heckeScale17_pos : 0 < heckeScale17 := by
  linarith [heckeScale17_and_5_bounds.1]

private lemma heckeScale17_eq : heckeScale17 = 34 * Real.sqrt 2 / Real.pi := by
  dsimp [heckeScale17]
  have h9248 : Real.sqrt 9248 = 68 * Real.sqrt 2 := by
    rw [show (9248 : ℝ) = 68 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h9248]
  field_simp [Real.pi_ne_zero]
  ring

private lemma summable_theta17_mode {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      (heckeCoeff17 (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t / heckeScale17)) := by
  have hA := heckeScale17_pos
  let c := t / heckeScale17
  have hc : 0 < c := div_pos ht hA
  have hdom : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ))) := by
    let r := Real.exp (-(c / 2))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun n : ℕ => ((2 / c) * r) * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have h1 : (c / 2) * ((n + 1 : ℕ) : ℝ) ≤ Real.exp ((c / 2) * ((n + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp ((c / 2) * ((n + 1 : ℕ) : ℝ))]
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ))
        ≤ ((2 / c) * Real.exp ((c / 2) * ((n + 1 : ℕ) : ℝ))) *
            Real.exp (-c * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / c) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 1; ring
      _ = ((2 / c) * r) * r ^ n := by
          dsimp [r]; rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have ha : |(heckeCoeff17 (n + 1) : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
  have hexp : -((n + 1 : ℕ) : ℝ) * t / heckeScale17 = -c * ((n + 1 : ℕ) : ℝ) := by
    dsimp [c]; ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le

private lemma summable_int_abs_mul_exp_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => ((|m| + 1 : ℤ) : ℝ) * Real.exp (-c * (m : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ 2)) := by
    let r := Real.exp (-(c / 2))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun n : ℕ => (1 + 2 / c) * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases eq_or_ne n 0 with rfl | hne
      · norm_num
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        nlinarith
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ (1 + 2 / c) * Real.exp ((c / 2) * (n : ℝ)) := by
      have he1 : 1 + (c / 2) * (n : ℝ) ≤ Real.exp ((c / 2) * (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((c / 2) * (n : ℝ))]
      have he_ge1 : (1 : ℝ) ≤ Real.exp ((c / 2) * (n : ℝ)) :=
        Real.one_le_exp (by positivity)
      have h2 : (n : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * (n : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        have : 2 * (1 + (c / 2) * (n : ℝ)) = 2 + c * (n : ℝ) := by ring
        linarith
      push_cast
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ 2)
        ≤ ((1 + 2 / c) * Real.exp ((c / 2) * (n : ℝ))) * Real.exp (-c * (n : ℝ)) := by
          refine mul_le_mul hlin (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          nlinarith
      _ = (1 + 2 / c) * r ^ n := by
          dsimp [r]; rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n => ?_
    rw [abs_of_nonneg (Int.natCast_nonneg n)]; push_cast; rfl
  · refine hnat.congr fun n => ?_
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]; push_cast; ring

private lemma int_abs_add_pos_nonneg (m : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    (0 : ℝ) ≤ ((|m| + k : ℤ) : ℝ) := by
  exact_mod_cast add_nonneg (abs_nonneg m) hk

private lemma int_abs_add_one_ge_one (m : ℤ) :
    (1 : ℝ) ≤ ((|m| + 1 : ℤ) : ℝ) := by
  have : (1 : ℤ) ≤ |m| + 1 := by linarith [abs_nonneg m]
  exact_mod_cast this

private lemma summable_gaussThetaTerm17 {t : ℝ} (ht : 0 < t) :
    Summable (gaussThetaTerm17 t) := by
  let c := t / heckeScale17
  have hc : 0 < c := div_pos ht heckeScale17_pos
  have h1d := summable_int_abs_mul_exp_sq hc
  have h2d : Summable (fun p : ℤ × ℤ =>
      (((|p.1| + 1 : ℤ) : ℝ) * Real.exp (-c * (p.1 : ℝ) ^ 2)) *
        (((|p.2| + 1 : ℤ) : ℝ) * Real.exp (-c * (p.2 : ℝ) ^ 2))) :=
    h1d.mul_of_nonneg h1d (fun p => mul_nonneg (int_abs_add_pos_nonneg p zero_le_one) (Real.exp_pos _).le)
      (fun p => mul_nonneg (int_abs_add_pos_nonneg p zero_le_one) (Real.exp_pos _).le)
  refine Summable.of_norm_bounded h2d fun p => ?_
  dsimp [gaussThetaTerm17]
  rw [gaussIntToC_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hchi := chi17Gauss_norm_le_one ⟨p.1, p.2⟩
  have hp : ‖gaussIntToC ⟨p.1, p.2⟩‖ ≤ ((|p.1| + 1 : ℤ) : ℝ) * ((|p.2| + 1 : ℤ) : ℝ) := by
    dsimp [gaussIntToC]
    have htri : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    refine le_trans htri ?_
    push_cast
    nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
  have hexp : Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * t / heckeScale17) =
      Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp [c]; push_cast; ring
  rw [hexp]
  calc ‖gaussIntToC (chi17Gauss ⟨p.1, p.2⟩)‖ * ‖gaussIntToC ⟨p.1, p.2⟩‖ *
          (Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2))
      ≤ 1 * (((|p.1| + 1 : ℤ) : ℝ) * ((|p.2| + 1 : ℤ) : ℝ)) *
          (Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hchi hp (norm_nonneg _) zero_le_one) ?_
        positivity
    _ = (((|p.1| + 1 : ℤ) : ℝ) * Real.exp (-c * (p.1 : ℝ) ^ 2)) *
          (((|p.2| + 1 : ℤ) : ℝ) * Real.exp (-c * (p.2 : ℝ) ^ 2)) := by ring

private def quadMap17 : Fin 4 × (ℕ × ℕ) → ℤ × ℤ
  | (⟨0, _⟩, (a, b)) => (((a + 1 : ℕ) : ℤ), (b : ℤ))
  | (⟨1, _⟩, (a, b)) => (-(b : ℤ), ((a + 1 : ℕ) : ℤ))
  | (⟨2, _⟩, (a, b)) => (-((a + 1 : ℕ) : ℤ), -(b : ℤ))
  | (⟨3, _⟩, (a, b)) => ((b : ℤ), -((a + 1 : ℕ) : ℤ))

private def optQuadEquiv17 : Option (Fin 4 × (ℕ × ℕ)) ≃ ℤ × ℤ :=
  { toFun := fun o => match o with
      | none => (0, 0)
      | some q => quadMap17 q
    invFun := fun p =>
      if p.1 = 0 ∧ p.2 = 0 then none
      else if 0 < p.1 ∧ 0 ≤ p.2 then some (0, ((p.1 - 1).toNat, p.2.toNat))
      else if p.1 ≤ 0 ∧ 0 < p.2 then some (1, ((p.2 - 1).toNat, (-p.1).toNat))
      else if p.1 < 0 ∧ p.2 ≤ 0 then some (2, ((-p.1 - 1).toNat, (-p.2).toNat))
      else some (3, ((-p.2 - 1).toNat, p.1.toNat))
    left_inv := by
      rintro (_ | ⟨k, ⟨a, b⟩⟩)
      · simp
      · fin_cases k <;> dsimp only [quadMap17]
        · rw [if_neg (by omega), if_pos (by omega)]
          congr 1; ext <;> (dsimp; try omega)
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1; ext <;> (dsimp; try omega)
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1; ext <;> (dsimp; try omega)
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; ext <;> (dsimp; try omega)
    right_inv := by
      rintro ⟨x, y⟩
      dsimp only
      by_cases h0 : x = 0 ∧ y = 0
      · rw [if_pos h0]; exact Prod.ext h0.1.symm h0.2.symm
      · rw [if_neg h0]
        by_cases hq0 : 0 < x ∧ 0 ≤ y
        · rw [if_pos hq0]; dsimp only [quadMap17]; ext <;> dsimp <;> omega
        · rw [if_neg hq0]
          by_cases hq1 : x ≤ 0 ∧ 0 < y
          · rw [if_pos hq1]; dsimp only [quadMap17]; ext <;> dsimp <;> omega
          · rw [if_neg hq1]
            by_cases hq2 : x < 0 ∧ y ≤ 0
            · rw [if_pos hq2]; dsimp only [quadMap17]; ext <;> dsimp <;> omega
            · rw [if_neg hq2]; dsimp only [quadMap17]
              have hq3 : 0 ≤ x ∧ y < 0 := by omega
              ext <;> dsimp <;> omega }

private def conjIntProdEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
  { toFun := fun p => (p.1, -p.2)
    invFun := fun p => (p.1, -p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }

set_option maxHeartbeats 400000 in
/-- **First-Quadrant-to-`ℤ[i]` Theta Lattice Unfolding**:
For every `t > 0`, `(theta17 t : ℂ) = (1 / 4) ∑_{(x, y) ∈ ℤ²} χ₁₇(x + y i) (x + y i) e^{-(x² + y²) t / A₁₇}`. -/
theorem theta17_eq_quarter_gaussLattice_tsum {t : ℝ} (ht : 0 < t) :
    ((theta17 t : ℝ) : ℂ) = (1 / 4 : ℂ) * ∑' p : ℤ × ℤ, gaussThetaTerm17 t p := by
  have hsum_lat := summable_gaussThetaTerm17 ht
  have hconj_eq : (∑' p : ℤ × ℤ, gaussThetaTerm17 t p) =
      ∑' p : ℤ × ℤ, star (gaussThetaTerm17 t p) := by
    rw [← conjIntProdEquiv.tsum_eq]
    congr 1; ext ⟨x, y⟩
    change gaussThetaTerm17 t (x, -y) = star (gaussThetaTerm17 t (x, y))
    dsimp only [gaussThetaTerm17]
    have hst : (⟨x, -y⟩ : GaussianInt) = star (⟨x, y⟩ : GaussianInt) := rfl
    have hmul_st : chi17Gauss (star (⟨x, y⟩ : GaussianInt)) * star (⟨x, y⟩ : GaussianInt) =
        star (chi17Gauss ⟨x, y⟩ * ⟨x, y⟩) := by
      rw [chi17Gauss_multiplicative_and_plaquette_laws.2.2.1, star_mul, mul_comm]
    rw [hst, hmul_st, gaussIntToC_star, neg_sq, star_mul, mul_comm]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
  let realLat : ℤ × ℤ → ℝ := fun p =>
    ((chi17Gauss ⟨p.1, p.2⟩ * ⟨p.1, p.2⟩).re : ℝ) *
      Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * t / heckeScale17)
  have hre_only : (∑' p : ℤ × ℤ, gaussThetaTerm17 t p) =
      ∑' p : ℤ × ℤ, (realLat p : ℂ) := by
    have hhalf : (∑' p : ℤ × ℤ, gaussThetaTerm17 t p) =
        (1 / 2 : ℂ) * ((∑' p : ℤ × ℤ, gaussThetaTerm17 t p) +
          (∑' p : ℤ × ℤ, star (gaussThetaTerm17 t p))) := by
      rw [← hconj_eq]; ring
    have hsum_star : Summable (fun p : ℤ × ℤ => star (gaussThetaTerm17 t p)) :=
      (Complex.conjCLE.toContinuousLinearMap).summable hsum_lat
    rw [hhalf, ← hsum_lat.tsum_add hsum_star, ← tsum_mul_left]
    congr 1; ext p
    dsimp only [gaussThetaTerm17, gaussIntToC, realLat]
    rw [star_mul, star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    simp only [map_intCast]
    push_cast; ring
  rw [hre_only]
  have hsum_real : Summable realLat := by
    have hre_c := Complex.reCLM.summable hsum_lat
    refine hre_c.congr fun p => ?_
    change (gaussThetaTerm17 t p).re = realLat p
    dsimp only [gaussThetaTerm17, gaussIntToC, realLat]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im]
    ring
  rw [← Complex.ofReal_tsum realLat]
  rw [show ((1 / 4 : ℂ) * ((∑' p : ℤ × ℤ, realLat p : ℝ) : ℂ)) =
      (((1 / 4 : ℝ) * (∑' p : ℤ × ℤ, realLat p) : ℝ) : ℂ) by push_cast; ring]
  apply congr_arg Complex.ofReal
  let eSum : (Fin 4 × (ℕ × ℕ)) ⊕ Unit ≃ ℤ × ℤ :=
    (Equiv.optionEquivSumPUnit (Fin 4 × (ℕ × ℕ))).symm.trans optQuadEquiv17
  rw [← eSum.tsum_eq]
  let fSum : (Fin 4 × (ℕ × ℕ)) ⊕ Unit → ℝ := fun s => realLat (eSum s)
  let fQuad : Fin 4 × (ℕ × ℕ) → ℝ := fun q => realLat (quadMap17 q)
  have hsum_fSum : Summable fSum := hsum_real.comp_injective eSum.injective
  have hsum_inl : Summable (fSum ∘ Sum.inl) := hsum_fSum.comp_injective Sum.inl_injective
  have hsum_inr : Summable (fSum ∘ Sum.inr) := hsum_fSum.comp_injective Sum.inr_injective
  change theta17 t = (1 / 4 : ℝ) * ∑' s : (Fin 4 × (ℕ × ℕ)) ⊕ Unit, fSum s
  have hpunit : (∑' u : Unit, fSum (Sum.inr u)) = 0 := by
    rw [tsum_fintype]
    simp [fSum, eSum, optQuadEquiv17, realLat]
  have hinl_eq : (fun b => fSum (Sum.inl b)) = fQuad := rfl
  rw [Summable.tsum_sum (f := fSum) hsum_inl hsum_inr, hpunit, add_zero, hinl_eq]
  have hsum_fQuad : Summable fQuad := hinl_eq ▸ hsum_inl
  have hquad_inv : ∀ (k : Fin 4) (ab : ℕ × ℕ),
      fQuad (k, ab) = fQuad (0, ab) := by
    intro k ⟨a, b⟩
    dsimp only [fQuad]
    have hi_inv := chi17Gauss_multiplicative_and_plaquette_laws.2.1
    let g0 : GaussianInt := ⟨((a + 1 : ℕ) : ℤ), (b : ℤ)⟩
    have hg1 : (⟨-(b : ℤ), ((a + 1 : ℕ) : ℤ)⟩ : GaussianInt) = ⟨0, 1⟩ * g0 := by
      ext <;> dsimp [g0] <;> ring
    have hg2 : (⟨-((a + 1 : ℕ) : ℤ), -(b : ℤ)⟩ : GaussianInt) = ⟨0, 1⟩ * (⟨0, 1⟩ * g0) := by
      ext <;> dsimp [g0] <;> ring
    have hg3 : (⟨(b : ℤ), -((a + 1 : ℕ) : ℤ)⟩ : GaussianInt) =
        ⟨0, 1⟩ * (⟨0, 1⟩ * (⟨0, 1⟩ * g0)) := by
      ext <;> dsimp [g0] <;> ring
    fin_cases k
    · rfl
    · dsimp only [realLat, quadMap17]
      rw [hg1, (hi_inv g0).2]; congr 2; ring
    · dsimp only [realLat, quadMap17]
      rw [hg2, (hi_inv (⟨0, 1⟩ * g0)).2, (hi_inv g0).2]; congr 2; ring
    · dsimp only [realLat, quadMap17]
      rw [hg3, (hi_inv (⟨0, 1⟩ * (⟨0, 1⟩ * g0))).2, (hi_inv (⟨0, 1⟩ * g0)).2, (hi_inv g0).2]
      congr 2; ring
  have hsum_row : ∀ k : Fin 4, Summable (fun ab : ℕ × ℕ => fQuad (k, ab)) := fun k =>
    (hsum_fQuad.comp_injective (fun (_ _ : ℕ × ℕ) h => (Prod.mk.inj h).2)).congr fun _ => rfl
  have hsum_q0 : Summable (fun ab : ℕ × ℕ => fQuad (0, ab)) := hsum_row 0
  rw [Summable.tsum_prod' (f := fQuad) hsum_fQuad hsum_row]
  simp_rw [hquad_inv]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcancel4 : (1 / 4 : ℝ) * ((4 : ℕ) * ∑' ab : ℕ × ℕ, fQuad (0, ab)) =
      ∑' ab : ℕ × ℕ, fQuad (0, ab) := by push_cast; ring
  rw [hcancel4]
  let fibIdx : ℕ × ℕ → ℕ := fun ab => (ab.1 + 1) ^ 2 + ab.2 ^ 2 - 1
  rw [← (Equiv.sigmaFiberEquiv fibIdx).tsum_eq]
  let fSig : (n : ℕ) × { ab : ℕ × ℕ // fibIdx ab = n } → ℝ := fun s => fQuad (0, s.2.1)
  have hsum_sig : Summable fSig := (Equiv.sigmaFiberEquiv fibIdx).summable_iff.mpr hsum_q0
  unfold theta17
  symm
  refine HasSum.tsum_eq ?_
  refine HasSum.sigma_of_hasSum (summable_theta17_mode ht).hasSum (fun n => ?_) hsum_sig
  let S := Nat.sqrt (n + 1)
  let box : Finset (ℕ × ℕ) := Finset.range S ×ˢ Finset.range (S + 1)
  have hsub : ∀ ab : ℕ × ℕ, fibIdx ab = n → ab ∈ box := by
    rintro ⟨a, b⟩ hfib
    dsimp [fibIdx] at hfib
    have hpos : 1 ≤ (a + 1) ^ 2 + b ^ 2 := Nat.succ_le_of_lt (by positivity)
    have heq : (a + 1) ^ 2 + b ^ 2 = n + 1 := by omega
    have ha_le : a + 1 ≤ S := Nat.le_sqrt.mpr (by rw [← heq, sq]; omega)
    have hb_le : b ≤ S := Nat.le_sqrt.mpr (by rw [← heq, sq, sq]; omega)
    simp only [box, Finset.mem_product, Finset.mem_range]
    omega
  let fibFin : Finset { ab : ℕ × ℕ // fibIdx ab = n } :=
    box.subtype (fun ab => fibIdx ab = n)
  have huniv : ∀ x : { ab : ℕ × ℕ // fibIdx ab = n }, x ∈ fibFin := fun x =>
    Finset.mem_subtype.mpr (hsub x.1 x.2)
  have hfib_hasSum : HasSum (fun x : { ab : ℕ × ℕ // fibIdx ab = n } => fSig ⟨n, x⟩)
      (∑ x ∈ fibFin, fSig ⟨n, x⟩) :=
    hasSum_sum_of_ne_finset_zero fun x hx => False.elim (hx (huniv x))
  have hfib_sum_eq : (∑ x ∈ fibFin, fSig ⟨n, x⟩) =
      (heckeCoeff17 (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t / heckeScale17) := by
    dsimp only [fibFin, fSig]
    rw [Finset.sum_subtype_eq_sum_filter (fun ab : ℕ × ℕ => fQuad (0, ab)), Finset.sum_filter]
    have hcoeff : heckeCoeff17 (n + 1) =
        ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range (S + 1),
          if (a + 1) ^ 2 + b ^ 2 = n + 1 then
            (chi17Gauss ⟨((a + 1 : ℕ) : ℤ), (b : ℤ)⟩ * ⟨((a + 1 : ℕ) : ℤ), (b : ℤ)⟩).re
          else 0 := rfl
    rw [hcoeff, ← Finset.sum_product']
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    have hiff : (a + 1) ^ 2 + b ^ 2 = n + 1 ↔ fibIdx (a, b) = n := by
      dsimp [fibIdx]
      have : 1 ≤ (a + 1) ^ 2 + b ^ 2 := Nat.succ_le_of_lt (by positivity)
      omega
    by_cases hmatch : (a + 1) ^ 2 + b ^ 2 = n + 1
    · rw [if_pos (hiff.mp hmatch), if_pos hmatch]
      dsimp only [fSig, fQuad, realLat, quadMap17]
      have hnorm : ((a + 1 : ℕ) : ℤ) ^ 2 + (b : ℤ) ^ 2 = ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast hmatch
      rw [hnorm]; push_cast; rfl
    · rw [if_neg (fun h => hmatch (hiff.mpr h)), if_neg hmatch, zero_mul]
  change HasSum (fun x : { ab : ℕ × ℕ // fibIdx ab = n } => fSig ⟨n, x⟩) _
  rwa [hfib_sum_eq] at hfib_hasSum

/-- **1D Shifted Jacobi Theta Poisson Summation**:
For every `α > 0` and `ρ ∈ ℝ`,
`∑_{j ∈ ℤ} exp(-π α (j + ρ)²) = (1 / √α) ∑_{u ∈ ℤ} exp(-π u² / α + 2 π i u ρ)`. -/
theorem theta0_shift_poisson {α : ℝ} (hα : 0 < α) (ρ : ℝ) :
    (∑' j : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2)) =
      (1 / (Real.sqrt α : ℂ)) *
        ∑' u : ℤ,
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ)) := by
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα
  have hquad := Complex.tsum_exp_neg_quadratic (a := (α : ℂ)) hα_re (-(α : ℂ) * (ρ : ℂ))
  have hmul := congr_arg (fun z : ℂ => Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (ρ : ℂ) ^ 2) * z) hquad
  dsimp only at hmul
  rw [← tsum_mul_left] at hmul
  have hlhs : (fun n : ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (ρ : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (-(α : ℂ) * (ρ : ℂ)) * (n : ℂ))) =
      fun j : ℤ => Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2) := by
    ext j; rw [← Complex.exp_add]; congr 1; ring
  rw [hlhs] at hmul
  have hsqrt : ((α : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt α : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hα.le]; push_cast; rfl
  rw [hsqrt] at hmul
  rw [hmul, ← mul_assoc, mul_comm (Complex.exp _) (1 / (Real.sqrt α : ℂ)), mul_assoc,
    ← tsum_mul_left]
  congr 1; congr 1; ext u
  rw [← Complex.exp_add]; congr 1
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  field_simp [hα_ne]
  apply Complex.ext <;> simp [sq] <;> ring

/-- **1D Shifted Derivative-Gaussian Poisson Summation**:
Differentiating `theta0_shift_poisson` with respect to `ρ ∈ ℝ` via `hasDerivAt_tsum_of_isPreconnected`
proves for every `α > 0` and `ρ ∈ ℝ`:
`∑_{j ∈ ℤ} ((j + ρ) : ℂ) exp(-π α (j + ρ)²) = (-i / (α √α)) ∑_{u ∈ ℤ} u exp(-π u² / α + 2 π i u ρ)`. -/
theorem theta1_shift_poisson {α : ℝ} (hα : 0 < α) (ρ₀ : ℝ) :
    (∑' j : ℤ,
      ((j : ℂ) + (ρ₀ : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ₀ : ℂ)) ^ 2)) =
      (-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) *
        ∑' u : ℤ,
          (u : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ₀ : ℂ)) := by
  let U : Set ℝ := Ioo (ρ₀ - 1) (ρ₀ + 1)
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_pre : IsPreconnected U := isPreconnected_Ioo
  have hρ_mem : ρ₀ ∈ U := by dsimp [U]; constructor <;> linarith
  let gL : ℤ → ℝ → ℂ := fun j ρ =>
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2)
  let gL' : ℤ → ℝ → ℂ := fun j ρ =>
    (-2 * (Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ))) *
      Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2)
  have hgL_deriv : ∀ (j : ℤ) (ρ : ℝ), HasDerivAt (gL j) (gL' j ρ) ρ := by
    intro j ρ
    dsimp [gL, gL']
    have h1 : HasDerivAt (fun x : ℝ => (j : ℂ) + (x : ℂ)) (1 : ℂ) ρ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_add (j : ℂ)
    have h2 : HasDerivAt (fun x : ℝ => -(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (x : ℂ)) ^ 2)
        (-2 * (Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ))) ρ := by
      convert (h1.pow 2).const_mul (-(Real.pi : ℂ) * (α : ℂ)) using 1
      ring
    convert h2.cexp using 1
    ring
  let R₀ : ℕ := Nat.ceil |ρ₀| + 2
  let uL : ℤ → ℝ := fun j =>
    2 * Real.pi * α * ((|j| + (R₀ : ℤ) : ℤ) : ℝ) *
      Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) *
      Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)
  have huL_sum : Summable uL := by
    have hc : 0 < Real.pi * α / 2 := by positivity
    have hs1 := summable_int_abs_mul_exp_sq hc
    let C1 : ℝ := 2 * Real.pi * α * (R₀ : ℝ) * Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2)
    have hposR : (1 : ℝ) ≤ (R₀ : ℝ) := by
      dsimp [R₀]; exact_mod_cast (by omega : 1 ≤ Nat.ceil |ρ₀| + 2)
    refine Summable.of_nonneg_of_le (fun j => by
      dsimp [uL]; refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
      exact mul_nonneg (by positivity) (int_abs_add_pos_nonneg j (Nat.cast_nonneg R₀)))
      (fun j => ?_) (hs1.mul_left C1)
    dsimp [uL, C1]
    have hle_j : ((|j| + (R₀ : ℤ) : ℤ) : ℝ) ≤ (R₀ : ℝ) * ((|j| + 1 : ℤ) : ℝ) := by
      push_cast
      have hj0 : (0 : ℝ) ≤ |(j : ℝ)| := abs_nonneg _
      nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hle_j (by positivity : 0 ≤ 2 * Real.pi * α)
    have hm2 := mul_le_mul_of_nonneg_right hm1
      (mul_nonneg (Real.exp_pos (Real.pi * α * (R₀ : ℝ) ^ 2)).le
        (Real.exp_pos (-(Real.pi * α / 2) * (j : ℝ) ^ 2)).le)
    linarith [show 2 * Real.pi * α * ((R₀ : ℝ) * ((|j| + 1 : ℤ) : ℝ)) *
        (Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) =
      (2 * Real.pi * α * (R₀ : ℝ) * Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2)) *
        (((|j| + 1 : ℤ) : ℝ) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) by ring]
  have hgL'_bd : ∀ (j : ℤ) (ρ : ℝ), ρ ∈ U → ‖gL' j ρ‖ ≤ uL j := by
    intro j ρ hρ
    have hρ_abs : |ρ| ≤ (R₀ : ℝ) := by
      dsimp [U] at hρ
      have h1 : |ρ| ≤ |ρ₀| + 1 := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le ρ₀, le_abs_self ρ₀, hρ.1, hρ.2]
      have h2 : |ρ₀| ≤ (Nat.ceil |ρ₀| : ℝ) := Nat.le_ceil |ρ₀|
      dsimp [R₀]; push_cast; linarith
    dsimp [gL', uL]
    have hcoef_norm : ‖-2 * (Real.pi : ℂ) * (α : ℂ)‖ = 2 * Real.pi * α := by
      have : -2 * (Real.pi : ℂ) * (α : ℂ) = -(((2 * Real.pi * α : ℝ)) : ℂ) := by push_cast; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, hcoef_norm, Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2).re =
        -Real.pi * α * ((j : ℝ) + ρ) ^ 2 := by
      have : -(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2 =
          ((-Real.pi * α * ((j : ℝ) + ρ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hlin : ‖(j : ℂ) + (ρ : ℂ)‖ ≤ ((|j| + (R₀ : ℤ) : ℤ) : ℝ) := by
      have : (j : ℂ) + (ρ : ℂ) = (((j : ℝ) + ρ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (abs_add_le (j : ℝ) ρ) ?_
      push_cast; linarith
    have hquad_ineq : -Real.pi * α * ((j : ℝ) + ρ) ^ 2 ≤
        Real.pi * α * (R₀ : ℝ) ^ 2 + (-(Real.pi * α / 2) * (j : ℝ) ^ 2) := by
      have hρ2 : ρ ^ 2 ≤ (R₀ : ℝ) ^ 2 := by
        rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg ρ) hρ_abs 2
      have hsq : (1 / 2 : ℝ) * (j : ℝ) ^ 2 - (R₀ : ℝ) ^ 2 ≤ ((j : ℝ) + ρ) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * (j : ℝ) + ρ), sq_nonneg (j : ℝ), sq_nonneg ρ]
      nlinarith [mul_pos Real.pi_pos hα]
    have hexp_le : Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2) ≤
        Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hquad_ineq
    calc 2 * Real.pi * α * ‖(j : ℂ) + (ρ : ℂ)‖ * Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2)
        ≤ 2 * Real.pi * α * ((|j| + (R₀ : ℤ) : ℤ) : ℝ) *
            (Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) *
              Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) hexp_le
            (Real.exp_pos _).le ?_
          exact mul_nonneg (by positivity) (int_abs_add_pos_nonneg j (Nat.cast_nonneg R₀))
      _ = _ := by ring
  have hgL0_sum : Summable (fun j : ℤ => gL j ρ₀) := by
    refine Summable.of_norm_bounded (summable_int_abs_mul_exp_sq (c := Real.pi * α / 2) (by positivity)
      |>.mul_left (Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2))) fun j => ?_
    dsimp [gL]
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ₀ : ℂ)) ^ 2).re =
        -Real.pi * α * ((j : ℝ) + ρ₀) ^ 2 := by
      have : -(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ₀ : ℂ)) ^ 2 =
          ((-Real.pi * α * ((j : ℝ) + ρ₀) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hρ_abs : |ρ₀| ≤ (R₀ : ℝ) := by
      dsimp [R₀]; push_cast; linarith [Nat.le_ceil |ρ₀|]
    have hρ2 : ρ₀ ^ 2 ≤ (R₀ : ℝ) ^ 2 := by
      rw [← sq_abs ρ₀]; exact pow_le_pow_left₀ (abs_nonneg _) hρ_abs 2
    have hsq : (1 / 2 : ℝ) * (j : ℝ) ^ 2 - (R₀ : ℝ) ^ 2 ≤ ((j : ℝ) + ρ₀) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (j : ℝ) + ρ₀), sq_nonneg (j : ℝ), sq_nonneg ρ₀]
    have hexp_le : Real.exp (-Real.pi * α * ((j : ℝ) + ρ₀) ^ 2) ≤
        Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_pos Real.pi_pos hα]
    have h1 := int_abs_add_one_ge_one j
    calc Real.exp (-Real.pi * α * ((j : ℝ) + ρ₀) ^ 2)
        ≤ Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) * (1 * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) := by
          simpa using hexp_le
      _ ≤ Real.exp (Real.pi * α * (R₀ : ℝ) ^ 2) *
            (((|j| + 1 : ℤ) : ℝ) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (Real.exp_pos _).le
  have hLHS_deriv : HasDerivAt (fun ρ => ∑' j : ℤ, gL j ρ) (∑' j : ℤ, gL' j ρ₀) ρ₀ :=
    hasDerivAt_tsum_of_isPreconnected huL_sum hU_open hU_pre
      (fun j ρ _ => hgL_deriv j ρ) hgL'_bd hρ_mem hgL0_sum hρ_mem
  let gR : ℤ → ℝ → ℂ := fun u ρ =>
    Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ))
  let gR' : ℤ → ℝ → ℂ := fun u ρ =>
    (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * gR u ρ
  have hgR_deriv : ∀ (u : ℤ) (ρ : ℝ), HasDerivAt (gR u) (gR' u ρ) ρ := by
    intro u ρ
    dsimp [gR, gR']
    have h1 : HasDerivAt (fun x : ℝ => -(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (x : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ρ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))).const_add
        (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ))
    convert h1.cexp using 1
    ring
  have hgR_norm : ∀ (u : ℤ) (ρ : ℝ), ‖gR u ρ‖ = Real.exp (-(Real.pi / α) * (u : ℝ) ^ 2) := by
    intro u ρ
    dsimp [gR]
    rw [Complex.norm_exp]
    congr 1
    have hsplit : -(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ) =
        ((-(Real.pi / α) * (u : ℝ) ^ 2 : ℝ) : ℂ) +
          (((2 * Real.pi * (u : ℝ) * ρ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  let uR : ℤ → ℝ := fun u =>
    2 * Real.pi * (((|u| + 1 : ℤ) : ℝ) * Real.exp (-(Real.pi / α) * (u : ℝ) ^ 2))
  have huR_sum : Summable uR :=
    (summable_int_abs_mul_exp_sq (div_pos Real.pi_pos hα)).mul_left (2 * Real.pi)
  have hgR'_bd : ∀ (u : ℤ) (ρ : ℝ), ρ ∈ U → ‖gR' u ρ‖ ≤ uR u := by
    intro u ρ _
    dsimp [gR', uR]
    have h2pi_norm : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hgR_norm, norm_mul, h2pi_norm, Complex.norm_intCast]
    have hu_le : |(u : ℝ)| ≤ ((|u| + 1 : ℤ) : ℝ) := by push_cast; linarith
    calc 2 * Real.pi * |(u : ℝ)| * Real.exp (-(Real.pi / α) * (u : ℝ) ^ 2)
        ≤ 2 * Real.pi * ((|u| + 1 : ℤ) : ℝ) * Real.exp (-(Real.pi / α) * (u : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by positivity))
            (Real.exp_pos _).le
      _ = _ := by ring
  have hgR0_sum : Summable (fun u : ℤ => gR u ρ₀) := by
    refine Summable.of_norm_bounded (summable_int_abs_mul_exp_sq (div_pos Real.pi_pos hα)) fun u => ?_
    rw [hgR_norm]
    simpa using mul_le_mul_of_nonneg_right (int_abs_add_one_ge_one u) (Real.exp_pos _).le
  have hRHS_deriv : HasDerivAt
      (fun ρ => (1 / (Real.sqrt α : ℂ)) * ∑' u : ℤ, gR u ρ)
      ((1 / (Real.sqrt α : ℂ)) * ∑' u : ℤ, gR' u ρ₀) ρ₀ :=
    (hasDerivAt_tsum_of_isPreconnected huR_sum hU_open hU_pre
      (fun u ρ _ => hgR_deriv u ρ) hgR'_bd hρ_mem hgR0_sum hρ_mem).const_mul _
  have hfun_eq : (fun ρ : ℝ => ∑' j : ℤ, gL j ρ) =
      fun ρ : ℝ => (1 / (Real.sqrt α : ℂ)) * ∑' u : ℤ, gR u ρ := by
    ext ρ; exact theta0_shift_poisson hα ρ
  rw [hfun_eq] at hLHS_deriv
  have hderiv_eq : (∑' j : ℤ, gL' j ρ₀) = (1 / (Real.sqrt α : ℂ)) * ∑' u : ℤ, gR' u ρ₀ :=
    hLHS_deriv.unique hRHS_deriv
  have hlhs_pull : (∑' j : ℤ, gL' j ρ₀) =
      (-2 * (Real.pi : ℂ) * (α : ℂ)) *
        ∑' j : ℤ, ((j : ℂ) + (ρ₀ : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ₀ : ℂ)) ^ 2) := by
    dsimp [gL']
    simp_rw [mul_assoc (-2 * (Real.pi : ℂ) * (α : ℂ))]
    exact tsum_mul_left
  have hrhs_pull : (∑' u : ℤ, gR' u ρ₀) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑' u : ℤ, (u : ℂ) * gR u ρ₀ := by
    dsimp [gR']
    simp_rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]
    exact tsum_mul_left
  rw [hlhs_pull, hrhs_pull] at hderiv_eq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsq_ne : (Real.sqrt α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hfac_ne : -2 * (Real.pi : ℂ) * (α : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hα_ne
  apply mul_left_cancel₀ hfac_ne
  rw [hderiv_eq]
  dsimp [gR]
  field_simp [hpi_ne, hα_ne, hsq_ne]

private lemma qsym17PlusInv_mul :
    ∀ a b : ZMod 17, qsym17PlusInv (a * b) = qsym17PlusInv a * qsym17PlusInv b := by decide

private lemma qsym17MinusInv_mul :
    ∀ a b : ZMod 17, qsym17MinusInv (a * b) = qsym17MinusInv a * qsym17MinusInv b := by decide

private lemma qsym17MinusInv_eq_star_plus :
    ∀ v : ZMod 17, qsym17MinusInv v = star (qsym17PlusInv v) := by decide

private lemma eps2p2iInvMod4_mod8_half_shift :
    ∀ u8 v8 : ZMod 8, (u8.val + v8.val) % 2 = 0 →
      eps2p2iInvMod4
        ((((u8.val : ZMod 4).val + (v8.val : ZMod 4).val) / 2 : ℕ),
         (((v8.val : ZMod 4).val + 8 - (u8.val : ZMod 4).val) / 2 : ℕ)) =
      eps2p2iInvMod4
        (((u8.val + v8.val) / 2 : ℕ), ((v8.val + 8 - u8.val) / 2 : ℕ)) := by decide

private lemma qsym17PlusInv_sum_zero :
    (∑ s : ZMod 17, qsym17PlusInv s) = 0 := by decide

private lemma qsym17PlusInv_norm_sq_unit :
    ∀ s : ZMod 17, s ≠ 0 → qsym17PlusInv s * star (qsym17PlusInv s) = 1 := by decide

private lemma mod4_gauss_sum_table :
    ∀ u v : ZMod 4,
      (∑ ax : ZMod 4, ∑ ay : ZMod 4,
        eps2p2iInvMod4 (ax, ay) * (⟨0, 1⟩ : GaussianInt) ^ (u * ax + v * ay).val) =
      if (u.val + v.val) % 2 == 0 then
        (⟨4, 4⟩ : GaussianInt) *
          eps2p2iInvMod4 ((((u.val + v.val) / 2 : ℕ) : ZMod 4),
            (((v.val + 8 - u.val) / 2 : ℕ) : ZMod 4))
      else 0 := by decide

/-- **Exact `68 × 68` Two-Dimensional CRT Gauss Sum Identity (`W(χ₁₇) = 68 + 68 i`)**:
For every `(u, v) ∈ ℤ × ℤ`,
`∑_{rx, ry ∈ Fin 68} χ₁₇(rx + ry i) exp(2 π i (u rx + v ry) / 68)` equals
`(68 + 68 i) χ₁₇((u + v)/2 + i (v - u)/2)` when `u + v` is even, and `0` when `u + v` is odd. -/
theorem chi17Gauss_dft68_pos (u v : ℤ) :
    (∑ rx : Fin 68, ∑ ry : Fin 68,
      gaussIntToC (chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((u : ℂ) * (rx.val : ℂ) + (v : ℂ) * (ry.val : ℂ)) / 68)) =
    if (u + v) % 2 = 0 then
      (68 + 68 * Complex.I) *
        gaussIntToC (chi17Gauss ⟨(u + v) / 2, (v - u) / 2⟩)
    else 0 := by
  let crt68 : ZMod 4 × ZMod 17 ≃ Fin 68 :=
    { toFun := fun p => ⟨(17 * p.1.val + 52 * p.2.val) % 68, Nat.mod_lt _ (by decide)⟩
      invFun := fun r => ((r.val : ZMod 4), (r.val : ZMod 17))
      left_inv := by decide
      right_inv := by decide }
  have hexp_per : ∀ k : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
    intro k
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hexp_crt : ∀ (w : ℤ) (p : ZMod 4 × ZMod 17),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((w : ℂ) * ((crt68 p).val : ℂ)) / 68) =
        (Complex.I ^ (((w : ZMod 4) * p.1).val)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-4 * w * (p.2.val : ℤ) : ℤ) : ℂ) / 17) := by
    intro w ⟨a, b⟩
    let raw : ℤ := 17 * (a.val : ℤ) + 52 * (b.val : ℤ)
    have hmod_z : ((crt68 (a, b)).val : ℤ) = raw - 68 * (raw / 68) := by
      have hc0 : ((crt68 (a, b)).val : ℤ) = ((17 * a.val + 52 * b.val : ℕ) : ℤ) % 68 := by
        dsimp [crt68]
      have hraw_eq : ((17 * a.val + 52 * b.val : ℕ) : ℤ) = raw := by dsimp [raw]
      rw [hc0, hraw_eq]; omega
    have hsplit1 : 2 * (Real.pi : ℂ) * Complex.I * ((w : ℂ) * ((crt68 (a, b)).val : ℂ)) / 68 =
        2 * (Real.pi : ℂ) * Complex.I * ((w * (a.val : ℤ) : ℤ) : ℂ) / 4 +
          2 * (Real.pi : ℂ) * Complex.I * ((-4 * w * (b.val : ℤ) : ℤ) : ℂ) / 17 +
          2 * (Real.pi : ℂ) * Complex.I * ((w * (b.val : ℤ) - w * (raw / 68) : ℤ) : ℂ) := by
      have hc : ((crt68 (a, b)).val : ℂ) = (raw : ℂ) - 68 * ((raw / 68 : ℤ) : ℂ) := by
        exact_mod_cast hmod_z
      rw [hc]; dsimp [raw]; push_cast; ring
    rw [hsplit1, Complex.exp_add, Complex.exp_add, hexp_per, mul_one]
    congr 1
    let m4 : ℕ := ((w : ZMod 4) * a).val
    have hm4_mod : (w * (a.val : ℤ) - (m4 : ℤ)) % 4 = 0 := by
      have hz : (((w * (a.val : ℤ) - (m4 : ℤ) : ℤ) : ZMod 4)) = 0 := by
        dsimp [m4]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz with ⟨q, hq⟩
      omega
    let q4 : ℤ := (w * (a.val : ℤ) - (m4 : ℤ)) / 4
    have hq4 : w * (a.val : ℤ) = (m4 : ℤ) + 4 * q4 := by dsimp [q4]; omega
    have hsplit4 : 2 * (Real.pi : ℂ) * Complex.I * ((w * (a.val : ℤ) : ℤ) : ℂ) / 4 =
        (m4 : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I * (q4 : ℂ) := by
      rw [hq4]; push_cast; ring
    rw [hsplit4, Complex.exp_add, hexp_per, mul_one, Complex.exp_nat_mul,
      Complex.exp_pi_div_two_mul_I]
  have hchi_crt : ∀ (px py : ZMod 4 × ZMod 17),
      chi17Gauss ⟨((crt68 px).val : ℤ), ((crt68 py).val : ℤ)⟩ =
        eps2p2iInvMod4 (px.1, py.1) *
          qsym17PlusInv (px.2 + 4 * py.2) *
          qsym17MinusInv (px.2 + 13 * py.2) := by
    intro px py
    unfold chi17Gauss
    have hx4 : (((crt68 px).val : ℤ) : ZMod 4) = px.1 := by
      rw [Int.cast_natCast]; exact congr_arg Prod.fst (crt68.symm_apply_apply px)
    have hy4 : (((crt68 py).val : ℤ) : ZMod 4) = py.1 := by
      rw [Int.cast_natCast]; exact congr_arg Prod.fst (crt68.symm_apply_apply py)
    have hx17 : (((crt68 px).val : ℤ) : ZMod 17) = px.2 := by
      rw [Int.cast_natCast]; exact congr_arg Prod.snd (crt68.symm_apply_apply px)
    have hy17 : (((crt68 py).val : ℤ) : ZMod 17) = py.2 := by
      rw [Int.cast_natCast]; exact congr_arg Prod.snd (crt68.symm_apply_apply py)
    dsimp [gaussMod17Plus, gaussMod17Minus]
    rw [hx4, hy4, hx17, hy17]
  rw [← crt68.sum_comp]
  simp_rw [← crt68.sum_comp]
  have hterm_factor : ∀ (px py : ZMod 4 × ZMod 17),
      gaussIntToC (chi17Gauss ⟨((crt68 px).val : ℤ), ((crt68 py).val : ℤ)⟩) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((u : ℂ) * ((crt68 px).val : ℂ) + (v : ℂ) * ((crt68 py).val : ℂ)) / 68) =
      (gaussIntToC (eps2p2iInvMod4 (px.1, py.1)) *
        Complex.I ^ (((u : ZMod 4) * px.1 + (v : ZMod 4) * py.1).val)) *
      (gaussIntToC (qsym17PlusInv (px.2 + 4 * py.2) * qsym17MinusInv (px.2 + 13 * py.2)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((-4 * (u * (px.2.val : ℤ) + v * (py.2.val : ℤ)) : ℤ) : ℂ) / 17)) := by
    intro px py
    rw [hchi_crt, mul_assoc (eps2p2iInvMod4 _), gaussIntToC_mul]
    have hadd_exp : 2 * (Real.pi : ℂ) * Complex.I *
        ((u : ℂ) * ((crt68 px).val : ℂ) + (v : ℂ) * ((crt68 py).val : ℂ)) / 68 =
        2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) * ((crt68 px).val : ℂ)) / 68 +
          2 * (Real.pi : ℂ) * Complex.I * ((v : ℂ) * ((crt68 py).val : ℂ)) / 68 := by ring
    rw [hadd_exp, Complex.exp_add, hexp_crt u px, hexp_crt v py]
    have hI_mod : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := by
      intro n
      have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have hI_comb : Complex.I ^ (((u : ZMod 4) * px.1).val) *
        Complex.I ^ (((v : ZMod 4) * py.1).val) =
        Complex.I ^ (((u : ZMod 4) * px.1 + (v : ZMod 4) * py.1).val) := by
      rw [← pow_add, hI_mod, ZMod.val_add]
    have hexp17_comb :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-4 * u * (px.2.val : ℤ) : ℤ) : ℂ) / 17) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-4 * v * (py.2.val : ℤ) : ℤ) : ℂ) / 17) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((-4 * (u * (px.2.val : ℤ) + v * (py.2.val : ℤ)) : ℤ) : ℂ) / 17) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc gaussIntToC (eps2p2iInvMod4 (px.1, py.1)) *
          gaussIntToC (qsym17PlusInv (px.2 + 4 * py.2) * qsym17MinusInv (px.2 + 13 * py.2)) *
          ((Complex.I ^ ((u : ZMod 4) * px.1).val *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-4 * u * ↑px.2.val) / 17)) *
            (Complex.I ^ ((v : ZMod 4) * py.1).val *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-4 * v * ↑py.2.val) / 17)))
        = (gaussIntToC (eps2p2iInvMod4 (px.1, py.1)) *
            (Complex.I ^ ((u : ZMod 4) * px.1).val * Complex.I ^ ((v : ZMod 4) * py.1).val)) *
          (gaussIntToC (qsym17PlusInv (px.2 + 4 * py.2) * qsym17MinusInv (px.2 + 13 * py.2)) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-4 * u * ↑px.2.val) / 17) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-4 * v * ↑py.2.val) / 17))) := by ring
      _ = _ := by rw [hI_comb, hexp17_comb]
  simp_rw [hterm_factor]
  have hfactor_4_17 :
      (∑ px : ZMod 4 × ZMod 17, ∑ py : ZMod 4 × ZMod 17,
        (gaussIntToC (eps2p2iInvMod4 (px.1, py.1)) *
          Complex.I ^ (((u : ZMod 4) * px.1 + (v : ZMod 4) * py.1).val)) *
        (gaussIntToC (qsym17PlusInv (px.2 + 4 * py.2) * qsym17MinusInv (px.2 + 13 * py.2)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((-4 * (u * (px.2.val : ℤ) + v * (py.2.val : ℤ)) : ℤ) : ℂ) / 17))) =
      (∑ ax : ZMod 4, ∑ ay : ZMod 4,
        gaussIntToC (eps2p2iInvMod4 (ax, ay)) *
          Complex.I ^ (((u : ZMod 4) * ax + (v : ZMod 4) * ay).val)) *
      (∑ bx : ZMod 17, ∑ by_1 : ZMod 17,
        gaussIntToC (qsym17PlusInv (bx + 4 * by_1) * qsym17MinusInv (bx + 13 * by_1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((-4 * (u * (bx.val : ℤ) + v * (by_1.val : ℤ)) : ℤ) : ℂ) / 17)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    congr 1; ext ax
    rw [Finset.sum_comm, Finset.sum_mul]
    congr 1; ext ay
    simp_rw [← Finset.mul_sum]
  rw [hfactor_4_17]
  have hI_pow_toC : ∀ n : ℕ, gaussIntToC ((⟨0, 1⟩ : GaussianInt) ^ n) = Complex.I ^ n := by
    intro n
    induction n with
    | zero => exact gaussIntToC_one
    | succ n ih =>
        rw [pow_succ, gaussIntToC_mul, ih, pow_succ]
        congr 1; dsimp [gaussIntToC]; simp
  have hmod4_eval :
      (∑ ax : ZMod 4, ∑ ay : ZMod 4,
        gaussIntToC (eps2p2iInvMod4 (ax, ay)) *
          Complex.I ^ (((u : ZMod 4) * ax + (v : ZMod 4) * ay).val)) =
      gaussIntToC (∑ ax : ZMod 4, ∑ ay : ZMod 4,
        eps2p2iInvMod4 (ax, ay) *
          (⟨0, 1⟩ : GaussianInt) ^ (((u : ZMod 4) * ax + (v : ZMod 4) * ay).val)) := by
    have hmap_sum : ∀ (s : Finset (ZMod 4)) (f : ZMod 4 → GaussianInt),
        gaussIntToC (∑ x ∈ s, f x) = ∑ x ∈ s, gaussIntToC (f x) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => exact gaussIntToC_zero
      | cons a s ha ih => rw [Finset.sum_cons, gaussIntToC_add, ih, Finset.sum_cons]
    rw [hmap_sum]
    congr 1; ext ax; rw [hmap_sum]; congr 1; ext ay
    rw [gaussIntToC_mul, hI_pow_toC]
  rw [hmod4_eval, mod4_gauss_sum_table (u : ZMod 4) (v : ZMod 4)]
  have hpar_iff : (((u : ZMod 4).val + (v : ZMod 4).val) % 2 == 0) = decide ((u + v) % 2 = 0) := by
    have hu4 : ((u : ZMod 4).val : ℤ) % 2 = u % 2 := by
      have hz : ((u - ((u : ZMod 4).val : ℤ) : ℤ) : ZMod 4) = 0 := by simp
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz with ⟨q, hq⟩; omega
    have hv4 : ((v : ZMod 4).val : ℤ) % 2 = v % 2 := by
      have hz : ((v - ((v : ZMod 4).val : ℤ) : ℤ) : ZMod 4) = 0 := by simp
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz with ⟨q, hq⟩; omega
    by_cases hp : (u + v) % 2 = 0
    · rw [decide_eq_true hp]
      have : ((u : ZMod 4).val + (v : ZMod 4).val) % 2 = 0 := by omega
      simp [this]
    · rw [decide_eq_false hp]
      have : ((u : ZMod 4).val + (v : ZMod 4).val) % 2 ≠ 0 := by omega
      simp [this]
  by_cases hpar : (u + v) % 2 = 0
  · have hpar4 : (((u : ZMod 4).val + (v : ZMod 4).val) % 2 == 0) = true := by
      rw [hpar_iff, decide_eq_true hpar]
    rw [if_pos hpar4, if_pos hpar]
    let a : ℤ := (u + v) / 2
    let b : ℤ := (v - u) / 2
    have hu_ab : u = a - b := by dsimp [a, b]; omega
    have hv_ab : v = a + b := by dsimp [a, b]; omega
    have heps_ab : eps2p2iInvMod4
        (((((u : ZMod 4).val + (v : ZMod 4).val) / 2 : ℕ) : ZMod 4),
         ((((v : ZMod 4).val + 8 - (u : ZMod 4).val) / 2 : ℕ) : ZMod 4)) =
        eps2p2iInvMod4 ((a : ZMod 4), (b : ZMod 4)) := by
      let u8 : ZMod 8 := (u : ZMod 8)
      let v8 : ZMod 8 := (v : ZMod 8)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (u - (u8.val : ℤ)) 8).mp (by dsimp [u8]; simp) with ⟨qu, hqu⟩
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (v - (v8.val : ℤ)) 8).mp (by dsimp [v8]; simp) with ⟨qv, hqv⟩
      have hu4_eq : (u : ZMod 4) = (u8.val : ZMod 4) := by
        have : ((u - (u8.val : ℤ) : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨2 * qu, by omega⟩
        simpa [sub_eq_zero] using this
      have hv4_eq : (v : ZMod 4) = (v8.val : ZMod 4) := by
        have : ((v - (v8.val : ℤ) : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨2 * qv, by omega⟩
        simpa [sub_eq_zero] using this
      have hpar8 : (u8.val + v8.val) % 2 = 0 := by omega
      have hu8_lt : u8.val < 8 := u8.val_lt
      have ha8_eq : (((u8.val + v8.val) / 2 : ℕ) : ZMod 4) = (a : ZMod 4) := by
        have hnat : (((u8.val + v8.val) / 2 : ℕ) : ℤ) = ((u8.val : ℤ) + (v8.val : ℤ)) / 2 := by
          rw [Int.natCast_ediv, Nat.cast_add]; rfl
        have hd : (4 : ℤ) ∣ (a - (((u8.val + v8.val) / 2 : ℕ) : ℤ)) := by
          rw [hnat]; dsimp [a]; refine ⟨qu + qv, ?_⟩; omega
        symm; apply sub_eq_zero.mp
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
        simpa using this
      have hb8_eq : (((v8.val + 8 - u8.val) / 2 : ℕ) : ZMod 4) = (b : ZMod 4) := by
        have hnat : (((v8.val + 8 - u8.val) / 2 : ℕ) : ℤ) =
            ((v8.val : ℤ) + 8 - (u8.val : ℤ)) / 2 := by
          rw [Int.natCast_ediv, Nat.cast_sub (by omega), Nat.cast_add]; rfl
        have hd : (4 : ℤ) ∣ (b - (((v8.val + 8 - u8.val) / 2 : ℕ) : ℤ)) := by
          rw [hnat]; dsimp [b]; refine ⟨qv - qu - 1, ?_⟩; omega
        symm; apply sub_eq_zero.mp
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
        simpa using this
      rw [hu4_eq, hv4_eq, eps2p2iInvMod4_mod8_half_shift u8 v8 hpar8, ha8_eq, hb8_eq]
    rw [heps_ab]
    let ζ17 : ZMod 17 → ℂ := fun m =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) / 17)
    have hζ17_int : ∀ k : ℤ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 17) = ζ17 (k : ZMod 17) := by
      intro k
      dsimp [ζ17]
      have hdvd : (17 : ℤ) ∣ (k - ((k : ZMod 17).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp; simp
      rcases hdvd with ⟨q, hq⟩
      have hk_eq : (k : ℂ) = ((k : ZMod 17).val : ℂ) + 17 * (q : ℂ) := by
        have : k = ((k : ZMod 17).val : ℤ) + 17 * q := by linarith
        exact_mod_cast this
      rw [hk_eq]
      have hsplit17 : 2 * (Real.pi : ℂ) * Complex.I * (((k : ZMod 17).val : ℂ) + 17 * (q : ℂ)) / 17 =
          2 * (Real.pi : ℂ) * Complex.I * ((k : ZMod 17).val : ℂ) / 17 +
            2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) := by ring
      rw [hsplit17, Complex.exp_add, hexp_per, mul_one]
    let stEquiv : ZMod 17 × ZMod 17 ≃ ZMod 17 × ZMod 17 :=
      { toFun := fun p => (9 * (p.1 + p.2), 15 * (p.1 - p.2))
        invFun := fun p => (p.1 + 4 * p.2, p.1 + 13 * p.2)
        left_inv := fun ⟨s, t⟩ => by
          have h17 : (17 : ZMod 17) = 0 := by decide
          ext <;> dsimp
          · linear_combination (4 * s - 3 * t) * h17
          · linear_combination (12 * s - 11 * t) * h17
        right_inv := fun ⟨x, y⟩ => by
          have h17 : (17 : ZMod 17) = 0 := by decide
          ext <;> dsimp
          · linear_combination (x + 9 * y) * h17
          · linear_combination (-8 * y) * h17 }
    have hmod17_eval :
        (∑ bx : ZMod 17, ∑ by_1 : ZMod 17,
          gaussIntToC (qsym17PlusInv (bx + 4 * by_1) * qsym17MinusInv (bx + 13 * by_1)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((-4 * (u * (bx.val : ℤ) + v * (by_1.val : ℤ)) : ℤ) : ℂ) / 17)) =
        17 * gaussIntToC (qsym17PlusInv ((a : ZMod 17) + 4 * (b : ZMod 17)) *
          qsym17MinusInv ((a : ZMod 17) + 13 * (b : ZMod 17))) := by
      have hcur : (∑ bx : ZMod 17, ∑ by_1 : ZMod 17,
          gaussIntToC (qsym17PlusInv (bx + 4 * by_1) * qsym17MinusInv (bx + 13 * by_1)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((-4 * (u * (bx.val : ℤ) + v * (by_1.val : ℤ)) : ℤ) : ℂ) / 17)) =
          ∑ p : ZMod 17 × ZMod 17,
            gaussIntToC (qsym17PlusInv (p.1 + 4 * p.2) * qsym17MinusInv (p.1 + 13 * p.2)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((-4 * (u * (p.1.val : ℤ) + v * (p.2.val : ℤ)) : ℤ) : ℂ) / 17) :=
        (Fintype.sum_prod_type (fun p : ZMod 17 × ZMod 17 =>
          gaussIntToC (qsym17PlusInv (p.1 + 4 * p.2) * qsym17MinusInv (p.1 + 13 * p.2)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((-4 * (u * (p.1.val : ℤ) + v * (p.2.val : ℤ)) : ℤ) : ℂ) / 17))).symm
      rw [hcur, ← stEquiv.sum_comp]
      have hexp_st : ∀ p : ZMod 17 × ZMod 17,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((-4 * (u * ((stEquiv p).1.val : ℤ) + v * ((stEquiv p).2.val : ℤ)) : ℤ) : ℂ) / 17) =
          ζ17 (6 * ((a : ZMod 17) + 13 * (b : ZMod 17)) * p.1) *
            ζ17 (7 * ((a : ZMod 17) + 4 * (b : ZMod 17)) * p.2) := by
        intro p
        rw [hζ17_int]
        have hcast : ((-4 * (u * ((stEquiv p).1.val : ℤ) + v * ((stEquiv p).2.val : ℤ)) : ℤ) : ZMod 17) =
            6 * ((a : ZMod 17) + 13 * (b : ZMod 17)) * p.1 +
              7 * ((a : ZMod 17) + 4 * (b : ZMod 17)) * p.2 := by
          rw [hu_ab, hv_ab]
          dsimp [stEquiv]
          simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_sub,
            Int.cast_natCast, ZMod.natCast_zmod_val]
          have h17z : (17 : ZMod 17) = 0 := by decide
          linear_combination (-6 * (a : ZMod 17) * p.1 + 1 * (a : ZMod 17) * p.2 -
            6 * (b : ZMod 17) * p.1 + 4 * (b : ZMod 17) * p.2) * h17z
        rw [hcast]
        have h1 : (((6 * ((a : ZMod 17) + 13 * (b : ZMod 17)) * p.1).val +
            (7 * ((a : ZMod 17) + 4 * (b : ZMod 17)) * p.2).val : ℤ) : ZMod 17) =
            6 * ((a : ZMod 17) + 13 * (b : ZMod 17)) * p.1 +
              7 * ((a : ZMod 17) + 4 * (b : ZMod 17)) * p.2 := by simp
        rw [← h1, ← hζ17_int]
        dsimp [ζ17]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hst_inv : ∀ p : ZMod 17 × ZMod 17,
          (stEquiv p).1 + 4 * (stEquiv p).2 = p.1 ∧
          (stEquiv p).1 + 13 * (stEquiv p).2 = p.2 := fun p => by
        have := stEquiv.symm_apply_apply p
        exact ⟨congr_arg Prod.fst this, congr_arg Prod.snd this⟩
      have hprod17 :
          (∑ x : ZMod 17 × ZMod 17,
            gaussIntToC (qsym17PlusInv ((stEquiv x).1 + 4 * (stEquiv x).2) *
              qsym17MinusInv ((stEquiv x).1 + 13 * (stEquiv x).2)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((-4 * (u * ((stEquiv x).1.val : ℤ) + v * ((stEquiv x).2.val : ℤ)) : ℤ) : ℂ) / 17)) =
          (∑ s : ZMod 17, gaussIntToC (qsym17PlusInv s) *
            ζ17 (6 * ((a : ZMod 17) + 13 * (b : ZMod 17)) * s)) *
          (∑ t : ZMod 17, gaussIntToC (qsym17MinusInv t) *
            ζ17 (7 * ((a : ZMod 17) + 4 * (b : ZMod 17)) * t)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [hst_inv, hexp_st, gaussIntToC_mul]
        rw [Finset.sum_mul]
        congr 1; ext s; rw [Finset.mul_sum]; congr 1; ext t; ring
      rw [hprod17]
      let τplus1 : ℂ := ∑ s : ZMod 17, gaussIntToC (qsym17PlusInv s) * ζ17 s
      have hζ17_sum_zero : (∑ s : ZMod 17, ζ17 s) = 0 := by
        let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 17)
        have hω_pow : ∀ s : ZMod 17, ζ17 s = ω ^ s.val := by
          intro s; dsimp [ζ17, ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
        have hω_ne1 : ω ≠ 1 := by
          dsimp [ω]; intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨m, hm⟩
          have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
          have h17m : (1 : ℂ) / 17 = (m : ℂ) := by
            apply mul_right_cancel₀ hne
            calc (1 : ℂ) / 17 * (2 * ↑Real.pi * Complex.I)
                = 2 * ↑Real.pi * Complex.I / 17 := by ring
              _ = ↑m * (2 * ↑Real.pi * Complex.I) := hm
          have h17z : (1 : ℤ) = 17 * m := by
            have : (1 : ℂ) = 17 * (m : ℂ) := by
              calc (1 : ℂ) = 17 * ((1 : ℂ) / 17) := by norm_num
                _ = 17 * (m : ℂ) := by rw [h17m]
            exact_mod_cast this
          omega
        have hω17 : ω ^ 17 = 1 := by
          dsimp [ω]; rw [← Complex.exp_nat_mul]
          have : ((17 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 17) =
              2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) := by push_cast; ring
          rw [this]; exact hexp_per 1
        have hrange : (∑ s : ZMod 17, ζ17 s) = ∑ k ∈ Finset.range 17, ω ^ k := by
          simp_rw [hω_pow]
          exact Fin.sum_univ_eq_sum_range (fun k => ω ^ k) 17
        rw [hrange]
        apply mul_right_cancel₀ (sub_ne_zero.mpr hω_ne1)
        rw [zero_mul, geom_sum_mul, hω17, sub_self]
      have hτ_plus_shift : ∀ c : ZMod 17,
          (∑ s : ZMod 17, gaussIntToC (qsym17PlusInv s) * ζ17 (c * s)) =
            gaussIntToC (qsym17MinusInv c) * τplus1 := by
        intro c
        by_cases hc0 : c = 0
        · subst hc0
          have h0q : qsym17MinusInv 0 = 0 := by decide
          have hζ0 : ζ17 0 = 1 := by dsimp [ζ17]; simp
          simp_rw [zero_mul, hζ0, mul_one, h0q, gaussIntToC_zero, zero_mul]
          have hmap : ∀ (s : Finset (ZMod 17)),
              (∑ x ∈ s, gaussIntToC (qsym17PlusInv x)) = gaussIntToC (∑ x ∈ s, qsym17PlusInv x) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => exact gaussIntToC_zero.symm
            | cons x s hx ih => rw [Finset.sum_cons, ih, Finset.sum_cons, gaussIntToC_add]
          rw [hmap, qsym17PlusInv_sum_zero, gaussIntToC_zero]
        · let mulEquiv : ZMod 17 ≃ ZMod 17 :=
            { toFun := fun u => c⁻¹ * u
              invFun := fun s => c * s
              left_inv := fun u => by dsimp; rw [← mul_assoc, ZMod.mul_inv_of_unit c (IsUnit.mk0 c hc0), one_mul]
              right_inv := fun s => by dsimp; rw [← mul_assoc, ZMod.inv_mul_of_unit c (IsUnit.mk0 c hc0), one_mul] }
          rw [← mulEquiv.sum_comp]
          have hcinv : qsym17PlusInv (c⁻¹) = qsym17MinusInv c := by
            revert hc0; revert c; decide
          dsimp [mulEquiv, τplus1]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hcs : c * (c⁻¹ * s) = s := by
            rw [← mul_assoc, mul_comm c c⁻¹, ZMod.inv_mul_of_unit c (IsUnit.mk0 c hc0), one_mul]
          rw [hcs, qsym17PlusInv_mul, gaussIntToC_mul, hcinv, mul_assoc]
      have hτ_minus_shift : ∀ c : ZMod 17,
          (∑ t : ZMod 17, gaussIntToC (qsym17MinusInv t) * ζ17 (c * t)) =
            gaussIntToC (qsym17PlusInv (-c)) * star τplus1 := by
        intro c
        have hconj_τ : star τplus1 = ∑ t : ZMod 17, gaussIntToC (qsym17MinusInv t) * ζ17 (-t) := by
          dsimp only [τplus1]
          rw [star_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [star_mul, mul_comm, ← gaussIntToC_star, ← qsym17MinusInv_eq_star_plus]
          congr 1
          dsimp [ζ17]
          rw [← Complex.exp_conj]
          have hconj_arg : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) / 17) =
              2 * (Real.pi : ℂ) * Complex.I * ((-(t.val : ℤ) : ℤ) : ℂ) / 17 := by
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_natCast, Int.cast_neg, Int.cast_natCast]
            ring
          rw [hconj_arg, hζ17_int]
          simp [ζ17]
        rw [hconj_τ]
        by_cases hc0 : c = 0
        · subst hc0
          have h0q : qsym17PlusInv (-0) = 0 := by decide
          have hζ0 : ζ17 0 = 1 := by dsimp [ζ17]; simp
          simp_rw [zero_mul, hζ0, mul_one, h0q, gaussIntToC_zero, zero_mul]
          have hqmsum : (∑ x : ZMod 17, qsym17MinusInv x) = 0 := by decide
          have hmap : ∀ (s : Finset (ZMod 17)),
              (∑ x ∈ s, gaussIntToC (qsym17MinusInv x)) = gaussIntToC (∑ x ∈ s, qsym17MinusInv x) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => exact gaussIntToC_zero.symm
            | cons x s hx ih => rw [Finset.sum_cons, ih, Finset.sum_cons, gaussIntToC_add]
          rw [hmap, hqmsum, gaussIntToC_zero]
        · have hnc0 : -c ≠ 0 := neg_ne_zero.mpr hc0
          let mulEquiv : ZMod 17 ≃ ZMod 17 :=
            { toFun := fun u => (-c)⁻¹ * u
              invFun := fun t => (-c) * t
              left_inv := fun u => by
                dsimp; rw [← mul_assoc, ZMod.mul_inv_of_unit (-c) (IsUnit.mk0 (-c) hnc0), one_mul]
              right_inv := fun t => by
                dsimp; rw [← mul_assoc, ZMod.inv_mul_of_unit (-c) (IsUnit.mk0 (-c) hnc0), one_mul] }
          rw [← mulEquiv.sum_comp, Finset.mul_sum]
          have hcinv : qsym17MinusInv ((-c)⁻¹) = qsym17PlusInv (-c) := by
            revert hc0; revert c; decide
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp [mulEquiv]
          have hct : c * ((-c)⁻¹ * t) = -t := by
            have : (-c) * ((-c)⁻¹ * t) = t := by
              rw [← mul_assoc, mul_comm (-c) (-c)⁻¹,
                ZMod.inv_mul_of_unit (-c) (IsUnit.mk0 (-c) hnc0), one_mul]
            linear_combination -this
          rw [hct, qsym17MinusInv_mul, gaussIntToC_mul, hcinv, mul_assoc]
      have hτ_norm17 : τplus1 * star τplus1 = 17 := by
        have hconj_τ : star τplus1 = ∑ t : ZMod 17, gaussIntToC (star (qsym17PlusInv t)) * ζ17 (-t) := by
          have := hτ_minus_shift (-1)
          have hq1 : qsym17PlusInv (-(-1 : ZMod 17)) = 1 := by decide
          rw [hq1, gaussIntToC_one, one_mul] at this
          rw [← this]
          refine Finset.sum_congr rfl fun t _ => by
            rw [qsym17MinusInv_eq_star_plus, neg_one_mul]
        dsimp only [τplus1]
        rw [hconj_τ, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hζ_sub : ∀ s t : ZMod 17, ζ17 s * ζ17 (-t) = ζ17 (s - t) := by
          intro s t
          have hadd : ζ17 s * ζ17 (-t) =
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((s.val : ℤ) + ((-t).val : ℤ) : ℤ) : ℂ) / 17) := by
            dsimp [ζ17]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hadd, hζ17_int]
          congr 1
          simp [sub_eq_add_neg]
        have h0_van : qsym17PlusInv 0 = 0 := by decide
        rw [Finset.sum_comm]
        have ht0 : gaussIntToC (star (qsym17PlusInv 0)) = 0 := by
          rw [h0_van]; exact gaussIntToC_zero
        have houter : ∀ t : ZMod 17,
            (∑ s : ZMod 17, (gaussIntToC (qsym17PlusInv s) * ζ17 s) *
              (gaussIntToC (star (qsym17PlusInv t)) * ζ17 (-t))) =
            if t ≠ 0 then ∑ r : ZMod 17, gaussIntToC (qsym17PlusInv r) * ζ17 ((r - 1) * t) else 0 := by
          intro t
          by_cases ht : t = 0
          · subst ht; rw [if_neg (not_not.mpr rfl)]; simp [ht0]
          · rw [if_pos ht]
            let rtEquiv : ZMod 17 ≃ ZMod 17 :=
              { toFun := fun r => r * t
                invFun := fun s => s * t⁻¹
                left_inv := fun r => by
                  dsimp; rw [mul_assoc, ZMod.mul_inv_of_unit t (IsUnit.mk0 t ht), mul_one]
                right_inv := fun s => by
                  dsimp; rw [mul_assoc, ZMod.inv_mul_of_unit t (IsUnit.mk0 t ht), mul_one] }
            rw [← rtEquiv.sum_comp]
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [rtEquiv]
            have hnorm1 : qsym17PlusInv t * star (qsym17PlusInv t) = 1 :=
              qsym17PlusInv_norm_sq_unit t ht
            calc (gaussIntToC (qsym17PlusInv (r * t)) * ζ17 (r * t)) *
                  (gaussIntToC (star (qsym17PlusInv t)) * ζ17 (-t))
                = gaussIntToC (qsym17PlusInv r * (qsym17PlusInv t * star (qsym17PlusInv t))) *
                    (ζ17 (r * t) * ζ17 (-t)) := by
                  simp only [qsym17PlusInv_mul, gaussIntToC_mul]; ring
              _ = gaussIntToC (qsym17PlusInv r) * ζ17 ((r - 1) * t) := by
                  rw [hnorm1, mul_one, hζ_sub, show r * t - t = (r - 1) * t by ring]
        simp_rw [houter]
        rw [← Finset.sum_filter, Finset.sum_comm]
        have hinner_r : ∀ r : ZMod 17,
            (∑ t ∈ Finset.univ.filter (fun t : ZMod 17 => t ≠ 0),
              gaussIntToC (qsym17PlusInv r) * ζ17 ((r - 1) * t)) =
            if r = 1 then 16 else -gaussIntToC (qsym17PlusInv r) := by
          intro r
          rw [← Finset.mul_sum]
          by_cases hr1 : r = 1
          · subst hr1; rw [if_pos rfl]
            have hq1 : qsym17PlusInv 1 = 1 := by decide
            have hζ0 : ζ17 0 = 1 := by dsimp [ζ17]; simp
            have hcard : (Finset.univ.filter (fun t : ZMod 17 => t ≠ 0)).card = 16 := by decide
            simp_rw [sub_self, zero_mul, hζ0, hq1, gaussIntToC_one, one_mul, Finset.sum_const,
              hcard, nsmul_eq_mul]
            norm_num
          · rw [if_neg hr1]
            have hd_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
            let dEquiv : ZMod 17 ≃ ZMod 17 :=
              { toFun := fun t => (r - 1) * t
                invFun := fun u => (r - 1)⁻¹ * u
                left_inv := fun t => by
                  dsimp; rw [← mul_assoc, ZMod.inv_mul_of_unit (r - 1) (IsUnit.mk0 (r - 1) hd_ne), one_mul]
                right_inv := fun u => by
                  dsimp; rw [← mul_assoc, ZMod.mul_inv_of_unit (r - 1) (IsUnit.mk0 (r - 1) hd_ne), one_mul] }
            have hfull : (∑ t : ZMod 17, ζ17 ((r - 1) * t)) = 0 := by
              have : (∑ t : ZMod 17, ζ17 ((r - 1) * t)) = ∑ u : ZMod 17, ζ17 u :=
                dEquiv.sum_comp ζ17
              rw [this, hζ17_sum_zero]
            have hsplit0 : (∑ t : ZMod 17, ζ17 ((r - 1) * t)) =
                ζ17 ((r - 1) * 0) +
                  ∑ t ∈ Finset.univ.filter (fun t : ZMod 17 => t ≠ 0), ζ17 ((r - 1) * t) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17))]
              congr 1
            have hζ0 : ζ17 0 = 1 := by dsimp [ζ17]; simp
            rw [mul_zero, hζ0] at hsplit0
            have hsum_neg1 : (∑ t ∈ Finset.univ.filter (fun t : ZMod 17 => t ≠ 0),
                ζ17 ((r - 1) * t)) = -1 := by linear_combination hfull - hsplit0
            rw [hsum_neg1]; ring
        simp_rw [hinner_r]
        have hfull_q : (∑ r : ZMod 17, gaussIntToC (qsym17PlusInv r)) = 0 := by
          have hmap : ∀ s : Finset (ZMod 17),
              (∑ x ∈ s, gaussIntToC (qsym17PlusInv x)) = gaussIntToC (∑ x ∈ s, qsym17PlusInv x) := by
            intro s; induction s using Finset.cons_induction with
            | empty => exact gaussIntToC_zero.symm
            | cons x s hx ih => rw [Finset.sum_cons, ih, Finset.sum_cons, gaussIntToC_add]
          rw [hmap, qsym17PlusInv_sum_zero, gaussIntToC_zero]
        have hsplit1 : (∑ r : ZMod 17,
            (if r = 1 then (16 : ℂ) else -gaussIntToC (qsym17PlusInv r))) +
            (∑ r : ZMod 17, gaussIntToC (qsym17PlusInv r)) = 17 := by
          rw [← Finset.sum_add_distrib,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod 17))]
          have hq1 : qsym17PlusInv 1 = 1 := by decide
          rw [if_pos rfl, hq1, gaussIntToC_one]
          have her : (∑ x ∈ Finset.univ.erase (1 : ZMod 17),
              ((if x = 1 then (16 : ℂ) else -gaussIntToC (qsym17PlusInv x)) +
                gaussIntToC (qsym17PlusInv x))) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [if_neg (Finset.ne_of_mem_erase hx), neg_add_cancel]
          rw [her, add_zero]; norm_num
        rw [hfull_q, add_zero] at hsplit1
        exact hsplit1
      rw [hτ_plus_shift (6 * ((a : ZMod 17) + 13 * (b : ZMod 17))),
        hτ_minus_shift (7 * ((a : ZMod 17) + 4 * (b : ZMod 17)))]
      have hq67 : qsym17MinusInv (6 * ((a : ZMod 17) + 13 * (b : ZMod 17))) *
          qsym17PlusInv (-(7 * ((a : ZMod 17) + 4 * (b : ZMod 17)))) =
          qsym17PlusInv ((a : ZMod 17) + 4 * (b : ZMod 17)) *
            qsym17MinusInv ((a : ZMod 17) + 13 * (b : ZMod 17)) := by
        rw [qsym17MinusInv_mul, show -(7 * ((a : ZMod 17) + 4 * (b : ZMod 17))) =
          (-7) * ((a : ZMod 17) + 4 * (b : ZMod 17)) by ring, qsym17PlusInv_mul]
        have h67_one : qsym17MinusInv 6 * qsym17PlusInv (-7) = 1 := by decide
        calc (qsym17MinusInv 6 * qsym17MinusInv (↑a + 13 * ↑b)) *
              (qsym17PlusInv (-7) * qsym17PlusInv (↑a + 4 * ↑b))
            = (qsym17MinusInv 6 * qsym17PlusInv (-7)) *
                (qsym17PlusInv (↑a + 4 * ↑b) * qsym17MinusInv (↑a + 13 * ↑b)) := by ring
          _ = _ := by rw [h67_one, one_mul]
      calc (gaussIntToC (qsym17MinusInv (6 * (↑a + 13 * ↑b))) * τplus1) *
            (gaussIntToC (qsym17PlusInv (-(7 * (↑a + 4 * ↑b)))) * star τplus1)
          = (τplus1 * star τplus1) *
              gaussIntToC (qsym17MinusInv (6 * (↑a + 13 * ↑b)) *
                qsym17PlusInv (-(7 * (↑a + 4 * ↑b)))) := by
              rw [gaussIntToC_mul]; ring
        _ = 17 * gaussIntToC (qsym17PlusInv (↑a + 4 * ↑b) * qsym17MinusInv (↑a + 13 * ↑b)) := by
              rw [hτ_norm17, hq67]
    rw [hmod17_eval, gaussIntToC_mul]
    have h44 : gaussIntToC ⟨4, 4⟩ = 4 + 4 * Complex.I := by dsimp [gaussIntToC]; norm_num
    rw [h44]
    have hchi_ab : gaussIntToC (chi17Gauss ⟨a, b⟩) =
        gaussIntToC (eps2p2iInvMod4 ((a : ZMod 4), (b : ZMod 4))) *
          gaussIntToC (qsym17PlusInv ((a : ZMod 17) + 4 * (b : ZMod 17)) *
            qsym17MinusInv ((a : ZMod 17) + 13 * (b : ZMod 17))) := by
      unfold chi17Gauss
      rw [mul_assoc, gaussIntToC_mul]; rfl
    rw [hchi_ab]; ring
  · have hpar4 : (((u : ZMod 4).val + (v : ZMod 4).val) % 2 == 0) = false := by
      rw [hpar_iff, decide_eq_false hpar]
    rw [if_neg (by simp [hpar4]), if_neg hpar, gaussIntToC_zero, zero_mul]

private def mod68Equiv17 : ℤ × Fin 68 ≃ ℤ :=
  { toFun := fun p => 68 * p.1 + (p.2.val : ℤ)
    invFun := fun x => (x / 68, ⟨(x % 68).toNat, by
      have h0 : 0 ≤ x % 68 := Int.emod_nonneg x (by decide)
      have h1 : x % 68 < 68 := Int.emod_lt_of_pos x (by decide)
      omega⟩)
    left_inv := by
      rintro ⟨j, ⟨r, hr⟩⟩
      ext
      · dsimp; omega
      · dsimp
        have hmod : (68 * j + (r : ℤ)) % 68 = (r : ℤ) := by omega
        rw [hmod]; omega
    right_inv := fun x => by
      dsimp
      have h0 : 0 ≤ x % 68 := Int.emod_nonneg x (by decide)
      have hto : ((x % 68).toNat : ℤ) = x % 68 := Int.toNat_of_nonneg h0
      rw [hto]; omega }

private def mod68Prod17 : (Fin 68 × Fin 68) × (ℤ × ℤ) ≃ ℤ × ℤ :=
  { toFun := fun q => (mod68Equiv17 (q.2.1, q.1.1), mod68Equiv17 (q.2.2, q.1.2))
    invFun := fun p =>
      (((mod68Equiv17.symm p.1).2, (mod68Equiv17.symm p.2).2),
        ((mod68Equiv17.symm p.1).1, (mod68Equiv17.symm p.2).1))
    left_inv := fun ⟨⟨rx, ry⟩, ⟨j, k⟩⟩ => by simp only [Equiv.symm_apply_apply]
    right_inv := fun ⟨x, y⟩ => by
      dsimp
      exact Prod.ext (mod68Equiv17.apply_symm_apply x) (mod68Equiv17.apply_symm_apply y) }

private def parSumEquiv17 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  { toFun := fun q =>
      match q with
      | Sum.inl xy => (xy.1 - xy.2, xy.1 + xy.2)
      | Sum.inr xy => (xy.1 - xy.2 + 1, xy.1 + xy.2)
    invFun := fun uv =>
      if (uv.1 + uv.2) % 2 = 0 then Sum.inl ((uv.1 + uv.2) / 2, (uv.2 - uv.1) / 2)
      else Sum.inr ((uv.1 + uv.2 - 1) / 2, (uv.2 - uv.1 + 1) / 2)
    left_inv := by
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · dsimp
        have hp : (a - b + (a + b)) % 2 = 0 := by omega
        rw [if_pos hp]; congr 1; ext <;> dsimp <;> omega
      · dsimp
        have hp : (a - b + 1 + (a + b)) % 2 ≠ 0 := by omega
        rw [if_neg hp]; congr 1; ext <;> dsimp <;> omega
    right_inv := by
      rintro ⟨u, v⟩
      dsimp only
      by_cases hp : (u + v) % 2 = 0
      · rw [if_pos hp]; dsimp; ext <;> dsimp <;> omega
      · rw [if_neg hp]; dsimp; ext <;> dsimp <;> omega }

set_option maxHeartbeats 600000 in
/-- **2D Hecke–Poisson Theta Functional Equation `Θ₁₇(1 / t) = t² · Θ₁₇(t)` (`t > 0`)**:
Combines `theta17_eq_quarter_gaussLattice_tsum`, the 1D shifted Poisson formulas
`theta0_shift_poisson` and `theta1_shift_poisson`, and the exact `68 × 68` CRT Gauss sum
`chi17Gauss_dft68_pos` (`W(χ₁₇) = 68 + 68 i`). -/
theorem theta17_functional_equation {t : ℝ} (ht : 0 < t) :
    theta17 (1 / t) = t ^ 2 * theta17 t := by
  apply Complex.ofReal_injective
  push_cast
  have ht_inv : 0 < 1 / t := div_pos one_pos ht
  rw [theta17_eq_quarter_gaussLattice_tsum ht, theta17_eq_quarter_gaussLattice_tsum ht_inv]
  let mod68Prod := mod68Prod17
  have hchi_per68 : ∀ (x y : ℤ) (rx ry : Fin 68),
      chi17Gauss ⟨68 * x + (rx.val : ℤ), 68 * y + (ry.val : ℤ)⟩ =
        chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩ := by
    intro x y rx ry
    unfold chi17Gauss gaussMod17Plus gaussMod17Minus
    have hx4 : ((68 * x + (rx.val : ℤ) : ℤ) : ZMod 4) = ((rx.val : ℤ) : ZMod 4) := by
      have h68 : (68 : ZMod 4) = 0 := by decide
      simp [h68]
    have hy4 : ((68 * y + (ry.val : ℤ) : ℤ) : ZMod 4) = ((ry.val : ℤ) : ZMod 4) := by
      have h68 : (68 : ZMod 4) = 0 := by decide
      simp [h68]
    have hx17 : ((68 * x + (rx.val : ℤ) : ℤ) : ZMod 17) = ((rx.val : ℤ) : ZMod 17) := by
      have h68 : (68 : ZMod 17) = 0 := by decide
      simp [h68]
    have hy17 : ((68 * y + (ry.val : ℤ) : ℤ) : ZMod 17) = ((ry.val : ℤ) : ZMod 17) := by
      have h68 : (68 : ZMod 17) = 0 := by decide
      simp [h68]
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hx4, hy4, hx17, hy17]
  let α : ℝ := 68 * Real.sqrt 2 * t
  have hα : 0 < α := by dsimp [α]; positivity
  have hA_rel : (68 : ℝ) ^ 2 * t / heckeScale17 = Real.pi * α := by
    rw [heckeScale17_eq]; dsimp [α]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2, Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum_t := summable_gaussThetaTerm17 ht
  let fMod68 : (Fin 68 × Fin 68) × (ℤ × ℤ) → ℂ := fun q => gaussThetaTerm17 t (mod68Prod q)
  have hsum_comp : Summable fMod68 :=
    hsum_t.comp_injective mod68Prod.injective
  have hsum_comp_r : ∀ r : Fin 68 × Fin 68, Summable (fun jk : ℤ × ℤ => fMod68 (r, jk)) :=
    fun r => (hsum_comp.comp_injective (fun (_ _ : ℤ × ℤ) h => (Prod.mk.inj h).2)).congr fun _ => rfl
  have htsum_split : (∑' p : ℤ × ℤ, gaussThetaTerm17 t p) =
      ∑ r : Fin 68 × Fin 68, ∑' jk : ℤ × ℤ, gaussThetaTerm17 t (mod68Prod (r, jk)) := by
    rw [← mod68Prod.tsum_eq,
      Summable.tsum_prod' (f := fMod68) hsum_comp hsum_comp_r,
      tsum_fintype]
  rw [htsum_split]
  let e0 : ℝ → ℤ → ℂ := fun ρ j =>
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2)
  let e1 : ℝ → ℤ → ℂ := fun ρ j =>
    ((j : ℂ) + (ρ : ℂ)) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2)
  have he0_sum : ∀ ρ : ℝ, Summable (fun j : ℤ => ‖e0 ρ j‖) := by
    intro ρ
    let Rρ : ℝ := |ρ| + 1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_int_abs_mul_exp_sq (c := Real.pi * α / 2) (by positivity)).mul_left
        (Real.exp (Real.pi * α * Rρ ^ 2)))
    dsimp [e0]
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2).re =
        -Real.pi * α * ((j : ℝ) + ρ) ^ 2 := by
      have : -(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2 =
          ((-Real.pi * α * ((j : ℝ) + ρ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hρ2 : ρ ^ 2 ≤ Rρ ^ 2 := by
      rw [← sq_abs ρ]; dsimp [Rρ]; exact pow_le_pow_left₀ (abs_nonneg ρ) (by linarith) 2
    have hsq : (1 / 2 : ℝ) * (j : ℝ) ^ 2 - Rρ ^ 2 ≤ ((j : ℝ) + ρ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (j : ℝ) + ρ), sq_nonneg (j : ℝ), sq_nonneg ρ]
    have hexp : Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2) ≤
        Real.exp (Real.pi * α * Rρ ^ 2) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_pos Real.pi_pos hα]
    have h1 := int_abs_add_one_ge_one j
    calc Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2)
        ≤ Real.exp (Real.pi * α * Rρ ^ 2) * (1 * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) := by
          simpa using hexp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (Real.exp_pos _).le
  have he1_sum : ∀ ρ : ℝ, Summable (fun j : ℤ => ‖e1 ρ j‖) := by
    intro ρ
    let Rρ : ℕ := Nat.ceil |ρ| + 1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_int_abs_mul_exp_sq (c := Real.pi * α / 2) (by positivity)).mul_left
        ((Rρ : ℝ) * Real.exp (Real.pi * α * (Rρ : ℝ) ^ 2)))
    dsimp [e1]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2).re =
        -Real.pi * α * ((j : ℝ) + ρ) ^ 2 := by
      have : -(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρ : ℂ)) ^ 2 =
          ((-Real.pi * α * ((j : ℝ) + ρ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hρ_le : |ρ| ≤ (Rρ : ℝ) := by dsimp [Rρ]; push_cast; linarith [Nat.le_ceil |ρ|]
    have hρ2 : ρ ^ 2 ≤ (Rρ : ℝ) ^ 2 := by
      rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg ρ) hρ_le 2
    have hsq : (1 / 2 : ℝ) * (j : ℝ) ^ 2 - (Rρ : ℝ) ^ 2 ≤ ((j : ℝ) + ρ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (j : ℝ) + ρ), sq_nonneg (j : ℝ), sq_nonneg ρ]
    have hexp : Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2) ≤
        Real.exp (Real.pi * α * (Rρ : ℝ) ^ 2) * Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_pos Real.pi_pos hα]
    have hR1 : (1 : ℝ) ≤ (Rρ : ℝ) := by dsimp [Rρ]; exact_mod_cast (by omega : 1 ≤ Nat.ceil |ρ| + 1)
    have hlin : ‖(j : ℂ) + (ρ : ℂ)‖ ≤ (Rρ : ℝ) * ((|j| + 1 : ℤ) : ℝ) := by
      have : (j : ℂ) + (ρ : ℂ) = (((j : ℝ) + ρ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (abs_add_le (j : ℝ) ρ) ?_
      push_cast
      nlinarith [abs_nonneg (j : ℝ)]
    calc ‖(j : ℂ) + (ρ : ℂ)‖ * Real.exp (-Real.pi * α * ((j : ℝ) + ρ) ^ 2)
        ≤ ((Rρ : ℝ) * ((|j| + 1 : ℤ) : ℝ)) *
            (Real.exp (Real.pi * α * (Rρ : ℝ) ^ 2) *
              Real.exp (-(Real.pi * α / 2) * (j : ℝ) ^ 2)) :=
          mul_le_mul hlin hexp (Real.exp_pos _).le
            (mul_nonneg (Nat.cast_nonneg Rρ) (int_abs_add_pos_nonneg j zero_le_one))
      _ = _ := by ring
  let d0 : ℤ → ℂ := fun u => Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ))
  let d1 : ℤ → ℂ := fun u => (u : ℂ) * Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ))
  let ph : ℝ → ℤ → ℂ := fun ρ u =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ))
  have hph_norm : ∀ (ρ : ℝ) (u : ℤ), ‖ph ρ u‖ = 1 := by
    intro ρ u; dsimp [ph]
    have : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ) =
        ((2 * Real.pi * (u : ℝ) * ρ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hd0_norm_sum : Summable (fun u : ℤ => ‖d0 u‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
      (summable_int_abs_mul_exp_sq (div_pos Real.pi_pos hα))
    dsimp [d0]; rw [Complex.norm_exp]
    have : (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ)).re = -(Real.pi / α) * (u : ℝ) ^ 2 := by
      have h : -(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) =
          ((-(Real.pi / α) * (u : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    rw [this]
    simpa using mul_le_mul_of_nonneg_right (int_abs_add_one_ge_one u) (Real.exp_pos _).le
  have hd1_norm_sum : Summable (fun u : ℤ => ‖d1 u‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
      (summable_int_abs_mul_exp_sq (div_pos Real.pi_pos hα))
    dsimp [d1]; rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
    have : (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ)).re = -(Real.pi / α) * (u : ℝ) ^ 2 := by
      have h : -(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) =
          ((-(Real.pi / α) * (u : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    rw [this]
    have hu_le : |(u : ℝ)| ≤ ((|u| + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
  have hsub_eval : ∀ r : Fin 68 × Fin 68,
      (∑' jk : ℤ × ℤ, gaussThetaTerm17 t (mod68Prod (r, jk))) =
      ∑' uv : ℤ × ℤ,
        gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩) *
          ((68 : ℂ) / ((α : ℂ) ^ 2)) * (-Complex.I * (uv.1 : ℂ) + (uv.2 : ℂ)) *
          (d0 uv.1 * d0 uv.2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((uv.1 : ℂ) * (r.1.val : ℂ) + (uv.2 : ℂ) * (r.2.val : ℂ)) / 68) := by
    rintro ⟨rx, ry⟩
    let ρx : ℝ := (rx.val : ℝ) / 68
    let ρy : ℝ := (ry.val : ℝ) / 68
    have hterm_jk : ∀ jk : ℤ × ℤ,
        gaussThetaTerm17 t (mod68Prod ((rx, ry), jk)) =
        (68 * gaussIntToC (chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩)) *
          (e1 ρx jk.1 * e0 ρy jk.2 + Complex.I * (e0 ρx jk.1 * e1 ρy jk.2)) := by
      rintro ⟨j, k⟩
      dsimp [gaussThetaTerm17, mod68Prod, mod68Prod17, mod68Equiv17]
      rw [hchi_per68 j k rx ry, gaussIntToC_mul]
      have hg : gaussIntToC ⟨68 * j + (rx.val : ℤ), 68 * k + (ry.val : ℤ)⟩ =
          68 * (((j : ℂ) + (ρx : ℂ)) + Complex.I * ((k : ℂ) + (ρy : ℂ))) := by
        dsimp [gaussIntToC, ρx, ρy]; push_cast; ring
      have hexp_jk : (Real.exp (-((((68 * j + (rx.val : ℤ)) ^ 2 +
          (68 * k + (ry.val : ℤ)) ^ 2 : ℤ) : ℝ)) * t / heckeScale17) : ℂ) =
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((j : ℂ) + (ρx : ℂ)) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((k : ℂ) + (ρy : ℂ)) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have h1 : -((((68 * j + (rx.val : ℤ)) ^ 2 + (68 * k + (ry.val : ℤ)) ^ 2 : ℤ) : ℝ)) * t /
            heckeScale17 =
            -((68 : ℝ) ^ 2 * t / heckeScale17) * (((j : ℝ) + ρx) ^ 2 + ((k : ℝ) + ρy) ^ 2) := by
          dsimp [ρx, ρy]; push_cast; ring
        rw [h1, hA_rel]; push_cast; ring
      rw [hg, hexp_jk]
      dsimp [e0, e1]; ring
    simp_rw [hterm_jk]
    rw [tsum_mul_left]
    have hs_10 : Summable (fun jk : ℤ × ℤ => e1 ρx jk.1 * e0 ρy jk.2) :=
      ((he1_sum ρx).mul_of_nonneg (he0_sum ρy) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).of_norm_bounded (fun _ => le_of_eq (norm_mul _ _))
    have hs_01 : Summable (fun jk : ℤ × ℤ => Complex.I * (e0 ρx jk.1 * e1 ρy jk.2)) :=
      (((he0_sum ρx).mul_of_nonneg (he1_sum ρy) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).of_norm_bounded (fun _ => le_of_eq (norm_mul _ _))).mul_left _
    rw [hs_10.tsum_add hs_01, tsum_mul_left]
    have hprod1 : (∑' jk : ℤ × ℤ, e1 ρx jk.1 * e0 ρy jk.2) =
        (∑' j : ℤ, e1 ρx j) * (∑' k : ℤ, e0 ρy k) :=
      (tsum_mul_tsum_of_summable_norm (he1_sum ρx) (he0_sum ρy)).symm
    have hprod2 : (∑' jk : ℤ × ℤ, e0 ρx jk.1 * e1 ρy jk.2) =
        (∑' j : ℤ, e0 ρx j) * (∑' k : ℤ, e1 ρy k) :=
      (tsum_mul_tsum_of_summable_norm (he0_sum ρx) (he1_sum ρy)).symm
    rw [hprod1, hprod2]
    dsimp only [e0, e1]
    rw [theta1_shift_poisson hα ρx, theta0_shift_poisson hα ρy,
      theta0_shift_poisson hα ρx, theta1_shift_poisson hα ρy]
    have hd0_ph : ∀ ρ : ℝ,
        (∑' u : ℤ, Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ))) =
        ∑' u : ℤ, d0 u * ph ρ u := by
      intro ρ; congr 1; ext u; dsimp [d0, ph]; rw [← Complex.exp_add]
    have hd1_ph : ∀ ρ : ℝ,
        (∑' u : ℤ, (u : ℂ) * Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ρ : ℂ))) =
        ∑' u : ℤ, d1 u * ph ρ u := by
      intro ρ; congr 1; ext u; dsimp [d1, ph]; rw [Complex.exp_add]; ring
    rw [hd1_ph ρx, hd0_ph ρy, hd0_ph ρx, hd1_ph ρy]
    have hsd0 : ∀ ρ : ℝ, Summable (fun u : ℤ => ‖d0 u * ph ρ u‖) := fun ρ =>
      hd0_norm_sum.congr fun u => by rw [norm_mul, hph_norm, mul_one]
    have hsd1 : ∀ ρ : ℝ, Summable (fun u : ℤ => ‖d1 u * ph ρ u‖) := fun ρ =>
      hd1_norm_sum.congr fun u => by dsimp only [d1]; rw [norm_mul, norm_mul, norm_mul, hph_norm, mul_one]
    have hmul_dual1 : (∑' u : ℤ, d1 u * ph ρx u) * (∑' v : ℤ, d0 v * ph ρy v) =
        ∑' uv : ℤ × ℤ, (d1 uv.1 * ph ρx uv.1) * (d0 uv.2 * ph ρy uv.2) :=
      tsum_mul_tsum_of_summable_norm (hsd1 ρx) (hsd0 ρy)
    have hmul_dual2 : (∑' u : ℤ, d0 u * ph ρx u) * (∑' v : ℤ, d1 v * ph ρy v) =
        ∑' uv : ℤ × ℤ, (d0 uv.1 * ph ρx uv.1) * (d1 uv.2 * ph ρy uv.2) :=
      tsum_mul_tsum_of_summable_norm (hsd0 ρx) (hsd1 ρy)
    have hsqα : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hα.le
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hsq_ne : (Real.sqrt α : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
    have hcoef1 : (-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) * (1 / (Real.sqrt α : ℂ)) =
        -Complex.I / ((α : ℂ) ^ 2) := by
      field_simp [hα_ne, hsq_ne]; rw [sq, hsqα]
    have hcoef2 : (1 / (Real.sqrt α : ℂ)) * (-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) =
        -Complex.I / ((α : ℂ) ^ 2) := by
      field_simp [hα_ne, hsq_ne]; rw [sq, hsqα]
    have hpull1 : ((-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) * ∑' u : ℤ, d1 u * ph ρx u) *
        ((1 / (Real.sqrt α : ℂ)) * ∑' v : ℤ, d0 v * ph ρy v) =
        (-Complex.I / ((α : ℂ) ^ 2)) *
          ∑' uv : ℤ × ℤ, (d1 uv.1 * ph ρx uv.1) * (d0 uv.2 * ph ρy uv.2) := by
      calc _ = ((-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) * (1 / (Real.sqrt α : ℂ))) *
                ((∑' u : ℤ, d1 u * ph ρx u) * (∑' v : ℤ, d0 v * ph ρy v)) := by ring
        _ = _ := by rw [hcoef1, hmul_dual1]
    have hpull2 : ((1 / (Real.sqrt α : ℂ)) * ∑' u : ℤ, d0 u * ph ρx u) *
        ((-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ))) * ∑' v : ℤ, d1 v * ph ρy v) =
        (-Complex.I / ((α : ℂ) ^ 2)) *
          ∑' uv : ℤ × ℤ, (d0 uv.1 * ph ρx uv.1) * (d1 uv.2 * ph ρy uv.2) := by
      calc _ = ((1 / (Real.sqrt α : ℂ)) * (-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ)))) *
                ((∑' u : ℤ, d0 u * ph ρx u) * (∑' v : ℤ, d1 v * ph ρy v)) := by ring
        _ = _ := by rw [hcoef2, hmul_dual2]
    rw [hpull1, hpull2]
    have hs_d1 : Summable (fun uv : ℤ × ℤ => (d1 uv.1 * ph ρx uv.1) * (d0 uv.2 * ph ρy uv.2)) :=
      (((hsd1 ρx).mul_of_nonneg (hsd0 ρy) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm).of_norm
    have hs_d2 : Summable (fun uv : ℤ × ℤ => (d0 uv.1 * ph ρx uv.1) * (d1 uv.2 * ph ρy uv.2)) :=
      (((hsd0 ρx).mul_of_nonneg (hsd1 ρy) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm).of_norm
    rw [← mul_assoc Complex.I (-Complex.I / ((α : ℂ) ^ 2)),
      ← tsum_mul_left, ← tsum_mul_left,
      ← (hs_d1.mul_left _).tsum_add (hs_d2.mul_left _), ← tsum_mul_left]
    congr 1; ext ⟨u, v⟩
    have hph_mul : ph ρx u * ph ρy v =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((u : ℂ) * (rx.val : ℂ) + (v : ℂ) * (ry.val : ℂ)) / 68) := by
      dsimp [ph, ρx, ρy]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : (68 * gaussIntToC (chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩)) *
        ((-Complex.I / (α : ℂ) ^ 2) * ((d1 u * ph ρx u) * (d0 v * ph ρy v)) +
          (Complex.I * (-Complex.I / (α : ℂ) ^ 2)) * ((d0 u * ph ρx u) * (d1 v * ph ρy v))) =
        gaussIntToC (chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩) *
          ((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * d1 u * d0 v + Complex.I * (-Complex.I) * d0 u * d1 v) *
          (ph ρx u * ph ρy v) := by ring
    rw [h1, hph_mul]
    dsimp [d1, d0]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2]; ring
  simp_rw [hsub_eval]
  have hsum_dual_r : ∀ r : Fin 68 × Fin 68,
      Summable (fun uv : ℤ × ℤ =>
        gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩) *
          ((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (uv.1 : ℂ) + (uv.2 : ℂ)) *
          (d0 uv.1 * d0 uv.2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((uv.1 : ℂ) * (r.1.val : ℂ) + (uv.2 : ℂ) * (r.2.val : ℂ)) / 68)) := by
    intro r
    let C0 : ℝ := 68 / α ^ 2
    have hmaj : Summable (fun uv : ℤ × ℤ => C0 * (‖d1 uv.1‖ * ‖d0 uv.2‖ + ‖d0 uv.1‖ * ‖d1 uv.2‖)) :=
      (((hd1_norm_sum.mul_of_nonneg hd0_norm_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).add
        (hd0_norm_sum.mul_of_nonneg hd1_norm_sum (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)))).mul_left C0
    refine Summable.of_norm_bounded hmaj fun ⟨u, v⟩ => ?_
    have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((u : ℂ) * (r.1.val : ℂ) + (v : ℂ) * (r.2.val : ℂ)) / 68)‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I *
          ((u : ℂ) * (r.1.val : ℂ) + (v : ℂ) * (r.2.val : ℂ)) / 68 =
          ((2 * Real.pi * ((u : ℝ) * (r.1.val : ℝ) + (v : ℝ) * (r.2.val : ℝ)) / 68 : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hchi1 := chi17Gauss_norm_le_one ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩
    have hc0_eq : ‖(68 : ℂ) / (α : ℂ) ^ 2‖ = C0 := by
      dsimp [C0]; rw [norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hα.le]
    rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, norm_mul, hc0_eq]
    have huv : ‖-Complex.I * (u : ℂ) + (v : ℂ)‖ * (‖d0 u‖ * ‖d0 v‖) ≤
        ‖d1 u‖ * ‖d0 v‖ + ‖d0 u‖ * ‖d1 v‖ := by
      have htri : ‖-Complex.I * (u : ℂ) + (v : ℂ)‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hd1u : ‖d1 u‖ = ‖(u : ℂ)‖ * ‖d0 u‖ := by dsimp [d1, d0]; exact norm_mul _ _
      have hd1v : ‖d1 v‖ = ‖(v : ℂ)‖ * ‖d0 v‖ := by dsimp [d1, d0]; exact norm_mul _ _
      rw [hd1u, hd1v]
      have hm := mul_le_mul_of_nonneg_right htri (mul_nonneg (norm_nonneg (d0 u)) (norm_nonneg (d0 v)))
      linarith
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
    have hprod_nn : 0 ≤ ‖-Complex.I * (u : ℂ) + (v : ℂ)‖ * (‖d0 u‖ * ‖d0 v‖) := by positivity
    calc ‖gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩)‖ * C0 *
          ‖-Complex.I * (u : ℂ) + (v : ℂ)‖ * (‖d0 u‖ * ‖d0 v‖)
        = ‖gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩)‖ *
            (C0 * (‖-Complex.I * (u : ℂ) + (v : ℂ)‖ * (‖d0 u‖ * ‖d0 v‖))) := by ring
      _ ≤ 1 * (C0 * (‖-Complex.I * (u : ℂ) + (v : ℂ)‖ * (‖d0 u‖ * ‖d0 v‖))) :=
          mul_le_mul_of_nonneg_right hchi1 (mul_nonneg hC0_nn hprod_nn)
      _ ≤ C0 * (‖d1 u‖ * ‖d0 v‖ + ‖d0 u‖ * ‖d1 v‖) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left huv hC0_nn
  rw [← Summable.tsum_finsetSum (fun r _ => hsum_dual_r r)]
  let evenTerm : ℤ × ℤ → ℂ := fun uv =>
    if (uv.1 + uv.2) % 2 = 0 then
      ((1 / (t : ℂ) ^ 2) : ℂ) * gaussThetaTerm17 (1 / t) ((uv.1 + uv.2) / 2, (uv.2 - uv.1) / 2)
    else 0
  have hcollapse_uv : ∀ uv : ℤ × ℤ,
      (∑ r : Fin 68 × Fin 68,
        gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩) *
          ((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (uv.1 : ℂ) + (uv.2 : ℂ)) *
          (d0 uv.1 * d0 uv.2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((uv.1 : ℂ) * (r.1.val : ℂ) + (uv.2 : ℂ) * (r.2.val : ℂ)) / 68)) =
      evenTerm uv := by
    rintro ⟨u, v⟩
    dsimp only [evenTerm]
    have hpull :
        (∑ r : Fin 68 × Fin 68,
          gaussIntToC (chi17Gauss ⟨(r.1.val : ℤ), (r.2.val : ℤ)⟩) *
            ((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (u : ℂ) + (v : ℂ)) *
            (d0 u * d0 v) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((u : ℂ) * (r.1.val : ℂ) + (v : ℂ) * (r.2.val : ℂ)) / 68)) =
        (((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (u : ℂ) + (v : ℂ)) * (d0 u * d0 v)) *
          (∑ rx : Fin 68, ∑ ry : Fin 68,
            gaussIntToC (chi17Gauss ⟨(rx.val : ℤ), (ry.val : ℤ)⟩) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((u : ℂ) * (rx.val : ℂ) + (v : ℂ) * (ry.val : ℂ)) / 68)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      congr 1; ext rx; rw [Finset.mul_sum]; congr 1; ext ry; ring
    rw [hpull, chi17Gauss_dft68_pos u v]
    by_cases hpar : (u + v) % 2 = 0
    · rw [if_pos hpar, if_pos hpar]
      let a : ℤ := (u + v) / 2
      let b : ℤ := (v - u) / 2
      have hu : u = a - b := by dsimp [a, b]; omega
      have hv : v = a + b := by dsimp [a, b]; omega
      dsimp [gaussThetaTerm17]
      change (((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (u : ℂ) + (v : ℂ)) * (d0 u * d0 v)) *
          ((68 + 68 * Complex.I) * gaussIntToC (chi17Gauss ⟨a, b⟩)) =
        (1 / (t : ℂ) ^ 2) * (gaussIntToC (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩) *
          (Real.exp (-(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17) : ℂ))
      rw [gaussIntToC_mul]
      have hd0_prod : d0 u * d0 v =
          (Real.exp (-(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17) : ℂ) := by
        dsimp only [d0]
        rw [← Complex.exp_add, Complex.ofReal_exp]
        apply congr_arg Complex.exp
        have hsq_uv : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
          rw [hu, hv]; push_cast; ring
        have hexp_real : -(Real.pi : ℝ) * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / α =
            -(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17 := by
          rw [hsq_uv, heckeScale17_eq]; dsimp only [α]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have ht0 : t ≠ 0 := ht.ne'
          have hcast_ab : (((a ^ 2 + b ^ 2 : ℤ) : ℝ)) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by push_cast; rfl
          rw [hcast_ab]
          field_simp [hs2, ht0, Real.pi_ne_zero]; ring
        have hc_lhs : -(Real.pi : ℂ) * (u : ℂ) ^ 2 / (α : ℂ) +
            -(Real.pi : ℂ) * (v : ℂ) ^ 2 / (α : ℂ) =
            ((-(Real.pi : ℝ) * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / α : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc_lhs, hexp_real]
      rw [hd0_prod]
      have hα2 : (α : ℂ) ^ 2 = (9248 : ℂ) * (t : ℂ) ^ 2 := by
        dsimp [α]
        have hs2_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        push_cast
        calc ((68 : ℂ) * ↑(Real.sqrt 2) * ↑t) ^ 2
            = (68 : ℂ) ^ 2 * (↑(Real.sqrt 2) : ℂ) ^ 2 * (t : ℂ) ^ 2 := by ring
          _ = (9248 : ℂ) * (t : ℂ) ^ 2 := by rw [hs2_c]; norm_num
      have hlin_ab : (-Complex.I * (u : ℂ) + (v : ℂ)) * (68 + 68 * Complex.I) =
          136 * gaussIntToC ⟨a, b⟩ := by
        dsimp [gaussIntToC]; rw [hu, hv]
        apply Complex.ext <;> simp <;> ring
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      calc ((68 : ℂ) / (α : ℂ) ^ 2) * (-Complex.I * (u : ℂ) + (v : ℂ)) *
            ((Real.exp (-(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17) : ℂ)) *
            ((68 + 68 * Complex.I) * gaussIntToC (chi17Gauss ⟨a, b⟩))
          = (((68 : ℂ) / (α : ℂ) ^ 2) * ((-Complex.I * (u : ℂ) + (v : ℂ)) * (68 + 68 * Complex.I))) *
              (gaussIntToC (chi17Gauss ⟨a, b⟩) *
                (Real.exp (-(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17) : ℂ)) := by ring
        _ = (1 / (t : ℂ) ^ 2) *
              ((gaussIntToC (chi17Gauss ⟨a, b⟩) * gaussIntToC ⟨a, b⟩) *
                (Real.exp (-(((a ^ 2 + b ^ 2 : ℤ) : ℝ)) * (1 / t) / heckeScale17) : ℂ)) := by
              rw [hlin_ab, hα2]; field_simp [ht_ne]; ring
    · rw [if_neg hpar, if_neg hpar, mul_zero]
  simp_rw [hcollapse_uv]
  -- Explicit `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ` parity equivalence!
  let fPar : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℂ := fun s => evenTerm (parSumEquiv17 s)
  have hsum_inl : Summable (fPar ∘ Sum.inl) := by
    refine ((summable_gaussThetaTerm17 ht_inv).mul_left (1 / (t : ℂ) ^ 2)).congr fun ⟨x, y⟩ => ?_
    dsimp [fPar, evenTerm, parSumEquiv17]
    rw [if_pos (by omega)]
    have hx : (x - y + (x + y)) / 2 = x := by omega
    have hy : (x + y - (x - y)) / 2 = y := by omega
    rw [hx, hy]
  have hsum_inr : Summable (fPar ∘ Sum.inr) := by
    refine summable_zero.congr fun ⟨x, y⟩ => ?_
    dsimp [fPar, evenTerm, parSumEquiv17]
    rw [if_neg (by omega)]
  have heven_eval : (∑' uv : ℤ × ℤ, evenTerm uv) =
      (1 / (t : ℂ) ^ 2) * ∑' xy : ℤ × ℤ, gaussThetaTerm17 (1 / t) xy := by
    rw [← parSumEquiv17.tsum_eq evenTerm]
    change (∑' s : (ℤ × ℤ) ⊕ (ℤ × ℤ), fPar s) = _
    rw [Summable.tsum_sum (f := fPar) hsum_inl hsum_inr]
    have htrue0 : (∑' xy : ℤ × ℤ, fPar (Sum.inr xy)) = 0 := by
      have : (fun xy : ℤ × ℤ => fPar (Sum.inr xy)) = fun _ => 0 := by
        ext ⟨x, y⟩; dsimp [fPar, evenTerm, parSumEquiv17]; rw [if_neg (by omega)]
      rw [this, tsum_zero]
    have hfalse : (fun xy : ℤ × ℤ => fPar (Sum.inl xy)) =
        fun xy : ℤ × ℤ => (1 / (t : ℂ) ^ 2) * gaussThetaTerm17 (1 / t) xy := by
      ext ⟨x, y⟩; dsimp [fPar, evenTerm, parSumEquiv17]
      rw [if_pos (by omega)]
      have hx : (x - y + (x + y)) / 2 = x := by omega
      have hy : (x + y - (x - y)) / 2 = y := by omega
      rw [hx, hy]
    rw [htrue0, add_zero, hfalse, tsum_mul_left]
  rw [heven_eval]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht_ne]

/-!
### Compact-Interval Mellin Substitution & Tannery Plaquette Limit for `foldedCentralL17`
-/

/-- The `(2 + 2i)`-plaquette `4 × 4` rational kernel `∑_{rx, ry ∈ Fin 4} χ₁(rx, ry) / (w + rx - i ry)`. -/
def plaquetteBlock4 (w : ℂ) : ℂ :=
  ∑ rx : Fin 4, ∑ ry : Fin 4,
    gaussIntToC (eps2p2iInvMod4 ((rx.val : ZMod 4), (ry.val : ZMod 4))) /
      (w + ((rx.val : ℂ) - (ry.val : ℂ) * Complex.I))

/-- **The Doubly-Periodic Elliptic Plaquette Lattice Series `H(w)` on `ℂ / (2 + 2i) ℤ[i]`**:
`H(w) = ∑_{(m, n) ∈ ℤ²} plaquetteBlock4 (w + 4 (m - i n))`. -/
def plaquetteEllipticH (w : ℂ) : ℂ :=
  ∑' mn : ℤ × ℤ, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))

/-- Pure mod-`17` quartic character `(b_x + 4 b_y / 17)₄⁻¹ · (b_x + 13 b_y / 17)₄⁻¹` on `Fin 17 × Fin 17`. -/
def q17Mod17 (b : Fin 17 × Fin 17) : GaussianInt :=
  qsym17PlusInv ((b.1.val : ZMod 17) + 4 * (b.2.val : ZMod 17)) *
    qsym17MinusInv ((b.1.val : ZMod 17) + 13 * (b.2.val : ZMod 17))

/-- Damped exponential-rational kernel `F_η(x, y) = e^{-η (x² + y²)} / (x - i y)` (`η ≥ 0`). -/
private def dampedInvConj (η x y : ℝ) : ℂ :=
  (Real.exp (-η * (x ^ 2 + y ^ 2)) : ℂ) / ((x : ℂ) - (y : ℂ) * Complex.I)

/-- **Uniform `η`-Independent `O(|z|⁻³)` Mixed-Difference Bound for `dampedInvConj`**:
For every `η ≥ 0`, every `(x₀, y₀) ∈ ℝ²`, and shift `L > 0` such that `R ≤ √(x² + y²)` for all
`(x, y) ∈ [x₀, x₀ + L] × [y₀, y₀ + L]` (`R > 0`),
`‖dampedInvConj η x₀ y₀ - dampedInvConj η (x₀ + L) y₀ - dampedInvConj η x₀ (y₀ + L) + dampedInvConj η (x₀ + L) (y₀ + L)‖ ≤ 8 * L² / R³`. -/
private lemma dampedInvConj_plaquette_norm_le {η x₀ y₀ L R : ℝ}
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hR : 0 < R)
    (hbox : ∀ x ∈ Icc x₀ (x₀ + L), ∀ y ∈ Icc y₀ (y₀ + L), R ^ 2 ≤ x ^ 2 + y ^ 2) :
    ‖dampedInvConj η x₀ y₀ - dampedInvConj η (x₀ + L) y₀ -
        dampedInvConj η x₀ (y₀ + L) + dampedInvConj η (x₀ + L) (y₀ + L)‖ ≤
      8 * L ^ 2 / R ^ 3 := by
  -- Helper derivatives in `x` then `y`:
  let fx : ℝ → ℝ → ℂ := fun x y =>
    let z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    (-(1 / z ^ 2) - (2 * (η : ℂ) * (x : ℂ)) / z) * (Real.exp (-η * (x ^ 2 + y ^ 2)) : ℂ)
  let fxy : ℝ → ℝ → ℂ := fun x y =>
    let z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    ((-2 * Complex.I) / z ^ 3 +
      (2 * (η : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ))) / z ^ 2 +
      (4 * (η : ℂ) ^ 2 * (x : ℂ) * (y : ℂ)) / z) *
      (Real.exp (-η * (x ^ 2 + y ^ 2)) : ℂ)
  have hz_norm_ge : ∀ x ∈ Icc x₀ (x₀ + L), ∀ y ∈ Icc y₀ (y₀ + L),
      R ≤ ‖(x : ℂ) - (y : ℂ) * Complex.I‖ ∧ (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
    intro x hx y hy
    have hr2 := hbox x hx y hy
    have hnorm_sq : ‖(x : ℂ) - (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      have hz : (x : ℂ) - (y : ℂ) * Complex.I = ⟨x, -y⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
    have hn_ge : R ≤ ‖(x : ℂ) - (y : ℂ) * Complex.I‖ := by
      nlinarith [norm_nonneg ((x : ℂ) - (y : ℂ) * Complex.I)]
    refine ⟨hn_ge, fun h0 => ?_⟩
    rw [h0, norm_zero] at hn_ge; linarith
  have hderiv_x : ∀ y ∈ Icc y₀ (y₀ + L), ∀ x ∈ Icc x₀ (x₀ + L),
      HasDerivAt (fun u : ℝ => dampedInvConj η u y) (fx x y) x := by
    intro y hy x hx
    have hzne := (hz_norm_ge x hx y hy).2
    dsimp [dampedInvConj, fx]
    have hexp_d : HasDerivAt (fun u : ℝ => (Real.exp (-η * (u ^ 2 + y ^ 2)) : ℂ))
        (((-2 * η * x) * Real.exp (-η * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) x := by
      have hr : HasDerivAt (fun u : ℝ => Real.exp (-η * (u ^ 2 + y ^ 2)))
          ((-2 * η * x) * Real.exp (-η * (x ^ 2 + y ^ 2))) x := by
        convert (((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (-η)).exp using 1
        ring
      exact hr.ofReal_comp
    have hz_d : HasDerivAt (fun u : ℝ => (u : ℂ) - (y : ℂ) * Complex.I) (1 : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((y : ℂ) * Complex.I)
    convert hexp_d.div hz_d hzne using 1
    push_cast; field_simp [hzne]; ring
  have hderiv_y : ∀ x ∈ Icc x₀ (x₀ + L), ∀ y ∈ Icc y₀ (y₀ + L),
      HasDerivAt (fun v : ℝ => fx x v) (fxy x y) y := by
    intro x hx y hy
    have hzne := (hz_norm_ge x hx y hy).2
    dsimp [fx, fxy]
    have hz_d : HasDerivAt (fun v : ℝ => (x : ℂ) - (v : ℂ) * Complex.I) (-Complex.I) y := by
      have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
      simpa using (hasDerivAt_const y (x : ℂ)).sub h1
    have hrat_d : HasDerivAt
        (fun v : ℝ => -(1 / ((x : ℂ) - (v : ℂ) * Complex.I) ^ 2) -
          (2 * (η : ℂ) * (x : ℂ)) / ((x : ℂ) - (v : ℂ) * Complex.I))
        ((-2 * Complex.I) / ((x : ℂ) - (y : ℂ) * Complex.I) ^ 3 -
          (2 * Complex.I * (η : ℂ) * (x : ℂ)) / ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2) y := by
      have hd1 : HasDerivAt (fun v : ℝ => 1 / ((x : ℂ) - (v : ℂ) * Complex.I) ^ 2)
          ((2 * Complex.I) / ((x : ℂ) - (y : ℂ) * Complex.I) ^ 3) y := by
        convert (hasDerivAt_const y (1 : ℂ)).div (hz_d.pow 2) (pow_ne_zero 2 hzne) using 1
        dsimp
        set z0 : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
        field_simp [hzne]; ring
      have hd2 : HasDerivAt
          (fun v : ℝ => (2 * (η : ℂ) * (x : ℂ)) / ((x : ℂ) - (v : ℂ) * Complex.I))
          ((2 * Complex.I * (η : ℂ) * (x : ℂ)) / ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2) y := by
        convert (hasDerivAt_const y (2 * (η : ℂ) * (x : ℂ))).div hz_d hzne using 1
        set z0 : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
        field_simp [hzne]; ring
      convert hd1.neg.sub hd2 using 1; ring
    have hexp_d : HasDerivAt (fun v : ℝ => (Real.exp (-η * (x ^ 2 + v ^ 2)) : ℂ))
        (((-2 * η * y) * Real.exp (-η * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) y := by
      have hr : HasDerivAt (fun v : ℝ => Real.exp (-η * (x ^ 2 + v ^ 2)))
          ((-2 * η * y) * Real.exp (-η * (x ^ 2 + y ^ 2))) y := by
        convert (((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (-η)).exp using 1
        ring
      exact hr.ofReal_comp
    convert hrat_d.mul hexp_d using 1
    push_cast
    set z0 : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    have hx_z0 : (x : ℂ) = z0 + (y : ℂ) * Complex.I := by dsimp [z0]; ring
    field_simp [hzne]
    rw [hx_z0]
    apply Complex.ext <;> simp [pow_succ] <;> ring
  -- Pointwise bound `‖fxy x y‖ ≤ 8 / R ^ 3` on the rectangle!
  have hfxy_bound : ∀ x ∈ Icc x₀ (x₀ + L), ∀ y ∈ Icc y₀ (y₀ + L),
      ‖fxy x y‖ ≤ 8 / R ^ 3 := by
    intro x hx y hy
    let z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    have hzn_ge : R ≤ ‖z‖ := (hz_norm_ge x hx y hy).1
    have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le hR hzn_ge
    have hzn_sq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
      have hz : z = ⟨x, -y⟩ := by apply Complex.ext <;> simp [z]
      rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
    let s : ℝ := η * ‖z‖ ^ 2
    have hs_nn : 0 ≤ s := by dsimp [s]; positivity
    have hexp_s : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
      have h3 := Real.sum_le_exp_of_nonneg hs_nn 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h3
      norm_num at h3; linarith
    have hs_e1 : s * Real.exp (-s) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos s)]
      linarith [sq_nonneg s]
    have hs_e2 : s ^ 2 * Real.exp (-s) ≤ 2 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos s)]
      linarith
    have he_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [fxy]
    change ‖((-2 * Complex.I) / z ^ 3 + (2 * (η : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ))) / z ^ 2 +
        (4 * (η : ℂ) ^ 2 * (x : ℂ) * (y : ℂ)) / z) * (Real.exp (-η * (x ^ 2 + y ^ 2)) : ℂ)‖ ≤ _
    rw [← hzn_sq, show -η * ‖z‖ ^ 2 = -s by dsimp [s]; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri : ‖(-2 * Complex.I) / z ^ 3 +
        (2 * (η : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ))) / z ^ 2 +
        (4 * (η : ℂ) ^ 2 * (x : ℂ) * (y : ℂ)) / z‖ ≤
        2 / ‖z‖ ^ 3 + (2 * η * ‖z‖) / ‖z‖ ^ 2 + (2 * η ^ 2 * ‖z‖ ^ 2) / ‖z‖ := by
      refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
      · rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow]
      · rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hη, norm_pow]
        have hyx : ‖(y : ℂ) - Complex.I * (x : ℂ)‖ = ‖z‖ := by
          have h1 : (y : ℂ) - Complex.I * (x : ℂ) = ⟨y, -x⟩ := by apply Complex.ext <;> simp
          have hsq1 : ‖(y : ℂ) - Complex.I * (x : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
            rw [h1, Complex.sq_norm, Complex.normSq_mk]; ring
          have hsq_eq : ‖(y : ℂ) - Complex.I * (x : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := hsq1.trans hzn_sq.symm
          nlinarith [norm_nonneg ((y : ℂ) - Complex.I * (x : ℂ)), norm_nonneg z]
        rw [hyx]
      · rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hη, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        apply div_le_div_of_nonneg_right _ hzn_pos.le
        have h2xy : 2 * (|x| * |y|) ≤ ‖z‖ ^ 2 := by
          rw [hzn_sq]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
        nlinarith [sq_nonneg η]
    have hsum8 : (2 / ‖z‖ ^ 3 + (2 * η * ‖z‖) / ‖z‖ ^ 2 + (2 * η ^ 2 * ‖z‖ ^ 2) / ‖z‖) *
        Real.exp (-s) ≤ 8 / ‖z‖ ^ 3 := by
      have halg : (2 / ‖z‖ ^ 3 + (2 * η * ‖z‖) / ‖z‖ ^ 2 + (2 * η ^ 2 * ‖z‖ ^ 2) / ‖z‖) *
          Real.exp (-s) =
          (2 * Real.exp (-s) + 2 * (s * Real.exp (-s)) + 2 * (s ^ 2 * Real.exp (-s))) / ‖z‖ ^ 3 := by
        dsimp [s]; field_simp [hzn_pos.ne']
      rw [halg]
      apply div_le_div_of_nonneg_right _ (pow_pos hzn_pos 3).le
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le)
      (le_trans hsum8 ?_)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hR 3) (pow_le_pow_left₀ hR.le hzn_ge 3)
  -- Apply 1D Lipschitz / MVT twice: first to `g(x) := dampedInvConj η x (y₀ + L) - dampedInvConj η x y₀` on `[x₀, x₀ + L]`,
  -- whose derivative is `fx x (y₀ + L) - fx x y₀`, which is bounded by `(8 / R³) * L` via MVT in `y` on `[y₀, y₀ + L]`!
  have hy0_mem : y₀ ∈ Icc y₀ (y₀ + L) := ⟨le_rfl, by linarith⟩
  have hyL_mem : y₀ + L ∈ Icc y₀ (y₀ + L) := ⟨by linarith, le_rfl⟩
  have hfx_diff_bound : ∀ x ∈ Icc x₀ (x₀ + L),
      ‖fx x (y₀ + L) - fx x y₀‖ ≤ (8 / R ^ 3) * L := by
    intro x hx
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => fx x v) (f' := fun v => fxy x v) (s := Icc y₀ (y₀ + L))
      (fun v hv => (hderiv_y x hx v hv).hasDerivWithinAt)
      (fun v hv => hfxy_bound x hx v hv)
      (convex_Icc y₀ (y₀ + L)) hy0_mem hyL_mem
    simpa [Real.norm_eq_abs, abs_of_nonneg hL] using hmv
  let gx : ℝ → ℂ := fun u => dampedInvConj η u (y₀ + L) - dampedInvConj η u y₀
  have hgx_deriv : ∀ x ∈ Icc x₀ (x₀ + L),
      HasDerivWithinAt gx (fx x (y₀ + L) - fx x y₀) (Icc x₀ (x₀ + L)) x := by
    intro x hx
    exact ((hderiv_x (y₀ + L) hyL_mem x hx).sub (hderiv_x y₀ hy0_mem x hx)).hasDerivWithinAt
  have hmv_x := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gx) (f' := fun x => fx x (y₀ + L) - fx x y₀) (s := Icc x₀ (x₀ + L))
    hgx_deriv hfx_diff_bound (convex_Icc x₀ (x₀ + L))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hrew_gx : gx (x₀ + L) - gx x₀ =
      dampedInvConj η x₀ y₀ - dampedInvConj η (x₀ + L) y₀ -
        dampedInvConj η x₀ (y₀ + L) + dampedInvConj η (x₀ + L) (y₀ + L) := by
    dsimp [gx]; ring
  rw [← hrew_gx]
  refine le_trans hmv_x ?_
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hL]
  apply le_of_eq; ring

private lemma summable_int_prod_inv_cube :
    Summable (fun mn : ℤ × ℤ => (1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3)) := by
  have h1d : Summable (fun m : ℤ => (1 : ℝ) / (((|m| : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)))
      rw [one_div]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      apply inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _)
      apply Real.rpow_le_rpow hn1_pos.le _ (by norm_num)
      linarith
    refine ⟨hnat.congr fun n => ?_, hnat.congr fun n => ?_⟩
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hprod := h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun mn => by
    have h1 : (0 : ℝ) ≤ ((|mn.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.1
    have h2 : (0 : ℝ) ≤ ((|mn.2| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.2
    have : 0 < (|mn.1| + |mn.2| + 1 : ℝ) := by linarith
    positivity) (fun ⟨m, n⟩ => ?_) hprod
  -- `(|m| + 1/2)^(3/2) * (|n| + 1/2)^(3/2) ≤ ((|m| + |n| + 1)) ^ 3`? Wait: we want the REVERSE inequality:
  -- `1 / (|m| + |n| + 1)^3 ≤ (1 / (|m| + 1/2)^(3/2)) * (1 / (|n| + 1/2)^(3/2))`
  -- i.e. `(|m| + 1/2)^(3/2) * (|n| + 1/2)^(3/2) ≤ (|m| + |n| + 1)^3`, which is AM-GM `a * b ≤ (a + b)^2`!
  let a : ℝ := (|(m : ℝ)| + 1 / 2)
  let b : ℝ := (|(n : ℝ)| + 1 / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab_eq : (|m| + |n| + 1 : ℝ) = a + b := by
    dsimp [a, b]; rw [Int.cast_abs, Int.cast_abs]; ring
  rw [hab_eq, one_div_mul_one_div]
  apply one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _))
  rw [← Real.mul_rpow ha.le hb.le]
  have ham : a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  calc (a * b) ^ (3 / 2 : ℝ)
      ≤ ((a + b) ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ham (by norm_num)
    _ = (a + b) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (a + b) ^ (3 : ℕ) := Real.rpow_natCast (a + b) 3

/-- **`O(|mn|⁻³)` Absolute Summability of `plaquetteEllipticH w` for Every `w ∈ ℂ`**: -/
theorem summable_plaquetteEllipticH (w : ℂ) :
    Summable (fun mn : ℤ × ℤ =>
      plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
  -- Use `plaquette_sOne_rational_decay_and_lemniscatic_17torsion_quartic.1` directly!
  -- `plaquetteBlock4 u = plaq2(u + 1) - i * plaq2(u - i)` with `a = 2, b = -2 i`!
  let Rw : ℕ := Nat.ceil ‖w‖ + 4
  have htail : ∀ mn : ℤ × ℤ, (Rw : ℝ) ≤ (|mn.1| + |mn.2| : ℝ) →
      ‖plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))‖ ≤
        512 * ((1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3)) := by
    intro ⟨m, n⟩ hmn
    let u : ℂ := w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I)
    have hmn_norm : ((|m| + |n| : ℝ)) / 2 ≤ ‖(m : ℂ) - (n : ℂ) * Complex.I‖ := by
      have hz : (m : ℂ) - (n : ℂ) * Complex.I = ⟨(m : ℝ), -(n : ℝ)⟩ := by
        apply Complex.ext <;> simp
      have hsq : ‖(m : ℂ) - (n : ℂ) * Complex.I‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
        rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
      have hcs : ((|(m : ℝ)| + |(n : ℝ)|) / 2) ^ 2 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(m : ℝ)| - |(n : ℝ)|), sq_abs (m : ℝ), sq_abs (n : ℝ)]
      rw [Int.cast_abs, Int.cast_abs]
      nlinarith [norm_nonneg ((m : ℂ) - (n : ℂ) * Complex.I)]
    have hw_le : ‖w‖ ≤ (Rw : ℝ) - 4 := by
      dsimp [Rw]; push_cast; linarith [Nat.le_ceil ‖w‖]
    have hu_ge : (|m| + |n| + 4 : ℝ) ≤ ‖u‖ := by
      have h1 : 4 * ‖(m : ℂ) - (n : ℂ) * Complex.I‖ - ‖w‖ ≤ ‖u‖ := by
        dsimp [u]
        have := norm_sub_norm_le (4 * ((m : ℂ) - (n : ℂ) * Complex.I)) (-w)
        rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_ofNat] at this
        exact this
      have hRw4 : (4 : ℝ) ≤ (Rw : ℝ) := by dsimp [Rw]; exact_mod_cast (by omega : 4 ≤ Nat.ceil ‖w‖ + 4)
      linarith
    have hbox_uv : ∀ (dx dy : ℝ), |dx| ≤ 1 → |dy| ≤ 1 →
        ∀ x ∈ Icc (u.re + dx) (u.re + dx + 2), ∀ y ∈ Icc (-u.im + dy) (-u.im + dy + 2),
          (((|m| + |n| + 1 : ℝ) / 2)) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      intro dx dy hdx hdy x hx y hy
      have hshift_le : ‖((x : ℂ) - (y : ℂ) * Complex.I) - u‖ ≤ 5 := by
        have hre : |(x - u.re)| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, (abs_le.mp hdx).1, (abs_le.mp hdx).2]
        have him : |(-y - u.im)| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, (abs_le.mp hdy).1, (abs_le.mp hdy).2]
        have hmk : ((x : ℂ) - (y : ℂ) * Complex.I) - u = ⟨x - u.re, -y - u.im⟩ := by
          apply Complex.ext <;> simp
        have hsq2 : ‖((x : ℂ) - (y : ℂ) * Complex.I) - u‖ ^ 2 ≤ 25 := by
          rw [hmk, Complex.sq_norm, Complex.normSq_mk]
          have h1 : (x - u.re) ^ 2 ≤ 9 := by
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hre 2) (by norm_num)
          have h2 : (-y - u.im) ^ 2 ≤ 9 := by
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) him 2) (by norm_num)
          linarith
        nlinarith [norm_nonneg (((x : ℂ) - (y : ℂ) * Complex.I) - u)]
      have hnorm_xy : ((|m| + |n| + 1 : ℝ) / 2) ≤ ‖(x : ℂ) - (y : ℂ) * Complex.I‖ := by
        have htri := norm_sub_norm_le u (u - ((x : ℂ) - (y : ℂ) * Complex.I))
        rw [sub_sub_cancel, norm_sub_rev] at htri
        have hmn4 : (4 : ℝ) ≤ (|m| + |n| : ℝ) := by
          have : (4 : ℝ) ≤ (Rw : ℝ) := by dsimp [Rw]; exact_mod_cast (by omega : 4 ≤ Nat.ceil ‖w‖ + 4)
          linarith
        linarith
      have hsq_xy : ‖(x : ℂ) - (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
        have hz : (x : ℂ) - (y : ℂ) * Complex.I = ⟨x, -y⟩ := by apply Complex.ext <;> simp
        rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
      rw [← hsq_xy]
      have hpos_r : 0 ≤ (|m| + |n| + 1 : ℝ) / 2 := by
        have h1 : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
        have h2 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
        linarith
      exact pow_le_pow_left₀ hpos_r hnorm_xy 2
    have hR_pos : 0 < (|m| + |n| + 1 : ℝ) / 2 := by
      have h1 : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
      have h2 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
      linarith
    have hbA := dampedInvConj_plaquette_norm_le (η := 0) (x₀ := u.re + 1) (y₀ := -u.im)
      (L := 2) (R := (|m| + |n| + 1 : ℝ) / 2) le_rfl (by norm_num) hR_pos
      (by simpa only [add_zero] using hbox_uv 1 0 (by norm_num) (by norm_num))
    have hbB := dampedInvConj_plaquette_norm_le (η := 0) (x₀ := u.re) (y₀ := -u.im + 1)
      (L := 2) (R := (|m| + |n| + 1 : ℝ) / 2) le_rfl (by norm_num) hR_pos
      (by simpa only [add_zero] using hbox_uv 0 1 (by norm_num) (by norm_num))
    have hd0_eq : ∀ (a b : ℝ),
        dampedInvConj 0 (u.re + a) (-u.im + b) = 1 / (u + ((a : ℂ) - (b : ℂ) * Complex.I)) := by
      intro a b
      dsimp [dampedInvConj]
      rw [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one]
      congr 1
      apply Complex.ext <;> simp; ring
    have hblock_split : plaquetteBlock4 u =
        (dampedInvConj 0 (u.re + 1) (-u.im) - dampedInvConj 0 (u.re + 1 + 2) (-u.im) -
          dampedInvConj 0 (u.re + 1) (-u.im + 2) + dampedInvConj 0 (u.re + 1 + 2) (-u.im + 2)) +
        (-Complex.I) *
          (dampedInvConj 0 u.re (-u.im + 1) - dampedInvConj 0 (u.re + 2) (-u.im + 1) -
            dampedInvConj 0 u.re (-u.im + 1 + 2) + dampedInvConj 0 (u.re + 2) (-u.im + 1 + 2)) := by
      unfold plaquetteBlock4
      simp only [Fin.sum_univ_four]
      have c00 : eps2p2iInvMod4 (0, 0) = 0 := by decide
      have c01 : eps2p2iInvMod4 (0, 1) = ⟨0, -1⟩ := by decide
      have c02 : eps2p2iInvMod4 (0, 2) = 0 := by decide
      have c03 : eps2p2iInvMod4 (0, 3) = ⟨0, 1⟩ := by decide
      have c10 : eps2p2iInvMod4 (1, 0) = ⟨1, 0⟩ := by decide
      have c11 : eps2p2iInvMod4 (1, 1) = 0 := by decide
      have c12 : eps2p2iInvMod4 (1, 2) = ⟨-1, 0⟩ := by decide
      have c13 : eps2p2iInvMod4 (1, 3) = 0 := by decide
      have c20 : eps2p2iInvMod4 (2, 0) = 0 := by decide
      have c21 : eps2p2iInvMod4 (2, 1) = ⟨0, 1⟩ := by decide
      have c22 : eps2p2iInvMod4 (2, 2) = 0 := by decide
      have c23 : eps2p2iInvMod4 (2, 3) = ⟨0, -1⟩ := by decide
      have c30 : eps2p2iInvMod4 (3, 0) = ⟨-1, 0⟩ := by decide
      have c31 : eps2p2iInvMod4 (3, 1) = 0 := by decide
      have c32 : eps2p2iInvMod4 (3, 2) = ⟨1, 0⟩ := by decide
      have c33 : eps2p2iInvMod4 (3, 3) = 0 := by decide
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
        show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rw [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]
      have e10 : dampedInvConj 0 (u.re + 1) (-u.im) = 1 / (u + (1 - 0 * Complex.I)) := by
        simpa using hd0_eq 1 0
      have e30 : dampedInvConj 0 (u.re + 1 + 2) (-u.im) = 1 / (u + (3 - 0 * Complex.I)) := by
        rw [show u.re + 1 + 2 = u.re + 3 by ring]; simpa using hd0_eq 3 0
      have e12 : dampedInvConj 0 (u.re + 1) (-u.im + 2) = 1 / (u + (1 - 2 * Complex.I)) :=
        hd0_eq 1 2
      have e32 : dampedInvConj 0 (u.re + 1 + 2) (-u.im + 2) = 1 / (u + (3 - 2 * Complex.I)) := by
        rw [show u.re + 1 + 2 = u.re + 3 by ring]; exact hd0_eq 3 2
      have e01 : dampedInvConj 0 u.re (-u.im + 1) = 1 / (u + (0 - 1 * Complex.I)) := by
        simpa using hd0_eq 0 1
      have e21 : dampedInvConj 0 (u.re + 2) (-u.im + 1) = 1 / (u + (2 - 1 * Complex.I)) :=
        hd0_eq 2 1
      have e03 : dampedInvConj 0 u.re (-u.im + 1 + 2) = 1 / (u + (0 - 3 * Complex.I)) := by
        rw [show -u.im + 1 + 2 = -u.im + 3 by ring]; simpa using hd0_eq 0 3
      have e23 : dampedInvConj 0 (u.re + 2) (-u.im + 1 + 2) = 1 / (u + (2 - 3 * Complex.I)) := by
        rw [show -u.im + 1 + 2 = -u.im + 3 by ring]; exact hd0_eq 2 3
      rw [e10, e30, e12, e32, e01, e21, e03, e23]
      dsimp [gaussIntToC]
      push_cast; ring
    rw [hblock_split]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hcomb : 8 * (2 : ℝ) ^ 2 / (((|m| + |n| + 1 : ℝ) / 2) ^ 3) +
        8 * (2 : ℝ) ^ 2 / (((|m| + |n| + 1 : ℝ) / 2) ^ 3) =
        512 * ((1 : ℝ) / ((|m| + |n| + 1 : ℝ) ^ 3)) := by
      field_simp [hR_pos.ne']; ring
    linarith
  refine Summable.of_norm_bounded_eventually
    (summable_int_prod_inv_cube.mul_left 512) ?_
  rw [Filter.eventually_cofinite]
  refine ((Finset.Icc (-(Rw : ℤ)) (Rw : ℤ) ×ˢ Finset.Icc (-(Rw : ℤ)) (Rw : ℤ)).finite_toSet).subset ?_
  intro ⟨m, n⟩ hnot
  simp only [Set.mem_setOf_eq] at hnot
  have hlt : (|m| + |n| : ℝ) < (Rw : ℝ) := by
    by_contra hge
    exact hnot (htail (m, n) (not_lt.mp hge))
  have hlt_z : |m| + |n| < (Rw : ℤ) := by exact_mod_cast hlt
  have hm_abs : |m| ≤ (Rw : ℤ) := by linarith [abs_nonneg n]
  have hn_abs : |n| ≤ (Rw : ℤ) := by linarith [abs_nonneg m]
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp hm_abs, abs_le.mp hn_abs⟩

private lemma intervalIntegral_tsum_of_norm_le {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {F : ι → ℝ → E} {M : ι → ℝ}
    (hcont : ∀ i, ContinuousOn (F i) (Icc a b))
    (hbound : ∀ i, ∀ t ∈ Icc a b, ‖F i t‖ ≤ M i)
    (hM : Summable M) :
    (∫ t in a..b, ∑' i, F i t) = ∑' i, ∫ t in a..b, F i t := by
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc a b)) ?_ ?_).symm
  · intro i
    exact (hcont i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine Summable.of_nonneg_of_le
      (fun i => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      (fun i => ?_) (hM.mul_left (volume.real (Ioc a b)))
    have hle : (∫ t in Ioc a b, ‖F i t‖) ≤ ∫ _ in Ioc a b, M i :=
      setIntegral_mono_on
        ((hcont i).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((continuousOn_const : ContinuousOn (fun _ : ℝ => M i) (Icc a b)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        measurableSet_Ioc (fun t ht => hbound i t (Ioc_subset_Icc_self ht))
    refine le_trans hle ?_
    rw [setIntegral_const, smul_eq_mul]

private lemma intervalIntegral_exp_neg_mul {c a b : ℝ} (hc : c ≠ 0) :
    (∫ t in a..b, Real.exp (-c * t)) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.exp (-c * x) / c)) (Real.exp (-c * t)) t := by
    intro t _
    convert (((hasDerivAt_id' t).const_mul (-c)).exp.div_const c).neg using 1
    dsimp; field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-c * t)) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-c * t))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma continuousOn_theta17_Ici {a : ℝ} (ha : 0 < a) :
    ContinuousOn theta17 (Ici a) := by
  unfold theta17
  refine continuousOn_tsum (fun n => by fun_prop) (summable_theta17_mode ha).abs ?_
  intro n t ht
  have ha_t : a ≤ t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have hA := heckeScale17_pos
  apply div_le_div_of_nonneg_right _ hA.le
  nlinarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]

private lemma theta17_integral_inv_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ t in ε..1, theta17 t) = ∫ u in (1 : ℝ)..(1 / ε), theta17 u := by
  have h1_le : (1 : ℝ) ≤ 1 / ε := one_le_one_div hε hε1
  have hu_pos : ∀ u ∈ uIcc (1 / ε) (1 : ℝ), (1 : ℝ) ≤ u := by
    intro u hu; rw [uIcc_comm, uIcc_of_le h1_le] at hu; exact hu.1
  have hf_deriv : ∀ u ∈ uIcc (1 / ε) (1 : ℝ),
      HasDerivAt (fun x : ℝ => 1 / x) (-(1 / u ^ 2)) u := by
    intro u hu
    have hne : u ≠ 0 := by linarith [hu_pos u hu]
    simpa [one_div] using hasDerivAt_inv hne
  have hf'_cont : ContinuousOn (fun u : ℝ => -(1 / u ^ 2)) (uIcc (1 / ε) (1 : ℝ)) := by
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_)
    intro u hu; exact pow_ne_zero 2 (by linarith [hu_pos u hu])
  have hg_cont : ContinuousOn theta17 ((fun x : ℝ => 1 / x) '' uIcc (1 / ε) (1 : ℝ)) := by
    refine (continuousOn_theta17_Ici hε).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [uIcc_comm, uIcc_of_le h1_le] at hu
    rw [mem_Ici]
    have hu0 : 0 < u := by linarith [hu.1]
    rw [le_div_iff₀ hu0]
    have := mul_le_mul_of_nonneg_left hu.2 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  have hsub := (intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont).symm
  have hend1 : (1 : ℝ) / (1 / ε) = ε := one_div_one_div ε
  have hend2 : (1 : ℝ) / 1 = 1 := div_one 1
  rw [hend1, hend2] at hsub
  rw [hsub, intervalIntegral.integral_symm 1 (1 / ε), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le h1_le] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  dsimp
  rw [theta17_functional_equation hu0]
  field_simp [hu0.ne']

private def e17_4Equiv : Fin 17 × (ℤ × Fin 4) ≃ ℤ :=
  { toFun := fun ⟨b, m, r⟩ => 17 * (4 * m + (r.val : ℤ)) - 16 * (b.val : ℤ)
    invFun := fun x =>
      let bval : ℤ := x % 17
      let q : ℤ := (x + 16 * bval) / 17
      (⟨bval.toNat, by
        have h0 : 0 ≤ x % 17 := Int.emod_nonneg x (by decide)
        have h1 : x % 17 < 17 := Int.emod_lt_of_pos x (by decide)
        omega⟩,
       (q / 4, ⟨(q % 4).toNat, by
        have h0 : 0 ≤ q % 4 := Int.emod_nonneg q (by decide)
        have h1 : q % 4 < 4 := Int.emod_lt_of_pos q (by decide)
        omega⟩))
    left_inv := by
      rintro ⟨⟨b, hb⟩, m, ⟨r, hr⟩⟩
      dsimp
      have hmod17 : (17 * (4 * m + (r : ℤ)) - 16 * (b : ℤ)) % 17 = (b : ℤ) := by omega
      simp only [hmod17]
      ext <;> dsimp <;> omega
    right_inv := by
      intro x
      dsimp
      have hb0 : 0 ≤ x % 17 := Int.emod_nonneg x (by decide)
      have hq0 : 0 ≤ ((x + 16 * (x % 17)) / 17) % 4 := Int.emod_nonneg _ (by decide)
      rw [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg hq0]
      omega }

private def latProd17 : (Fin 17 × Fin 17) × ((ℤ × ℤ) × (Fin 4 × Fin 4)) ≃ ℤ × ℤ :=
  { toFun := fun ⟨b, mn, r⟩ => (e17_4Equiv (b.1, mn.1, r.1), e17_4Equiv (b.2, mn.2, r.2))
    invFun := fun ⟨x, y⟩ =>
      let px := e17_4Equiv.symm x
      let py := e17_4Equiv.symm y
      ((px.1, py.1), ((px.2.1, py.2.1), (px.2.2, py.2.2)))
    left_inv := fun ⟨⟨bx, by_1⟩, ⟨m, n⟩, ⟨rx, ry⟩⟩ => by simp only [Equiv.symm_apply_apply]
    right_inv := fun ⟨x, y⟩ => by
      dsimp
      exact Prod.ext (e17_4Equiv.apply_symm_apply x) (e17_4Equiv.apply_symm_apply y) }

set_option maxHeartbeats 600000 in
/-- **Mellin-to-Plaquette Limit Formula for `foldedCentralL17`**:
Equates `(foldedCentralL17 : ℂ)` via `theta17_functional_equation`, compact-interval Mellin
symmetry `[ε_k, 1 / ε_k]` (`ε_k = 1 / (k + 2)`), CRT reindexing `17 (4 m + r) - 16 b`, and
Tannery's dominated convergence theorem across uniform `O(|mn|⁻³)` plaquette blocks to the
`256`-point `17`-torsion elliptic plaquette sum:
`(foldedCentralL17 : ℂ) = (1 / 68) ∑_{b ∈ (Fin 17)²} q₁₇(b) · H(-16 (b_x - i b_y) / 17)`. -/
theorem foldedCentralL17_eq_plaquetteEllipticH_sum :
    (foldedCentralL17 : ℂ) =
      (1 / 68 : ℂ) * ∑ b : Fin 17 × Fin 17,
        gaussIntToC (q17Mod17 b) *
          plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17) := by
  have hA_pos := heckeScale17_pos
  have hA_ne : (heckeScale17 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  let aSeq : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
  let bSeq : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  have ha_pos : ∀ k, 0 < aSeq k := fun k => by dsimp [aSeq]; positivity
  have ha_le1 : ∀ k, aSeq k ≤ 1 := fun k => by
    dsimp [aSeq]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k + 2)
  have hb_eq : ∀ k, 1 / aSeq k = bSeq k := fun k => one_div_one_div _
  have hab_le : ∀ k, aSeq k ≤ bSeq k := fun k =>
    le_trans (ha_le1 k) (by dsimp [bSeq]; exact_mod_cast (by omega : 1 ≤ k + 2))
  let ISeq : ℕ → ℂ := fun k =>
    (((1 / heckeScale17) * ∫ t in aSeq k..bSeq k, theta17 t : ℝ) : ℂ)
  -- Limit 1: `ISeq k → (foldedCentralL17 : ℂ)` as `k → ∞` via `Θ₁₇(1/t) = t² Θ₁₇(t)` on `[aSeq k, bSeq k]`!
  have hlim1 : Tendsto ISeq atTop (𝓝 (foldedCentralL17 : ℂ)) := by
    have hreal_eq : ∀ k : ℕ,
        (1 / heckeScale17) * (∫ t in aSeq k..bSeq k, theta17 t) =
        2 * ∑' n : ℕ,
          ((heckeCoeff17 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) -
              Real.exp (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17)) := by
      intro k
      have h1_le_b : (1 : ℝ) ≤ bSeq k := by dsimp [bSeq]; exact_mod_cast (by omega : 1 ≤ k + 2)
      have hcont_ab : ContinuousOn theta17 (Icc (aSeq k) (bSeq k)) :=
        (continuousOn_theta17_Ici (ha_pos k)).mono fun x hx => hx.1
      have hint1 : IntervalIntegrable theta17 volume (aSeq k) 1 :=
        (hcont_ab.mono (by
          rw [uIcc_of_le (ha_le1 k)]
          exact Icc_subset_Icc_right h1_le_b)).intervalIntegrable
      have hint2 : IntervalIntegrable theta17 volume 1 (bSeq k) :=
        (hcont_ab.mono (by
          rw [uIcc_of_le h1_le_b]
          exact Icc_subset_Icc_left (ha_le1 k))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        theta17_integral_inv_eq (ha_pos k) (ha_le1 k), hb_eq k]
      have h2int : (1 / heckeScale17) *
          ((∫ u in (1 : ℝ)..bSeq k, theta17 u) + ∫ u in (1 : ℝ)..bSeq k, theta17 u) =
          2 * ((1 / heckeScale17) * ∫ u in (1 : ℝ)..bSeq k, theta17 u) := by ring
      rw [h2int]
      congr 1
      unfold theta17
      rw [intervalIntegral_tsum_of_norm_le h1_le_b (fun n => by fun_prop)
        (M := fun n => |(heckeCoeff17 (n + 1) : ℝ)| *
          Real.exp (-((n + 1 : ℕ) : ℝ) * 1 / heckeScale17))
        (fun n t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          apply div_le_div_of_nonneg_right _ hA_pos.le
          nlinarith [ht.1, show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity])
        ((summable_theta17_mode zero_lt_one).abs.congr fun n => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)])]
      rw [← tsum_mul_left]
      congr 1; ext n
      let c : ℝ := ((n + 1 : ℕ) : ℝ) / heckeScale17
      have hc_ne : c ≠ 0 := div_ne_zero (by positivity) hA_pos.ne'
      have hrew_exp : (fun t : ℝ => (heckeCoeff17 (n + 1) : ℝ) *
          Real.exp (-((n + 1 : ℕ) : ℝ) * t / heckeScale17)) =
          fun t : ℝ => (heckeCoeff17 (n + 1) : ℝ) * Real.exp (-c * t) := by
        ext t; dsimp [c]; ring
      rw [hrew_exp, intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hc_ne]
      dsimp [c]
      have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hA_pos.ne', hn_ne]
    have hlim_real : Tendsto (fun k : ℕ => (1 / heckeScale17) * ∫ t in aSeq k..bSeq k, theta17 t)
        atTop (𝓝 foldedCentralL17) := by
      simp_rw [hreal_eq]
      unfold foldedCentralL17
      refine Tendsto.const_mul 2 ?_
      let r : ℝ := Real.exp (-1 / heckeScale17)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
        rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos hA_pos))
      have hdom : Summable (fun n : ℕ => (2 * r) * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r)
      refine tendsto_tsum_of_dominated_convergence hdom (fun n => ?_) (Eventually.of_forall fun k n => ?_)
      · have hscale : Tendsto (fun k : ℕ => ((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17) atTop atTop := by
          have hb_top : Tendsto bSeq atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
          have hc_pos : 0 < ((n + 1 : ℕ) : ℝ) / heckeScale17 := div_pos (by positivity) hA_pos
          have := (Tendsto.const_mul_atTop hc_pos hb_top)
          refine this.congr fun k => by ring
        have hexp0 : Tendsto (fun k : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17))
            atTop (𝓝 0) := by
          have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
          refine this.congr fun k => by dsimp; congr 1; ring
        simpa using (tendsto_const_nhds.sub hexp0).const_mul
          ((heckeCoeff17 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))
      · rw [Real.norm_eq_abs, abs_mul]
        have ha1 : |(heckeCoeff17 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
            div_le_one (by positivity)]
          exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
        have hb1 : (1 : ℝ) ≤ bSeq k := by dsimp [bSeq]; exact_mod_cast (by omega : 1 ≤ k + 2)
        have hexp_le : Real.exp (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17) ≤
            Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) := by
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ hA_pos.le
          nlinarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
        have hdiff_le : |Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) -
            Real.exp (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17)| ≤
            2 * Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
          linarith [Real.exp_pos (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17),
            Real.exp_pos (-((n + 1 : ℕ) : ℝ) / heckeScale17)]
        have hr_eq : 2 * Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) = (2 * r) * r ^ n := by
          dsimp [r]; rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
        rw [← hr_eq]
        calc |(heckeCoeff17 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)| *
              |Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17) -
                Real.exp (-((n + 1 : ℕ) : ℝ) * bSeq k / heckeScale17)|
            ≤ 1 * (2 * Real.exp (-((n + 1 : ℕ) : ℝ) / heckeScale17)) :=
              mul_le_mul ha1 hdiff_le (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real)
  -- Limit 2: Unfold onto `ℤ[i]`, integrate termwise over `[aSeq k, bSeq k]`, reindex by
  -- `17 * (4 * mn + r) - 16 * b`, and apply Tannery's theorem across `mn : ℤ × ℤ`!
  let e17_4 := e17_4Equiv
  let latProd := latProd17
  have hchi_lat : ∀ (b : Fin 17 × Fin 17) (mn : ℤ × ℤ) (r : Fin 4 × Fin 4),
      chi17Gauss ⟨(latProd (b, mn, r)).1, (latProd (b, mn, r)).2⟩ =
        eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4)) * q17Mod17 b := by
    intro ⟨bx, by_1⟩ ⟨m, n⟩ ⟨rx, ry⟩
    dsimp [latProd, latProd17, e17_4Equiv]
    unfold chi17Gauss q17Mod17 gaussMod17Plus gaussMod17Minus
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hx4 : ((17 * (4 * m + (rx.val : ℤ)) - 16 * (bx.val : ℤ) : ℤ) : ZMod 4) =
        (rx.val : ZMod 4) := by
      have h4 : (4 : ZMod 4) = 0 := by decide
      have h16 : (16 : ZMod 4) = 0 := by decide
      have h17 : (17 : ZMod 4) = 1 := by decide
      push_cast; rw [h4, h16, h17]; ring
    have hy4 : ((17 * (4 * n + (ry.val : ℤ)) - 16 * (by_1.val : ℤ) : ℤ) : ZMod 4) =
        (ry.val : ZMod 4) := by
      have h4 : (4 : ZMod 4) = 0 := by decide
      have h16 : (16 : ZMod 4) = 0 := by decide
      have h17 : (17 : ZMod 4) = 1 := by decide
      push_cast; rw [h4, h16, h17]; ring
    have hx17 : ((17 * (4 * m + (rx.val : ℤ)) - 16 * (bx.val : ℤ) : ℤ) : ZMod 17) =
        (bx.val : ZMod 17) := by
      have h17 : (17 : ZMod 17) = 0 := by decide
      have h16 : (-16 : ZMod 17) = 1 := by decide
      push_cast; rw [h17, zero_mul, zero_sub, ← neg_mul, show -(16 : ZMod 17) = -16 from rfl,
        h16, one_mul]
    have hy17 : ((17 * (4 * n + (ry.val : ℤ)) - 16 * (by_1.val : ℤ) : ℤ) : ZMod 17) =
        (by_1.val : ZMod 17) := by
      have h17 : (17 : ZMod 17) = 0 := by decide
      have h16 : (-16 : ZMod 17) = 1 := by decide
      push_cast; rw [h17, zero_mul, zero_sub, ← neg_mul, show -(16 : ZMod 17) = -16 from rfl,
        h16, one_mul]
    rw [hx4, hy4, hx17, hy17, mul_assoc]
  let dampedTerm : ℕ → ℤ × ℤ → ℂ := fun k p =>
    gaussIntToC (chi17Gauss ⟨p.1, p.2⟩) *
      (dampedInvConj (aSeq k / heckeScale17) (p.1 : ℝ) (p.2 : ℝ) -
        dampedInvConj (bSeq k / heckeScale17) (p.1 : ℝ) (p.2 : ℝ))
  let dampedBlock17 : ℕ → (Fin 17 × Fin 17) → (ℤ × ℤ) → ℂ := fun k b mn =>
    ∑ r : Fin 4 × Fin 4,
      gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
        (dampedInvConj (aSeq k / heckeScale17)
          ((latProd (b, mn, r)).1 : ℝ) ((latProd (b, mn, r)).2 : ℝ) -
         dampedInvConj (bSeq k / heckeScale17)
          ((latProd (b, mn, r)).1 : ℝ) ((latProd (b, mn, r)).2 : ℝ))
  have hISeq_lat : ∀ k : ℕ,
      ISeq k = (1 / 4 : ℂ) * ∑ b : Fin 17 × Fin 17,
        gaussIntToC (q17Mod17 b) * ∑' mn : ℤ × ℤ, dampedBlock17 k b mn := by
    intro k
    dsimp [ISeq]
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hcongr_th : (∫ t in aSeq k..bSeq k, ((theta17 t : ℝ) : ℂ)) =
        (1 / 4 : ℂ) * ∫ t in aSeq k..bSeq k, ∑' p : ℤ × ℤ, gaussThetaTerm17 t p := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (hab_le k)] at ht
      exact theta17_eq_quarter_gaussLattice_tsum (lt_of_lt_of_le (ha_pos k) ht.1)
    rw [hcongr_th]
    let ca : ℝ := aSeq k / heckeScale17
    have hca : 0 < ca := div_pos (ha_pos k) hA_pos
    have h1d := summable_int_abs_mul_exp_sq hca
    let Mlat : ℤ × ℤ → ℝ := fun p =>
      (((|p.1| + 1 : ℤ) : ℝ) * Real.exp (-ca * (p.1 : ℝ) ^ 2)) *
        (((|p.2| + 1 : ℤ) : ℝ) * Real.exp (-ca * (p.2 : ℝ) ^ 2))
    have hMlat_sum : Summable Mlat :=
      h1d.mul_of_nonneg h1d
        (fun p => mul_nonneg (int_abs_add_pos_nonneg p zero_le_one) (Real.exp_pos _).le)
        (fun p => mul_nonneg (int_abs_add_pos_nonneg p zero_le_one) (Real.exp_pos _).le)
    have hMlat_bound : ∀ p : ℤ × ℤ, ∀ t ∈ Icc (aSeq k) (bSeq k),
        ‖gaussThetaTerm17 t p‖ ≤ Mlat p := by
      intro p t ht
      dsimp [gaussThetaTerm17, Mlat]
      rw [gaussIntToC_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hchi := chi17Gauss_norm_le_one ⟨p.1, p.2⟩
      have hp : ‖gaussIntToC ⟨p.1, p.2⟩‖ ≤ ((|p.1| + 1 : ℤ) : ℝ) * ((|p.2| + 1 : ℤ) : ℝ) := by
        dsimp [gaussIntToC]
        have htri : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
        refine le_trans htri ?_
        push_cast; nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
      have hexp_le : Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * t / heckeScale17) ≤
          Real.exp (-ca * (p.1 : ℝ) ^ 2) * Real.exp (-ca * (p.2 : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        have hrhs : -ca * (p.1 : ℝ) ^ 2 + -ca * (p.2 : ℝ) ^ 2 =
            -(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * aSeq k / heckeScale17 := by
          dsimp [ca]; push_cast; ring
        rw [hrhs]
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hA_pos.le
        push_cast
        have hnn : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
        nlinarith [ht.1]
      calc ‖gaussIntToC (chi17Gauss ⟨p.1, p.2⟩)‖ * ‖gaussIntToC ⟨p.1, p.2⟩‖ *
              Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)) * t / heckeScale17)
          ≤ (1 * (((|p.1| + 1 : ℤ) : ℝ) * ((|p.2| + 1 : ℤ) : ℝ))) *
              (Real.exp (-ca * (p.1 : ℝ) ^ 2) * Real.exp (-ca * (p.2 : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul hchi hp (norm_nonneg _) zero_le_one) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    rw [intervalIntegral_tsum_of_norm_le (hab_le k)
      (fun p => by dsimp [gaussThetaTerm17]; fun_prop) hMlat_bound hMlat_sum]
    have hpull_A : (((1 / heckeScale17 : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * ∑' p : ℤ × ℤ, ∫ t in aSeq k..bSeq k, gaussThetaTerm17 t p)) =
        (1 / 4 : ℂ) * ∑' p : ℤ × ℤ, ((1 / (heckeScale17 : ℂ)) *
          ∫ t in aSeq k..bSeq k, gaussThetaTerm17 t p) := by
      rw [← mul_assoc, mul_comm ((1 / heckeScale17 : ℝ) : ℂ) (1 / 4 : ℂ), mul_assoc,
        ← tsum_mul_left]
      push_cast; rfl
    rw [hpull_A]
    congr 1
    have hterm_eq : ∀ p : ℤ × ℤ,
        (1 / (heckeScale17 : ℂ)) * (∫ t in aSeq k..bSeq k, gaussThetaTerm17 t p) =
          dampedTerm k p := by
      rintro ⟨x, y⟩
      by_cases hxy : x = 0 ∧ y = 0
      · rcases hxy with ⟨rfl, rfl⟩
        have hchi0 : chi17Gauss ⟨0, 0⟩ = 0 := by decide
        dsimp [gaussThetaTerm17, dampedTerm]
        simp [hchi0, gaussIntToC_zero]
      · have hsq_pos : (0 : ℝ) < (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
          have : x ≠ 0 ∨ y ≠ 0 := by tauto
          rcases this with hx | hy
          · have : (0 : ℝ) < (x : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hx)
            nlinarith [sq_nonneg (y : ℝ)]
          · have : (0 : ℝ) < (y : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hy)
            nlinarith [sq_nonneg (x : ℝ)]
        let cxy : ℝ := ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / heckeScale17
        have hcxy_ne : cxy ≠ 0 := div_ne_zero hsq_pos.ne' hA_pos.ne'
        dsimp [gaussThetaTerm17, dampedTerm, dampedInvConj]
        have hrew : (fun t : ℝ => gaussIntToC (chi17Gauss ⟨x, y⟩ * ⟨x, y⟩) *
            (Real.exp (-(((x ^ 2 + y ^ 2 : ℤ) : ℝ)) * t / heckeScale17) : ℂ)) =
            fun t : ℝ => gaussIntToC (chi17Gauss ⟨x, y⟩ * ⟨x, y⟩) *
              (Real.exp (-cxy * t) : ℂ) := by
          ext t; congr 2; dsimp [cxy]; push_cast; ring
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
          intervalIntegral_exp_neg_mul hcxy_ne, gaussIntToC_mul]
        have hconj_ne : (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
          intro h0
          have hre := congr_arg Complex.re h0
          have him := congr_arg Complex.im h0
          simp at hre him
          exact hxy ⟨hre, him⟩
        have hnorm_c : ((x : ℂ) + (y : ℂ) * Complex.I) * ((x : ℂ) - (y : ℂ) * Complex.I) =
            (((x : ℝ) ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [sq]; ring
        have hsq_c_ne : (((x : ℝ) ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hsq_pos.ne'
        have hcxy_c_ne : (cxy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcxy_ne
        have hg_xy : gaussIntToC ⟨x, y⟩ = (x : ℂ) + (y : ℂ) * Complex.I := by
          dsimp [gaussIntToC]
        rw [hg_xy]
        have h1 : -cxy * aSeq k = -(aSeq k / heckeScale17) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
          dsimp [cxy]; ring
        have h2 : -cxy * bSeq k = -(bSeq k / heckeScale17) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
          dsimp [cxy]; ring
        rw [h1, h2, Complex.ofReal_div, Complex.ofReal_sub]
        dsimp only [cxy]
        have hcast_cxy : ((((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / heckeScale17 : ℝ) : ℂ) =
            (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (heckeScale17 : ℂ)) := by push_cast; rfl
        rw [hcast_cxy]
        apply mul_right_cancel₀ hconj_ne
        have hcancel_sq : (((x : ℂ) + (y : ℂ) * Complex.I) /
            ((((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (heckeScale17 : ℂ)))) =
            (heckeScale17 : ℂ) / ((x : ℂ) - (y : ℂ) * Complex.I) := by
          have hsq2 : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = ((x : ℂ) + (y : ℂ) * Complex.I) *
              ((x : ℂ) - (y : ℂ) * Complex.I) := by
            apply Complex.ext <;> simp [sq]; ring
          rw [hsq2]
          have hplus_ne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hnorm_c; exact hsq_c_ne hnorm_c.symm
          field_simp [hA_ne, hplus_ne, hconj_ne]
        set ea : ℂ := (Real.exp (-(aSeq k / heckeScale17) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) : ℂ)
        set eb : ℂ := (Real.exp (-(bSeq k / heckeScale17) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) : ℂ)
        calc 1 / (heckeScale17 : ℂ) *
              ((gaussIntToC (chi17Gauss ⟨x, y⟩) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
                ((ea - eb) / (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (heckeScale17 : ℂ)))) *
              ((x : ℂ) - (y : ℂ) * Complex.I)
            = gaussIntToC (chi17Gauss ⟨x, y⟩) *
                ((1 / (heckeScale17 : ℂ)) *
                  (((x : ℂ) + (y : ℂ) * Complex.I) /
                    (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (heckeScale17 : ℂ))) *
                  ((x : ℂ) - (y : ℂ) * Complex.I)) *
                (ea - eb) := by ring
          _ = _ := by
              rw [hcancel_sq]
              field_simp [hA_ne, hconj_ne]
    simp_rw [hterm_eq]
    have hdamped_sum : Summable (dampedTerm k) := by
      have hdom_int : Summable (fun p : ℤ × ℤ =>
          ((1 / heckeScale17) * (bSeq k - aSeq k)) * Mlat p) :=
        hMlat_sum.mul_left _
      refine Summable.of_norm_bounded hdom_int fun p => ?_
      rw [← hterm_eq p, norm_mul, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hA_pos.le, intervalIntegral.integral_of_le (hab_le k)]
      have hle1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (aSeq k) (bSeq k)))
        (gaussThetaTerm17 · p)
      have hle2 : (∫ t in Ioc (aSeq k) (bSeq k), ‖gaussThetaTerm17 t p‖) ≤
          ∫ _ in Ioc (aSeq k) (bSeq k), Mlat p :=
        setIntegral_mono_on
          (((by dsimp [gaussThetaTerm17]; fun_prop :
            ContinuousOn (fun t => gaussThetaTerm17 t p) (Icc (aSeq k) (bSeq k))).norm).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => Mlat p)
            (Icc (aSeq k) (bSeq k))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc (fun t ht => hMlat_bound p t (Ioc_subset_Icc_self ht))
      have hvol : (∫ _ in Ioc (aSeq k) (bSeq k), Mlat p) = (bSeq k - aSeq k) * Mlat p := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (hab_le k)]
      rw [hvol] at hle2
      calc (1 / heckeScale17) * ‖∫ t in Ioc (aSeq k) (bSeq k), gaussThetaTerm17 t p‖
          ≤ (1 / heckeScale17) * ((bSeq k - aSeq k) * Mlat p) :=
            mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (by positivity)
        _ = _ := by ring
    have hcomp1 : Summable (fun q => dampedTerm k (latProd q)) :=
      hdamped_sum.comp_injective latProd.injective
    rw [← latProd.tsum_eq,
      hcomp1.tsum_prod' (fun b => hcomp1.comp_injective fun _ _ h => (Prod.mk.inj h).2),
      tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcomp_b : Summable (fun q : (ℤ × ℤ) × (Fin 4 × Fin 4) => dampedTerm k (latProd (b, q))) :=
      hcomp1.comp_injective fun q₁ q₂ h => (Prod.mk.inj h).2
    rw [hcomp_b.tsum_prod' (fun mn => hcomp_b.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
    have hpull_b : ∀ mn : ℤ × ℤ,
        (∑' r : Fin 4 × Fin 4, dampedTerm k (latProd (b, mn, r))) =
          gaussIntToC (q17Mod17 b) * dampedBlock17 k b mn := by
      intro mn
      rw [tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [dampedTerm]
      rw [hchi_lat b mn r, gaussIntToC_mul]; ring
    rw [show (fun mn : ℤ × ℤ => ∑' r : Fin 4 × Fin 4, dampedTerm k (latProd (b, mn, r))) =
        (fun mn : ℤ × ℤ => gaussIntToC (q17Mod17 b) * dampedBlock17 k b mn) from funext hpull_b,
      tsum_mul_left]
  -- Now prove `Tendsto ISeq atTop (𝓝 ((1 / 68 : ℂ) * ∑ b, ...))` by Tannery's theorem for each `b`!
  have hlim2 : Tendsto ISeq atTop
      (𝓝 ((1 / 68 : ℂ) * ∑ b : Fin 17 × Fin 17,
        gaussIntToC (q17Mod17 b) *
          plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17))) := by
    rw [show ISeq = (fun k => (1 / 4 : ℂ) * ∑ b : Fin 17 × Fin 17,
        gaussIntToC (q17Mod17 b) * ∑' mn : ℤ × ℤ, dampedBlock17 k b mn) from funext hISeq_lat]
    have hrew68 : (1 / 68 : ℂ) * (∑ b : Fin 17 × Fin 17,
        gaussIntToC (q17Mod17 b) *
          plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17)) =
        (1 / 4 : ℂ) * ∑ b : Fin 17 × Fin 17,
          gaussIntToC (q17Mod17 b) *
            ((1 / 17 : ℂ) *
              plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrew68]
    refine Tendsto.const_mul (1 / 4 : ℂ) (tendsto_finset_sum _ fun b _ => ?_)
    refine Tendsto.const_mul (gaussIntToC (q17Mod17 b)) ?_
    unfold plaquetteEllipticH
    rw [← tsum_mul_left]
    let wb : ℂ := -16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17
    -- Uniform all-`mn` majorant `256000 * (1 / (|mn.1| + |mn.2| + 1)^3)`!
    refine tendsto_tsum_of_dominated_convergence
      (summable_int_prod_inv_cube.mul_left 256000)
      (fun mn => ?_) (Eventually.of_forall fun k mn => ?_)
    · -- Pointwise limit as `k → ∞` for fixed `b` and `mn`:
      dsimp [dampedBlock17]
      have hfin_eq : (1 / 17 : ℂ) * plaquetteBlock4 (wb + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) =
          ∑ r : Fin 4 × Fin 4,
            gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
              ((1 / (((latProd (b, mn, r)).1 : ℂ) - ((latProd (b, mn, r)).2 : ℂ) * Complex.I)) - 0) := by
        unfold plaquetteBlock4
        have hcur : (∑ rx : Fin 4, ∑ ry : Fin 4,
            gaussIntToC (eps2p2iInvMod4 ((rx.val : ZMod 4), (ry.val : ZMod 4))) /
              (wb + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I) +
                ((rx.val : ℂ) - (ry.val : ℂ) * Complex.I))) =
            ∑ r : Fin 4 × Fin 4,
              gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) /
                (wb + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I) +
                  ((r.1.val : ℂ) - (r.2.val : ℂ) * Complex.I)) :=
          (Fintype.sum_prod_type (fun r : Fin 4 × Fin 4 =>
            gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) /
              (wb + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I) +
                ((r.1.val : ℂ) - (r.2.val : ℂ) * Complex.I)))).symm
        rw [hcur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdenom : (((latProd (b, mn, r)).1 : ℂ) - ((latProd (b, mn, r)).2 : ℂ) * Complex.I) =
            17 * (wb + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I) +
              ((r.1.val : ℂ) - (r.2.val : ℂ) * Complex.I)) := by
          dsimp [latProd, latProd17, e17_4Equiv, wb]; push_cast; ring
        rw [hdenom, sub_zero, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hfin_eq]
      refine tendsto_finset_sum _ fun r _ => ?_
      by_cases heps : eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4)) = 0
      · simp [heps, gaussIntToC_zero]
      · refine Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
        · -- `aSeq k / heckeScale17 → 0`, so `dampedInvConj → 1 / (x - i y)`
          dsimp [dampedInvConj]
          have ha0 : Tendsto (fun k : ℕ => aSeq k / heckeScale17) atTop (𝓝 0) := by
            have ha_inv : Tendsto aSeq atTop (𝓝 0) :=
              (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun k => by
                dsimp [aSeq]
            simpa using ha_inv.div_const heckeScale17
          have hexp1 : Tendsto (fun k : ℕ =>
              (Real.exp (-(aSeq k / heckeScale17) *
                (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)) : ℂ))
              atTop (𝓝 (1 : ℂ)) := by
            have hr_t : Tendsto (fun k : ℕ =>
                -(aSeq k / heckeScale17) *
                  (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2))
                atTop (𝓝 0) := by
              simpa using (ha0.neg.mul_const
                (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2))
            have hr_exp : Tendsto (fun k : ℕ =>
                Real.exp (-(aSeq k / heckeScale17) *
                  (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)))
                atTop (𝓝 1) := by
              simpa using Real.continuous_exp.continuousAt.tendsto.comp hr_t
            have hc1 : Tendsto (fun k : ℕ =>
                (Real.exp (-(aSeq k / heckeScale17) *
                  (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)) : ℂ))
                atTop (𝓝 ((1 : ℝ) : ℂ)) :=
              (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_exp).congr fun _ => rfl
            rwa [Complex.ofReal_one] at hc1
          exact hexp1.div_const _
        · -- `bSeq k / heckeScale17 → +∞` and `x^2 + y^2 ≥ 1 > 0` because `rx + ry` is odd!
          dsimp [dampedInvConj]
          have hodd : (r.1.val + r.2.val) % 2 = 1 := by
            revert heps; generalize r.1 = rx; generalize r.2 = ry; revert rx ry; decide
          have hxy_ne : (latProd (b, mn, r)).1 ≠ 0 ∨ (latProd (b, mn, r)).2 ≠ 0 := by
            by_contra h0
            push_neg at h0
            have hsum0 : (latProd (b, mn, r)).1 + (latProd (b, mn, r)).2 = 0 := by
              rw [h0.1, h0.2]; rfl
            dsimp [latProd, latProd17, e17_4Equiv] at hsum0
            omega
          have hsq_pos : (0 : ℝ) <
              ((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2 := by
            rcases hxy_ne with hx | hy
            · have : (0 : ℝ) < ((latProd (b, mn, r)).1 : ℝ) ^ 2 :=
                sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hx)
              nlinarith [sq_nonneg ((latProd (b, mn, r)).2 : ℝ)]
            · have : (0 : ℝ) < ((latProd (b, mn, r)).2 : ℝ) ^ 2 :=
                sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hy)
              nlinarith [sq_nonneg ((latProd (b, mn, r)).1 : ℝ)]
          have hscale : Tendsto (fun k : ℕ =>
              (bSeq k / heckeScale17) *
                (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2))
              atTop atTop := by
            have hb_top : Tendsto bSeq atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
            have hc_pos : 0 < (((latProd (b, mn, r)).1 : ℝ) ^ 2 +
                ((latProd (b, mn, r)).2 : ℝ) ^ 2) / heckeScale17 := div_pos hsq_pos hA_pos
            refine (Tendsto.const_mul_atTop hc_pos hb_top).congr fun k => by ring
          have hexp0 : Tendsto (fun k : ℕ =>
              (Real.exp (-(bSeq k / heckeScale17) *
                (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)) : ℂ))
              atTop (𝓝 (0 : ℂ)) := by
            have hr0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
            have hr0' : Tendsto (fun k : ℕ =>
                Real.exp (-(bSeq k / heckeScale17) *
                  (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)))
                atTop (𝓝 0) := hr0.congr fun k => by dsimp; congr 1; ring
            have hc0 : Tendsto (fun k : ℕ =>
                (Real.exp (-(bSeq k / heckeScale17) *
                  (((latProd (b, mn, r)).1 : ℝ) ^ 2 + ((latProd (b, mn, r)).2 : ℝ) ^ 2)) : ℂ))
                atTop (𝓝 ((0 : ℝ) : ℂ)) :=
              (Complex.continuous_ofReal.continuousAt.tendsto.comp hr0').congr fun _ => rfl
            rwa [Complex.ofReal_zero] at hc0
          simpa using hexp0.div_const _
    · -- Uniform `k`-independent `O(|mn|⁻³)` bound `‖dampedBlock17 k b mn‖ ≤ 256000 / (|m| + |n| + 1)^3`!
      rcases mn with ⟨m, n⟩
      by_cases hfar : (20 : ℤ) ≤ |m| + |n|
      · -- Far region `|m| + |n| ≥ 20`: apply `dampedInvConj_plaquette_norm_le` with `L = 34`,
        -- `R = 17 * (|m| + |n| + 1)` to both `η₁ = aSeq k / A₁₇` and `η₂ = bSeq k / A₁₇`!
        let xbase : ℝ := (68 * m - 16 * (b.1.val : ℤ) : ℤ)
        let ybase : ℝ := (68 * n - 16 * (b.2.val : ℤ) : ℤ)
        let Rmn : ℝ := 17 * (|m| + |n| + 1 : ℝ)
        have hR_pos : 0 < Rmn := by
          dsimp [Rmn]
          have h1 : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
          have h2 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
          linarith
        have hbox_34 : ∀ (dx dy : ℝ), 0 ≤ dx → dx ≤ 17 → 0 ≤ dy → dy ≤ 17 →
            ∀ x ∈ Icc (xbase + dx) (xbase + dx + 34),
            ∀ y ∈ Icc (ybase + dy) (ybase + dy + 34),
              Rmn ^ 2 ≤ x ^ 2 + y ^ 2 := by
          intro dx dy hdx0 hdx17 hdy0 hdy17 x hx y hy
          have hbx : (0 : ℤ) ≤ (b.1.val : ℤ) ∧ (b.1.val : ℤ) ≤ 16 := ⟨by positivity, by omega⟩
          have hby : (0 : ℤ) ≤ (b.2.val : ℤ) ∧ (b.2.val : ℤ) ≤ 16 := ⟨by positivity, by omega⟩
          have hxb : 68 * |(m : ℝ)| - 256 ≤ |xbase| := by
            dsimp [xbase]
            have h1 := abs_sub_abs_le_abs_sub (68 * (m : ℝ)) (16 * (b.1.val : ℝ))
            have habs_b1 : |(b.1.val : ℝ)| = (b.1.val : ℝ) := abs_of_nonneg (Nat.cast_nonneg b.1.val)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 68),
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), habs_b1] at h1
            have hb16 : (b.1.val : ℝ) ≤ 16 := by exact_mod_cast hbx.2
            push_cast; linarith
          have hyb : 68 * |(n : ℝ)| - 256 ≤ |ybase| := by
            dsimp [ybase]
            have h1 := abs_sub_abs_le_abs_sub (68 * (n : ℝ)) (16 * (b.2.val : ℝ))
            have habs_b2 : |(b.2.val : ℝ)| = (b.2.val : ℝ) := abs_of_nonneg (Nat.cast_nonneg b.2.val)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 68),
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), habs_b2] at h1
            have hb16 : (b.2.val : ℝ) ≤ 16 := by exact_mod_cast hby.2
            push_cast; linarith
          have hx_diff : |x - xbase| ≤ 51 := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          have hy_diff : |y - ybase| ≤ 51 := by
            rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          have hx_ge : |xbase| - 51 ≤ |x| := by
            have := abs_sub_abs_le_abs_sub xbase (xbase - x)
            rw [sub_sub_cancel, abs_sub_comm] at this; linarith
          have hy_ge : |ybase| - 51 ≤ |y| := by
            have := abs_sub_abs_le_abs_sub ybase (ybase - y)
            rw [sub_sub_cancel, abs_sub_comm] at this; linarith
          have hfar_r : (20 : ℝ) ≤ |(m : ℝ)| + |(n : ℝ)| := by
            rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hfar
          have hsum_xy : 2 * Rmn ≤ |x| + |y| := by
            dsimp [Rmn]; rw [Int.cast_abs, Int.cast_abs]; linarith
          have hcs : ((|x| + |y|) / 2) ^ 2 ≤ x ^ 2 + y ^ 2 := by
            nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
          have hR_le : Rmn ≤ (|x| + |y|) / 2 := by linarith
          exact le_trans (pow_le_pow_left₀ hR_pos.le hR_le 2) hcs
        have hblock_eta : ∀ {η : ℝ}, 0 ≤ η →
            ‖∑ r : Fin 4 × Fin 4,
              gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
                dampedInvConj η ((latProd (b, (m, n), r)).1 : ℝ)
                  ((latProd (b, (m, n), r)).2 : ℝ)‖ ≤
            16 * (34 : ℝ) ^ 2 / Rmn ^ 3 := by
          intro η hη
          have hsplit_eta :
              (∑ r : Fin 4 × Fin 4,
                gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
                  dampedInvConj η ((latProd (b, (m, n), r)).1 : ℝ)
                    ((latProd (b, (m, n), r)).2 : ℝ)) =
              (dampedInvConj η (xbase + 17) ybase - dampedInvConj η (xbase + 17 + 34) ybase -
                dampedInvConj η (xbase + 17) (ybase + 34) +
                dampedInvConj η (xbase + 17 + 34) (ybase + 34)) +
              (-Complex.I) *
                (dampedInvConj η xbase (ybase + 17) - dampedInvConj η (xbase + 34) (ybase + 17) -
                  dampedInvConj η xbase (ybase + 17 + 34) +
                  dampedInvConj η (xbase + 34) (ybase + 17 + 34)) := by
            rw [Fintype.sum_prod_type]
            simp only [Fin.sum_univ_four]
            have c00 : eps2p2iInvMod4 (0, 0) = 0 := by decide
            have c01 : eps2p2iInvMod4 (0, 1) = ⟨0, -1⟩ := by decide
            have c02 : eps2p2iInvMod4 (0, 2) = 0 := by decide
            have c03 : eps2p2iInvMod4 (0, 3) = ⟨0, 1⟩ := by decide
            have c10 : eps2p2iInvMod4 (1, 0) = ⟨1, 0⟩ := by decide
            have c11 : eps2p2iInvMod4 (1, 1) = 0 := by decide
            have c12 : eps2p2iInvMod4 (1, 2) = ⟨-1, 0⟩ := by decide
            have c13 : eps2p2iInvMod4 (1, 3) = 0 := by decide
            have c20 : eps2p2iInvMod4 (2, 0) = 0 := by decide
            have c21 : eps2p2iInvMod4 (2, 1) = ⟨0, 1⟩ := by decide
            have c22 : eps2p2iInvMod4 (2, 2) = 0 := by decide
            have c23 : eps2p2iInvMod4 (2, 3) = ⟨0, -1⟩ := by decide
            have c30 : eps2p2iInvMod4 (3, 0) = ⟨-1, 0⟩ := by decide
            have c31 : eps2p2iInvMod4 (3, 1) = 0 := by decide
            have c32 : eps2p2iInvMod4 (3, 2) = ⟨1, 0⟩ := by decide
            have c33 : eps2p2iInvMod4 (3, 3) = 0 := by decide
            dsimp only [latProd, latProd17, e17_4Equiv]
            simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
              show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
            rw [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]
            have h17_x0 : ((17 * (4 * m + 0) - 16 * (b.1.val : ℤ) : ℤ) : ℝ) = xbase := by
              dsimp [xbase]; push_cast; ring
            have h17_x1 : ((17 * (4 * m + 1) - 16 * (b.1.val : ℤ) : ℤ) : ℝ) = xbase + 17 := by
              dsimp [xbase]; push_cast; ring
            have h17_x2 : ((17 * (4 * m + 2) - 16 * (b.1.val : ℤ) : ℤ) : ℝ) = xbase + 34 := by
              dsimp [xbase]; push_cast; ring
            have h17_x3 : ((17 * (4 * m + 3) - 16 * (b.1.val : ℤ) : ℤ) : ℝ) = xbase + 17 + 34 := by
              dsimp [xbase]; push_cast; ring
            have h17_y0 : ((17 * (4 * n + 0) - 16 * (b.2.val : ℤ) : ℤ) : ℝ) = ybase := by
              dsimp [ybase]; push_cast; ring
            have h17_y1 : ((17 * (4 * n + 1) - 16 * (b.2.val : ℤ) : ℤ) : ℝ) = ybase + 17 := by
              dsimp [ybase]; push_cast; ring
            have h17_y2 : ((17 * (4 * n + 2) - 16 * (b.2.val : ℤ) : ℤ) : ℝ) = ybase + 34 := by
              dsimp [ybase]; push_cast; ring
            have h17_y3 : ((17 * (4 * n + 3) - 16 * (b.2.val : ℤ) : ℤ) : ℝ) = ybase + 17 + 34 := by
              dsimp [ybase]; push_cast; ring
            rw [h17_x0, h17_x1, h17_x2, h17_x3, h17_y0, h17_y1, h17_y2, h17_y3]
            dsimp [gaussIntToC]; push_cast; ring
          rw [hsplit_eta]
          have hb1 := dampedInvConj_plaquette_norm_le hη (L := 34) (by norm_num) hR_pos
            (hbox_34 17 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          have hb2 := dampedInvConj_plaquette_norm_le hη (L := 34) (by norm_num) hR_pos
            (hbox_34 0 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          simp only [add_zero] at hb1 hb2
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
          have hsum16 : 8 * (34 : ℝ) ^ 2 / Rmn ^ 3 + 8 * (34 : ℝ) ^ 2 / Rmn ^ 3 =
              16 * (34 : ℝ) ^ 2 / Rmn ^ 3 := by ring
          linarith
        have hdiff_split : dampedBlock17 k b (m, n) =
            (∑ r : Fin 4 × Fin 4,
              gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
                dampedInvConj (aSeq k / heckeScale17) ((latProd (b, (m, n), r)).1 : ℝ)
                  ((latProd (b, (m, n), r)).2 : ℝ)) -
            (∑ r : Fin 4 × Fin 4,
              gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))) *
                dampedInvConj (bSeq k / heckeScale17) ((latProd (b, (m, n), r)).1 : ℝ)
                  ((latProd (b, (m, n), r)).2 : ℝ)) := by
          dsimp [dampedBlock17]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hdiff_split]
        have h1 := hblock_eta (div_nonneg (ha_pos k).le hA_pos.le)
        have h2 := hblock_eta (div_nonneg (le_trans (ha_pos k).le (hab_le k)) hA_pos.le)
        refine le_trans (norm_sub_le _ _) (le_trans (add_le_add h1 h2) ?_)
        have hc3 : 0 < (|m| + |n| + 1 : ℝ) ^ 3 := by
          have h1 : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
          have h2 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
          have : 0 < (|m| + |n| + 1 : ℝ) := by linarith
          positivity
        have hR3 : Rmn ^ 3 = (17 : ℝ) ^ 3 * (|m| + |n| + 1 : ℝ) ^ 3 := by dsimp [Rmn]; ring
        rw [hR3]
        rw [show 16 * (34 : ℝ) ^ 2 / ((17 : ℝ) ^ 3 * (|m| + |n| + 1 : ℝ) ^ 3) +
            16 * (34 : ℝ) ^ 2 / ((17 : ℝ) ^ 3 * (|m| + |n| + 1 : ℝ) ^ 3) =
            (128 / 17 : ℝ) * ((1 : ℝ) / ((|m| + |n| + 1 : ℝ) ^ 3)) by
          field_simp [hc3.ne']; norm_num]
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      · -- Near box `|m| + |n| < 20`: every active term has `x² + y² ≥ 1`, so `‖dampedBlock17‖ ≤ 32 ≤ 256000 / 20³`!
        have hlt20 : |m| + |n| ≤ 19 := by omega
        have hden_le : (|m| + |n| + 1 : ℝ) ^ 3 ≤ 8000 := by
          have h1 : (|m| + |n| + 1 : ℝ) ≤ 20 := by
            have : |m| + |n| + 1 ≤ 20 := by omega
            exact_mod_cast this
          have h0 : 0 ≤ (|m| + |n| + 1 : ℝ) := by
            have ha : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
            have hb : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
            linarith
          calc (|m| + |n| + 1 : ℝ) ^ 3 ≤ (20 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1 3
            _ = 8000 := by norm_num
        have hden_pos : 0 < (|m| + |n| + 1 : ℝ) ^ 3 := by
          have ha : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
          have hb : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
          have : 0 < (|m| + |n| + 1 : ℝ) := by linarith
          positivity
        have h32_le : (32 : ℝ) ≤ 256000 * ((1 : ℝ) / ((|m| + |n| + 1 : ℝ) ^ 3)) := by
          rw [mul_one_div, le_div_iff₀ hden_pos]
          linarith
        refine le_trans ?_ h32_le
        dsimp [dampedBlock17]
        refine le_trans (norm_sum_le _ _) ?_
        have hcard16 : (Finset.univ : Finset (Fin 4 × Fin 4)).card = 16 := by decide
        refine le_trans (Finset.sum_le_sum fun r _ => ?_)
          (by rw [Finset.sum_const, hcard16, nsmul_eq_mul]; norm_num :
            (∑ _r : Fin 4 × Fin 4, (2 : ℝ)) ≤ 32)
        by_cases heps : eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4)) = 0
        · simp [heps, gaussIntToC_zero]
        · have heps_norm : ‖gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4)))‖ ≤ 1 := by
            apply gaussIntToC_norm_le_one
            generalize ((r.1.val : ZMod 4), (r.2.val : ZMod 4)) = p; revert p; decide
          have hodd : (r.1.val + r.2.val) % 2 = 1 := by
            revert heps; generalize r.1 = rx; generalize r.2 = ry; revert rx ry; decide
          have hxy_ne : (latProd (b, (m, n), r)).1 ≠ 0 ∨ (latProd (b, (m, n), r)).2 ≠ 0 := by
            by_contra h0; push_neg at h0
            have hsum0 : (latProd (b, (m, n), r)).1 + (latProd (b, (m, n), r)).2 = 0 := by
              rw [h0.1, h0.2]; rfl
            dsimp [latProd, latProd17, e17_4Equiv] at hsum0; omega
          have hsq_ge1 : (1 : ℝ) ≤
              ((latProd (b, (m, n), r)).1 : ℝ) ^ 2 + ((latProd (b, (m, n), r)).2 : ℝ) ^ 2 := by
            have hz : (1 : ℤ) ≤ (latProd (b, (m, n), r)).1 ^ 2 + (latProd (b, (m, n), r)).2 ^ 2 := by
              rcases hxy_ne with hx | hy
              · have : 1 ≤ (latProd (b, (m, n), r)).1 ^ 2 := by
                  have := sq_pos_of_ne_zero hx; omega
                linarith [sq_nonneg (latProd (b, (m, n), r)).2]
              · have : 1 ≤ (latProd (b, (m, n), r)).2 ^ 2 := by
                  have := sq_pos_of_ne_zero hy; omega
                linarith [sq_nonneg (latProd (b, (m, n), r)).1]
            exact_mod_cast hz
          have hd_le1 : ∀ {η : ℝ}, 0 ≤ η →
              ‖dampedInvConj η ((latProd (b, (m, n), r)).1 : ℝ)
                ((latProd (b, (m, n), r)).2 : ℝ)‖ ≤ 1 := by
            intro η hη
            dsimp [dampedInvConj]
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (-η * (((latProd (b, (m, n), r)).1 : ℝ) ^ 2 +
                ((latProd (b, (m, n), r)).2 : ℝ) ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have hn_ge1 : (1 : ℝ) ≤ ‖(((latProd (b, (m, n), r)).1 : ℝ) : ℂ) -
                (((latProd (b, (m, n), r)).2 : ℝ) : ℂ) * Complex.I‖ := by
              have hz : (((latProd (b, (m, n), r)).1 : ℝ) : ℂ) -
                  (((latProd (b, (m, n), r)).2 : ℝ) : ℂ) * Complex.I =
                  ⟨((latProd (b, (m, n), r)).1 : ℝ), -((latProd (b, (m, n), r)).2 : ℝ)⟩ := by
                apply Complex.ext <;> simp
              have hsq : ‖(((latProd (b, (m, n), r)).1 : ℝ) : ℂ) -
                  (((latProd (b, (m, n), r)).2 : ℝ) : ℂ) * Complex.I‖ ^ 2 =
                  ((latProd (b, (m, n), r)).1 : ℝ) ^ 2 + ((latProd (b, (m, n), r)).2 : ℝ) ^ 2 := by
                rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
              nlinarith [norm_nonneg ((((latProd (b, (m, n), r)).1 : ℝ) : ℂ) -
                (((latProd (b, (m, n), r)).2 : ℝ) : ℂ) * Complex.I)]
            exact div_le_one_of_le₀ (le_trans he1 hn_ge1) (norm_nonneg _)
          rw [norm_mul]
          have hd1 := hd_le1 (div_nonneg (ha_pos k).le hA_pos.le)
          have hd2 := hd_le1 (div_nonneg (le_trans (ha_pos k).le (hab_le k)) hA_pos.le)
          have hsub2 : ‖dampedInvConj (aSeq k / heckeScale17) ((latProd (b, (m, n), r)).1 : ℝ)
              ((latProd (b, (m, n), r)).2 : ℝ) -
            dampedInvConj (bSeq k / heckeScale17) ((latProd (b, (m, n), r)).1 : ℝ)
              ((latProd (b, (m, n), r)).2 : ℝ)‖ ≤ 2 :=
            le_trans (norm_sub_le _ _) (by linarith)
          nlinarith [norm_nonneg (gaussIntToC (eps2p2iInvMod4 ((r.1.val : ZMod 4), (r.2.val : ZMod 4))))]
  exact tendsto_nhds_unique hlim1 hlim2

/-!
## 2. Weierstrass `(℘, ℘')` Parametrization of `E_lem : Y² = X³ - X` on `(1, i)` & Liouville Rational Identity for `plaquetteEllipticH`
-/

/-- The unit Gaussian square period pair `(ω₁, ω₂) = (1, i)` generating `ℤ[i] ⊂ ℂ`. -/
def unitSquarePeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congr_arg Complex.re hst
    have him := congr_arg Complex.im hst
    simp at hre him
    exact ⟨hre, him⟩

private abbrev L₀ : PeriodPair := unitSquarePeriodPair

private lemma unitSquare_mem_lattice_iff {z : ℂ} :
    z ∈ L₀.lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * Complex.I = z := by
  rw [PeriodPair.mem_lattice]
  change (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * Complex.I = z) ↔ _
  simp only [mul_one]

private lemma unitSquare_int_add_mul_I_mem (m n : ℤ) :
    (m : ℂ) + (n : ℂ) * Complex.I ∈ L₀.lattice :=
  unitSquare_mem_lattice_iff.mpr ⟨m, n, rfl⟩

private lemma unitSquare_mul_I_mem {z : ℂ} (hz : z ∈ L₀.lattice) :
    Complex.I * z ∈ L₀.lattice := by
  rcases unitSquare_mem_lattice_iff.mp hz with ⟨m, n, rfl⟩
  refine unitSquare_mem_lattice_iff.mpr ⟨-n, m, ?_⟩
  push_cast
  apply Complex.ext <;> (simp; try ring)

private lemma unitSquare_mul_neg_I_mem {z : ℂ} (hz : z ∈ L₀.lattice) :
    (-Complex.I) * z ∈ L₀.lattice := by
  have := L₀.lattice.neg_mem (unitSquare_mul_I_mem hz)
  simpa only [neg_mul] using this

private lemma unitSquare_mul_I_mem_iff {z : ℂ} :
    Complex.I * z ∈ L₀.lattice ↔ z ∈ L₀.lattice := by
  refine ⟨fun h => ?_, unitSquare_mul_I_mem⟩
  have h1 := unitSquare_mul_neg_I_mem h
  have h2 : (-Complex.I) * (Complex.I * z) = z := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rwa [h2] at h1

private lemma unitSquare_star_mem {z : ℂ} (hz : z ∈ L₀.lattice) :
    star z ∈ L₀.lattice := by
  rcases unitSquare_mem_lattice_iff.mp hz with ⟨m, n, rfl⟩
  refine unitSquare_mem_lattice_iff.mpr ⟨m, -n, ?_⟩
  push_cast
  apply Complex.ext <;> (simp; try ring)

private def unitLatMulIEquiv : L₀.lattice ≃ L₀.lattice where
  toFun l := ⟨Complex.I * l.1, unitSquare_mul_I_mem l.2⟩
  invFun l := ⟨(-Complex.I) * l.1, unitSquare_mul_neg_I_mem l.2⟩
  left_inv l := by
    ext; dsimp
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  right_inv l := by
    ext; dsimp
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private def unitLatStarEquiv : L₀.lattice ≃ L₀.lattice where
  toFun l := ⟨star l.1, unitSquare_star_mem l.2⟩
  invFun l := ⟨star l.1, unitSquare_star_mem l.2⟩
  left_inv l := by ext; exact star_star l.1
  right_inv l := by ext; exact star_star l.1

/-- CM `[i]` and complex-conjugation symmetries of `℘`, `℘'`, `g₂`, and `g₃` on `ℤ[i]`. -/
lemma unitSquare_weierstrass_symmetries :
    (∀ z : ℂ, ℘[L₀] (Complex.I * z) = -℘[L₀] z) ∧
    (∀ z : ℂ, ℘'[L₀] (Complex.I * z) = Complex.I * ℘'[L₀] z) ∧
    (∀ z : ℂ, ℘[L₀] (star z) = star (℘[L₀] z)) ∧
    (∀ z : ℂ, ℘'[L₀] (star z) = star (℘'[L₀] z)) ∧
    L₀.g₃ = 0 ∧
    star L₀.g₂ = L₀.g₂ := by
  have hI2 : ∀ w : ℂ, (Complex.I * w) ^ 2 = -w ^ 2 := fun w => by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hI3 : ∀ w : ℂ, (Complex.I * w) ^ 3 = -Complex.I * w ^ 3 := fun w => by
    calc (Complex.I * w) ^ 3 = (Complex.I * w) ^ 2 * (Complex.I * w) := by ring
      _ = -Complex.I * w ^ 3 := by rw [hI2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    unfold PeriodPair.weierstrassP
    rw [← unitLatMulIEquiv.tsum_eq, ← tsum_neg]
    congr 1; ext l
    dsimp [unitLatMulIEquiv]
    rw [show Complex.I * z - Complex.I * l.1 = Complex.I * (z - l.1) by ring,
      hI2 (z - l.1), hI2 l.1, div_neg, div_neg]
    ring
  · intro z
    unfold PeriodPair.derivWeierstrassP
    rw [← unitLatMulIEquiv.tsum_eq, mul_neg, ← tsum_mul_left]
    congr 1; congr 1; ext l
    dsimp [unitLatMulIEquiv]
    rw [show Complex.I * z - Complex.I * l.1 = Complex.I * (z - l.1) by ring, hI3 (z - l.1)]
    have hinv : (-Complex.I)⁻¹ = Complex.I := by
      rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp
    rw [div_eq_mul_inv, mul_inv, hinv, div_eq_mul_inv]; ring
  · intro z
    unfold PeriodPair.weierstrassP
    rw [← unitLatStarEquiv.tsum_eq]
    have hst := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).map_tsum
      (L := SummationFilter.unconditional _)
      (f := fun l : L₀.lattice => 1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2)
    change _ = Complex.conjCLE (∑' l : L₀.lattice, (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2))
    rw [hst]
    congr 1; ext l
    dsimp [unitLatStarEquiv]
    change 1 / (star z - star l.1) ^ 2 - 1 / (star l.1) ^ 2 =
      star (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2)
    simp
  · intro z
    unfold PeriodPair.derivWeierstrassP
    rw [← unitLatStarEquiv.tsum_eq, star_neg]
    congr 1
    have hst := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).map_tsum
      (L := SummationFilter.unconditional _)
      (f := fun l : L₀.lattice => (2 : ℂ) / (z - l.1) ^ 3)
    change _ = Complex.conjCLE (∑' l : L₀.lattice, (2 : ℂ) / (z - l.1) ^ 3)
    rw [hst]
    congr 1; ext l
    dsimp [unitLatStarEquiv]
    change (2 : ℂ) / (star z - star l.1) ^ 3 = star ((2 : ℂ) / (z - l.1) ^ 3)
    simp
  · unfold PeriodPair.g₃
    suffices hG6 : L₀.G 6 = 0 by rw [hG6, mul_zero]
    rw [← CharZero.eq_neg_self_iff]
    unfold PeriodPair.G
    conv_lhs => rw [← unitLatMulIEquiv.tsum_eq]
    rw [← tsum_neg]
    congr 1; ext l
    dsimp [unitLatMulIEquiv]
    have hI6 : (Complex.I * l.1) ^ 6 = -l.1 ^ 6 := by
      calc (Complex.I * l.1) ^ 6 = ((Complex.I * l.1) ^ 2) ^ 3 := by ring
        _ = (-l.1 ^ 2) ^ 3 := by rw [hI2]
        _ = -l.1 ^ 6 := by ring
    rw [hI6, inv_neg]
  · unfold PeriodPair.g₂
    rw [Complex.star_def, map_mul, map_ofNat, ← Complex.star_def]
    congr 1
    unfold PeriodPair.G
    symm
    conv_lhs => rw [← unitLatStarEquiv.tsum_eq]
    have hst := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).map_tsum
      (L := SummationFilter.unconditional _)
      (f := fun l : L₀.lattice => (l.1 ^ 4)⁻¹)
    change _ = Complex.conjCLE (∑' l : L₀.lattice, (l.1 ^ 4)⁻¹)
    rw [hst]
    congr 1; ext l
    dsimp [unitLatStarEquiv]
    change (star l.1 ^ 4)⁻¹ = star ((l.1 ^ 4)⁻¹)
    simp

/-- Half-period values on `(1, i)`: `z₁ = (1 + i)/2 ∉ ℤ[i]`, `℘(z₁) = 0`, `℘'(z₁) = 0`, `℘'(1/2) = 0`. -/
lemma unitSquare_halfPeriod_zeros :
    (1 / 2 : ℂ) ∉ L₀.lattice ∧
    ((1 + Complex.I) / 2 : ℂ) ∉ L₀.lattice ∧
    ℘[L₀] ((1 + Complex.I) / 2) = 0 ∧
    ℘'[L₀] ((1 + Complex.I) / 2) = 0 ∧
    ℘'[L₀] (1 / 2) = 0 := by
  rcases unitSquare_weierstrass_symmetries with ⟨hPI, hP'I, _, _, _, _⟩
  have h12_not : (1 / 2 : ℂ) ∉ L₀.lattice := by
    simpa [L₀, unitSquarePeriodPair] using L₀.ω₁_div_two_notMem_lattice
  let z₁ : ℂ := (1 + Complex.I) / 2
  have hz₁_not : z₁ ∉ L₀.lattice := by
    have h := (L₀.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
    convert h using 1
    dsimp [z₁, L₀, unitSquarePeriodPair]; push_cast; ring
  have hIz₁ : Complex.I * z₁ = z₁ - (1 : ℂ) := by
    dsimp [z₁]; apply Complex.ext <;> (simp; try ring)
  have h1_lat : (1 : ℂ) ∈ L₀.lattice := L₀.ω₁_mem_lattice
  have hPz₁ : ℘[L₀] z₁ = 0 := by
    have h1 := hPI z₁
    rw [hIz₁, L₀.weierstrassP_sub_coe z₁ ⟨1, h1_lat⟩] at h1
    exact CharZero.eq_neg_self_iff.mp h1
  have hP'z₁ : ℘'[L₀] z₁ = 0 := by
    have h1 := hP'I z₁
    rw [hIz₁, L₀.derivWeierstrassP_sub_coe z₁ ⟨1, h1_lat⟩] at h1
    have hne : (1 - Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this
    apply mul_left_cancel₀ hne
    rw [mul_zero]
    linear_combination h1
  have hP'12 : ℘'[L₀] (1 / 2) = 0 := by
    have h1 : ℘'[L₀] ((1 / 2 : ℂ) - (1 : ℂ)) = ℘'[L₀] (1 / 2) :=
      L₀.derivWeierstrassP_sub_coe (1 / 2) ⟨1, h1_lat⟩
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, L₀.derivWeierstrassP_neg] at h1
    exact CharZero.eq_neg_self_iff.mp h1.symm
  exact ⟨h12_not, hz₁_not, hPz₁, hP'z₁, hP'12⟩

/-- Reusable pole-order-`2` removable singularity lemma: if `f 0 = 0` and `(f * id ^ 2)` agrees on a
neighborhood of `0` with an analytic function `F` satisfying `F 0 = 0`, `deriv F 0 = 0`, and
`deriv (deriv F) 0 = 0`, then `AnalyticAt ℂ f 0`. -/
private lemma analyticAt_zero_of_mul_sq_eventuallyEq {f F : ℂ → ℂ}
    (hf0 : f 0 = 0) (hF_an : AnalyticAt ℂ F 0) (heq : (f * id ^ 2) =ᶠ[𝓝 0] F)
    (h0 : F 0 = 0) (h1 : deriv F 0 = 0) (h2 : deriv (deriv F) 0 = 0) :
    AnalyticAt ℂ f 0 := by
  have hfg_an : AnalyticAt ℂ (f * id ^ 2) 0 := hF_an.congr heq.symm
  refine AnalyticAt.of_meromorphicOrderAt_pos (one_pos.trans_le ?_) hf0
  suffices 3 ≤ meromorphicOrderAt (f * id ^ 2) 0 by
    have hmer_f : MeromorphicAt f 0 := by
      have hid_mer : MeromorphicAt ((id : ℂ → ℂ) ^ 2) 0 := by fun_prop
      have hdiv := hfg_an.meromorphicAt.div hid_mer
      refine hdiv.congr ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      dsimp
      exact mul_div_cancel_right₀ (f z) (pow_ne_zero 2 hz)
    rw [meromorphicOrderAt_mul hmer_f (by fun_prop), meromorphicOrderAt_pow (by fun_prop)] at this
    rw [← WithTop.add_le_add_iff_right (z := (2 : WithTop ℤ)) (by simp)]
    simpa [-add_le_add_iff_left_of_ne_top] using this
  rw [AnalyticAt.meromorphicOrderAt_eq hfg_an]
  refine ENat.monotone_map_iff.mpr Nat.mono_cast
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfg_an).mpr fun i hi => ?_)
  rw [heq.iteratedDeriv_eq]
  have hi_lt : i < 3 := by exact_mod_cast hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact h2

/-- Second derivative identity `deriv ℘'[L₀] z = 6 * ℘[L₀] z ^ 2 - L₀.g₂ / 2` for all `z ∉ ℤ[i]`. -/
lemma unitSquare_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L₀.lattice) :
    deriv ℘'[L₀] z = 6 * ℘[L₀] z ^ 2 - L₀.g₂ / 2 := by
  let rel2 : ℂ → ℂ := fun w =>
    open Classical in
    if w ∈ L₀.lattice then 0 else deriv ℘'[L₀] w - 6 * ℘[L₀] w ^ 2 + L₀.g₂ / 2
  have hper : ∀ (w : ℂ) (l : L₀.lattice), rel2 (w + l.1) = rel2 w := by
    intro w l
    dsimp [rel2]
    have hmem : (w + l.1 ∈ L₀.lattice) ↔ (w ∈ L₀.lattice) :=
      L₀.lattice.toAddSubgroup.add_mem_cancel_right l.2
    have hd : deriv ℘'[L₀] (w + l.1) = deriv ℘'[L₀] w := by
      rw [← deriv_comp_add_const]
      congr 1; ext u; exact L₀.derivWeierstrassP_add_coe u l
    by_cases hw : w ∈ L₀.lattice
    · rw [if_pos (hmem.mpr hw), if_pos hw]
    · rw [if_neg (mt hmem.mp hw), if_neg hw, hd, L₀.weierstrassP_add_coe w l]
  have han0 : AnalyticAt ℂ rel2 0 := by
    let F : ℂ → ℂ := fun w =>
      w ^ 2 * deriv ℘'[L₀ - (0 : ℂ)] w - 12 * ℘[L₀ - (0 : ℂ)] w -
        6 * w ^ 2 * ℘[L₀ - (0 : ℂ)] w ^ 2 + (L₀.g₂ / 2) * w ^ 2
    have hP_an : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_weierstrassPExcept 0
    have hP'_an : AnalyticAt ℂ (deriv ℘'[L₀ - (0 : ℂ)]) 0 :=
      (L₀.analyticAt_derivWeierstrassPExcept 0).deriv
    have hF_an : AnalyticAt ℂ F 0 := by dsimp [F]; fun_prop
    have heq : (rel2 * id ^ 2) =ᶠ[𝓝 0] F := by
      filter_upwards [L₀.compl_lattice_diff_singleton_mem_nhds 0] with w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [rel2, F]
      · have hnot : w ∉ L₀.lattice := fun hm => hw ⟨hm, hw0⟩
        have hd_eq : deriv ℘'[L₀] w = deriv ℘'[L₀ - (0 : ℂ)] w + 6 / w ^ 4 := by
          have hsub : ℘'[L₀] =ᶠ[𝓝 w] fun u => ℘'[L₀ - (0 : ℂ)] u - 2 / u ^ 3 :=
            Eventually.of_forall fun u => by
              simpa using (L₀.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ u).symm
          rw [hsub.deriv_eq]
          have hd1 : DifferentiableAt ℂ ℘'[L₀ - (0 : ℂ)] w :=
            (L₀.analyticOnNhd_derivWeierstrassPExcept 0 w hw).differentiableAt
          have hd2 : HasDerivAt (fun u : ℂ => (2 : ℂ) / u ^ 3) (-6 / w ^ 4) w := by
            convert ((hasDerivAt_const w (2 : ℂ)).div (hasDerivAt_pow 3 w) (pow_ne_zero 3 hw0)) using 1
            dsimp; field_simp [hw0]; ring
          rw [deriv_fun_sub hd1 hd2.differentiableAt, hd2.deriv]; ring
        have hp_eq : ℘[L₀] w = ℘[L₀ - (0 : ℂ)] w + 1 / w ^ 2 := by
          have := L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
          dsimp at this; rw [← this]; simp
        dsimp [rel2, F]
        rw [if_neg hnot, hd_eq, hp_eq]
        field_simp [hw0]; ring
    have hF0 : F 0 = 0 := by simp [F]
    let F' : ℂ → ℂ := fun w =>
      (2 * w * deriv ℘'[L₀ - (0 : ℂ)] w + w ^ 2 * deriv (deriv ℘'[L₀ - (0 : ℂ)]) w) -
        12 * ℘'[L₀ - (0 : ℂ)] w -
        (12 * w * ℘[L₀ - (0 : ℂ)] w ^ 2 + 12 * w ^ 2 * ℘[L₀ - (0 : ℂ)] w * ℘'[L₀ - (0 : ℂ)] w) +
        L₀.g₂ * w
    have hF_deriv_ev : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt F (F' w) w := by
      filter_upwards [L₀.compl_lattice_diff_singleton_mem_nhds 0] with w hw
      have ha1 : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] w := L₀.analyticOnNhd_weierstrassPExcept 0 w hw
      have ha2 : AnalyticAt ℂ ℘'[L₀ - (0 : ℂ)] w := L₀.analyticOnNhd_derivWeierstrassPExcept 0 w hw
      have hd_p : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] w) w := by
        rw [← L₀.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw]
        exact ha1.differentiableAt.hasDerivAt
      have hd_p' : HasDerivAt (deriv ℘'[L₀ - (0 : ℂ)]) (deriv (deriv ℘'[L₀ - (0 : ℂ)]) w) w :=
        ha2.deriv.differentiableAt.hasDerivAt
      dsimp [F, F']
      have t1 : HasDerivAt (fun u => u ^ 2 * deriv ℘'[L₀ - (0 : ℂ)] u)
          (2 * w * deriv ℘'[L₀ - (0 : ℂ)] w + w ^ 2 * deriv (deriv ℘'[L₀ - (0 : ℂ)]) w) w := by
        convert (hasDerivAt_pow 2 w).mul hd_p' using 1; ring
      have t2 : HasDerivAt (fun u => 12 * ℘[L₀ - (0 : ℂ)] u) (12 * ℘'[L₀ - (0 : ℂ)] w) w :=
        hd_p.const_mul 12
      have t3 : HasDerivAt (fun u => 6 * u ^ 2 * ℘[L₀ - (0 : ℂ)] u ^ 2)
          (12 * w * ℘[L₀ - (0 : ℂ)] w ^ 2 +
            12 * w ^ 2 * ℘[L₀ - (0 : ℂ)] w * ℘'[L₀ - (0 : ℂ)] w) w := by
        convert (((hasDerivAt_pow 2 w).const_mul 6).mul (hd_p.pow 2)) using 1; dsimp; ring
      have t4 : HasDerivAt (fun u => (L₀.g₂ / 2) * u ^ 2) (L₀.g₂ * w) w := by
        convert ((hasDerivAt_pow 2 w).const_mul (L₀.g₂ / 2)) using 1; ring
      exact ((t1.sub t2).sub t3).add t4
    have hderiv_eq : deriv F =ᶠ[𝓝 0] F' := hF_deriv_ev.mono fun w hw => hw.deriv
    have hF1 : deriv F 0 = 0 := by
      rw [hderiv_eq.eq_of_nhds]; simp [F']
    have hF2 : deriv (deriv F) 0 = 0 := by
      rw [hderiv_eq.deriv_eq]
      have ha1 : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] 0 := hP_an
      have ha2 : AnalyticAt ℂ ℘'[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_derivWeierstrassPExcept 0
      have hd_p0 : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] 0) 0 := by
        rw [← L₀.deriv_weierstrassPExcept_same 0]; exact ha1.differentiableAt.hasDerivAt
      have hd_p'0 : HasDerivAt ℘'[L₀ - (0 : ℂ)] (deriv ℘'[L₀ - (0 : ℂ)] 0) 0 :=
        ha2.differentiableAt.hasDerivAt
      have hd_dp'0 : HasDerivAt (deriv ℘'[L₀ - (0 : ℂ)]) (deriv (deriv ℘'[L₀ - (0 : ℂ)]) 0) 0 :=
        ha2.deriv.differentiableAt.hasDerivAt
      have hd_ddp'0 : HasDerivAt (deriv (deriv ℘'[L₀ - (0 : ℂ)]))
          (deriv (deriv (deriv ℘'[L₀ - (0 : ℂ)])) 0) 0 :=
        ha2.deriv.deriv.differentiableAt.hasDerivAt
      have s1 : HasDerivAt (fun w => 2 * w * deriv ℘'[L₀ - (0 : ℂ)] w +
          w ^ 2 * deriv (deriv ℘'[L₀ - (0 : ℂ)]) w) (2 * deriv ℘'[L₀ - (0 : ℂ)] 0) 0 := by
        convert (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul hd_dp'0).add
          ((hasDerivAt_pow 2 (0 : ℂ)).mul hd_ddp'0) using 1
        simp
      have s2 : HasDerivAt (fun w => 12 * ℘'[L₀ - (0 : ℂ)] w) (12 * deriv ℘'[L₀ - (0 : ℂ)] 0) 0 :=
        hd_p'0.const_mul 12
      have s3 : HasDerivAt (fun w => 12 * w * ℘[L₀ - (0 : ℂ)] w ^ 2 +
          12 * w ^ 2 * ℘[L₀ - (0 : ℂ)] w * ℘'[L₀ - (0 : ℂ)] w) 0 0 := by
        convert ((((hasDerivAt_id (0 : ℂ)).const_mul 12).mul (hd_p0.pow 2)).add
          ((((hasDerivAt_pow 2 (0 : ℂ)).const_mul 12).mul hd_p0).mul hd_p'0)) using 1
        simp
      have s4 : HasDerivAt (fun w => L₀.g₂ * w) L₀.g₂ 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul L₀.g₂
      have htot : HasDerivAt F' (2 * deriv ℘'[L₀ - (0 : ℂ)] 0 - 12 * deriv ℘'[L₀ - (0 : ℂ)] 0 + L₀.g₂) 0 := by
        convert ((s1.sub s2).sub s3).add s4 using 1; ring
      rw [htot.deriv, L₀.deriv_derivWeierstrassPExcept_self 0, L₀.sumInvPow_zero]
      unfold PeriodPair.g₂; ring
    exact analyticAt_zero_of_mul_sq_eventuallyEq (by simp [rel2]) hF_an heq hF0 hF1 hF2
  have han_all : ∀ x : ℂ, AnalyticAt ℂ rel2 x := by
    intro x
    by_cases hx : x ∈ L₀.lattice
    · have h0 := han0
      rw [← sub_self x] at h0
      convert h0.comp (f := fun w => w - x) (by fun_prop) using 1
      ext w; dsimp
      have := hper (w - x) ⟨x, hx⟩
      rwa [sub_add_cancel] at this
    · have ha : AnalyticAt ℂ (fun w => deriv ℘'[L₀] w - 6 * ℘[L₀] w ^ 2 + L₀.g₂ / 2) x := by
        have h1 := (L₀.analyticOnNhd_derivWeierstrassP x hx).deriv
        have h2 := L₀.analyticOnNhd_weierstrassP x hx
        fun_prop
      refine ha.congr ?_
      filter_upwards [L₀.isClosed_lattice.isOpen_compl.mem_nhds hx] with w hw
      have hw_not : w ∉ L₀.lattice := hw
      dsimp [rel2]; rw [if_neg hw_not]
  have hdiff : Differentiable ℂ rel2 := fun x => (han_all x).differentiableAt
  have hzero : rel2 z = 0 := by
    refine (hdiff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L₀.lattice rel2 hdiff.continuous
        fun w l hl => hper w ⟨l, hl⟩).isBounded z 0).trans ?_
    simp [rel2]
  dsimp [rel2] at hzero
  rw [if_neg hz] at hzero
  linear_combination hzero

private lemma unitSquare_mul_one_add_I_mem {z : ℂ} (hz : z ∈ L₀.lattice) :
    (1 + Complex.I) * z ∈ L₀.lattice := by
  rw [add_mul, one_mul]
  exact L₀.lattice.add_mem hz (unitSquare_mul_I_mem hz)

private lemma unitSquare_mul_one_add_I_mem_iff {z : ℂ} :
    (1 + Complex.I) * z ∈ L₀.lattice ↔
      z ∈ L₀.lattice ∨ z - (1 + Complex.I) / 2 ∈ L₀.lattice := by
  let z₁ : ℂ := (1 + Complex.I) / 2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases unitSquare_mem_lattice_iff.mp h with ⟨m, n, hmn⟩
    have h2z : 2 * z = ((m + n : ℤ) : ℂ) + ((n - m : ℤ) : ℂ) * Complex.I := by
      have h1 : (1 - Complex.I) * ((1 + Complex.I) * z) = 2 * z := by
        apply Complex.ext <;> (simp; try ring)
      rw [← h1, ← hmn]; push_cast
      apply Complex.ext <;> (simp; try ring)
    by_cases hpar : (m + n) % 2 = 0
    · left
      let a : ℤ := (m + n) / 2
      let b : ℤ := (n - m) / 2
      have ha : 2 * a = m + n := by dsimp [a]; omega
      have hb : 2 * b = n - m := by dsimp [b]; omega
      refine unitSquare_mem_lattice_iff.mpr ⟨a, b, ?_⟩
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      rw [h2z, ← ha, ← hb]; push_cast; ring
    · right
      let a : ℤ := (m + n - 1) / 2
      let b : ℤ := (n - m - 1) / 2
      have ha : 2 * a + 1 = m + n := by dsimp [a]; omega
      have hb : 2 * b + 1 = n - m := by dsimp [b]; omega
      refine unitSquare_mem_lattice_iff.mpr ⟨a, b, ?_⟩
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      dsimp [z₁]
      rw [mul_sub, h2z, ← ha, ← hb]; push_cast; ring
  · rcases h with hz | hzz
    · exact unitSquare_mul_one_add_I_mem hz
    · have h1 := unitSquare_mul_one_add_I_mem hzz
      have h2 : (1 + Complex.I) * z = (1 + Complex.I) * (z - z₁) + Complex.I := by
        dsimp [z₁]; apply Complex.ext <;> (simp; try ring)
      rw [h2]
      exact L₀.lattice.add_mem h1 L₀.ω₂_mem_lattice

/-- Denominator-free `[1 + i]`-endomorphism identity on `(1, i)`:
`2 i ℘((1 + i) z) ℘(z) - ℘(z)² + g₂ / 4 = 0` for all `(1 + i) z ∉ ℤ[i]`. -/
lemma unitSquare_endomorphism_one_add_I {z : ℂ} (hz : (1 + Complex.I) * z ∉ L₀.lattice) :
    2 * Complex.I * ℘[L₀] ((1 + Complex.I) * z) * ℘[L₀] z - ℘[L₀] z ^ 2 + L₀.g₂ / 4 = 0 := by
  let z₁ : ℂ := (1 + Complex.I) / 2
  rcases unitSquare_halfPeriod_zeros with ⟨_, hz₁_not, hPz₁, hP'z₁, _⟩
  have hPz₁' : ℘[L₀] z₁ = 0 := hPz₁
  have hP'z₁' : ℘'[L₀] z₁ = 0 := hP'z₁
  have hI_lat : Complex.I ∈ L₀.lattice := L₀.ω₂_mem_lattice
  let rel1pI : ℂ → ℂ := fun w =>
    open Classical in
    if (1 + Complex.I) * w ∈ L₀.lattice then 0
    else 2 * Complex.I * ℘[L₀] ((1 + Complex.I) * w) * ℘[L₀] w - ℘[L₀] w ^ 2 + L₀.g₂ / 4
  have h1pI_ne : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have h1pI_sq : (1 + Complex.I : ℂ) ^ 2 = 2 * Complex.I := by
    apply Complex.ext <;> (simp [sq]; try ring)
  have hper : ∀ (w : ℂ) (l : L₀.lattice), rel1pI (w + l.1) = rel1pI w := by
    intro w l
    dsimp [rel1pI]
    have hl' : (1 + Complex.I) * l.1 ∈ L₀.lattice := unitSquare_mul_one_add_I_mem l.2
    have hadd : (1 + Complex.I) * (w + l.1) = (1 + Complex.I) * w + (1 + Complex.I) * l.1 :=
      mul_add _ _ _
    have hmem : ((1 + Complex.I) * (w + l.1) ∈ L₀.lattice) ↔ ((1 + Complex.I) * w ∈ L₀.lattice) := by
      rw [hadd]; exact L₀.lattice.toAddSubgroup.add_mem_cancel_right hl'
    by_cases hw : (1 + Complex.I) * w ∈ L₀.lattice
    · rw [if_pos (hmem.mpr hw), if_pos hw]
    · rw [if_neg (mt hmem.mp hw), if_neg hw, hadd,
        L₀.weierstrassP_add_coe ((1 + Complex.I) * w) ⟨_, hl'⟩, L₀.weierstrassP_add_coe w l]
  -- Step 1: Analyticity at `0`
  have han0 : AnalyticAt ℂ rel1pI 0 := by
    let F₀ : ℂ → ℂ := fun w =>
      (2 * Complex.I * ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * w) - ℘[L₀ - (0 : ℂ)] w) *
        (w ^ 2 * ℘[L₀ - (0 : ℂ)] w + 1) + (L₀.g₂ / 4) * w ^ 2
    have hP0_an : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_weierstrassPExcept 0
    have hP0_comp_an : AnalyticAt ℂ (fun w => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * w)) 0 := by
      have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
      have ha : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * (0 : ℂ)) := h0.symm ▸ hP0_an
      exact ha.comp (f := fun w => (1 + Complex.I) * w) (by fun_prop)
    have hF₀_an : AnalyticAt ℂ F₀ 0 := by dsimp [F₀]; fun_prop
    have hnhd1 : ((fun w : ℂ => (1 + Complex.I) * w) ⁻¹' (↑L₀.lattice \ {(0 : ℂ)})ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun w : ℂ => (1 + Complex.I) * w) 0 := by fun_prop
      have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
      exact hc.preimage_mem_nhds (h0.symm ▸ L₀.compl_lattice_diff_singleton_mem_nhds 0)
    have heq : (rel1pI * id ^ 2) =ᶠ[𝓝 0] F₀ := by
      filter_upwards [L₀.compl_lattice_diff_singleton_mem_nhds 0, hnhd1] with w hw1 hw2
      by_cases hw0 : w = 0
      · subst hw0; simp [rel1pI, F₀]
      · have hmw0 : (1 + Complex.I) * w ≠ 0 := mul_ne_zero h1pI_ne hw0
        have hm_not : (1 + Complex.I) * w ∉ L₀.lattice := fun hm => hw2 ⟨hm, hmw0⟩
        have hp1 : ℘[L₀] w = ℘[L₀ - (0 : ℂ)] w + 1 / w ^ 2 := by
          have := L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
          dsimp at this; rw [← this]; simp
        have hp2 : ℘[L₀] ((1 + Complex.I) * w) =
            ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * w) + 1 / (2 * Complex.I * w ^ 2) := by
          have := L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ ((1 + Complex.I) * w)
          dsimp at this; rw [← this]
          have hsq : ((1 + Complex.I) * w) ^ 2 = 2 * Complex.I * w ^ 2 := by
            rw [mul_pow, h1pI_sq]
          simp [hsq]
        dsimp [rel1pI, F₀]
        rw [if_neg hm_not, hp1, hp2]
        field_simp [hw0, Complex.I_ne_zero]; ring
    have hF₀_0 : F₀ 0 = 0 := by simp [F₀]
    let A : ℂ → ℂ := fun w => 2 * Complex.I * ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * w) - ℘[L₀ - (0 : ℂ)] w
    let B : ℂ → ℂ := fun w => w ^ 2 * ℘[L₀ - (0 : ℂ)] w + 1
    let A' : ℂ → ℂ := fun w =>
      2 * Complex.I * (1 + Complex.I) * ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * w) - ℘'[L₀ - (0 : ℂ)] w
    let B' : ℂ → ℂ := fun w => 2 * w * ℘[L₀ - (0 : ℂ)] w + w ^ 2 * ℘'[L₀ - (0 : ℂ)] w
    let F₀' : ℂ → ℂ := fun w => A' w * B w + A w * B' w + (L₀.g₂ / 2) * w
    have hF₀_deriv_ev : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt F₀ (F₀' w) w := by
      filter_upwards [L₀.compl_lattice_diff_singleton_mem_nhds 0, hnhd1] with w hw1 hw2
      have hd_p : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] w) w := by
        rw [← L₀.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw1]
        exact (L₀.analyticOnNhd_weierstrassPExcept 0 w hw1).differentiableAt.hasDerivAt
      have hd_pm : HasDerivAt (fun u => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u))
          ((1 + Complex.I) * ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * w)) w := by
        have hbase : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * w))
            ((1 + Complex.I) * w) := by
          rw [← L₀.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw2]
          exact (L₀.analyticOnNhd_weierstrassPExcept 0 _ hw2).differentiableAt.hasDerivAt
        convert hbase.comp w ((hasDerivAt_id w).const_mul (1 + Complex.I)) using 1; ring
      have hdA : HasDerivAt A (A' w) w := by
        dsimp [A, A']; convert (hd_pm.const_mul (2 * Complex.I)).sub hd_p using 1; ring
      have hdB : HasDerivAt B (B' w) w := by
        dsimp [B, B']; convert ((hasDerivAt_pow 2 w).mul hd_p).add_const (1 : ℂ) using 1; ring
      have hdC : HasDerivAt (fun u => (L₀.g₂ / 4) * u ^ 2) ((L₀.g₂ / 2) * w) w := by
        convert ((hasDerivAt_pow 2 w).const_mul (L₀.g₂ / 4)) using 1; ring
      change HasDerivAt (fun u => A u * B u + (L₀.g₂ / 4) * u ^ 2) _ w
      exact (hdA.mul hdB).add hdC
    have hd_eq : deriv F₀ =ᶠ[𝓝 0] F₀' := hF₀_deriv_ev.mono fun w hw => hw.deriv
    have hA0 : A 0 = 0 := by simp [A]
    have hA'0 : A' 0 = 0 := by simp [A']
    have hB0 : B 0 = 1 := by simp [B]
    have hB'0 : B' 0 = 0 := by simp [B']
    have hF₀_1 : deriv F₀ 0 = 0 := by
      rw [hd_eq.eq_of_nhds]; dsimp [F₀']; rw [hA0, hA'0, hB0, hB'0]; ring
    have hF₀_2 : deriv (deriv F₀) 0 = 0 := by
      rw [hd_eq.deriv_eq]
      have haP : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] 0 := hP0_an
      have haP' : AnalyticAt ℂ ℘'[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_derivWeierstrassPExcept 0
      have hd_p0 : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] 0) 0 := by
        rw [← L₀.deriv_weierstrassPExcept_same 0]; exact haP.differentiableAt.hasDerivAt
      have hd_p'0 : HasDerivAt ℘'[L₀ - (0 : ℂ)] (deriv ℘'[L₀ - (0 : ℂ)] 0) 0 :=
        haP'.differentiableAt.hasDerivAt
      have hd_p'm0 : HasDerivAt (fun w => ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * w))
          ((1 + Complex.I) * deriv ℘'[L₀ - (0 : ℂ)] 0) 0 := by
        have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
        have hb : HasDerivAt ℘'[L₀ - (0 : ℂ)] (deriv ℘'[L₀ - (0 : ℂ)] 0) ((1 + Complex.I) * 0) := by
          rw [h0]; exact hd_p'0
        convert hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (1 + Complex.I)) using 1; ring
      have hdA'0 : HasDerivAt A'
          ((2 * Complex.I * (1 + Complex.I) ^ 2 - 1) * deriv ℘'[L₀ - (0 : ℂ)] 0) 0 := by
        dsimp [A']
        convert (hd_p'm0.const_mul (2 * Complex.I * (1 + Complex.I))).sub hd_p'0 using 1; ring
      have hdA0 : HasDerivAt A (A' 0) 0 := by
        dsimp [A, A']
        have hpm0 : HasDerivAt (fun u => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u))
            ((1 + Complex.I) * ℘'[L₀ - (0 : ℂ)] 0) 0 := by
          have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
          have hb : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] 0) ((1 + Complex.I) * 0) := by
            rw [h0]; exact hd_p0
          convert hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (1 + Complex.I)) using 1; ring
        convert (hpm0.const_mul (2 * Complex.I)).sub hd_p0 using 1; simp
      have hdB0 : HasDerivAt B (B' 0) 0 := by
        dsimp [B, B']; convert ((hasDerivAt_pow 2 (0 : ℂ)).mul hd_p0).add_const (1 : ℂ) using 1; ring
      have hdB'0 : HasDerivAt B' 0 0 := by
        dsimp [B']
        convert (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul hd_p0).add
          ((hasDerivAt_pow 2 (0 : ℂ)).mul hd_p'0) using 1
        simp
      have hdC'0 : HasDerivAt (fun w => (L₀.g₂ / 2) * w) (L₀.g₂ / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (L₀.g₂ / 2)
      have htot := ((hdA'0.mul hdB0).add (hdA0.mul hdB'0)).add hdC'0
      change HasDerivAt F₀' _ 0 at htot
      rw [htot.deriv, hA0, hA'0, hB0, hB'0, h1pI_sq,
        L₀.deriv_derivWeierstrassPExcept_self 0, L₀.sumInvPow_zero]
      unfold PeriodPair.g₂
      apply Complex.ext <;> (simp; try ring)
    exact analyticAt_zero_of_mul_sq_eventuallyEq (by simp [rel1pI]) hF₀_an heq hF₀_0 hF₀_1 hF₀_2
  -- Step 2: Analyticity at `z₁ = (1 + i) / 2`
  have hanz₁ : AnalyticAt ℂ rel1pI z₁ := by
    let g₁ : ℂ → ℂ := fun u => rel1pI (z₁ + u)
    suffices hg₁_an : AnalyticAt ℂ g₁ 0 by
      have hcomp : AnalyticAt ℂ (fun w => g₁ (w - z₁)) z₁ := by
        have ha : AnalyticAt ℂ g₁ (z₁ - z₁) := by rw [sub_self]; exact hg₁_an
        exact ha.comp (f := fun w => w - z₁) (by fun_prop)
      refine hcomp.congr (Eventually.of_forall fun w => ?_)
      dsimp [g₁]; rw [add_sub_cancel]
    let F₁ : ℂ → ℂ := fun u =>
      (2 * Complex.I * u ^ 2 * ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u) + 1) * ℘[L₀] (z₁ + u) -
        u ^ 2 * ℘[L₀] (z₁ + u) ^ 2 + (L₀.g₂ / 4) * u ^ 2
    have hP0_comp_an : AnalyticAt ℂ (fun u => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u)) 0 := by
      have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
      have ha : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * (0 : ℂ)) :=
        h0.symm ▸ L₀.analyticAt_weierstrassPExcept 0
      exact ha.comp (f := fun u => (1 + Complex.I) * u) (by fun_prop)
    have hPz₁_an : AnalyticAt ℂ (fun u => ℘[L₀] (z₁ + u)) 0 := by
      have ha : AnalyticAt ℂ ℘[L₀] (z₁ + 0) := by
        rw [add_zero]; exact L₀.analyticOnNhd_weierstrassP z₁ hz₁_not
      exact ha.comp (f := fun u => z₁ + u) (by fun_prop)
    have hF₁_an : AnalyticAt ℂ F₁ 0 := by dsimp [F₁]; fun_prop
    have hnhd1 : ((fun u : ℂ => (1 + Complex.I) * u) ⁻¹' (↑L₀.lattice \ {(0 : ℂ)})ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun u : ℂ => (1 + Complex.I) * u) 0 := by fun_prop
      have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
      exact hc.preimage_mem_nhds (h0.symm ▸ L₀.compl_lattice_diff_singleton_mem_nhds 0)
    have hnhd2 : ((fun u : ℂ => z₁ + u) ⁻¹' (↑L₀.lattice)ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun u : ℂ => z₁ + u) 0 := by fun_prop
      have h0 : z₁ + (0 : ℂ) = z₁ := add_zero _
      exact hc.preimage_mem_nhds (h0.symm ▸ L₀.isClosed_lattice.isOpen_compl.mem_nhds hz₁_not)
    have hz₁_mul : ∀ u : ℂ, (1 + Complex.I) * (z₁ + u) = (1 + Complex.I) * u + Complex.I := by
      intro u; dsimp [z₁]; apply Complex.ext <;> (simp; try ring)
    have hz₁_I : (1 + Complex.I) * z₁ = Complex.I := by
      dsimp [z₁]; apply Complex.ext <;> (simp; try ring)
    have heq : (g₁ * id ^ 2) =ᶠ[𝓝 0] F₁ := by
      filter_upwards [hnhd1, hnhd2] with u hu1 hu2
      by_cases hu0 : u = 0
      · subst hu0
        dsimp [g₁, rel1pI, F₁]
        rw [add_zero, hz₁_I, if_pos hI_lat, hPz₁']
        ring
      · have hmu0 : (1 + Complex.I) * u ≠ 0 := mul_ne_zero h1pI_ne hu0
        have hm_not : (1 + Complex.I) * u ∉ L₀.lattice := fun hm => hu1 ⟨hm, hmu0⟩
        have hm_shift_not : (1 + Complex.I) * (z₁ + u) ∉ L₀.lattice := by
          rw [hz₁_mul]
          exact mt (L₀.lattice.toAddSubgroup.add_mem_cancel_right hI_lat).mp hm_not
        have hp2 : ℘[L₀] ((1 + Complex.I) * (z₁ + u)) =
            ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u) + 1 / (2 * Complex.I * u ^ 2) := by
          rw [hz₁_mul, L₀.weierstrassP_add_coe _ ⟨Complex.I, hI_lat⟩]
          have := L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ ((1 + Complex.I) * u)
          dsimp at this; rw [← this]
          have hsq : ((1 + Complex.I) * u) ^ 2 = 2 * Complex.I * u ^ 2 := by
            rw [mul_pow, h1pI_sq]
          simp [hsq]
        dsimp [g₁, rel1pI, F₁]
        rw [if_neg hm_shift_not, hp2]
        field_simp [hu0, Complex.I_ne_zero]
    have hg₁_0 : g₁ 0 = 0 := by
      dsimp [g₁, rel1pI]; rw [add_zero, hz₁_I, if_pos hI_lat]
    have hF₁_0 : F₁ 0 = 0 := by dsimp [F₁]; rw [add_zero, hPz₁']; ring
    let C : ℂ → ℂ := fun u => 2 * Complex.I * u ^ 2 * ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u) + 1
    let D : ℂ → ℂ := fun u => ℘[L₀] (z₁ + u)
    let C' : ℂ → ℂ := fun u =>
      4 * Complex.I * u * ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * u) +
        2 * Complex.I * (1 + Complex.I) * u ^ 2 * ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * u)
    let D' : ℂ → ℂ := fun u => ℘'[L₀] (z₁ + u)
    let F₁' : ℂ → ℂ := fun u =>
      C' u * D u + C u * D' u - (2 * u * D u ^ 2 + 2 * u ^ 2 * D u * D' u) + (L₀.g₂ / 2) * u
    have hF₁_deriv_ev : ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt F₁ (F₁' u) u := by
      filter_upwards [hnhd1, hnhd2] with u hu1 hu2
      have hd_pm : HasDerivAt (fun v => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * v))
          ((1 + Complex.I) * ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * u)) u := by
        have hb : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * u))
            ((1 + Complex.I) * u) := by
          rw [← L₀.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hu1]
          exact (L₀.analyticOnNhd_weierstrassPExcept 0 _ hu1).differentiableAt.hasDerivAt
        convert hb.comp u ((hasDerivAt_id u).const_mul (1 + Complex.I)) using 1; ring
      have hdC : HasDerivAt C (C' u) u := by
        dsimp [C, C']
        convert (((hasDerivAt_pow 2 u).const_mul (2 * Complex.I)).mul hd_pm).add_const (1 : ℂ) using 1
        ring
      have hdD : HasDerivAt D (D' u) u := by
        dsimp [D, D']
        have hb : HasDerivAt ℘[L₀] (℘'[L₀] (z₁ + u)) (z₁ + u) := by
          rw [← L₀.deriv_weierstrassP]
          exact (L₀.analyticOnNhd_weierstrassP (z₁ + u) hu2).differentiableAt.hasDerivAt
        simpa using hb.comp u ((hasDerivAt_id u).const_add z₁)
      have hdE : HasDerivAt (fun v => v ^ 2 * D v ^ 2)
          (2 * u * D u ^ 2 + 2 * u ^ 2 * D u * D' u) u := by
        convert (hasDerivAt_pow 2 u).mul (hdD.pow 2) using 1; dsimp; ring
      have hdG : HasDerivAt (fun v => (L₀.g₂ / 4) * v ^ 2) ((L₀.g₂ / 2) * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (L₀.g₂ / 4)) using 1; ring
      change HasDerivAt (fun v => C v * D v - v ^ 2 * D v ^ 2 + (L₀.g₂ / 4) * v ^ 2) _ u
      exact ((hdC.mul hdD).sub hdE).add hdG
    have hd_eq1 : deriv F₁ =ᶠ[𝓝 0] F₁' := hF₁_deriv_ev.mono fun u hu => hu.deriv
    have hC0 : C 0 = 1 := by simp [C]
    have hC'0 : C' 0 = 0 := by simp [C']
    have hD0 : D 0 = 0 := by dsimp [D]; rw [add_zero, hPz₁']
    have hD'0 : D' 0 = 0 := by dsimp [D']; rw [add_zero, hP'z₁']
    have hF₁_1 : deriv F₁ 0 = 0 := by
      rw [hd_eq1.eq_of_nhds]; dsimp [F₁']; rw [hC0, hC'0, hD0, hD'0]; ring
    have hF₁_2 : deriv (deriv F₁) 0 = 0 := by
      rw [hd_eq1.deriv_eq]
      have haP : AnalyticAt ℂ ℘[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_weierstrassPExcept 0
      have haP' : AnalyticAt ℂ ℘'[L₀ - (0 : ℂ)] 0 := L₀.analyticAt_derivWeierstrassPExcept 0
      have hd_pm0 : HasDerivAt (fun v => ℘[L₀ - (0 : ℂ)] ((1 + Complex.I) * v))
          ((1 + Complex.I) * ℘'[L₀ - (0 : ℂ)] 0) 0 := by
        have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
        have hb : HasDerivAt ℘[L₀ - (0 : ℂ)] (℘'[L₀ - (0 : ℂ)] 0) ((1 + Complex.I) * 0) := by
          rw [h0, ← L₀.deriv_weierstrassPExcept_same 0]; exact haP.differentiableAt.hasDerivAt
        convert hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (1 + Complex.I)) using 1; ring
      have hd_p'm0 : HasDerivAt (fun v => ℘'[L₀ - (0 : ℂ)] ((1 + Complex.I) * v))
          ((1 + Complex.I) * deriv ℘'[L₀ - (0 : ℂ)] 0) 0 := by
        have h0 : (1 + Complex.I) * (0 : ℂ) = 0 := mul_zero _
        have hb : HasDerivAt ℘'[L₀ - (0 : ℂ)] (deriv ℘'[L₀ - (0 : ℂ)] 0) ((1 + Complex.I) * 0) := by
          rw [h0]; exact haP'.differentiableAt.hasDerivAt
        convert hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (1 + Complex.I)) using 1; ring
      have hdC'0 : HasDerivAt C' 0 0 := by
        dsimp [C']
        convert (((hasDerivAt_id (0 : ℂ)).const_mul (4 * Complex.I)).mul hd_pm0).add
          (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (2 * Complex.I * (1 + Complex.I))).mul hd_p'm0) using 1
        simp
      have hdC0 : HasDerivAt C (C' 0) 0 := by
        dsimp [C, C']
        convert (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (2 * Complex.I)).mul hd_pm0).add_const (1 : ℂ) using 1
        simp
      have hdD0 : HasDerivAt D (D' 0) 0 := by
        dsimp [D, D']
        have hb : HasDerivAt ℘[L₀] (℘'[L₀] (z₁ + 0)) (z₁ + 0) := by
          rw [add_zero, ← L₀.deriv_weierstrassP]
          exact (L₀.analyticOnNhd_weierstrassP z₁ hz₁_not).differentiableAt.hasDerivAt
        simpa using hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z₁)
      have hdD'0 : HasDerivAt D' (deriv ℘'[L₀] z₁) 0 := by
        dsimp [D']
        have hb : HasDerivAt ℘'[L₀] (deriv ℘'[L₀] (z₁ + 0)) (z₁ + 0) := by
          rw [add_zero]
          exact (L₀.analyticOnNhd_derivWeierstrassP z₁ hz₁_not).differentiableAt.hasDerivAt
        simpa using hb.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z₁)
      have hdE'0 : HasDerivAt (fun u => 2 * u * D u ^ 2 + 2 * u ^ 2 * D u * D' u) 0 0 := by
        convert ((((hasDerivAt_id (0 : ℂ)).const_mul 2).mul (hdD0.pow 2)).add
          ((((hasDerivAt_pow 2 (0 : ℂ)).const_mul 2).mul hdD0).mul hdD'0)) using 1
        simp [hD0]
      have hdG'0 : HasDerivAt (fun u => (L₀.g₂ / 2) * u) (L₀.g₂ / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (L₀.g₂ / 2)
      have htot := (((hdC'0.mul hdD0).add (hdC0.mul hdD'0)).sub hdE'0).add hdG'0
      change HasDerivAt F₁' _ 0 at htot
      rw [htot.deriv, hC0, hC'0, hD0, hD'0, unitSquare_deriv_derivWeierstrassP hz₁_not, hPz₁']
      ring
    exact analyticAt_zero_of_mul_sq_eventuallyEq hg₁_0 hF₁_an heq hF₁_0 hF₁_1 hF₁_2
  -- Step 3: Analytic everywhere on `ℂ`, hence `0` by Liouville
  have han_all : ∀ x : ℂ, AnalyticAt ℂ rel1pI x := by
    intro x
    by_cases hmx : (1 + Complex.I) * x ∈ L₀.lattice
    · rcases unitSquare_mul_one_add_I_mem_iff.mp hmx with hx | hxz₁
      · have h0 := han0
        rw [← sub_self x] at h0
        convert h0.comp (f := fun w => w - x) (by fun_prop) using 1
        ext w; dsimp
        have := hper (w - x) ⟨x, hx⟩
        rwa [sub_add_cancel] at this
      · have h1 : AnalyticAt ℂ rel1pI (z₁ + (x - x)) := by rw [sub_self, add_zero]; exact hanz₁
        convert h1.comp (f := fun w => z₁ + (w - x)) (by fun_prop) using 1
        ext w; dsimp
        have hrew : z₁ + (w - x) = w - (x - z₁) := by ring
        rw [hrew]
        have := hper (w - (x - z₁)) ⟨x - z₁, hxz₁⟩
        rwa [sub_add_cancel] at this
    · have hx_not : x ∉ L₀.lattice := mt unitSquare_mul_one_add_I_mem hmx
      have ha : AnalyticAt ℂ
          (fun w => 2 * Complex.I * ℘[L₀] ((1 + Complex.I) * w) * ℘[L₀] w -
            ℘[L₀] w ^ 2 + L₀.g₂ / 4) x := by
        have h1 := L₀.analyticOnNhd_weierstrassP x hx_not
        have h2 : AnalyticAt ℂ (fun w => ℘[L₀] ((1 + Complex.I) * w)) x :=
          (L₀.analyticOnNhd_weierstrassP ((1 + Complex.I) * x) hmx).comp
            (f := fun w => (1 + Complex.I) * w) (by fun_prop)
        fun_prop
      have hnhd_m : ((fun w : ℂ => (1 + Complex.I) * w) ⁻¹' (↑L₀.lattice)ᶜ) ∈ 𝓝 x := by
        have hc : ContinuousAt (fun w : ℂ => (1 + Complex.I) * w) x := by fun_prop
        exact hc.preimage_mem_nhds (L₀.isClosed_lattice.isOpen_compl.mem_nhds hmx)
      refine ha.congr ?_
      filter_upwards [hnhd_m] with w hw
      have hw_not : (1 + Complex.I) * w ∉ L₀.lattice := hw
      dsimp [rel1pI]; rw [if_neg hw_not]
  have hdiff : Differentiable ℂ rel1pI := fun x => (han_all x).differentiableAt
  have hzero : rel1pI z = 0 := by
    refine (hdiff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L₀.lattice rel1pI hdiff.continuous
        fun w l hl => hper w ⟨l, hl⟩).isBounded z 0).trans ?_
    simp [rel1pI]
  dsimp [rel1pI] at hzero
  rwa [if_neg hz] at hzero

/-- Half-period constant `e₁ = ℘(1 / 2)` on `(1, i)`. -/
def unitSquareE1 : ℂ := ℘[L₀] (1 / 2)

/-- `L₀.g₂ = 4 * e₁²`, `L₀.g₂ ≠ 0`, `e₁ ≠ 0`, `star e₁ = e₁`, and `℘(z) = 0 ⟹ (1 + i) z ∈ ℤ[i]`. -/
lemma unitSquare_g2_and_e1_ne_zero :
    L₀.g₂ = 4 * unitSquareE1 ^ 2 ∧
    L₀.g₂ ≠ 0 ∧
    unitSquareE1 ≠ 0 ∧
    star unitSquareE1 = unitSquareE1 ∧
    (∀ z : ℂ, ℘[L₀] z = 0 → (1 + Complex.I) * z ∈ L₀.lattice) := by
  rcases unitSquare_halfPeriod_zeros with ⟨h12_not, hz₁_not, hPz₁, _, _⟩
  let z₁ : ℂ := (1 + Complex.I) / 2
  have hm12 : (1 + Complex.I) * (1 / 2 : ℂ) = z₁ := by dsimp [z₁]; ring
  have hm12_not : (1 + Complex.I) * (1 / 2 : ℂ) ∉ L₀.lattice := hm12.symm ▸ hz₁_not
  have hrel12 := unitSquare_endomorphism_one_add_I hm12_not
  rw [hm12, show ℘[L₀] z₁ = 0 from hPz₁] at hrel12
  have hg2_eq : L₀.g₂ = 4 * unitSquareE1 ^ 2 := by
    dsimp [unitSquareE1]; linear_combination 4 * hrel12
  have hg2_ne : L₀.g₂ ≠ 0 := by
    intro hg0
    have h1pI_ne : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
    let u : ℕ → ℂ := fun k => z₁ / (1 + Complex.I) ^ k
    have hu_prop : ∀ k : ℕ, u k ∉ L₀.lattice ∧ ℘[L₀] (u k) = 0 ∧ u k ≠ 0 := by
      intro k
      induction k with
      | zero =>
          dsimp [u]
          rw [pow_zero, div_one]
          refine ⟨hz₁_not, hPz₁, ?_⟩
          dsimp [z₁]; intro h0; have := congr_arg Complex.re h0; simp at this
      | succ k ih =>
          have hmul : (1 + Complex.I) * u (k + 1) = u k := by
            dsimp [u]; rw [pow_succ']; field_simp [h1pI_ne]
          have hnot_lat : u (k + 1) ∉ L₀.lattice := fun hm =>
            ih.1 (hmul ▸ unitSquare_mul_one_add_I_mem hm)
          have hrel := unitSquare_endomorphism_one_add_I (z := u (k + 1)) (hmul.symm ▸ ih.1)
          rw [hmul, ih.2.1, hg0] at hrel
          have hp0 : ℘[L₀] (u (k + 1)) = 0 := by
            apply eq_zero_of_pow_eq_zero (n := 2); linear_combination -hrel
          have hne0 : u (k + 1) ≠ 0 := by
            dsimp [u]
            refine div_ne_zero ?_ (pow_ne_zero (k + 1) h1pI_ne)
            dsimp [z₁]; intro h0; have := congr_arg Complex.re h0; simp at this
          exact ⟨hnot_lat, hp0, hne0⟩
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      have hnorm_lt : ‖(1 + Complex.I : ℂ)⁻¹‖ < 1 := by
        rw [norm_inv]
        have hmk : (1 + Complex.I : ℂ) = ⟨1, 1⟩ := by apply Complex.ext <;> simp
        have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, hmk, Complex.normSq_mk]; norm_num
        have hgt1 : 1 < ‖(1 + Complex.I : ℂ)‖ := by
          nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
        exact inv_lt_one_of_one_lt₀ hgt1
      have hpow0 : Tendsto (fun k : ℕ => ((1 + Complex.I : ℂ)⁻¹) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt
      have hrew : u = fun k : ℕ => z₁ * ((1 + Complex.I : ℂ)⁻¹) ^ k := by
        ext k; dsimp [u]; rw [inv_pow, div_eq_mul_inv]
      rw [hrew]
      simpa using hpow0.const_mul z₁
    have hlim0 : Tendsto (fun k : ℕ => (u k) ^ 2 * ℘[L₀] (u k)) atTop (𝓝 0) := by
      have h0 : (fun k : ℕ => (u k) ^ 2 * ℘[L₀] (u k)) = fun _ => 0 := by
        ext k; rw [(hu_prop k).2.1, mul_zero]
      rw [h0]; exact tendsto_const_nhds
    have hlim1 : Tendsto (fun k : ℕ => (u k) ^ 2 * ℘[L₀] (u k)) atTop (𝓝 1) := by
      have hform : ∀ k : ℕ, (u k) ^ 2 * ℘[L₀] (u k) = (u k) ^ 2 * ℘[L₀ - (0 : ℂ)] (u k) + 1 := by
        intro k
        have := L₀.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem _) (u k)
        rw [if_neg (hu_prop k).2.2] at this
        simpa using this
      simp_rw [hform]
      have hc : ContinuousAt (fun w : ℂ => w ^ 2 * ℘[L₀ - (0 : ℂ)] w + 1) 0 := by
        have := (L₀.analyticAt_weierstrassPExcept 0).continuousAt
        fun_prop
      simpa using hc.tendsto.comp hu_tendsto
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
  have he1_ne : unitSquareE1 ≠ 0 := by
    intro h0; apply hg2_ne; rw [hg2_eq, h0]; ring
  have he1_star : star unitSquareE1 = unitSquareE1 := by
    unfold unitSquareE1
    rw [← unitSquare_weierstrass_symmetries.2.2.1]
    congr 1; norm_num
  refine ⟨hg2_eq, hg2_ne, he1_ne, he1_star, fun z hPz => ?_⟩
  by_contra hnot
  have hrel := unitSquare_endomorphism_one_add_I hnot
  rw [hPz] at hrel
  apply hg2_ne
  linear_combination 4 * hrel

/-- Normalized lemniscatic abscissa `X(z) = ℘(z) / e₁` on `ℂ / ℤ[i]`. -/
def weierX (z : ℂ) : ℂ := ℘[L₀] z / unitSquareE1

/-- Scale factor `s_Y` satisfying `s_Y² = 4 e₁³` (real when `e₁ > 0`, pure imaginary when `e₁ < 0`). -/
def weierYScale : ℂ :=
  if 0 ≤ unitSquareE1.re then
    2 * unitSquareE1 * (Real.sqrt unitSquareE1.re : ℂ)
  else
    2 * unitSquareE1 * Complex.I * (Real.sqrt (-unitSquareE1.re) : ℂ)

/-- Normalized lemniscatic ordinate `Y(z) = ℘'(z) / weierYScale` satisfying `Y(z)² = X(z)³ - X(z)`. -/
def weierY (z : ℂ) : ℂ := ℘'[L₀] z / weierYScale

private lemma weierYScale_sq_and_ne_zero :
    weierYScale ^ 2 = 4 * unitSquareE1 ^ 3 ∧ weierYScale ≠ 0 := by
  rcases unitSquare_g2_and_e1_ne_zero with ⟨_, _, he1_ne, he1_star, _⟩
  have he1_real : unitSquareE1 = (unitSquareE1.re : ℂ) := by
    apply Complex.ext
    · simp
    · have him := congr_arg Complex.im he1_star
      simp at him ⊢
      linarith
  have hsq : weierYScale ^ 2 = 4 * unitSquareE1 ^ 3 := by
    unfold weierYScale
    by_cases hre : 0 ≤ unitSquareE1.re
    · rw [if_pos hre]
      have hs : (Real.sqrt unitSquareE1.re : ℂ) ^ 2 = unitSquareE1 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hre, ← he1_real]
      calc (2 * unitSquareE1 * (Real.sqrt unitSquareE1.re : ℂ)) ^ 2
          = 4 * unitSquareE1 ^ 2 * (Real.sqrt unitSquareE1.re : ℂ) ^ 2 := by ring
        _ = 4 * unitSquareE1 ^ 3 := by rw [hs]; ring
    · rw [if_neg hre]
      have hneg : 0 ≤ -unitSquareE1.re := by linarith
      have hs : (Real.sqrt (-unitSquareE1.re) : ℂ) ^ 2 = -unitSquareE1 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hneg]
        push_cast; rw [← he1_real]
      calc (2 * unitSquareE1 * Complex.I * (Real.sqrt (-unitSquareE1.re) : ℂ)) ^ 2
          = 4 * unitSquareE1 ^ 2 * Complex.I ^ 2 * (Real.sqrt (-unitSquareE1.re) : ℂ) ^ 2 := by ring
        _ = 4 * unitSquareE1 ^ 3 := by rw [Complex.I_sq, hs]; ring
  refine ⟨hsq, fun h0 => ?_⟩
  have h3 : 4 * unitSquareE1 ^ 3 = 0 := by rw [← hsq, h0, zero_pow (by decide)]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 he1_ne) h3

/-- Complete normalized lemniscatic Weierstrass curve laws for `(weierX, weierY)` on `ℂ / ℤ[i]`. -/
lemma weierXY_lemniscatic_laws :
    (∀ z : ℂ, z ∉ L₀.lattice → weierY z ^ 2 = weierX z ^ 3 - weierX z) ∧
    (∀ z : ℂ, ∀ l : L₀.lattice, weierX (z + l.1) = weierX z ∧ weierY (z + l.1) = weierY z) ∧
    (∀ z : ℂ, weierX (-z) = weierX z ∧ weierY (-z) = -weierY z) ∧
    (∀ z : ℂ, weierX (Complex.I * z) = -weierX z ∧ weierY (Complex.I * z) = Complex.I * weierY z) ∧
    (∀ z : ℂ, weierX (star z) = star (weierX z)) ∧
    (∀ z : ℂ, (1 + Complex.I) * z ∉ L₀.lattice →
      weierX ((1 + Complex.I) * z) = (weierX z ^ 2 - 1) / (2 * Complex.I * weierX z) ∧
      weierX ((1 + Complex.I) * z) ^ 2 = lemPhi (weierX z ^ 2)) ∧
    weierX ((-1 + Complex.I) / 4) = Complex.I ∧
    (∀ z : ℂ, z ∉ L₀.lattice → weierX z ^ 2 + 1 = 0 →
      (2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) := by
  rcases unitSquare_g2_and_e1_ne_zero with ⟨hg2_eq, _, he1_ne, he1_star, hzero_lat⟩
  rcases weierYScale_sq_and_ne_zero with ⟨hs_sq, hs_ne⟩
  rcases unitSquare_weierstrass_symmetries with ⟨hPI, hP'I, hPstar, _, hg3_0, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    dsimp [weierX, weierY]
    rw [div_pow, hs_sq, L₀.derivWeierstrassP_sq z hz, hg2_eq, hg3_0, sub_zero]
    field_simp [he1_ne]
  · intro z l
    dsimp [weierX, weierY]
    rw [L₀.weierstrassP_add_coe z l, L₀.derivWeierstrassP_add_coe z l]
    exact ⟨rfl, rfl⟩
  · intro z
    dsimp [weierX, weierY]
    rw [L₀.weierstrassP_neg, L₀.derivWeierstrassP_neg, neg_div]
    exact ⟨rfl, rfl⟩
  · intro z
    dsimp [weierX, weierY]
    rw [hPI, hP'I, neg_div, mul_div_assoc]
    exact ⟨rfl, rfl⟩
  · intro z
    unfold weierX
    rw [star_div₀, hPstar, he1_star]
  · intro z hz
    have hX_ne : weierX z ≠ 0 := by
      dsimp [weierX]; exact div_ne_zero (fun h0 => hz (hzero_lat z h0)) he1_ne
    have hrel := unitSquare_endomorphism_one_add_I hz
    rw [hg2_eq] at hrel
    have h1 : weierX ((1 + Complex.I) * z) = (weierX z ^ 2 - 1) / (2 * Complex.I * weierX z) := by
      have h2I_ne : 2 * Complex.I * weierX z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hX_ne
      rw [eq_div_iff h2I_ne]
      dsimp [weierX]
      apply mul_right_cancel₀ (pow_ne_zero 2 he1_ne)
      field_simp [he1_ne]
      linear_combination hrel
    refine ⟨h1, ?_⟩
    rw [h1]; unfold lemPhi
    have h2I_ne : 2 * Complex.I * weierX z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hX_ne
    have h4X_ne : 4 * weierX z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hX_ne)
    rw [div_pow, show (2 * Complex.I * weierX z) ^ 2 = -4 * weierX z ^ 2 by
      calc (2 * Complex.I * weierX z) ^ 2 = 4 * Complex.I ^ 2 * weierX z ^ 2 := by ring
        _ = -4 * weierX z ^ 2 := by rw [Complex.I_sq]; ring]
    field_simp [h4X_ne]
  · -- `weierX ((-1 + I) / 4) = I`
    let z₀ : ℂ := (-1 + Complex.I) / 4
    have hmz₀ : (1 + Complex.I) * z₀ = (1 / 2 : ℂ) + (-1 : ℂ) := by
      dsimp [z₀]; apply Complex.ext <;> (simp; try ring)
    have h12_not := unitSquare_halfPeriod_zeros.1
    have hneg1_lat : (-1 : ℂ) ∈ L₀.lattice := L₀.lattice.neg_mem L₀.ω₁_mem_lattice
    have hmz₀_not : (1 + Complex.I) * z₀ ∉ L₀.lattice := by
      rw [hmz₀]
      exact mt (L₀.lattice.toAddSubgroup.add_mem_cancel_right hneg1_lat).mp h12_not
    have hX_m : weierX ((1 + Complex.I) * z₀) = 1 := by
      dsimp [weierX]
      rw [hmz₀, L₀.weierstrassP_add_coe (1 / 2) ⟨-1, hneg1_lat⟩]
      exact div_self he1_ne
    have hrel := unitSquare_endomorphism_one_add_I hmz₀_not
    rw [hg2_eq] at hrel
    have hX_eq : -(weierX z₀ - Complex.I) ^ 2 = 0 := by
      have hdiv : (2 * Complex.I * ℘[L₀] ((1 + Complex.I) * z₀) * ℘[L₀] z₀ -
          ℘[L₀] z₀ ^ 2 + 4 * unitSquareE1 ^ 2 / 4) / unitSquareE1 ^ 2 = 0 := by
        rw [hrel, zero_div]
      have hrew : (2 * Complex.I * ℘[L₀] ((1 + Complex.I) * z₀) * ℘[L₀] z₀ -
          ℘[L₀] z₀ ^ 2 + 4 * unitSquareE1 ^ 2 / 4) / unitSquareE1 ^ 2 =
          2 * Complex.I * weierX ((1 + Complex.I) * z₀) * weierX z₀ - weierX z₀ ^ 2 + 1 := by
        dsimp [weierX]; field_simp [he1_ne]
      rw [hrew, hX_m] at hdiv
      calc -(weierX z₀ - Complex.I) ^ 2
          = 2 * Complex.I * 1 * weierX z₀ - weierX z₀ ^ 2 - Complex.I ^ 2 := by ring
        _ = 0 := by rw [Complex.I_sq]; linear_combination hdiv
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (neg_eq_zero.mp hX_eq))
  · -- Zero characterization of `weierX z ^ 2 + 1 = 0` (`z ∉ L₀.lattice`)
    intro z hz hXsq
    have hX_ne : weierX z ≠ 0 := fun h0 => by rw [h0] at hXsq; norm_num at hXsq
    have hmz_not : (1 + Complex.I) * z ∉ L₀.lattice := fun hm =>
      hX_ne (by
        rcases unitSquare_mul_one_add_I_mem_iff.mp hm with h1 | h2
        · exact False.elim (hz h1)
        · dsimp [weierX]
          have : z = (1 + Complex.I) / 2 + (z - (1 + Complex.I) / 2) := by ring
          rw [this, L₀.weierstrassP_add_coe _ ⟨_, h2⟩, unitSquare_halfPeriod_zeros.2.2.1, zero_div])
    have h2z_not : 2 * z ∉ L₀.lattice := by
      intro h2z
      rcases unitSquare_mem_lattice_iff.mp h2z with ⟨m, n, hmn⟩
      let qm : ℤ := m / 2
      let rm : ℤ := m % 2
      let qn : ℤ := n / 2
      let rn : ℤ := n % 2
      have hm_split : m = 2 * qm + rm ∧ (rm = 0 ∨ rm = 1) := ⟨by dsimp [qm, rm]; omega, by dsimp [rm]; omega⟩
      have hn_split : n = 2 * qn + rn ∧ (rn = 0 ∨ rn = 1) := ⟨by dsimp [qn, rn]; omega, by dsimp [rn]; omega⟩
      have hz_form : z = ((rm : ℂ) / 2 + (rn : ℂ) / 2 * Complex.I) +
          ((qm : ℂ) + (qn : ℂ) * Complex.I) := by
        apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        rw [← hmn, hm_split.1, hn_split.1]; push_cast; ring
      have hqlat : (qm : ℂ) + (qn : ℂ) * Complex.I ∈ L₀.lattice := unitSquare_int_add_mul_I_mem qm qn
      rcases hm_split.2 with hrm0 | hrm1 <;> rcases hn_split.2 with hrn0 | hrn1
      · rw [hz_form, hrm0, hrn0] at hz; simp at hz; exact hz hqlat
      · have hXz : weierX z = -1 := by
          rw [hz_form, hrm0, hrn1]; push_cast; simp only [zero_div, zero_add, one_div]
          dsimp [weierX]
          rw [L₀.weierstrassP_add_coe _ ⟨_, hqlat⟩,
            show (2 : ℂ)⁻¹ * Complex.I = Complex.I * (1 / 2 : ℂ) by ring, hPI]
          change -unitSquareE1 / unitSquareE1 = -1
          rw [neg_div, div_self he1_ne]
        rw [hXz] at hXsq; norm_num at hXsq
      · have hXz : weierX z = 1 := by
          rw [hz_form, hrm1, hrn0]; push_cast; simp only [zero_div, zero_mul, add_zero]
          dsimp [weierX]
          rw [L₀.weierstrassP_add_coe _ ⟨_, hqlat⟩]
          exact div_self he1_ne
        rw [hXz] at hXsq; norm_num at hXsq
      · have hXz : weierX z = 0 := by
          rw [hz_form, hrm1, hrn1]; push_cast
          dsimp [weierX]
          rw [L₀.weierstrassP_add_coe _ ⟨_, hqlat⟩,
            show (1 : ℂ) / 2 + 1 / 2 * Complex.I = (1 + Complex.I) / 2 by ring,
            unitSquare_halfPeriod_zeros.2.2.1, zero_div]
        exact hX_ne hXz
    have hrel1 := unitSquare_endomorphism_one_add_I hmz_not
    rw [hg2_eq] at hrel1
    have hX1_sq : weierX ((1 + Complex.I) * z) ^ 2 = 1 := by
      have hX2 : weierX z ^ 2 = -1 := by linear_combination hXsq
      have h1 : weierX ((1 + Complex.I) * z) = (weierX z ^ 2 - 1) / (2 * Complex.I * weierX z) := by
        have h2I_ne : 2 * Complex.I * weierX z ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hX_ne
        rw [eq_div_iff h2I_ne]; dsimp [weierX]
        apply mul_right_cancel₀ (pow_ne_zero 2 he1_ne)
        field_simp [he1_ne]; linear_combination hrel1
      rw [h1, div_pow, show (2 * Complex.I * weierX z) ^ 2 = -4 * weierX z ^ 2 by
        calc (2 * Complex.I * weierX z) ^ 2 = 4 * Complex.I ^ 2 * weierX z ^ 2 := by ring
          _ = -4 * weierX z ^ 2 := by rw [Complex.I_sq]; ring, hX2]
      norm_num
    have h2Iz_eq : (1 + Complex.I) * ((1 + Complex.I) * z) = Complex.I * (2 * z) := by
      apply Complex.ext <;> (simp; try ring)
    have h2Iz_not : (1 + Complex.I) * ((1 + Complex.I) * z) ∉ L₀.lattice := by
      rw [h2Iz_eq]; exact mt unitSquare_mul_I_mem_iff.mp h2z_not
    have hrel2 := unitSquare_endomorphism_one_add_I h2Iz_not
    rw [hg2_eq] at hrel2
    have hP_2Iz : ℘[L₀] ((1 + Complex.I) * ((1 + Complex.I) * z)) = 0 := by
      have h1 : 2 * Complex.I * ℘[L₀] ((1 + Complex.I) * ((1 + Complex.I) * z)) *
          ℘[L₀] ((1 + Complex.I) * z) = 0 := by
        have hsq_p : ℘[L₀] ((1 + Complex.I) * z) ^ 2 = unitSquareE1 ^ 2 := by
          have : (℘[L₀] ((1 + Complex.I) * z) / unitSquareE1) ^ 2 = 1 := hX1_sq
          rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 he1_ne)] at this
          exact this
        rw [hsq_p] at hrel2
        linear_combination hrel2
      have hp_ne : ℘[L₀] ((1 + Complex.I) * z) ≠ 0 := fun h0 => by
        dsimp [weierX] at hX1_sq; rw [h0, zero_div, zero_pow (by decide)] at hX1_sq
        exact zero_ne_one hX1_sq
      rcases mul_eq_zero.mp h1 with h2 | h3
      · exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      · exact False.elim (hp_ne h3)
    have hlat3 := hzero_lat _ hP_2Iz
    have h3_eq : (1 + Complex.I) * ((1 + Complex.I) * ((1 + Complex.I) * z)) =
        Complex.I * ((2 + 2 * Complex.I) * z) := by
      apply Complex.ext <;> (simp; try ring)
    rw [h3_eq] at hlat3
    exact ⟨unitSquare_mul_I_mem_iff.mp hlat3, h2z_not⟩

@[local fun_prop]
private lemma analyticAt_weierstrassP_of_notMem {L : PeriodPair} {x : ℂ} (hx : x ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x hx

@[local fun_prop]
private lemma analyticAt_derivWeierstrassP_of_notMem {L : PeriodPair} {x : ℂ} (hx : x ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x hx

set_option maxHeartbeats 600000 in
attribute [local fun_prop] AnalyticAt.contDiffAt in
private lemma periodPair_addition_rel_zero (L : PeriodPair)
    (hg3 : L.g₃ = 0)
    (hP'' : ∀ {w : ℂ}, w ∉ L.lattice → deriv ℘'[L] w = 6 * ℘[L] w ^ 2 - L.g₂ / 2)
    {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (huv : u + v ∉ L.lattice) :
    ℘[L] (u + v) * (℘[L] u - ℘[L] v) ^ 2 -
      ℘[L] u * ℘[L] v * (℘[L] u + ℘[L] v) +
      (L.g₂ / 4) * (℘[L] u + ℘[L] v) +
      (1 / 2) * ℘'[L] u * ℘'[L] v = 0 := by
  let addRel : ℂ → ℂ := fun w =>
    open Classical in
    if w ∈ L.lattice ∨ w + v ∈ L.lattice then 0
    else ℘[L] (w + v) * (℘[L] w - ℘[L] v) ^ 2 -
      ℘[L] w * ℘[L] v * (℘[L] w + ℘[L] v) +
      (L.g₂ / 4) * (℘[L] w + ℘[L] v) +
      (1 / 2) * ℘'[L] w * ℘'[L] v
  have hper : ∀ (w : ℂ) (l : L.lattice), addRel (w + l.1) = addRel w := by
    intro w l
    dsimp [addRel]
    have hm1 : (w + l.1 ∈ L.lattice) ↔ (w ∈ L.lattice) :=
      L.lattice.toAddSubgroup.add_mem_cancel_right l.2
    have hm2 : (w + l.1 + v ∈ L.lattice) ↔ (w + v ∈ L.lattice) := by
      rw [show w + l.1 + v = (w + v) + l.1 by ring]
      exact L.lattice.toAddSubgroup.add_mem_cancel_right l.2
    by_cases hcond : w ∈ L.lattice ∨ w + v ∈ L.lattice
    · rw [if_pos (by tauto), if_pos hcond]
    · rw [if_neg (by tauto), if_neg hcond, show w + l.1 + v = (w + v) + l.1 by ring,
        L.weierstrassP_add_coe (w + v) l, L.weierstrassP_add_coe w l,
        L.derivWeierstrassP_add_coe w l]
  have hiter_Pv :
      iteratedDeriv 0 ℘[L] v = ℘[L] v ∧
      iteratedDeriv 1 ℘[L] v = ℘'[L] v ∧
      iteratedDeriv 2 ℘[L] v = 6 * ℘[L] v ^ 2 - L.g₂ / 2 ∧
      iteratedDeriv 3 ℘[L] v = 12 * ℘[L] v * ℘'[L] v ∧
      iteratedDeriv 4 ℘[L] v =
        12 * ℘'[L] v ^ 2 + 12 * ℘[L] v * (6 * ℘[L] v ^ 2 - L.g₂ / 2) := by
    have h1_all : iteratedDeriv 1 ℘[L] = ℘'[L] := by
      rw [iteratedDeriv_one, L.deriv_weierstrassP]
    have h2_on : ∀ w ∉ L.lattice, iteratedDeriv 2 ℘[L] w = 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
      intro w hw
      rw [iteratedDeriv_succ (n := 1), h1_all]
      exact hP'' hw
    have h3_on : ∀ w ∉ L.lattice, iteratedDeriv 3 ℘[L] w = 12 * ℘[L] w * ℘'[L] w := by
      intro w hw
      rw [iteratedDeriv_succ (n := 2)]
      have hev : iteratedDeriv 2 ℘[L] =ᶠ[𝓝 w] fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with z hz
        exact h2_on z hz
      rw [hev.deriv_eq]
      have hd : HasDerivAt ℘[L] (℘'[L] w) w := by
        rw [← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
      have htot : HasDerivAt (fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2)
          (12 * ℘[L] w * ℘'[L] w) w := by
        convert ((hd.pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1; dsimp; ring
      exact htot.deriv
    have h4_val : iteratedDeriv 4 ℘[L] v =
        12 * ℘'[L] v ^ 2 + 12 * ℘[L] v * (6 * ℘[L] v ^ 2 - L.g₂ / 2) := by
      rw [iteratedDeriv_succ (n := 3)]
      have hev : iteratedDeriv 3 ℘[L] =ᶠ[𝓝 v] fun z => 12 * ℘[L] z * ℘'[L] z := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hv] with z hz
        exact h3_on z hz
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt ℘[L] (℘'[L] v) v := by
        rw [← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP v hv).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt ℘'[L] (6 * ℘[L] v ^ 2 - L.g₂ / 2) v := by
        rw [← hP'' hv]
        exact (L.analyticOnNhd_derivWeierstrassP v hv).differentiableAt.hasDerivAt
      have htot : HasDerivAt (fun z => 12 * ℘[L] z * ℘'[L] z)
          (12 * ℘'[L] v ^ 2 + 12 * ℘[L] v * (6 * ℘[L] v ^ 2 - L.g₂ / 2)) v := by
        convert ((hd1.const_mul 12).mul hd2) using 1; ring
      exact htot.deriv
    exact ⟨rfl, congr_fun h1_all v, h2_on v hv, h3_on v hv, h4_val⟩
  have hPv_sq : ℘'[L] v ^ 2 = 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v := by
    rw [L.derivWeierstrassP_sq v hv, hg3, sub_zero]
  -- Step 1: Analyticity of `addRel` at `w = 0`
  have han0 : AnalyticAt ℂ addRel 0 := by
    let F : ℂ → ℂ := fun w =>
      ℘[L] (w + v) * (w ^ 2 * ℘[L - (0 : ℂ)] w + 1 - w ^ 2 * ℘[L] v) ^ 2 -
        ℘[L] v * (w ^ 2 * ℘[L - (0 : ℂ)] w + 1) *
          (w ^ 2 * ℘[L - (0 : ℂ)] w + 1 + w ^ 2 * ℘[L] v) +
        (L.g₂ / 4) * w ^ 2 * (w ^ 2 * ℘[L - (0 : ℂ)] w + 1 + w ^ 2 * ℘[L] v) +
        (1 / 2) * ℘'[L] v * (w ^ 4 * ℘'[L - (0 : ℂ)] w - 2 * w ^ 1)
    have hF_an : AnalyticAt ℂ F 0 := by
      dsimp [F]; fun_prop (disch := simpa using hv)
    have hnhd_v : ((fun w : ℂ => w + v) ⁻¹' (↑L.lattice)ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun w : ℂ => w + v) 0 := by fun_prop
      have h0 : (0 : ℂ) + v = v := zero_add v
      exact hc.preimage_mem_nhds (h0.symm ▸ L.isClosed_lattice.isOpen_compl.mem_nhds hv)
    have heq : (addRel * id ^ 4) =ᶠ[𝓝 0] F := by
      filter_upwards [L.compl_lattice_diff_singleton_mem_nhds 0, hnhd_v] with w hw1 hw2
      by_cases hw0 : w = 0
      · subst hw0; simp [addRel, F]
      · have hw_not : w ∉ L.lattice := fun hm => hw1 ⟨hm, hw0⟩
        have hwv_not : w + v ∉ L.lattice := hw2
        have hp : ℘[L] w = ℘[L - (0 : ℂ)] w + 1 / w ^ 2 := by
          have := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
          dsimp at this; rw [← this]; simp
        have hp' : ℘'[L] w = ℘'[L - (0 : ℂ)] w - 2 / w ^ 3 := by
          simpa using (L.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ w).symm
        dsimp [addRel, F]
        rw [if_neg (by tauto), hp, hp']
        field_simp [hw0]
    have hfg_an : AnalyticAt ℂ (addRel * id ^ 4) 0 := hF_an.congr heq.symm
    refine AnalyticAt.of_meromorphicOrderAt_pos (one_pos.trans_le ?_) (by simp [addRel])
    suffices 5 ≤ meromorphicOrderAt (addRel * id ^ 4) 0 by
      have hmer_f : MeromorphicAt addRel 0 := by
        have hid_mer : MeromorphicAt ((id : ℂ → ℂ) ^ 4) 0 := by fun_prop
        refine (hfg_an.meromorphicAt.div hid_mer).congr ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
        dsimp; exact mul_div_cancel_right₀ (addRel w) (pow_ne_zero 4 hw)
      rw [meromorphicOrderAt_mul hmer_f (by fun_prop), meromorphicOrderAt_pow (by fun_prop)] at this
      rw [← WithTop.add_le_add_iff_right (z := (4 : WithTop ℤ)) (by simp)]
      simpa [-add_le_add_iff_left_of_ne_top] using this
    rw [AnalyticAt.meromorphicOrderAt_eq hfg_an]
    refine ENat.monotone_map_iff.mpr Nat.mono_cast
      ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfg_an).mpr fun i hi => ?_)
    rw [heq.iteratedDeriv_eq]
    dsimp only [F]
    simp_rw [sq (_ - _)]
    simp (discharger := fun_prop (disch := simpa using hv)) only [iteratedDeriv_fun_add,
      iteratedDeriv_fun_sub, iteratedDeriv_fun_mul, iteratedDeriv_const, iteratedDeriv_fun_pow_zero,
      L.iteratedDeriv_derivWeierstrassPExcept_self, L.iteratedDeriv_weierstrassPExcept_self,
      iteratedDeriv_comp_add_const, zero_add]
    have hi_lt : i < 5 := by exact_mod_cast hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
        zero_add, add_zero, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
        mul_zero, zero_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
        show Nat.choose 3 2 = 3 from rfl, show Nat.choose 4 2 = 6 from rfl,
        show Nat.choose 4 3 = 4 from rfl,
        Nat.factorial_succ, Nat.factorial_zero, mul_one, one_mul,
        L.weierstrassPExcept_zero, L.sumInvPow_zero, L.G_eq_zero_of_odd 3 (by decide),
        PeriodPair.g₂, hiter_Pv.1, hiter_Pv.2.1, hiter_Pv.2.2.1, hiter_Pv.2.2.2.1,
        hiter_Pv.2.2.2.2]
      try rw [hPv_sq]
      try unfold PeriodPair.g₂
      ring
  -- Step 2: Analyticity of `addRel` at `w = -v`
  have han_negv : AnalyticAt ℂ addRel (-v) := by
    let g : ℂ → ℂ := fun w => addRel (w + (-v))
    suffices hg_an : AnalyticAt ℂ g 0 by
      have hcomp : AnalyticAt ℂ (fun z => g (z + v)) (-v) := by
        have ha : AnalyticAt ℂ g (-v + v) := by rw [neg_add_cancel]; exact hg_an
        exact ha.comp (f := fun z => z + v) (by fun_prop)
      refine hcomp.congr (Eventually.of_forall fun z => ?_)
      dsimp [g]; congr 1; ring
    let G : ℂ → ℂ := fun w =>
      (w ^ 2 * ℘[L - (0 : ℂ)] w + 1) * (℘[L] (w + (-v)) - ℘[L] v) ^ 2 -
        w ^ 2 * ℘[L] (w + (-v)) * ℘[L] v * (℘[L] (w + (-v)) + ℘[L] v) +
        (L.g₂ / 4) * w ^ 2 * (℘[L] (w + (-v)) + ℘[L] v) +
        (1 / 2) * w ^ 2 * ℘'[L] (w + (-v)) * ℘'[L] v
    have hnv_not : -v ∉ L.lattice := mt (fun h => by simpa using L.lattice.neg_mem h) hv
    have hG_an : AnalyticAt ℂ G 0 := by
      dsimp [G]; fun_prop (disch := simpa using hnv_not)
    have hnhd_nv : ((fun w : ℂ => w + (-v)) ⁻¹' (↑L.lattice)ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun w : ℂ => w + (-v)) 0 := by fun_prop
      have h0 : (0 : ℂ) + (-v) = -v := zero_add _
      exact hc.preimage_mem_nhds (h0.symm ▸ L.isClosed_lattice.isOpen_compl.mem_nhds hnv_not)
    have heq : (g * id ^ 2) =ᶠ[𝓝 0] G := by
      filter_upwards [L.compl_lattice_diff_singleton_mem_nhds 0, hnhd_nv] with w hw1 hw2
      by_cases hw0 : w = 0
      · subst hw0
        dsimp [g, addRel, G]
        rw [zero_add, neg_add_cancel, if_pos (Or.inr (zero_mem _)), L.weierstrassP_neg]
        ring
      · have hw_not : w ∉ L.lattice := fun hm => hw1 ⟨hm, hw0⟩
        have hvw_not : w + (-v) ∉ L.lattice := hw2
        have hsum_eq : w + (-v) + v = w := by ring
        have hp : ℘[L] w = ℘[L - (0 : ℂ)] w + 1 / w ^ 2 := by
          have := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
          dsimp at this; rw [← this]; simp
        dsimp [g, addRel, G]
        rw [hsum_eq, if_neg (by tauto), hp]
        field_simp [hw0]
    have hg0 : g 0 = 0 := by
      dsimp [g, addRel]; rw [zero_add, neg_add_cancel, if_pos (Or.inr (zero_mem _))]
    have hG_an_fg : AnalyticAt ℂ (g * id ^ 2) 0 := hG_an.congr heq.symm
    refine AnalyticAt.of_meromorphicOrderAt_pos (one_pos.trans_le ?_) hg0
    suffices 3 ≤ meromorphicOrderAt (g * id ^ 2) 0 by
      have hmer_g : MeromorphicAt g 0 := by
        have hid_mer : MeromorphicAt ((id : ℂ → ℂ) ^ 2) 0 := by fun_prop
        refine (hG_an_fg.meromorphicAt.div hid_mer).congr ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
        dsimp; exact mul_div_cancel_right₀ (g w) (pow_ne_zero 2 hw)
      rw [meromorphicOrderAt_mul hmer_g (by fun_prop), meromorphicOrderAt_pow (by fun_prop)] at this
      rw [← WithTop.add_le_add_iff_right (z := (2 : WithTop ℤ)) (by simp)]
      simpa [-add_le_add_iff_left_of_ne_top] using this
    rw [AnalyticAt.meromorphicOrderAt_eq hG_an_fg]
    refine ENat.monotone_map_iff.mpr Nat.mono_cast
      ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG_an_fg).mpr fun i hi => ?_)
    rw [heq.iteratedDeriv_eq]
    dsimp only [G]
    simp_rw [sq (_ - _)]
    simp (discharger := fun_prop (disch := simpa using hnv_not)) only [iteratedDeriv_fun_add,
      iteratedDeriv_fun_sub, iteratedDeriv_fun_mul, iteratedDeriv_const, iteratedDeriv_fun_pow_zero,
      L.iteratedDeriv_weierstrassPExcept_self, iteratedDeriv_comp_add_const, zero_add]
    have h1_nv : iteratedDeriv 1 ℘[L] (-v) = -℘'[L] v := by
      rw [iteratedDeriv_one, L.deriv_weierstrassP, L.derivWeierstrassP_neg]
    have h2_nv : iteratedDeriv 2 ℘[L] (-v) = 6 * ℘[L] v ^ 2 - L.g₂ / 2 := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, L.deriv_weierstrassP,
        hP'' hnv_not, L.weierstrassP_neg]
    have hi_lt : i < 3 := by exact_mod_cast hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
        zero_add, add_zero, Nat.reduceEqDiff, ↓reduceIte,
        mul_zero, zero_mul, Nat.cast_zero, Nat.cast_one,
        Nat.choose_self,
        Nat.factorial_succ, Nat.factorial_zero, mul_one, one_mul,
        L.weierstrassPExcept_zero, L.sumInvPow_zero,
        iteratedDeriv_zero, L.weierstrassP_neg, L.derivWeierstrassP_neg]
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
        zero_add, add_zero, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
        mul_zero, zero_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        Nat.choose_zero_right, Nat.choose_self,
        Nat.factorial_succ, Nat.factorial_zero, mul_one, one_mul,
        L.weierstrassPExcept_zero, L.sumInvPow_zero, h1_nv,
        iteratedDeriv_zero, L.weierstrassP_neg, L.derivWeierstrassP_neg]
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
        zero_add, add_zero, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
        mul_zero, zero_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
        Nat.factorial_succ, Nat.factorial_zero, mul_one, one_mul,
        L.weierstrassPExcept_zero, L.sumInvPow_zero, h1_nv, h2_nv,
        iteratedDeriv_zero, L.weierstrassP_neg, L.derivWeierstrassP_neg]
      linear_combination hPv_sq
  -- Step 3: Analytic everywhere on `ℂ`, hence `0` by Liouville
  have han_all : ∀ x : ℂ, AnalyticAt ℂ addRel x := by
    intro x
    by_cases hx : x ∈ L.lattice
    · have h0 := han0
      rw [← sub_self x] at h0
      convert h0.comp (f := fun w => w - x) (by fun_prop) using 1
      ext w; dsimp
      have := hper (w - x) ⟨x, hx⟩
      rwa [sub_add_cancel] at this
    · by_cases hxv : x + v ∈ L.lattice
      · have h1 : AnalyticAt ℂ addRel (-v + (x - x)) := by
          rw [sub_self, add_zero]; exact han_negv
        convert h1.comp (f := fun w => -v + (w - x)) (by fun_prop) using 1
        ext w; dsimp
        have hrew : -v + (w - x) = w - (x + v) := by ring
        rw [hrew]
        have := hper (w - (x + v)) ⟨x + v, hxv⟩
        rwa [sub_add_cancel] at this
      · have ha : AnalyticAt ℂ (fun w =>
            ℘[L] (w + v) * (℘[L] w - ℘[L] v) ^ 2 -
              ℘[L] w * ℘[L] v * (℘[L] w + ℘[L] v) +
              (L.g₂ / 4) * (℘[L] w + ℘[L] v) +
              (1 / 2) * ℘'[L] w * ℘'[L] v) x := by
          have h1 := L.analyticOnNhd_weierstrassP x hx
          have h2 := L.analyticOnNhd_derivWeierstrassP x hx
          have h3 : AnalyticAt ℂ (fun w => ℘[L] (w + v)) x :=
            (L.analyticOnNhd_weierstrassP (x + v) hxv).comp
              (f := fun w => w + v) (by fun_prop)
          fun_prop
        have hnhd_xv : ((fun w : ℂ => w + v) ⁻¹' (↑L.lattice)ᶜ) ∈ 𝓝 x := by
          have hc : ContinuousAt (fun w : ℂ => w + v) x := by fun_prop
          exact hc.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hxv)
        refine ha.congr ?_
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx, hnhd_xv] with w hw1 hw2
        have hw_not : w ∉ L.lattice := hw1
        have hwv_not : w + v ∉ L.lattice := hw2
        dsimp [addRel]; rw [if_neg (by tauto)]
  have hdiff : Differentiable ℂ addRel := fun x => (han_all x).differentiableAt
  have hzero : addRel u = 0 := by
    refine (hdiff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice addRel hdiff.continuous
        fun w l hl => hper w ⟨l, hl⟩).isBounded u 0).trans ?_
    simp [addRel]
  dsimp [addRel] at hzero
  rwa [if_neg (by tauto)] at hzero

/-- Reduced pole-order-`4` Weierstrass addition law on `(1, i)`:
For all `u, v ∉ ℤ[i]` with `u + v ∉ ℤ[i]`,
`(weierX (u + v) + weierX u + weierX v) * (weierX u - weierX v) ^ 2 = (weierY u - weierY v) ^ 2`. -/
lemma weierXY_addition_law {u v : ℂ}
    (hu : u ∉ L₀.lattice) (hv : v ∉ L₀.lattice) (huv : u + v ∉ L₀.lattice) :
    (weierX (u + v) + weierX u + weierX v) * (weierX u - weierX v) ^ 2 =
      (weierY u - weierY v) ^ 2 := by
  have hzero := periodPair_addition_rel_zero L₀
    unitSquare_weierstrass_symmetries.2.2.2.2.1
    (fun hw => unitSquare_deriv_derivWeierstrassP hw) hu hv huv
  rcases unitSquare_g2_and_e1_ne_zero with ⟨hg2_eq, _, he1_ne, _, _⟩
  rcases weierYScale_sq_and_ne_zero with ⟨hs_sq, hs_ne⟩
  have hPu_sq : ℘'[L₀] u ^ 2 = 4 * ℘[L₀] u ^ 3 - 4 * unitSquareE1 ^ 2 * ℘[L₀] u := by
    rw [L₀.derivWeierstrassP_sq u hu, hg2_eq, unitSquare_weierstrass_symmetries.2.2.2.2.1, sub_zero]
  have hPv_sq : ℘'[L₀] v ^ 2 = 4 * ℘[L₀] v ^ 3 - 4 * unitSquareE1 ^ 2 * ℘[L₀] v := by
    rw [L₀.derivWeierstrassP_sq v hv, hg2_eq, unitSquare_weierstrass_symmetries.2.2.2.2.1, sub_zero]
  rw [hg2_eq] at hzero
  dsimp [weierX, weierY]
  apply mul_right_cancel₀ (pow_ne_zero 3 he1_ne)
  have hrhs_scale : ((℘'[L₀] u / weierYScale - ℘'[L₀] v / weierYScale) ^ 2) * unitSquareE1 ^ 3 =
      (1 / 4 : ℂ) * (℘'[L₀] u ^ 2 - 2 * ℘'[L₀] u * ℘'[L₀] v + ℘'[L₀] v ^ 2) := by
    have h1 : (℘'[L₀] u / weierYScale - ℘'[L₀] v / weierYScale) ^ 2 =
        (℘'[L₀] u - ℘'[L₀] v) ^ 2 / weierYScale ^ 2 := by
      rw [← sub_div, div_pow]
    rw [h1, hs_sq]; field_simp [he1_ne]; ring
  rw [hrhs_scale, hPu_sq, hPv_sq]
  field_simp [he1_ne]
  linear_combination 4 * hzero


private lemma unitSquare_mem_lattice_iff' {z : ℂ} :
    z ∈ L₀.lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * Complex.I = z := by
  rw [PeriodPair.mem_lattice]
  change (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * Complex.I = z) ↔ _
  simp only [mul_one]

private lemma unitSquare_int_add_mul_I_mem' (m n : ℤ) :
    (m : ℂ) + (n : ℂ) * Complex.I ∈ L₀.lattice :=
  unitSquare_mem_lattice_iff'.mpr ⟨m, n, rfl⟩

private lemma unitSquare_mul_gauss_mem' (a b : ℤ) {z : ℂ} (hz : z ∈ L₀.lattice) :
    ((a : ℂ) + (b : ℂ) * Complex.I) * z ∈ L₀.lattice := by
  rcases unitSquare_mem_lattice_iff'.mp hz with ⟨m, n, rfl⟩
  refine unitSquare_mem_lattice_iff'.mpr ⟨a * m - b * n, a * n + b * m, ?_⟩
  push_cast
  apply Complex.ext <;> simp

private lemma unitSquare_mul_gauss_eq_mem (a b : ℤ) {z w : ℂ}
    (hz : z ∈ L₀.lattice) (heq : ((a : ℂ) + (b : ℂ) * Complex.I) * z = w) : w ∈ L₀.lattice :=
  heq ▸ unitSquare_mul_gauss_mem' a b hz

private lemma weierYScale_sq_and_ne_zero' :
    weierYScale ^ 2 = 4 * unitSquareE1 ^ 3 ∧ weierYScale ≠ 0 := by
  rcases unitSquare_g2_and_e1_ne_zero with ⟨_, _, he1_ne, he1_star, _⟩
  have he1_real : unitSquareE1 = (unitSquareE1.re : ℂ) := by
    apply Complex.ext
    · simp
    · have him := congr_arg Complex.im he1_star
      simp at him ⊢
      linarith
  have hsq : weierYScale ^ 2 = 4 * unitSquareE1 ^ 3 := by
    unfold weierYScale
    by_cases hre : 0 ≤ unitSquareE1.re
    · rw [if_pos hre]
      have hs : (Real.sqrt unitSquareE1.re : ℂ) ^ 2 = unitSquareE1 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hre, ← he1_real]
      calc (2 * unitSquareE1 * (Real.sqrt unitSquareE1.re : ℂ)) ^ 2
          = 4 * unitSquareE1 ^ 2 * (Real.sqrt unitSquareE1.re : ℂ) ^ 2 := by ring
        _ = 4 * unitSquareE1 ^ 3 := by rw [hs]; ring
    · rw [if_neg hre]
      have hneg : 0 ≤ -unitSquareE1.re := by linarith
      have hs : (Real.sqrt (-unitSquareE1.re) : ℂ) ^ 2 = -unitSquareE1 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hneg]
        push_cast; rw [← he1_real]
      calc (2 * unitSquareE1 * Complex.I * (Real.sqrt (-unitSquareE1.re) : ℂ)) ^ 2
          = 4 * unitSquareE1 ^ 2 * Complex.I ^ 2 * (Real.sqrt (-unitSquareE1.re) : ℂ) ^ 2 := by ring
        _ = 4 * unitSquareE1 ^ 3 := by rw [Complex.I_sq, hs]; ring
  refine ⟨hsq, fun h0 => ?_⟩
  have h3 : 4 * unitSquareE1 ^ 3 = 0 := by rw [← hsq, h0, zero_pow (by decide)]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 he1_ne) h3

private lemma unitSquare_star_mem' {z : ℂ} (hz : z ∈ L₀.lattice) :
    star z ∈ L₀.lattice := by
  rcases unitSquare_mem_lattice_iff'.mp hz with ⟨m, n, rfl⟩
  refine unitSquare_mem_lattice_iff'.mpr ⟨m, -n, ?_⟩
  push_cast
  apply Complex.ext <;> simp

/-!
## 2B. Symmetries, Pole Structure, & Liouville Rational Identity for `plaquetteEllipticH`
-/

/-- First `2 × 2` sub-plaquette (`rx ∈ {1, 3}, ry ∈ {0, 2}`) of `plaquetteBlock4`. -/
private def plaqBlockA (u : ℂ) : ℂ :=
  1 / (u + 1) - 1 / (u + 3) - 1 / (u + 1 - 2 * Complex.I) + 1 / (u + 3 - 2 * Complex.I)

/-- Second `2 × 2` sub-plaquette (`rx ∈ {0, 2}, ry ∈ {1, 3}`) of `plaquetteBlock4`. -/
private def plaqBlockB (u : ℂ) : ℂ :=
  1 / (u - Complex.I) - 1 / (u + 2 - Complex.I) -
    1 / (u - 3 * Complex.I) + 1 / (u + 2 - 3 * Complex.I)

private lemma plaquetteBlock4_eq_A_sub_I_B (u : ℂ) :
    plaquetteBlock4 u = plaqBlockA u - Complex.I * plaqBlockB u := by
  unfold plaquetteBlock4 plaqBlockA plaqBlockB
  simp only [Fin.sum_univ_four]
  have c00 : eps2p2iInvMod4 (0, 0) = 0 := by decide
  have c01 : eps2p2iInvMod4 (0, 1) = ⟨0, -1⟩ := by decide
  have c02 : eps2p2iInvMod4 (0, 2) = 0 := by decide
  have c03 : eps2p2iInvMod4 (0, 3) = ⟨0, 1⟩ := by decide
  have c10 : eps2p2iInvMod4 (1, 0) = ⟨1, 0⟩ := by decide
  have c11 : eps2p2iInvMod4 (1, 1) = 0 := by decide
  have c12 : eps2p2iInvMod4 (1, 2) = ⟨-1, 0⟩ := by decide
  have c13 : eps2p2iInvMod4 (1, 3) = 0 := by decide
  have c20 : eps2p2iInvMod4 (2, 0) = 0 := by decide
  have c21 : eps2p2iInvMod4 (2, 1) = ⟨0, 1⟩ := by decide
  have c22 : eps2p2iInvMod4 (2, 2) = 0 := by decide
  have c23 : eps2p2iInvMod4 (2, 3) = ⟨0, -1⟩ := by decide
  have c30 : eps2p2iInvMod4 (3, 0) = ⟨-1, 0⟩ := by decide
  have c31 : eps2p2iInvMod4 (3, 1) = 0 := by decide
  have c32 : eps2p2iInvMod4 (3, 2) = ⟨1, 0⟩ := by decide
  have c33 : eps2p2iInvMod4 (3, 3) = 0 := by decide
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]
  dsimp [gaussIntToC]
  push_cast
  ring

/-- General `2 × 2` rational plaquette bound: for `‖c‖ ≤ 4` and `‖u‖ ≥ 16`,
`‖1 / (u + c) - 1 / (u + c + 2) - 1 / (u + c - 2 i) + 1 / (u + c + 2 - 2 i)‖ ≤ 256 / ‖u‖ ^ 3`. -/
private lemma fourCorner_rational_norm_le {u c : ℂ} (hc : ‖c‖ ≤ 4) (hu : 16 ≤ ‖u‖) :
    ‖1 / (u + c) - 1 / (u + c + 2) - 1 / (u + c - 2 * Complex.I) +
        1 / (u + c + 2 - 2 * Complex.I)‖ ≤ 256 / ‖u‖ ^ 3 := by
  have h2I_norm : ‖(2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hsub_norm : ∀ d : ℂ, ‖d‖ ≤ 8 → ‖u‖ / 2 ≤ ‖u + d‖ ∧ u + d ≠ 0 := by
    intro d hd
    have htri := norm_sub_norm_le u (-d)
    rw [sub_neg_eq_add, norm_neg] at htri
    have hge : ‖u‖ / 2 ≤ ‖u + d‖ := by linarith
    have hpos : 0 < ‖u + d‖ := by linarith
    exact ⟨hge, norm_ne_zero_iff.mp hpos.ne'⟩
  have hd1 : ‖c‖ ≤ 8 := by linarith
  have hd2_6 : ‖c + 2‖ ≤ 6 := le_trans (norm_add_le c 2) (by rw [h2_norm]; linarith)
  have hd2 : ‖c + 2‖ ≤ 8 := by linarith
  have hd3 : ‖c - 2 * Complex.I‖ ≤ 8 := le_trans (norm_sub_le c _) (by rw [h2I_norm]; linarith)
  have hd4 : ‖c + 2 - 2 * Complex.I‖ ≤ 8 :=
    le_trans (norm_sub_le (c + 2) _) (by rw [h2I_norm]; linarith)
  rcases hsub_norm c hd1 with ⟨hge1, hne1⟩
  rcases hsub_norm (c + 2) hd2 with ⟨hge2, hne2⟩
  rcases hsub_norm (c - 2 * Complex.I) hd3 with ⟨hge3, hne3⟩
  rcases hsub_norm (c + 2 - 2 * Complex.I) hd4 with ⟨hge4, hne4⟩
  have hrew1 : u + (c + 2) = u + c + 2 := by ring
  have hrew2 : u + (c - 2 * Complex.I) = u + c - 2 * Complex.I := by ring
  have hrew3 : u + (c + 2 - 2 * Complex.I) = u + c + 2 - 2 * Complex.I := by ring
  rw [hrew1] at hge2 hne2
  rw [hrew2] at hge3 hne3
  rw [hrew3] at hge4 hne4
  have halg : 1 / (u + c) - 1 / (u + c + 2) - 1 / (u + c - 2 * Complex.I) +
      1 / (u + c + 2 - 2 * Complex.I) =
      (-8 * Complex.I * (u + c + 1 - Complex.I)) /
        ((u + c) * (u + c + 2) * (u + c - 2 * Complex.I) * (u + c + 2 - 2 * Complex.I)) := by
    field_simp [hne1, hne2, hne3, hne4]
    ring
  rw [halg, norm_div]
  have hnum : ‖-8 * Complex.I * (u + c + 1 - Complex.I)‖ ≤ 16 * ‖u‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 : ‖u + c + 1 - Complex.I‖ ≤ ‖u‖ + ‖c‖ + 1 + 1 := by
      have a1 := norm_sub_le (u + c + 1) Complex.I
      have a2 := norm_add_le (u + c) 1
      have a3 := norm_add_le u c
      rw [Complex.norm_I] at a1
      rw [norm_one] at a2
      linarith
    linarith
  have hu_half : 0 < ‖u‖ / 2 := by linarith
  have hden : (‖u‖ / 2) ^ 4 ≤
      ‖(u + c) * (u + c + 2) * (u + c - 2 * Complex.I) * (u + c + 2 - 2 * Complex.I)‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    have p12 : (‖u‖ / 2) * (‖u‖ / 2) ≤ ‖u + c‖ * ‖u + c + 2‖ :=
      mul_le_mul hge1 hge2 hu_half.le (le_trans hu_half.le hge1)
    have p34 : (‖u‖ / 2) * (‖u‖ / 2) ≤
        ‖u + c - 2 * Complex.I‖ * ‖u + c + 2 - 2 * Complex.I‖ :=
      mul_le_mul hge3 hge4 hu_half.le (le_trans hu_half.le hge3)
    calc (‖u‖ / 2) ^ 4 = ((‖u‖ / 2) * (‖u‖ / 2)) * ((‖u‖ / 2) * (‖u‖ / 2)) := by ring
      _ ≤ (‖u + c‖ * ‖u + c + 2‖) *
            (‖u + c - 2 * Complex.I‖ * ‖u + c + 2 - 2 * Complex.I‖) :=
          mul_le_mul p12 p34 (by positivity) (by positivity)
      _ = ‖u + c‖ * ‖u + c + 2‖ * ‖u + c - 2 * Complex.I‖ * ‖u + c + 2 - 2 * Complex.I‖ := by
          ring
  have hu_pos : 0 < ‖u‖ := by linarith
  calc ‖-8 * Complex.I * (u + c + 1 - Complex.I)‖ /
        ‖(u + c) * (u + c + 2) * (u + c - 2 * Complex.I) * (u + c + 2 - 2 * Complex.I)‖
      ≤ (16 * ‖u‖) / (‖u‖ / 2) ^ 4 :=
        div_le_div₀ (by positivity) hnum (pow_pos hu_half 4) hden
    _ = 256 / ‖u‖ ^ 3 := by field_simp [hu_pos.ne']; ring

private lemma summable_int_prod_inv_cube' :
    Summable (fun mn : ℤ × ℤ => (1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3)) := by
  have h1d : Summable (fun m : ℤ => (1 : ℝ) / (((|m| : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)))
      rw [one_div]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      apply inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _)
      apply Real.rpow_le_rpow hn1_pos.le _ (by norm_num)
      linarith
    refine ⟨hnat.congr fun n => ?_, hnat.congr fun n => ?_⟩
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hprod := h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun mn => by
    have h1 : (0 : ℝ) ≤ ((|mn.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.1
    have h2 : (0 : ℝ) ≤ ((|mn.2| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.2
    have : 0 < (|mn.1| + |mn.2| + 1 : ℝ) := by linarith
    positivity) (fun ⟨m, n⟩ => ?_) hprod
  let a : ℝ := (|(m : ℝ)| + 1 / 2)
  let b : ℝ := (|(n : ℝ)| + 1 / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab_eq : (|m| + |n| + 1 : ℝ) = a + b := by
    dsimp [a, b]; rw [Int.cast_abs, Int.cast_abs]; ring
  rw [hab_eq, one_div_mul_one_div]
  apply one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _))
  rw [← Real.mul_rpow ha.le hb.le]
  have ham : a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  calc (a * b) ^ (3 / 2 : ℝ)
      ≤ ((a + b) ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ham (by norm_num)
    _ = (a + b) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (a + b) ^ (3 : ℕ) := Real.rpow_natCast (a + b) 3

private lemma plaqBlockAB_tail_norm_le {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R)
    {mn : ℤ × ℤ} (hmn : R + 16 ≤ (|mn.1| + |mn.2| : ℝ)) :
    let u := w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)
    (16 ≤ ‖u‖) ∧
    ‖plaqBlockA u‖ ≤ 256 * ((1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3)) ∧
    ‖plaqBlockB u‖ ≤ 256 * ((1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3)) := by
  rcases mn with ⟨m, n⟩
  dsimp only
  set u : ℂ := w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I)
  have hmn_norm : ((|m| + |n| : ℝ)) / 2 ≤ ‖(m : ℂ) - (n : ℂ) * Complex.I‖ := by
    have hz : (m : ℂ) - (n : ℂ) * Complex.I = ⟨(m : ℝ), -(n : ℝ)⟩ := by
      apply Complex.ext <;> simp
    have hsq : ‖(m : ℂ) - (n : ℂ) * Complex.I‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      rw [hz, Complex.sq_norm, Complex.normSq_mk]; ring
    have hcs : ((|(m : ℝ)| + |(n : ℝ)|) / 2) ^ 2 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(m : ℝ)| - |(n : ℝ)|), sq_abs (m : ℝ), sq_abs (n : ℝ)]
    rw [Int.cast_abs, Int.cast_abs]
    nlinarith [norm_nonneg ((m : ℂ) - (n : ℂ) * Complex.I)]
  have hu_ge : (|m| + |n| + 1 : ℝ) ≤ ‖u‖ ∧ 16 ≤ ‖u‖ := by
    have h1 : 4 * ‖(m : ℂ) - (n : ℂ) * Complex.I‖ - ‖w‖ ≤ ‖u‖ := by
      dsimp [u]
      have := norm_sub_norm_le (4 * ((m : ℂ) - (n : ℂ) * Complex.I)) (-w)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_ofNat] at this
      exact this
    constructor <;> linarith
  have hpos_mn : 0 < (|m| + |n| + 1 : ℝ) := by linarith
  have hinv_le : 256 / ‖u‖ ^ 3 ≤ 256 * ((1 : ℝ) / ((|m| + |n| + 1 : ℝ) ^ 3)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos_mn 3)
      (pow_le_pow_left₀ hpos_mn.le hu_ge.1 3)
  have hA : ‖plaqBlockA u‖ ≤ 256 / ‖u‖ ^ 3 := by
    have hc1 : ‖(1 : ℂ)‖ ≤ 4 := by rw [norm_one]; norm_num
    have h := fourCorner_rational_norm_le (u := u) (c := 1) hc1 hu_ge.2
    have heq : 1 / (u + 1) - 1 / (u + 1 + 2) - 1 / (u + 1 - 2 * Complex.I) +
        1 / (u + 1 + 2 - 2 * Complex.I) = plaqBlockA u := by
      unfold plaqBlockA; ring
    rwa [heq] at h
  have hB : ‖plaqBlockB u‖ ≤ 256 / ‖u‖ ^ 3 := by
    have hcI : ‖(-Complex.I : ℂ)‖ ≤ 4 := by rw [norm_neg, Complex.norm_I]; norm_num
    have h := fourCorner_rational_norm_le (u := u) (c := -Complex.I) hcI hu_ge.2
    have heq : 1 / (u + -Complex.I) - 1 / (u + -Complex.I + 2) -
        1 / (u + -Complex.I - 2 * Complex.I) + 1 / (u + -Complex.I + 2 - 2 * Complex.I) =
        plaqBlockB u := by
      unfold plaqBlockB; ring
    rwa [heq] at h
  exact ⟨hu_ge.2, le_trans hA hinv_le, le_trans hB hinv_le⟩

private lemma summable_plaqBlockA_and_B (w : ℂ) :
    Summable (fun mn : ℤ × ℤ => plaqBlockA (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) ∧
    Summable (fun mn : ℤ × ℤ => plaqBlockB (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
  suffices ∀ (M : ℤ), ‖w‖ + 16 ≤ (M : ℝ) →
      Summable (fun mn : ℤ × ℤ => plaqBlockA (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) ∧
      Summable (fun mn : ℤ × ℤ => plaqBlockB (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) by
    exact this ((Nat.ceil ‖w‖ + 16 : ℕ) : ℤ) (by push_cast; linarith [Nat.le_ceil ‖w‖])
  intro M hM_ge
  have hfin : ∀ (f : ℤ × ℤ → ℂ),
      (∀ mn : ℤ × ℤ, (M : ℝ) ≤ (|mn.1| + |mn.2| : ℝ) →
        ‖f mn‖ ≤ 256 * ((1 : ℝ) / ((|mn.1| + |mn.2| + 1 : ℝ) ^ 3))) →
      Summable f := by
    intro f htail
    refine Summable.of_norm_bounded_eventually
      (summable_int_prod_inv_cube'.mul_left 256) ?_
    rw [Filter.eventually_cofinite]
    refine ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).finite_toSet).subset ?_
    intro ⟨m, n⟩ hnot
    simp only [Set.mem_setOf_eq] at hnot
    have hlt : (|m| + |n| : ℝ) < (M : ℝ) := by
      by_contra hge
      exact hnot (htail (m, n) (not_lt.mp hge))
    have hlt_z : |m| + |n| < M := by exact_mod_cast hlt
    have hm_abs : |m| ≤ M := by linarith [abs_nonneg n]
    have hn_abs : |n| ≤ M := by linarith [abs_nonneg m]
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp hm_abs, abs_le.mp hn_abs⟩
  refine ⟨hfin _ fun mn hmn =>
    (plaqBlockAB_tail_norm_le (norm_nonneg w) le_rfl (le_trans hM_ge hmn)).2.1,
    hfin _ fun mn hmn =>
    (plaqBlockAB_tail_norm_le (norm_nonneg w) le_rfl (le_trans hM_ge hmn)).2.2⟩

private lemma summable_twoCol_1d (c₁ c₂ v : ℂ) :
    Summable (fun m : ℤ => 1 / (v + 4 * (m : ℂ) + c₁) - 1 / (v + 4 * (m : ℂ) + c₂)) := by
  have h1d_sq : Summable (fun m : ℤ => (1 : ℝ) / (((|m| : ℝ) + 1) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) ^ 2)) := by
      have h := (summable_nat_add_iff 1).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
      exact h.congr fun k => by push_cast; ring
    refine ⟨hnat.congr fun k => ?_, hnat.congr fun k => ?_⟩
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
  suffices ∀ (K : ℤ), ‖v‖ + ‖c₁‖ + ‖c₂‖ + 4 ≤ (K : ℝ) →
      Summable (fun m : ℤ => 1 / (v + 4 * (m : ℂ) + c₁) - 1 / (v + 4 * (m : ℂ) + c₂)) by
    exact this ((Nat.ceil (‖v‖ + ‖c₁‖ + ‖c₂‖) + 4 : ℕ) : ℤ)
      (by push_cast; linarith [Nat.le_ceil (‖v‖ + ‖c₁‖ + ‖c₂‖)])
  intro K hK_ge
  refine Summable.of_norm_bounded_eventually (h1d_sq.mul_left (‖c₂ - c₁‖ + 1)) ?_
  rw [Filter.eventually_cofinite]
  refine ((Finset.Icc (-K) K).finite_toSet).subset ?_
  intro m hnot
  simp only [Set.mem_setOf_eq] at hnot
  by_contra hm_out
  simp only [Finset.coe_Icc, Set.mem_Icc] at hm_out
  have hm_gt : K < |m| := by rw [← abs_le] at hm_out; omega
  have hm_r : (K : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hm_gt.le
  have hnorm4m : 4 * |(m : ℝ)| = ‖(4 * (m : ℂ))‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
  have hd1_ge : |(m : ℝ)| + 1 ≤ ‖v + 4 * (m : ℂ) + c₁‖ := by
    have t1 := norm_sub_norm_le (4 * (m : ℂ)) (-(v + c₁))
    have t2 := norm_add_le v c₁
    rw [sub_neg_eq_add, norm_neg, ← hnorm4m, show 4 * (m : ℂ) + (v + c₁) = v + 4 * (m : ℂ) + c₁ by ring] at t1
    linarith [norm_nonneg c₂, abs_nonneg (m : ℝ)]
  have hd2_ge : |(m : ℝ)| + 1 ≤ ‖v + 4 * (m : ℂ) + c₂‖ := by
    have t1 := norm_sub_norm_le (4 * (m : ℂ)) (-(v + c₂))
    have t2 := norm_add_le v c₂
    rw [sub_neg_eq_add, norm_neg, ← hnorm4m, show 4 * (m : ℂ) + (v + c₂) = v + 4 * (m : ℂ) + c₂ by ring] at t1
    linarith [norm_nonneg c₁, abs_nonneg (m : ℝ)]
  have hpos1 : 0 < ‖v + 4 * (m : ℂ) + c₁‖ := by linarith [abs_nonneg (m : ℝ)]
  have hpos2 : 0 < ‖v + 4 * (m : ℂ) + c₂‖ := by linarith [abs_nonneg (m : ℝ)]
  have hcol_eq : 1 / (v + 4 * (m : ℂ) + c₁) - 1 / (v + 4 * (m : ℂ) + c₂) =
      (c₂ - c₁) / ((v + 4 * (m : ℂ) + c₁) * (v + 4 * (m : ℂ) + c₂)) := by
    field_simp [norm_ne_zero_iff.mp hpos1.ne', norm_ne_zero_iff.mp hpos2.ne']
    ring
  apply hnot
  rw [hcol_eq, norm_div, norm_mul]
  have hden_ge : (|(m : ℝ)| + 1) ^ 2 ≤ ‖v + 4 * (m : ℂ) + c₁‖ * ‖v + 4 * (m : ℂ) + c₂‖ := by
    rw [sq]; exact mul_le_mul hd1_ge hd2_ge (by positivity) hpos1.le
  calc ‖c₂ - c₁‖ / (‖v + 4 * (m : ℂ) + c₁‖ * ‖v + 4 * (m : ℂ) + c₂‖)
      ≤ (‖c₂ - c₁‖ + 1) / (|(m : ℝ)| + 1) ^ 2 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
    _ = (‖c₂ - c₁‖ + 1) * (1 / (|(m : ℝ)| + 1) ^ 2) := by ring

private def twoColBlk (c₁ c₂ u : ℂ) : ℂ :=
  (1 / (u + c₁) - 1 / (u + c₂)) - (1 / (u + 2 + c₁) - 1 / (u + 2 + c₂))

/-- 1D `O(m⁻²)` telescoping lemma for `twoColBlk c₁ c₂ u = col u - col (u + 2)`. -/
private lemma tsum_twoCol_add_two_neg (c₁ c₂ w : ℂ)
    (hsum1 : Summable (fun mn : ℤ × ℤ =>
      twoColBlk c₁ c₂ (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))))
    (hsum2 : Summable (fun mn : ℤ × ℤ =>
      twoColBlk c₁ c₂ (w + 2 + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)))) :
    (∑' mn : ℤ × ℤ, twoColBlk c₁ c₂ (w + 2 + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) =
    -(∑' mn : ℤ × ℤ, twoColBlk c₁ c₂ (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
  let col : ℂ → ℂ := fun u => 1 / (u + c₁) - 1 / (u + c₂)
  have hblk_col : ∀ u : ℂ, twoColBlk c₁ c₂ u = col u - col (u + 2) := fun _ => rfl
  let g1 : ℤ × ℤ → ℂ := fun mn => twoColBlk c₁ c₂ (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))
  let g2 : ℤ × ℤ → ℂ := fun mn => twoColBlk c₁ c₂ (w + 2 + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))
  let f1 : ℤ × ℤ → ℂ := g1 ∘ (Equiv.prodComm ℤ ℤ)
  let f2 : ℤ × ℤ → ℂ := g2 ∘ (Equiv.prodComm ℤ ℤ)
  have hf1 : Summable f1 := ((Equiv.prodComm ℤ ℤ).summable_iff (f := g1)).mpr hsum1
  have hf2 : Summable f2 := ((Equiv.prodComm ℤ ℤ).summable_iff (f := g2)).mpr hsum2
  have htsum1 : (∑' mn : ℤ × ℤ, g1 mn) = ∑' nm : ℤ × ℤ, f1 nm :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq g1).symm
  have htsum2 : (∑' mn : ℤ × ℤ, g2 mn) = ∑' nm : ℤ × ℤ, f2 nm :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq g2).symm
  change (∑' mn : ℤ × ℤ, g2 mn) = -(∑' mn : ℤ × ℤ, g1 mn)
  rw [htsum2, htsum1]
  have hrow1 : ∀ n : ℤ, Summable (fun m : ℤ => f1 (n, m)) := fun n =>
    hf1.comp_injective (i := fun m : ℤ => (n, m)) (fun _ _ h => (Prod.mk.inj h).2)
  have hrow2 : ∀ n : ℤ, Summable (fun m : ℤ => f2 (n, m)) := fun n =>
    hf2.comp_injective (i := fun m : ℤ => (n, m)) (fun _ _ h => (Prod.mk.inj h).2)
  rw [Summable.tsum_prod' (f := f2) hf2 hrow2, Summable.tsum_prod' (f := f1) hf1 hrow1, ← tsum_neg]
  congr 1; ext n
  let u_n : ℂ := w - 4 * (n : ℂ) * Complex.I
  let c0 : ℤ → ℂ := fun m => col (u_n + 4 * (m : ℂ))
  let c2 : ℤ → ℂ := fun m => col ((u_n + 2) + 4 * (m : ℂ))
  have hf1_eq : (fun m : ℤ => f1 (n, m)) = fun m : ℤ => c0 m - c2 m := by
    ext m
    change twoColBlk c₁ c₂ (w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I)) = c0 m - c2 m
    rw [hblk_col]; dsimp [c0, c2, u_n]; congr 2 <;> ring
  have hf2_eq : (fun m : ℤ => f2 (n, m)) = fun m : ℤ => c2 m - c0 (m + 1) := by
    ext m
    change twoColBlk c₁ c₂ (w + 2 + 4 * ((m : ℂ) - (n : ℂ) * Complex.I)) = c2 m - c0 (m + 1)
    rw [hblk_col]; dsimp [c0, c2, u_n]; simp only [Int.cast_add, Int.cast_one]; congr 2 <;> ring
  have hs0 : Summable c0 := summable_twoCol_1d c₁ c₂ u_n
  have hs2 : Summable c2 := summable_twoCol_1d c₁ c₂ (u_n + 2)
  have hs4 : Summable (fun m : ℤ => c0 (m + 1)) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff (f := c0)).mpr hs0
  have hshift4 : (∑' m : ℤ, c0 (m + 1)) = ∑' m : ℤ, c0 m :=
    (Equiv.addRight (1 : ℤ)).tsum_eq c0
  rw [hf2_eq, hf1_eq, hs2.tsum_sub hs4, hs0.tsum_sub hs2, hshift4]
  ring

private def rotPlaqEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun mn := (-mn.2 - 1, mn.1)
  invFun pq := (pq.2, -pq.1 - 1)
  left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by dsimp; ring)
  right_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp; ring) rfl

/-- Complete shift, `[i]`-rotation, `(2 + 2i) ℤ[i]`-periodicity, and half-period zero laws for `plaquetteEllipticH`. -/
lemma plaquetteEllipticH_symmetries :
    (∀ w : ℂ, plaquetteEllipticH (w + 2) = -plaquetteEllipticH w) ∧
    (∀ w : ℂ, plaquetteEllipticH (Complex.I * w) = plaquetteEllipticH w) ∧
    (∀ w : ℂ, plaquetteEllipticH (w + 2 * Complex.I) = -plaquetteEllipticH w) ∧
    (∀ z : ℂ, ∀ l : L₀.lattice,
      plaquetteEllipticH ((2 + 2 * Complex.I) * (z + l.1)) =
        plaquetteEllipticH ((2 + 2 * Complex.I) * z)) ∧
    plaquetteEllipticH (1 + Complex.I) = 0 := by
  have hsplit : ∀ w : ℂ,
      plaquetteEllipticH w =
        (∑' mn : ℤ × ℤ, plaqBlockA (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) -
        Complex.I * (∑' mn : ℤ × ℤ, plaqBlockB (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
    intro w
    unfold plaquetteEllipticH
    simp_rw [plaquetteBlock4_eq_A_sub_I_B]
    rcases summable_plaqBlockA_and_B w with ⟨hA, hB⟩
    rw [hA.tsum_sub (hB.mul_left Complex.I), tsum_mul_left]
  have hA_eq : ∀ u : ℂ, plaqBlockA u = twoColBlk 1 (1 - 2 * Complex.I) u := by
    intro u; unfold plaqBlockA twoColBlk
    have h1 : u + 2 + 1 = u + 3 := by ring
    have h2 : u + (1 - 2 * Complex.I) = u + 1 - 2 * Complex.I := by ring
    have h3 : u + 2 + (1 - 2 * Complex.I) = u + 3 - 2 * Complex.I := by ring
    rw [h1, h2, h3]; ring
  have hB_eq : ∀ u : ℂ, plaqBlockB u = twoColBlk (-Complex.I) (-3 * Complex.I) u := by
    intro u; unfold plaqBlockB twoColBlk
    have h1 : u + -Complex.I = u - Complex.I := by ring
    have h2 : u + 2 + -Complex.I = u + 2 - Complex.I := by ring
    have h3 : u + (-3 * Complex.I) = u - 3 * Complex.I := by ring
    have h4 : u + 2 + (-3 * Complex.I) = u + 2 - 3 * Complex.I := by ring
    rw [h1, h2, h3, h4]; ring
  have hA_neg : ∀ w : ℂ,
      (∑' mn : ℤ × ℤ, plaqBlockA (w + 2 + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) =
        -(∑' mn : ℤ × ℤ, plaqBlockA (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
    intro w
    have h1 := (summable_plaqBlockA_and_B w).1
    have h2 := (summable_plaqBlockA_and_B (w + 2)).1
    simp_rw [hA_eq] at h1 h2 ⊢
    exact tsum_twoCol_add_two_neg 1 (1 - 2 * Complex.I) w h1 h2
  have hB_neg : ∀ w : ℂ,
      (∑' mn : ℤ × ℤ, plaqBlockB (w + 2 + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) =
        -(∑' mn : ℤ × ℤ, plaqBlockB (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
    intro w
    have h1 := (summable_plaqBlockA_and_B w).2
    have h2 := (summable_plaqBlockA_and_B (w + 2)).2
    simp_rw [hB_eq] at h1 h2 ⊢
    exact tsum_twoCol_add_two_neg (-Complex.I) (-3 * Complex.I) w h1 h2
  have hadd2 : ∀ w : ℂ, plaquetteEllipticH (w + 2) = -plaquetteEllipticH w := by
    intro w
    rw [hsplit (w + 2), hsplit w, hA_neg w, hB_neg w]
    ring
  have hrotI : ∀ w : ℂ, plaquetteEllipticH (Complex.I * w) = plaquetteEllipticH w := by
    intro w
    conv_lhs => unfold plaquetteEllipticH
    have hterm : ∀ mn : ℤ × ℤ,
        plaquetteBlock4 (Complex.I * w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) =
          plaqBlockA (w + 4 * (((rotPlaqEquiv mn).1 : ℂ) - ((rotPlaqEquiv mn).2 : ℂ) * Complex.I)) +
          Complex.I * plaqBlockB
            (w + 2 + 4 * (((rotPlaqEquiv mn).1 : ℂ) - ((rotPlaqEquiv mn).2 : ℂ) * Complex.I)) := by
      rintro ⟨m, n⟩
      rw [plaquetteBlock4_eq_A_sub_I_B]
      dsimp [rotPlaqEquiv, plaqBlockA, plaqBlockB]
      push_cast
      set v : ℂ := w + 4 * (-(n : ℂ) - 1 - (m : ℂ) * Complex.I)
      have hfactor : ∀ (a b : ℂ),
          Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + a - b * Complex.I =
            Complex.I * (v + (4 - b) - (a * Complex.I)) := by
        intro a b
        dsimp [v]
        apply Complex.ext <;> simp <;> ring
      have e1 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 1) =
          (-Complex.I) * (1 / (v + 4 - Complex.I)) := by
        have h := hfactor 1 0
        simp only [sub_zero, zero_mul, one_mul] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have e2 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 3) =
          (-Complex.I) * (1 / (v + 4 - 3 * Complex.I)) := by
        have h := hfactor 3 0
        simp only [sub_zero, zero_mul] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have e3 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 1 - 2 * Complex.I) =
          (-Complex.I) * (1 / (v + 2 - Complex.I)) := by
        have h := hfactor 1 2
        rw [show (4 : ℂ) - 2 = 2 by norm_num, one_mul] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have e4 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 3 - 2 * Complex.I) =
          (-Complex.I) * (1 / (v + 2 - 3 * Complex.I)) := by
        have h := hfactor 3 2
        rw [show (4 : ℂ) - 2 = 2 by norm_num] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have f1 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) - Complex.I) =
          (-Complex.I) * (1 / (v + 3)) := by
        have h := hfactor 0 1
        rw [show Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 0 - 1 * Complex.I =
            Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) - Complex.I by ring,
          show (4 : ℂ) - 1 = 3 by norm_num, zero_mul, sub_zero] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have f2 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 2 - Complex.I) =
          (-Complex.I) * (1 / (v + 3 - 2 * Complex.I)) := by
        have h := hfactor 2 1
        rw [show Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 2 - 1 * Complex.I =
            Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 2 - Complex.I by ring,
          show (4 : ℂ) - 1 = 3 by norm_num] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have f3 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) - 3 * Complex.I) =
          (-Complex.I) * (1 / (v + 1)) := by
        have h := hfactor 0 3
        rw [show Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 0 - 3 * Complex.I =
            Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) - 3 * Complex.I by ring,
          show (4 : ℂ) - 3 = 1 by norm_num, zero_mul, sub_zero] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      have f4 : 1 / (Complex.I * w + 4 * ((m : ℂ) - (n : ℂ) * Complex.I) + 2 - 3 * Complex.I) =
          (-Complex.I) * (1 / (v + 1 - 2 * Complex.I)) := by
        have h := hfactor 2 3
        rw [show (4 : ℂ) - 3 = 1 by norm_num] at h
        rw [h, one_div, mul_inv, show (Complex.I : ℂ)⁻¹ = -Complex.I by
          rw [inv_eq_iff_eq_inv]; apply Complex.ext <;> simp, one_div]
      rw [e1, e2, e3, e4, f1, f2, f3, f4]
      rw [show w + 2 + 4 * (-(n : ℂ) - 1 - (m : ℂ) * Complex.I) - Complex.I = v + 2 - Complex.I by
          dsimp [v]; ring,
        show w + 2 + 4 * (-(n : ℂ) - 1 - (m : ℂ) * Complex.I) + 2 - Complex.I = v + 4 - Complex.I by
          dsimp [v]; ring,
        show w + 2 + 4 * (-(n : ℂ) - 1 - (m : ℂ) * Complex.I) - 3 * Complex.I = v + 2 - 3 * Complex.I by
          dsimp [v]; ring,
        show w + 2 + 4 * (-(n : ℂ) - 1 - (m : ℂ) * Complex.I) + 2 - 3 * Complex.I = v + 4 - 3 * Complex.I by
          dsimp [v]; ring]
      apply Complex.ext <;> simp <;> ring
    simp_rw [hterm]
    rw [rotPlaqEquiv.tsum_eq
      (fun pq : ℤ × ℤ =>
        plaqBlockA (w + 4 * ((pq.1 : ℂ) - (pq.2 : ℂ) * Complex.I)) +
        Complex.I * plaqBlockB (w + 2 + 4 * ((pq.1 : ℂ) - (pq.2 : ℂ) * Complex.I)))]
    have hsA := (summable_plaqBlockA_and_B w).1
    have hsB2 := (summable_plaqBlockA_and_B (w + 2)).2
    rw [hsA.tsum_add (hsB2.mul_left Complex.I), tsum_mul_left, hB_neg w, hsplit w]
    ring
  have hadd2I : ∀ w : ℂ, plaquetteEllipticH (w + 2 * Complex.I) = -plaquetteEllipticH w := by
    intro w
    have h1 : w + 2 * Complex.I = Complex.I * ((-Complex.I) * w + 2) := by
      apply Complex.ext <;> simp
    have h2 : (-Complex.I) * w = Complex.I * (Complex.I * (Complex.I * w)) := by
      apply Complex.ext <;> simp
    rw [h1, hrotI, hadd2, h2, hrotI, hrotI, hrotI]
  have hsub2 : ∀ w : ℂ, plaquetteEllipticH (w - 2) = -plaquetteEllipticH w := by
    intro w
    have := hadd2 (w - 2)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  have hsub2I : ∀ w : ℂ, plaquetteEllipticH (w - 2 * Complex.I) = -plaquetteEllipticH w := by
    intro w
    have := hadd2I (w - 2 * Complex.I)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  have hper_1 : ∀ w : ℂ, plaquetteEllipticH (w + (2 + 2 * Complex.I)) = plaquetteEllipticH w := by
    intro w
    rw [show w + (2 + 2 * Complex.I) = (w + 2) + 2 * Complex.I by ring, hadd2I, hadd2, neg_neg]
  have hper_I : ∀ w : ℂ, plaquetteEllipticH (w + (-2 + 2 * Complex.I)) = plaquetteEllipticH w := by
    intro w
    rw [show w + (-2 + 2 * Complex.I) = (w - 2) + 2 * Complex.I by ring, hadd2I, hsub2, neg_neg]
  have hper_int1 : ∀ (m : ℤ) (w : ℂ),
      plaquetteEllipticH (w + (m : ℂ) * (2 + 2 * Complex.I)) = plaquetteEllipticH w := by
    intro m
    induction m using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
        intro w
        rw [show w + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 + 2 * Complex.I) =
            (w + ((k : ℤ) : ℂ) * (2 + 2 * Complex.I)) + (2 + 2 * Complex.I) by push_cast; ring,
          hper_1, ih]
    | pred k ih =>
        intro w
        have hstep := hper_1 (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 + 2 * Complex.I))
        rw [show (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 + 2 * Complex.I)) + (2 + 2 * Complex.I) =
            w + ((-(k : ℤ) : ℤ) : ℂ) * (2 + 2 * Complex.I) by push_cast; ring] at hstep
        exact hstep.symm.trans (ih w)
  have hper_intI : ∀ (n : ℤ) (w : ℂ),
      plaquetteEllipticH (w + (n : ℂ) * (-2 + 2 * Complex.I)) = plaquetteEllipticH w := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
        intro w
        rw [show w + (((k : ℤ) + 1 : ℤ) : ℂ) * (-2 + 2 * Complex.I) =
            (w + ((k : ℤ) : ℂ) * (-2 + 2 * Complex.I)) + (-2 + 2 * Complex.I) by push_cast; ring,
          hper_I, ih]
    | pred k ih =>
        intro w
        have hstep := hper_I (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (-2 + 2 * Complex.I))
        rw [show (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (-2 + 2 * Complex.I)) + (-2 + 2 * Complex.I) =
            w + ((-(k : ℤ) : ℤ) : ℂ) * (-2 + 2 * Complex.I) by push_cast; ring] at hstep
        exact hstep.symm.trans (ih w)
  refine ⟨hadd2, hrotI, hadd2I, ?_, ?_⟩
  · intro z l
    rcases unitSquare_mem_lattice_iff'.mp l.2 with ⟨m, n, hl_eq⟩
    rw [← hl_eq,
      show (2 + 2 * Complex.I) * (z + ((m : ℂ) + (n : ℂ) * Complex.I)) =
        ((2 + 2 * Complex.I) * z + (m : ℂ) * (2 + 2 * Complex.I)) +
          (n : ℂ) * (-2 + 2 * Complex.I) by
        apply Complex.ext <;> simp <;> ring,
      hper_intI n _, hper_int1 m _]
  · have h1 : (1 + Complex.I : ℂ) = Complex.I * (1 + Complex.I) + 2 := by
      apply Complex.ext <;> simp; norm_num
    have hneg : plaquetteEllipticH (1 + Complex.I) = -plaquetteEllipticH (1 + Complex.I) := by
      conv_lhs => rw [h1]
      rw [hadd2, hrotI]
    linear_combination hneg / 2

/-- Pole predicate for `plaquetteEllipticH w`: `w = -a + b i` with `a + b` odd. -/
private def isPlaquettePole (w : ℂ) : Prop :=
  ∃ a b : ℤ, (a + b) % 2 ≠ 0 ∧ w + ((a : ℂ) - (b : ℂ) * Complex.I) = 0

private lemma isPlaquettePole_two_add_two_I_iff (z : ℂ) :
    isPlaquettePole ((2 + 2 * Complex.I) * z) ↔
      ((2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) := by
  constructor
  · rintro ⟨a, b, hodd, heq⟩
    have hz_eq : (2 + 2 * Complex.I) * z = ((-a : ℤ) : ℂ) + (b : ℂ) * Complex.I := by
      push_cast; linear_combination heq
    refine ⟨hz_eq ▸ unitSquare_int_add_mul_I_mem' (-a) b, fun h2z => ?_⟩
    rcases unitSquare_mem_lattice_iff'.mp h2z with ⟨m, n, hmn⟩
    have hprod : (2 + 2 * Complex.I) * z = ((m - n : ℤ) : ℂ) + ((m + n : ℤ) : ℂ) * Complex.I := by
      calc (2 + 2 * Complex.I) * z = (1 + Complex.I) * (2 * z) := by ring
        _ = (1 + Complex.I) * ((m : ℂ) + (n : ℂ) * Complex.I) := by rw [← hmn]
        _ = ((m - n : ℤ) : ℂ) + ((m + n : ℤ) : ℂ) * Complex.I := by
            push_cast; apply Complex.ext <;> simp; ring
    rw [hz_eq] at hprod
    have hre : (-a : ℝ) = ((m - n : ℤ) : ℝ) := by simpa using congr_arg Complex.re hprod
    have him : (b : ℝ) = ((m + n : ℤ) : ℝ) := by simpa using congr_arg Complex.im hprod
    have hre_z : -a = m - n := by exact_mod_cast hre
    have him_z : b = m + n := by exact_mod_cast him
    omega
  · rintro ⟨hlat, hnot2⟩
    rcases unitSquare_mem_lattice_iff'.mp hlat with ⟨u, v, huv⟩
    refine ⟨-u, v, ?_, ?_⟩
    · intro heven
      let m : ℤ := (u + v) / 2
      let n : ℤ := (v - u) / 2
      have h2m : 2 * m = u + v := by dsimp [m]; omega
      have h2n : 2 * n = v - u := by dsimp [n]; omega
      have h2z_eq : 2 * z = (m : ℂ) + (n : ℂ) * Complex.I := by
        have h1pI_ne : (1 + Complex.I : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this
        apply mul_left_cancel₀ h1pI_ne
        calc (1 + Complex.I) * (2 * z) = (2 + 2 * Complex.I) * z := by ring
          _ = (u : ℂ) + (v : ℂ) * Complex.I := huv.symm
          _ = (1 + Complex.I) * ((m : ℂ) + (n : ℂ) * Complex.I) := by
              apply Complex.ext <;> simp
              · have : (u : ℝ) = (m : ℝ) - (n : ℝ) := by
                  have h1 : (2 : ℤ) * (m - n) = 2 * u := by omega
                  have : m - n = u := by omega
                  exact_mod_cast this.symm
                linarith
              · have : (v : ℝ) = (m : ℝ) + (n : ℝ) := by
                  have h1 : (2 : ℤ) * (m + n) = 2 * v := by omega
                  have : m + n = v := by omega
                  exact_mod_cast this.symm
                linarith
      exact hnot2 (h2z_eq ▸ unitSquare_int_add_mul_I_mem' m n)
    · rw [← huv]; push_cast; ring

/-- Every pole `(2 + 2i) z ∈ ℤ[i] ∧ 2 z ∉ ℤ[i]` lies in one of the `4` unit cosets `i^r z₀ + ℤ[i]`,
where `z₀ = (-1 + i) / 4`. -/
private lemma pole_coset_classification {z : ℂ}
    (hpole : (2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) :
    ∃ r : Fin 4, z - Complex.I ^ r.val * ((-1 + Complex.I) / 4) ∈ L₀.lattice := by
  rcases (isPlaquettePole_two_add_two_I_iff z).mpr hpole with ⟨a, b, hodd, heq⟩
  have h4z : 4 * z = ((-a + b : ℤ) : ℂ) + ((a + b : ℤ) : ℂ) * Complex.I := by
    have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
    apply mul_left_cancel₀ h2p2i_ne
    have hz_eq : (2 + 2 * Complex.I) * z = ((-a : ℤ) : ℂ) + (b : ℂ) * Complex.I := by
      push_cast; linear_combination heq
    calc (2 + 2 * Complex.I) * (4 * z) = 4 * ((2 + 2 * Complex.I) * z) := by ring
      _ = 4 * (((-a : ℤ) : ℂ) + (b : ℂ) * Complex.I) := by rw [hz_eq]
      _ = (2 + 2 * Complex.I) * (((-a + b : ℤ) : ℂ) + ((a + b : ℤ) : ℂ) * Complex.I) := by
          push_cast; apply Complex.ext <;> simp <;> ring
  let A : ℤ := -a + b
  let B : ℤ := a + b
  have hB_odd : B % 2 = 1 := by dsimp [B]; omega
  have hA_odd : A % 2 = 1 := by dsimp [A]; omega
  have hAB_even : (A + B) % 2 = 0 := by dsimp [A, B]; omega
  -- `(A % 4, B % 4)` is one of `(3, 1), (3, 3), (1, 3), (1, 1)`
  have hcases : (A % 4 = 3 ∧ B % 4 = 1) ∨ (A % 4 = 3 ∧ B % 4 = 3) ∨
      (A % 4 = 1 ∧ B % 4 = 3) ∨ (A % 4 = 1 ∧ B % 4 = 1) := by omega
  rcases hcases with ⟨hA4, hB4⟩ | ⟨hA4, hB4⟩ | ⟨hA4, hB4⟩ | ⟨hA4, hB4⟩
  · refine ⟨0, unitSquare_mem_lattice_iff'.mpr ⟨(A + 1) / 4, (B - 1) / 4, ?_⟩⟩
    have h1 : 4 * ((A + 1) / 4) = A + 1 := by omega
    have h2 : 4 * ((B - 1) / 4) = B - 1 := by omega
    apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    have h1c : (4 : ℂ) * (((A + 1) / 4 : ℤ) : ℂ) = (A : ℂ) + 1 := by exact_mod_cast h1
    have h2c : (4 : ℂ) * (((B - 1) / 4 : ℤ) : ℂ) = (B : ℂ) - 1 := by exact_mod_cast h2
    rw [mul_sub, h4z]; dsimp [A, B] at h1c h2c ⊢
    push_cast at h1c h2c ⊢
    linear_combination h1c + Complex.I * h2c
  · refine ⟨1, unitSquare_mem_lattice_iff'.mpr ⟨(A + 1) / 4, (B + 1) / 4, ?_⟩⟩
    have h1 : 4 * ((A + 1) / 4) = A + 1 := by omega
    have h2 : 4 * ((B + 1) / 4) = B + 1 := by omega
    apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    have h1c : (4 : ℂ) * (((A + 1) / 4 : ℤ) : ℂ) = (A : ℂ) + 1 := by exact_mod_cast h1
    have h2c : (4 : ℂ) * (((B + 1) / 4 : ℤ) : ℂ) = (B : ℂ) + 1 := by exact_mod_cast h2
    rw [mul_sub, h4z]; dsimp [A, B] at h1c h2c ⊢
    push_cast at h1c h2c ⊢
    have hI : Complex.I ^ (1 : ℕ) * ((-1 + Complex.I) / 4) = (-1 - Complex.I) / 4 := by
      apply Complex.ext <;> simp; ring
    rw [hI]
    linear_combination h1c + Complex.I * h2c
  · refine ⟨2, unitSquare_mem_lattice_iff'.mpr ⟨(A - 1) / 4, (B + 1) / 4, ?_⟩⟩
    have h1 : 4 * ((A - 1) / 4) = A - 1 := by omega
    have h2 : 4 * ((B + 1) / 4) = B + 1 := by omega
    apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    have h1c : (4 : ℂ) * (((A - 1) / 4 : ℤ) : ℂ) = (A : ℂ) - 1 := by exact_mod_cast h1
    have h2c : (4 : ℂ) * (((B + 1) / 4 : ℤ) : ℂ) = (B : ℂ) + 1 := by exact_mod_cast h2
    rw [mul_sub, h4z]; dsimp [A, B] at h1c h2c ⊢
    push_cast at h1c h2c ⊢
    have hI : Complex.I ^ (2 : ℕ) * ((-1 + Complex.I) / 4) = (1 - Complex.I) / 4 := by
      apply Complex.ext <;> simp [sq] <;> ring
    rw [hI]
    linear_combination h1c + Complex.I * h2c
  · refine ⟨3, unitSquare_mem_lattice_iff'.mpr ⟨(A - 1) / 4, (B - 1) / 4, ?_⟩⟩
    have h1 : 4 * ((A - 1) / 4) = A - 1 := by omega
    have h2 : 4 * ((B - 1) / 4) = B - 1 := by omega
    apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    have h1c : (4 : ℂ) * (((A - 1) / 4 : ℤ) : ℂ) = (A : ℂ) - 1 := by exact_mod_cast h1
    have h2c : (4 : ℂ) * (((B - 1) / 4 : ℤ) : ℂ) = (B : ℂ) - 1 := by exact_mod_cast h2
    rw [mul_sub, h4z]; dsimp [A, B] at h1c h2c ⊢
    push_cast at h1c h2c ⊢
    have hI : Complex.I ^ (3 : ℕ) * ((-1 + Complex.I) / 4) = (1 + Complex.I) / 4 := by
      apply Complex.ext <;> simp [pow_succ]; ring
    rw [hI]
    linear_combination h1c + Complex.I * h2c

/-- Local differentiability of `plaquetteEllipticH` away from `isPlaquettePole`, and local
differentiability of `w ↦ plaquetteEllipticH w - 1 / (w + 1)` at `w = -1`. -/
private lemma plaquetteEllipticH_differentiable_and_residue :
    (∀ w₀ : ℂ, ¬ isPlaquettePole w₀ → DifferentiableAt ℂ plaquetteEllipticH w₀) ∧
    DifferentiableAt ℂ (fun w : ℂ => plaquetteEllipticH w - 1 / (w + 1)) (-1) := by
  have htail_diff : ∀ (w₀ : ℂ) (M : ℤ), (0 : ℤ) ≤ M → ‖w₀‖ + 18 ≤ (M : ℝ) →
      let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
      (∀ w : ℂ, plaquetteEllipticH w =
        (∑ mn ∈ box, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) +
        (∑' mn : ℤ × ℤ, if mn ∈ box then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)))) ∧
      DifferentiableAt ℂ
        (fun w : ℂ => ∑' mn : ℤ × ℤ, if mn ∈ box then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) w₀ := by
    intro w₀ M _hM0 hM_ge box
    have hsplit : ∀ w : ℂ, plaquetteEllipticH w =
        (∑ mn ∈ box, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) +
        (∑' mn : ℤ × ℤ, if mn ∈ box then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
      intro w
      unfold plaquetteEllipticH
      have hsum := summable_plaquetteEllipticH w
      have hfin_eq : (∑ mn ∈ box, if mn ∈ box then
          plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) else 0) =
          ∑ mn ∈ box, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) :=
        Finset.sum_congr rfl fun mn hmn => if_pos hmn
      have h1 : Summable (fun mn : ℤ × ℤ => if mn ∈ box then
          plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) else 0) :=
        summable_of_ne_finset_zero (s := box) fun mn hmn => if_neg hmn
      have h2 : Summable (fun mn : ℤ × ℤ => if mn ∈ box then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
        refine (hsum.sub h1).congr fun mn => ?_
        dsimp; by_cases h : mn ∈ box <;> simp [h]
      have hadd := h1.tsum_add h2
      have htot : (fun mn : ℤ × ℤ =>
          plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) =
          fun mn : ℤ × ℤ =>
            (if mn ∈ box then plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) else 0) +
            (if mn ∈ box then 0 else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
        ext mn; by_cases h : mn ∈ box <;> simp [h]
      calc (∑' mn : ℤ × ℤ, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)))
          = ∑' mn : ℤ × ℤ,
              ((if mn ∈ box then plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) else 0) +
               (if mn ∈ box then 0 else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)))) := by
            rw [htot]
        _ = (∑' mn : ℤ × ℤ, if mn ∈ box then plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)) else 0) +
            (∑' mn : ℤ × ℤ, if mn ∈ box then 0 else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) :=
            hadd
        _ = (∑ mn ∈ box, plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) +
            (∑' mn : ℤ × ℤ, if mn ∈ box then 0 else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
            rw [tsum_eq_sum (s := box) (fun mn hmn => if_neg hmn), hfin_eq]
    refine ⟨hsplit, ?_⟩
    have hdiff_on : DifferentiableOn ℂ
        (fun w : ℂ => ∑' mn : ℤ × ℤ, if mn ∈ box then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I)))
        (Metric.ball w₀ 1) := by
      refine differentiableOn_tsum_of_summable_norm
        (summable_int_prod_inv_cube'.mul_left 512)
        (fun mn => ?_) Metric.isOpen_ball (fun mn w hw => ?_)
      · by_cases hmn : mn ∈ box
        · simp only [if_pos hmn]; exact differentiableOn_const 0
        · simp only [if_neg hmn]
          unfold plaquetteBlock4
          refine DifferentiableOn.fun_sum fun rx _ => DifferentiableOn.fun_sum fun ry _ => ?_
          refine DifferentiableOn.div (differentiableOn_const _) (by fun_prop) fun w hw => ?_
          have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hw
            have := norm_sub_norm_le w w₀
            linarith
          have hmn_gt : (M : ℝ) < (|mn.1| + |mn.2| : ℝ) := by
            by_contra hle
            apply hmn
            have hle_z : |mn.1| + |mn.2| ≤ M := by exact_mod_cast (not_lt.mp hle)
            simp only [box, Finset.mem_product, Finset.mem_Icc]
            exact ⟨abs_le.mp (by linarith [abs_nonneg mn.2]),
              abs_le.mp (by linarith [abs_nonneg mn.1])⟩
          have hu16 := (plaqBlockAB_tail_norm_le (by positivity) hw_le (by linarith)).1
          have hrx_le : ‖((rx.val : ℂ) - (ry.val : ℂ) * Complex.I)‖ ≤ 6 := by
            have h1 := norm_sub_le (rx.val : ℂ) ((ry.val : ℂ) * Complex.I)
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_natCast] at h1
            have : (rx.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : rx.val ≤ 3)
            have : (ry.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : ry.val ≤ 3)
            linarith
          intro hzero
          have htri := norm_sub_norm_le (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))
            (-((rx.val : ℂ) - (ry.val : ℂ) * Complex.I))
          rw [sub_neg_eq_add, hzero, norm_zero, norm_neg] at htri
          linarith
      · by_cases hmn : mn ∈ box
        · simp only [if_pos hmn, norm_zero]
          have h1 : (0 : ℝ) ≤ ((|mn.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.1
          have h2 : (0 : ℝ) ≤ ((|mn.2| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg mn.2
          have : 0 < (|mn.1| + |mn.2| + 1 : ℝ) := by linarith
          positivity
        · simp only [if_neg hmn, plaquetteBlock4_eq_A_sub_I_B]
          have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hw
            have := norm_sub_norm_le w w₀
            linarith
          have hmn_gt : (M : ℝ) < (|mn.1| + |mn.2| : ℝ) := by
            by_contra hle
            apply hmn
            have hle_z : |mn.1| + |mn.2| ≤ M := by exact_mod_cast (not_lt.mp hle)
            simp only [box, Finset.mem_product, Finset.mem_Icc]
            exact ⟨abs_le.mp (by linarith [abs_nonneg mn.2]),
              abs_le.mp (by linarith [abs_nonneg mn.1])⟩
          rcases plaqBlockAB_tail_norm_le (by positivity) hw_le (by linarith) with ⟨_, hA, hB⟩
          refine le_trans (norm_sub_le _ _) ?_
          rw [norm_mul, Complex.norm_I, one_mul]
          linarith
    exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have heps_odd : ∀ (rx ry : Fin 4),
      eps2p2iInvMod4 ((rx.val : ZMod 4), (ry.val : ZMod 4)) ≠ 0 →
      (rx.val + ry.val) % 2 = 1 := by
    intro rx ry heps
    revert heps rx ry; decide
  refine ⟨?_, ?_⟩
  · intro w₀ hnot_pole
    suffices ∀ (M : ℤ), (0 : ℤ) ≤ M → ‖w₀‖ + 18 ≤ (M : ℝ) →
        DifferentiableAt ℂ plaquetteEllipticH w₀ by
      exact this ((Nat.ceil ‖w₀‖ + 18 : ℕ) : ℤ) (by positivity)
        (by push_cast; linarith [Nat.le_ceil ‖w₀‖])
    intro M hM0 hM_ge
    rcases htail_diff w₀ M hM0 hM_ge with ⟨hsplit, htd⟩
    have heq : plaquetteEllipticH = fun w =>
        (∑ mn ∈ Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M,
          plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) +
        (∑' mn : ℤ × ℤ,
          if mn ∈ Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M then 0
          else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) :=
      funext hsplit
    rw [heq]
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun mn _ => ?_) htd
    unfold plaquetteBlock4
    refine DifferentiableAt.fun_sum fun rx _ => DifferentiableAt.fun_sum fun ry _ => ?_
    by_cases heps : eps2p2iInvMod4 ((rx.val : ZMod 4), (ry.val : ZMod 4)) = 0
    · simp [heps, show gaussIntToC 0 = 0 by dsimp [gaussIntToC]; simp]
    · refine DifferentiableAt.div (differentiableAt_const _) (by fun_prop) fun hden => ?_
      apply hnot_pole
      refine ⟨4 * mn.1 + (rx.val : ℤ), 4 * mn.2 + (ry.val : ℤ), ?_, ?_⟩
      · have hodd := heps_odd rx ry heps
        omega
      · push_cast; linear_combination hden
  · suffices ∀ (M : ℤ), (0 : ℤ) ≤ M → ‖(-1 : ℂ)‖ + 18 ≤ (M : ℝ) →
        DifferentiableAt ℂ (fun w : ℂ => plaquetteEllipticH w - 1 / (w + 1)) (-1) by
      exact this 20 (by norm_num) (by rw [norm_neg, norm_one]; norm_num)
    intro M hM_pos hM_ge
    rcases htail_diff (-1) M hM_pos hM_ge with ⟨hsplit, htd⟩
    let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
    have h00_mem : ((0 : ℤ), (0 : ℤ)) ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by linarith, hM_pos⟩, ⟨by linarith, hM_pos⟩⟩
    have heq : (fun w : ℂ => plaquetteEllipticH w - 1 / (w + 1)) =
        fun w : ℂ =>
          ((∑ mn ∈ box.erase (0, 0),
              plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) +
            (plaquetteBlock4 w - 1 / (w + 1))) +
          (∑' mn : ℤ × ℤ, if mn ∈ box then 0
            else plaquetteBlock4 (w + 4 * ((mn.1 : ℂ) - (mn.2 : ℂ) * Complex.I))) := by
      ext w
      rw [hsplit w]
      dsimp only [box] at h00_mem ⊢
      rw [← Finset.add_sum_erase _ _ h00_mem]
      rw [show w + 4 * ((((0 : ℤ) : ℂ) - ((0 : ℤ) : ℂ) * Complex.I)) = w by push_cast; ring]
      ring
    rw [heq]
    refine DifferentiableAt.add (DifferentiableAt.add (DifferentiableAt.fun_sum fun mn hmn => ?_) ?_) htd
    · have hmn_ne : mn ≠ (0, 0) := (Finset.mem_erase.mp hmn).1
      unfold plaquetteBlock4
      refine DifferentiableAt.fun_sum fun rx _ => DifferentiableAt.fun_sum fun ry _ => ?_
      refine DifferentiableAt.div (differentiableAt_const _) (by fun_prop) fun hden => ?_
      have hre := congr_arg Complex.re hden
      have him := congr_arg Complex.im hden
      simp at hre him
      have hre' : ((-1 : ℤ) : ℝ) + 4 * (mn.1 : ℝ) + (rx.val : ℝ) = 0 := by push_cast; linarith
      have him' : ((-4 : ℤ) : ℝ) * (mn.2 : ℝ) - (ry.val : ℝ) = 0 := by push_cast; linarith
      have hre_z : (-1 : ℤ) + 4 * mn.1 + (rx.val : ℤ) = 0 := by exact_mod_cast hre'
      have him_z : (-4 : ℤ) * mn.2 - (ry.val : ℤ) = 0 := by exact_mod_cast him'
      have hm0 : mn.1 = 0 := by omega
      have hn0 : mn.2 = 0 := by omega
      exact hmn_ne (Prod.ext hm0 hn0)
    · -- At `mn = (0, 0)`, subtracting `1 / (w + 1)` cancels the `(rx = 1, ry = 0)` pole!
      have hcancel00 : (fun w : ℂ => plaquetteBlock4 w - 1 / (w + 1)) =
          fun w : ℂ =>
            -1 / (w + 3) - 1 / (w + 1 - 2 * Complex.I) + 1 / (w + 3 - 2 * Complex.I) -
            Complex.I * plaqBlockB w := by
        ext w; rw [plaquetteBlock4_eq_A_sub_I_B]; unfold plaqBlockA; ring
      rw [hcancel00]
      unfold plaqBlockB
      have ne1 : (-1 : ℂ) + 3 ≠ 0 := by norm_num
      have ne2 : (-1 : ℂ) + 1 - 2 * Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have ne3 : (-1 : ℂ) + 3 - 2 * Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have ne4 : (-1 : ℂ) - Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have ne5 : (-1 : ℂ) + 2 - Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have ne6 : (-1 : ℂ) - 3 * Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have ne7 : (-1 : ℂ) + 2 - 3 * Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      fun_prop (disch := assumption)

set_option maxHeartbeats 600000 in
/-- **Exact Weierstrass–Liouville Rational Identification of `plaquetteEllipticH`**:
`plaquetteEllipticH 0 ≠ 0`, and for every `z ∈ ℂ` not in the `4`-coset pole locus
`(2 + 2i) z ∈ ℤ[i] ∧ 2 z ∉ ℤ[i]`:
- If `z ∈ ℤ[i]`, `plaquetteEllipticH ((2 + 2i) z) = plaquetteEllipticH 0`;
- If `z ∉ ℤ[i]`, `weierX z ^ 2 + 1 ≠ 0` and
  `plaquetteEllipticH ((2 + 2i) z) = plaquetteEllipticH 0 * (weierX z ^ 2 - 1) / (weierX z ^ 2 + 1)`. -/
theorem plaquetteEllipticH_eq_zero_mul_weierX_kernel :
    plaquetteEllipticH 0 ≠ 0 ∧
    (∀ z : ℂ, z ∉ L₀.lattice →
      ¬ ((2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) →
      weierX z ^ 2 + 1 ≠ 0 ∧
      plaquetteEllipticH ((2 + 2 * Complex.I) * z) =
        plaquetteEllipticH 0 * ((weierX z ^ 2 - 1) / (weierX z ^ 2 + 1))) := by
  rcases unitSquare_g2_and_e1_ne_zero with ⟨hg2_eq, _, he1_ne, _, _⟩
  rcases weierYScale_sq_and_ne_zero' with ⟨hs_sq, hs_ne⟩
  rcases weierXY_lemniscatic_laws with
    ⟨hcurve, hXY_per, hXY_neg, hXY_I, _, _, hXz₀, hXpole_iff⟩
  rcases plaquetteEllipticH_symmetries with ⟨_, hH_I, _, hH_per, hH_1pI⟩
  rcases plaquetteEllipticH_differentiable_and_residue with ⟨hH_diff, hH_res⟩
  let ratKernel : ℂ → ℂ := fun z =>
    open Classical in
    if (2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice then 0
    else if z ∈ L₀.lattice then 1
    else (weierX z ^ 2 - 1) / (weierX z ^ 2 + 1)
  have hrat_per : ∀ (z : ℂ) (l : L₀.lattice), ratKernel (z + l.1) = ratKernel z := by
    intro z l
    dsimp only [ratKernel]
    have hl2p2i : (2 + 2 * Complex.I) * l.1 ∈ L₀.lattice := unitSquare_mul_gauss_mem' 2 2 l.2
    have hl2 : 2 * l.1 ∈ L₀.lattice := by
      simpa using unitSquare_mul_gauss_mem' 2 0 l.2
    have hm1 : ((2 + 2 * Complex.I) * (z + l.1) ∈ L₀.lattice) ↔
        ((2 + 2 * Complex.I) * z ∈ L₀.lattice) := by
      rw [mul_add]; exact L₀.lattice.toAddSubgroup.add_mem_cancel_right hl2p2i
    have hm2 : (2 * (z + l.1) ∈ L₀.lattice) ↔ (2 * z ∈ L₀.lattice) := by
      rw [mul_add]; exact L₀.lattice.toAddSubgroup.add_mem_cancel_right hl2
    have hm0 : (z + l.1 ∈ L₀.lattice) ↔ (z ∈ L₀.lattice) :=
      L₀.lattice.toAddSubgroup.add_mem_cancel_right l.2
    by_cases hp : (2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice
    · rw [if_pos (by tauto), if_pos hp]
    · rw [if_neg (by tauto), if_neg hp]
      by_cases hz : z ∈ L₀.lattice
      · rw [if_pos (hm0.mpr hz), if_pos hz]
      · rw [if_neg (mt hm0.mp hz), if_neg hz, (hXY_per z l).1]
  have hmul_I_mem_iff : ∀ w : ℂ, Complex.I * w ∈ L₀.lattice ↔ w ∈ L₀.lattice := by
    intro w
    refine ⟨fun h => ?_, fun h => by simpa using unitSquare_mul_gauss_mem' 0 1 h⟩
    exact unitSquare_mul_gauss_eq_mem 0 (-1) h (by push_cast; apply Complex.ext <;> simp)
  have hrat_I : ∀ z : ℂ, ratKernel (Complex.I * z) = ratKernel z := by
    intro z
    dsimp only [ratKernel]
    have hm1 : ((2 + 2 * Complex.I) * (Complex.I * z) ∈ L₀.lattice) ↔
        ((2 + 2 * Complex.I) * z ∈ L₀.lattice) := by
      rw [show (2 + 2 * Complex.I) * (Complex.I * z) = Complex.I * ((2 + 2 * Complex.I) * z) by ring]
      exact hmul_I_mem_iff _
    have hm2 : (2 * (Complex.I * z) ∈ L₀.lattice) ↔ (2 * z ∈ L₀.lattice) := by
      rw [show 2 * (Complex.I * z) = Complex.I * (2 * z) by ring]
      exact hmul_I_mem_iff _
    have hm0 : (Complex.I * z ∈ L₀.lattice) ↔ (z ∈ L₀.lattice) := hmul_I_mem_iff z
    by_cases hp : (2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice
    · rw [if_pos (by tauto), if_pos hp]
    · rw [if_neg (by tauto), if_neg hp]
      by_cases hz : z ∈ L₀.lattice
      · rw [if_pos (hm0.mpr hz), if_pos hz]
      · rw [if_neg (mt hm0.mp hz), if_neg hz, (hXY_I z).1, neg_sq]
  -- Differentiability of `ratKernel` at `z = 0`!
  have hrat_diff_0 : DifferentiableAt ℂ ratKernel 0 := by
    let G0 : ℂ → ℂ := fun w =>
      ((w ^ 2 * ℘[L₀ - (0 : ℂ)] w + 1) ^ 2 - unitSquareE1 ^ 2 * w ^ 4) /
        ((w ^ 2 * ℘[L₀ - (0 : ℂ)] w + 1) ^ 2 + unitSquareE1 ^ 2 * w ^ 4)
    have hG0_diff : DifferentiableAt ℂ G0 0 := by
      dsimp [G0]
      have ha : DifferentiableAt ℂ ℘[L₀ - (0 : ℂ)] 0 :=
        (L₀.analyticAt_weierstrassPExcept 0).differentiableAt
      have hden0 : ((0 : ℂ) ^ 2 * ℘[L₀ - (0 : ℂ)] 0 + 1) ^ 2 + unitSquareE1 ^ 2 * (0 : ℂ) ^ 4 ≠ 0 := by
        norm_num
      fun_prop (disch := assumption)
    -- Show `ratKernel =ᶠ[𝓝 0] G0`:
    have hnhd_2p2i : ((fun w : ℂ => (2 + 2 * Complex.I) * w) ⁻¹' (↑L₀.lattice \ {(0 : ℂ)})ᶜ) ∈ 𝓝 (0 : ℂ) := by
      have hc : ContinuousAt (fun w : ℂ => (2 + 2 * Complex.I) * w) 0 := by fun_prop
      have h0 : (2 + 2 * Complex.I) * (0 : ℂ) = 0 := mul_zero _
      exact hc.preimage_mem_nhds (h0.symm ▸ L₀.compl_lattice_diff_singleton_mem_nhds 0)
    refine hG0_diff.congr_of_eventuallyEq ?_
    filter_upwards [L₀.compl_lattice_diff_singleton_mem_nhds 0, hnhd_2p2i] with w hw1 hw2
    by_cases hw0 : w = 0
    · subst hw0
      dsimp [ratKernel, G0]
      have hnot : ¬ ((2 + 2 * Complex.I) * (0 : ℂ) ∈ L₀.lattice ∧ 2 * (0 : ℂ) ∉ L₀.lattice) := by
        simp [zero_mem]
      rw [if_neg hnot, if_pos (zero_mem _)]
      norm_num
    · have hw_not : w ∉ L₀.lattice := fun hm => hw1 ⟨hm, hw0⟩
      have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this
      have hm_not : (2 + 2 * Complex.I) * w ∉ L₀.lattice := fun hm =>
        hw2 ⟨hm, mul_ne_zero h2p2i_ne hw0⟩
      have hnot_p : ¬ ((2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice) :=
        fun hp => hm_not hp.1
      have hp_eq : ℘[L₀] w = ℘[L₀ - (0 : ℂ)] w + 1 / w ^ 2 := by
        have := L₀.weierstrassPExcept_add ⟨0, zero_mem _⟩ w
        dsimp at this; rw [← this]; simp
      dsimp [ratKernel, G0, weierX]
      rw [if_neg hnot_p, if_neg hw_not, hp_eq]
      have he1w_ne : unitSquareE1 * w ^ 2 ≠ 0 := mul_ne_zero he1_ne (pow_ne_zero 2 hw0)
      field_simp [he1_ne, hw0]
  -- Residue analysis at `z₀ = (-1 + I) / 4`!
  let z₀ : ℂ := (-1 + Complex.I) / 4
  have hz₀_2p2i : (2 + 2 * Complex.I) * z₀ = -1 := by
    dsimp [z₀]; apply Complex.ext <;> simp <;> ring
  have hz₀_not_lat : z₀ ∉ L₀.lattice := by
    intro hm
    rcases unitSquare_mem_lattice_iff'.mp hm with ⟨m, n, hmn⟩
    have hre := congr_arg Complex.re hmn
    simp [z₀] at hre
    have h4 : 4 * (m : ℝ) = -1 := by linarith
    have h4z : 4 * m = -1 := by exact_mod_cast h4
    omega
  have hz₀_pole : (2 + 2 * Complex.I) * z₀ ∈ L₀.lattice ∧ 2 * z₀ ∉ L₀.lattice := by
    refine ⟨?_, ?_⟩
    · rw [hz₀_2p2i]; exact L₀.lattice.neg_mem L₀.ω₁_mem_lattice
    · intro h2z
      rcases unitSquare_mem_lattice_iff'.mp h2z with ⟨m, n, hmn⟩
      have hre := congr_arg Complex.re hmn
      simp [z₀] at hre
      have h2 : 2 * (m : ℝ) = -1 := by linarith
      have h2_int : 2 * m = -1 := by exact_mod_cast h2
      omega
  have hP'z₀_ne : ℘'[L₀] z₀ ≠ 0 := by
    intro h0
    have hY0 : weierY z₀ = 0 := by dsimp [weierY]; rw [h0, zero_div]
    have hc := hcurve z₀ hz₀_not_lat
    rw [hY0, hXz₀] at hc
    have him := congr_arg Complex.im hc
    simp [pow_succ] at him
    norm_num at him
  let B : ℂ → ℂ := fun w => weierX w ^ 2 + 1
  let d₀ : ℂ := 2 * Complex.I * (℘'[L₀] z₀ / unitSquareE1)
  have hd₀_ne : d₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (div_ne_zero hP'z₀_ne he1_ne)
  have hB_z₀ : B z₀ = 0 := by
    dsimp [B]; rw [hXz₀, Complex.I_sq, neg_add_cancel]
  have hB_hasDeriv : HasDerivAt B d₀ z₀ := by
    have hdP : HasDerivAt ℘[L₀] (℘'[L₀] z₀) z₀ := by
      rw [← L₀.deriv_weierstrassP]
      exact (L₀.analyticOnNhd_weierstrassP z₀ hz₀_not_lat).differentiableAt.hasDerivAt
    have hdX : HasDerivAt weierX (℘'[L₀] z₀ / unitSquareE1) z₀ := hdP.div_const unitSquareE1
    convert (hdX.pow 2).add_const (1 : ℂ) using 1
    dsimp [d₀]; rw [hXz₀]; ring
  have hB_diff_nhd : DifferentiableOn ℂ B (↑L₀.lattice)ᶜ := by
    intro w hw
    dsimp [B, weierX]
    have hd := (L₀.analyticOnNhd_weierstrassP w hw).differentiableAt
    exact (((hd.div_const unitSquareE1).pow 2).add_const 1).differentiableWithinAt
  have hdslope_diff : DifferentiableAt ℂ (dslope B z₀) z₀ := by
    have hnhd : (↑L₀.lattice)ᶜ ∈ 𝓝 z₀ := L₀.isClosed_lattice.isOpen_compl.mem_nhds hz₀_not_lat
    exact ((Complex.differentiableOn_dslope hnhd).mpr hB_diff_nhd).differentiableAt hnhd
  have hdslope_z₀ : dslope B z₀ z₀ = d₀ := by
    rw [dslope_same, hB_hasDeriv.deriv]
  let κ : ℂ := (-d₀) / (2 * (2 + 2 * Complex.I))
  have hκ_ne : κ ≠ 0 := by
    dsimp [κ]
    refine div_ne_zero (neg_ne_zero.mpr hd₀_ne) (mul_ne_zero (by norm_num) ?_)
    intro h0; have := congr_arg Complex.re h0; simp at this
  let rawDiff : ℂ → ℂ := fun w => plaquetteEllipticH ((2 + 2 * Complex.I) * w) - κ * ratKernel w
  let L_pole : ℂ := limUnder (𝓝[≠] z₀) rawDiff
  let limDiff : ℂ → ℂ := fun w =>
    open Classical in
    if (2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice then L_pole
    else rawDiff w
  have hraw_per : ∀ (w : ℂ) (l : L₀.lattice), rawDiff (w + l.1) = rawDiff w := by
    intro w l; dsimp [rawDiff]; rw [hH_per w l, hrat_per w l]
  have hraw_I : ∀ w : ℂ, rawDiff (Complex.I * w) = rawDiff w := by
    intro w; dsimp [rawDiff]
    rw [show (2 + 2 * Complex.I) * (Complex.I * w) = Complex.I * ((2 + 2 * Complex.I) * w) by ring,
      hH_I, hrat_I]
  have hlim_per : ∀ (w : ℂ) (l : L₀.lattice), limDiff (w + l.1) = limDiff w := by
    intro w l
    dsimp only [limDiff]
    have hl2p2i : (2 + 2 * Complex.I) * l.1 ∈ L₀.lattice := unitSquare_mul_gauss_mem' 2 2 l.2
    have hl2 : 2 * l.1 ∈ L₀.lattice := by simpa using unitSquare_mul_gauss_mem' 2 0 l.2
    have hm1 : ((2 + 2 * Complex.I) * (w + l.1) ∈ L₀.lattice) ↔
        ((2 + 2 * Complex.I) * w ∈ L₀.lattice) := by
      rw [mul_add]; exact L₀.lattice.toAddSubgroup.add_mem_cancel_right hl2p2i
    have hm2 : (2 * (w + l.1) ∈ L₀.lattice) ↔ (2 * w ∈ L₀.lattice) := by
      rw [mul_add]; exact L₀.lattice.toAddSubgroup.add_mem_cancel_right hl2
    by_cases hp : (2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice
    · rw [if_pos (by tauto), if_pos hp]
    · rw [if_neg (by tauto), if_neg hp, hraw_per w l]
  have hlim_I : ∀ w : ℂ, limDiff (Complex.I * w) = limDiff w := by
    intro w
    dsimp only [limDiff]
    have hm1 : ((2 + 2 * Complex.I) * (Complex.I * w) ∈ L₀.lattice) ↔
        ((2 + 2 * Complex.I) * w ∈ L₀.lattice) := by
      rw [show (2 + 2 * Complex.I) * (Complex.I * w) = Complex.I * ((2 + 2 * Complex.I) * w) by ring]
      exact hmul_I_mem_iff _
    have hm2 : (2 * (Complex.I * w) ∈ L₀.lattice) ↔ (2 * w ∈ L₀.lattice) := by
      rw [show 2 * (Complex.I * w) = Complex.I * (2 * w) by ring]
      exact hmul_I_mem_iff _
    by_cases hp : (2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice
    · rw [if_pos (by tauto), if_pos hp]
    · rw [if_neg (by tauto), if_neg hp, hraw_I w]
  -- Non-pole differentiability of `limDiff`:
  have hlim_diff_nonpole : ∀ x : ℂ,
      ¬ ((2 + 2 * Complex.I) * x ∈ L₀.lattice ∧ 2 * x ∉ L₀.lattice) →
      DifferentiableAt ℂ limDiff x := by
    intro x hnot_p
    -- Open neighborhood avoiding the closed discrete set `(2 + 2i)⁻¹ L₀.lattice`... wait:
    -- Notice `x` could satisfy `2 * x ∈ L₀.lattice` (where `(2 + 2i) * x ∈ L₀.lattice` IS true,
    -- e.g. `x = 0` or `x = 1/2`), while for `w ≠ x` very close to `x`, `(2 + 2i) * w ∉ L₀.lattice`!
    -- Indeed `(2 + 2i)⁻¹ L₀.lattice \ {x}` is closed, so for ALL `w` in an open neighborhood `U` of `x`
    -- (`w ≠ x`), `(2 + 2i) * w ∉ L₀.lattice`, AND at `w = x` itself `hnot_p` holds!
    -- Therefore `limDiff =ᶠ[𝓝 x] rawDiff` for EVERY non-pole `x`!!
    have hnhd_no_pole : ∀ᶠ w in 𝓝 x,
        ¬ ((2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice) := by
      have hc : ContinuousAt (fun w : ℂ => (2 + 2 * Complex.I) * w) x := by fun_prop
      have hopen := hc.preimage_mem_nhds
        (L₀.compl_lattice_diff_singleton_mem_nhds ((2 + 2 * Complex.I) * x))
      filter_upwards [hopen] with w hw
      by_cases hwx : w = x
      · subst hwx; exact hnot_p
      · intro hp
        have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this
        exact hw ⟨hp.1, fun heq => hwx (mul_left_cancel₀ h2p2i_ne heq)⟩
    have hev_raw : limDiff =ᶠ[𝓝 x] rawDiff := by
      filter_upwards [hnhd_no_pole] with w hw
      dsimp [limDiff]; rw [if_neg hw]
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.sub ?_ (DifferentiableAt.const_mul ?_ κ)) hev_raw
    · have hnp : ¬ isPlaquettePole ((2 + 2 * Complex.I) * x) :=
        mt (isPlaquettePole_two_add_two_I_iff x).mp hnot_p
      exact (hH_diff _ hnp).comp x (by fun_prop)
    · by_cases hx_lat : x ∈ L₀.lattice
      · have h0 := hrat_diff_0
        rw [← sub_self x] at h0
        have hcomp : DifferentiableAt ℂ (fun w => ratKernel (w - x)) x :=
          DifferentiableAt.comp (g := ratKernel) (f := fun w => w - x) x h0 (by fun_prop)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        dsimp
        have := hrat_per (w - x) ⟨x, hx_lat⟩
        rwa [sub_add_cancel] at this
      · have hB_ne : weierX x ^ 2 + 1 ≠ 0 := fun h0 => hnot_p (hXpole_iff x hx_lat h0)
        have hdiff_frac : DifferentiableAt ℂ (fun w => (weierX w ^ 2 - 1) / (weierX w ^ 2 + 1)) x := by
          dsimp [weierX]
          have hd := (L₀.analyticOnNhd_weierstrassP x hx_lat).differentiableAt
          fun_prop (disch := assumption)
        refine hdiff_frac.congr_of_eventuallyEq ?_
        filter_upwards [hnhd_no_pole, L₀.isClosed_lattice.isOpen_compl.mem_nhds hx_lat] with w hw1 hw2
        have hw2' : w ∉ L₀.lattice := hw2
        dsimp [ratKernel]
        rw [if_neg hw1, if_neg hw2']
  -- Continuity & differentiability of `limDiff` at `z₀` via `dslope` residue cancellation!
  have hlim_diff_z₀ : DifferentiableAt ℂ limDiff z₀ := by
    let Hreg : ℂ → ℂ := fun w =>
      plaquetteEllipticH ((2 + 2 * Complex.I) * w) - 1 / ((2 + 2 * Complex.I) * w + 1)
    have hHreg_cont : ContinuousAt Hreg z₀ := by
      have hd : DifferentiableAt ℂ (fun u => plaquetteEllipticH u - 1 / (u + 1))
          ((2 + 2 * Complex.I) * z₀) := hz₀_2p2i.symm ▸ hH_res
      exact (hd.comp z₀ (by fun_prop)).continuousAt
    let Q : ℂ → ℂ := fun w => (weierX w ^ 2 - 1) / dslope B z₀ w
    have hQ_diff : DifferentiableAt ℂ Q z₀ := by
      dsimp [Q, weierX]
      have hdP := (L₀.analyticOnNhd_weierstrassP z₀ hz₀_not_lat).differentiableAt
      have hden_ne : dslope B z₀ z₀ ≠ 0 := hdslope_z₀.symm ▸ hd₀_ne
      exact (((hdP.div_const unitSquareE1).pow 2).sub_const 1).div hdslope_diff hden_ne
    have hQ_z₀ : Q z₀ = (-2 : ℂ) / d₀ := by
      dsimp [Q]; rw [hXz₀, hdslope_z₀, Complex.I_sq]; norm_num
    have hdslopeQ_cont : ContinuousAt (dslope Q z₀) z₀ :=
      continuousAt_dslope_same.mpr hQ_diff
    -- On punctured neighborhood of `z₀`, `rawDiff w = Hreg w - κ * dslope Q z₀ w`!
    have hnhd_punc : ∀ᶠ w in 𝓝[≠] z₀,
        rawDiff w = Hreg w - κ * dslope Q z₀ w := by
      have hc2p2i : ContinuousAt (fun w : ℂ => (2 + 2 * Complex.I) * w) z₀ := by fun_prop
      have hopen1 := hc2p2i.preimage_mem_nhds
        (L₀.compl_lattice_diff_singleton_mem_nhds ((2 + 2 * Complex.I) * z₀))
      have hopen2 := L₀.isClosed_lattice.isOpen_compl.mem_nhds hz₀_not_lat
      have hopen3 : {w : ℂ | dslope B z₀ w ≠ 0} ∈ 𝓝 z₀ :=
        hdslope_diff.continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (hdslope_z₀.symm ▸ hd₀_ne))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds hopen1,
        mem_nhdsWithin_of_mem_nhds hopen2,
        mem_nhdsWithin_of_mem_nhds hopen3] with w (hw_ne : w ≠ z₀) hw1 hw2 hw3
      have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this
      have hm_not : (2 + 2 * Complex.I) * w ∉ L₀.lattice := fun hm =>
        hw1 ⟨hm, fun heq => hw_ne (mul_left_cancel₀ h2p2i_ne heq)⟩
      have hnot_p : ¬ ((2 + 2 * Complex.I) * w ∈ L₀.lattice ∧ 2 * w ∉ L₀.lattice) :=
        fun hp => hm_not hp.1
      have hw_not_lat : w ∉ L₀.lattice := hw2
      have hdsl_ne : dslope B z₀ w ≠ 0 := hw3
      have hsub_ne : w - z₀ ≠ 0 := sub_ne_zero.mpr hw_ne
      have hB_fac : weierX w ^ 2 + 1 = (w - z₀) * dslope B z₀ w := by
        have := sub_smul_dslope B z₀ w
        rw [hB_z₀, sub_zero, smul_eq_mul] at this
        exact this.symm
      have hdQ : dslope Q z₀ w = (Q w - (-2 : ℂ) / d₀) / (w - z₀) := by
        rw [dslope_of_ne Q hw_ne, ← hQ_z₀, slope_def_field]
      have h2p2i_fac : (2 + 2 * Complex.I) * w + 1 = (2 + 2 * Complex.I) * (w - z₀) := by
        rw [mul_sub, hz₀_2p2i]; ring
      dsimp only [rawDiff, Hreg, ratKernel]
      rw [if_neg hnot_p, if_neg hw_not_lat, hB_fac, hdQ, h2p2i_fac]
      dsimp only [Q, κ]
      field_simp [h2p2i_ne, hsub_ne, hdsl_ne, hd₀_ne]
      ring
    have htend : Tendsto rawDiff (𝓝[≠] z₀) (𝓝 (Hreg z₀ - κ * dslope Q z₀ z₀)) :=
      ((hHreg_cont.sub (hdslopeQ_cont.const_mul κ)).continuousWithinAt.tendsto).congr'
        (EventuallyEq.symm hnhd_punc)
    have hL_eq : L_pole = Hreg z₀ - κ * dslope Q z₀ z₀ := htend.limUnder_eq
    -- Open ball around `z₀` containing NO OTHER pole!
    have hc2p2i : ContinuousAt (fun w : ℂ => (2 + 2 * Complex.I) * w) z₀ := by fun_prop
    obtain ⟨U, hU_sub, hU_open, hz₀_U⟩ := mem_nhds_iff.mp
      (hc2p2i.preimage_mem_nhds
        (L₀.compl_lattice_diff_singleton_mem_nhds ((2 + 2 * Complex.I) * z₀)))
    have hU_nhds : U ∈ 𝓝 z₀ := hU_open.mem_nhds hz₀_U
    have hdiff_punc : DifferentiableOn ℂ limDiff (U \ {z₀}) := by
      intro w ⟨hwU, hw_ne⟩
      have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this
      have hm_not : (2 + 2 * Complex.I) * w ∉ L₀.lattice := fun hm =>
        (hU_sub hwU) ⟨hm, fun heq => hw_ne (mul_left_cancel₀ h2p2i_ne heq)⟩
      exact (hlim_diff_nonpole w (fun hp => hm_not hp.1)).differentiableWithinAt
    have hcont_z₀ : ContinuousAt limDiff z₀ := by
      rw [continuousAt_iff_punctured_nhds]
      have hlim_z₀ : limDiff z₀ = L_pole := if_pos hz₀_pole
      rw [hlim_z₀, hL_eq]
      refine htend.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU_nhds, self_mem_nhdsWithin] with w hwU hw_ne
      have h2p2i_ne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this
      have hm_not : (2 + 2 * Complex.I) * w ∉ L₀.lattice := fun hm =>
        (hU_sub hwU) ⟨hm, fun heq => hw_ne (mul_left_cancel₀ h2p2i_ne heq)⟩
      dsimp [limDiff]; rw [if_neg (fun hp => hm_not hp.1)]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds).mp
      ⟨hdiff_punc, hcont_z₀⟩).differentiableAt hU_nhds
  -- Entire differentiability of `limDiff` on all of `ℂ`!
  have hlim_entire : Differentiable ℂ limDiff := by
    intro x
    by_cases hp : (2 + 2 * Complex.I) * x ∈ L₀.lattice ∧ 2 * x ∉ L₀.lattice
    · rcases pole_coset_classification hp with ⟨r, hrlat⟩
      let l_shift : ℂ := x - Complex.I ^ r.val * z₀
      let rotMap : ℂ → ℂ := fun w => Complex.I ^ (4 - r.val) * (w - l_shift)
      have hI4_pow : ∀ k : ℕ, k ≤ 4 → Complex.I ^ (4 - k) * Complex.I ^ k = 1 := by
        intro k hk
        rw [← pow_add, Nat.sub_add_cancel hk]
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
      have hrot_x : rotMap x = z₀ := by
        dsimp [rotMap, l_shift]
        rw [sub_sub_cancel, ← mul_assoc, hI4_pow r.val (by omega), one_mul]
      have hlim_I_pow : ∀ (k : ℕ) (u : ℂ), limDiff (Complex.I ^ k * u) = limDiff u := by
        intro k
        induction k with
        | zero => intro u; simp
        | succ m ih => intro u; rw [pow_succ', mul_assoc, hlim_I, ih]
      have hcomp : DifferentiableAt ℂ (limDiff ∘ rotMap) x :=
        (hrot_x.symm ▸ hlim_diff_z₀).comp x (by dsimp [rotMap]; fun_prop)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      dsimp [rotMap]
      rw [hlim_I_pow]
      have := hlim_per (w - l_shift) ⟨l_shift, hrlat⟩
      rwa [sub_add_cancel] at this
    · exact hlim_diff_nonpole x hp
  -- Liouville's theorem + evaluation at `z = 1 / 2` and `z = 0`!
  have h12_not_lat := unitSquare_halfPeriod_zeros.1
  have h12_not_pole : ¬ ((2 + 2 * Complex.I) * (1 / 2 : ℂ) ∈ L₀.lattice ∧
      2 * (1 / 2 : ℂ) ∉ L₀.lattice) := by
    intro hp; apply hp.2; norm_num; exact L₀.ω₁_mem_lattice
  have hX12 : weierX (1 / 2) = 1 := div_self he1_ne
  have hlim_12 : limDiff (1 / 2) = 0 := by
    dsimp [limDiff, rawDiff, ratKernel]
    rw [if_neg h12_not_pole, if_neg h12_not_lat,
      show (2 + 2 * Complex.I) * (1 / 2 : ℂ) = 1 + Complex.I by ring,
      hH_1pI, hX12]
    norm_num
  have hlim_zero_all : ∀ z : ℂ, limDiff z = 0 := by
    intro z
    refine (hlim_entire.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L₀.lattice limDiff hlim_entire.continuous
        fun w l hl => hlim_per w ⟨l, hl⟩).isBounded z (1 / 2)).trans hlim_12
  have h0_not_pole : ¬ ((2 + 2 * Complex.I) * (0 : ℂ) ∈ L₀.lattice ∧ 2 * (0 : ℂ) ∉ L₀.lattice) := by
    simp [zero_mem]
  have hH0_eq_κ : plaquetteEllipticH 0 = κ := by
    have h0 := hlim_zero_all 0
    dsimp only [limDiff, rawDiff, ratKernel] at h0
    simp only [if_neg h0_not_pole, if_pos (zero_mem L₀.lattice), mul_zero, mul_one] at h0
    exact sub_eq_zero.mp h0
  refine ⟨hH0_eq_κ ▸ hκ_ne, fun z hz_not hnot_p => ?_⟩
  have hB_ne : weierX z ^ 2 + 1 ≠ 0 := fun h0 => hnot_p (hXpole_iff z hz_not h0)
  have hz_eq0 := hlim_zero_all z
  dsimp only [limDiff, rawDiff, ratKernel] at hz_eq0
  simp only [if_neg hnot_p, if_neg hz_not, ← hH0_eq_κ] at hz_eq0
  exact ⟨hB_ne, sub_eq_zero.mp hz_eq0⟩

/-!
## 3. Exact `[1 + 4i]` / `[1 - 4i]` `17`-Torsion Quartic Splitting, `256`-Point CRT Collapse to `damerellTorsionSum17`, & Unconditional Central Vanishing `foldedCentralL17 = 0`, `completedLambda17 1 = 0`
-/

/-- Duplication laws for `(weierX, weierY)` on `E_lem : Y² = X³ - X`:
- `weierX (2 * z) = (weierX z ^ 2 + 1) ^ 2 / (4 * weierX z * (weierX z ^ 2 - 1))`
- `weierY (2 * z) = weierY z * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) / (8 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2)`. -/
private lemma weierXY_duplication {z : ℂ} (h2z : 2 * z ∉ L₀.lattice) :
    weierX z ≠ 0 ∧
    weierX z ^ 2 - 1 ≠ 0 ∧
    weierX (2 * z) = (weierX z ^ 2 + 1) ^ 2 / (4 * weierX z * (weierX z ^ 2 - 1)) ∧
    weierY (2 * z) =
      weierY z * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) /
        (8 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2) := by
  rcases unitSquare_g2_and_e1_ne_zero with ⟨_, _, he1_ne, _, hzero_lat⟩
  rcases weierYScale_sq_and_ne_zero' with ⟨_, hs_ne⟩
  rcases weierXY_lemniscatic_laws with ⟨_, _, hXY_neg, hXY_I, _, hXY_1pI, _, _⟩
  have hmul_I_mem_iff : ∀ w : ℂ, Complex.I * w ∈ L₀.lattice ↔ w ∈ L₀.lattice := by
    intro w
    refine ⟨fun h => ?_, fun h => by simpa using unitSquare_mul_gauss_mem' 0 1 h⟩
    exact unitSquare_mul_gauss_eq_mem 0 (-1) h (by push_cast; apply Complex.ext <;> simp)
  -- Auxiliary formula `weierX (2 * w) = f₂ (weierX w)` for ALL `w` with `2 * w ∉ L₀.lattice`!
  have hdup_X : ∀ w : ℂ, 2 * w ∉ L₀.lattice →
      weierX w ≠ 0 ∧
      weierX w ^ 2 - 1 ≠ 0 ∧
      weierX (2 * w) = (weierX w ^ 2 + 1) ^ 2 / (4 * weierX w * (weierX w ^ 2 - 1)) := by
    intro w h2w
    have h1pI_w : (1 + Complex.I) * w ∉ L₀.lattice := fun hm =>
      h2w (unitSquare_mul_gauss_eq_mem 1 (-1) hm
        (by push_cast; ring_nf; rw [Complex.I_sq]; ring))
    have h1pI_sq_w : (1 + Complex.I) * ((1 + Complex.I) * w) ∉ L₀.lattice := by
      rw [show (1 + Complex.I) * ((1 + Complex.I) * w) = Complex.I * (2 * w) by
        apply Complex.ext <;> simp <;> ring]
      exact mt (hmul_I_mem_iff _).mp h2w
    have hXw_ne : weierX w ≠ 0 := by
      dsimp [weierX]; exact div_ne_zero (fun h0 => h1pI_w (hzero_lat w h0)) he1_ne
    have hX1_ne : weierX ((1 + Complex.I) * w) ≠ 0 := by
      dsimp [weierX]; exact div_ne_zero (fun h0 => h1pI_sq_w (hzero_lat _ h0)) he1_ne
    have hf1 := (hXY_1pI w h1pI_w).1
    have hf2 := (hXY_1pI ((1 + Complex.I) * w) h1pI_sq_w).1
    have hXw2_ne : weierX w ^ 2 - 1 ≠ 0 := fun h0 => by
      rw [h0, zero_div] at hf1; exact hX1_ne hf1
    have h2w_eq : 2 * w = -(Complex.I * ((1 + Complex.I) * ((1 + Complex.I) * w))) := by
      apply Complex.ext <;> simp <;> ring
    have hX2 : weierX (2 * w) = -weierX ((1 + Complex.I) * ((1 + Complex.I) * w)) := by
      conv_lhs => rw [h2w_eq]
      rw [(hXY_neg _).1, (hXY_I _).1]
    rw [hX2, hf2, hf1]
    have h2I_ne : 2 * Complex.I * weierX w ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hXw_ne
    refine ⟨hXw_ne, hXw2_ne, ?_⟩
    rw [div_pow, show (2 * Complex.I * weierX w) ^ 2 = -4 * weierX w ^ 2 by
      calc (2 * Complex.I * weierX w) ^ 2 = 4 * Complex.I ^ 2 * weierX w ^ 2 := by ring
        _ = -4 * weierX w ^ 2 := by rw [Complex.I_sq]; ring]
    field_simp [hXw_ne, hXw2_ne, Complex.I_ne_zero]
    ring
  rcases hdup_X z h2z with ⟨hXz_ne, hXz2_ne, hX2z⟩
  refine ⟨hXz_ne, hXz2_ne, hX2z, ?_⟩
  -- Differentiate `weierX (2 * w) = f₂ (weierX w)` at `w = z`!
  have hz_not : z ∉ L₀.lattice := fun hm =>
    h2z (by simpa using unitSquare_mul_gauss_mem' 2 0 hm)
  have hopen_2w : {w : ℂ | 2 * w ∉ L₀.lattice} ∈ 𝓝 z := by
    have hc : ContinuousAt (fun w : ℂ => 2 * w) z := by fun_prop
    exact hc.preimage_mem_nhds (L₀.isClosed_lattice.isOpen_compl.mem_nhds h2z)
  have hev : (fun w : ℂ => weierX (2 * w)) =ᶠ[𝓝 z]
      fun w : ℂ => (weierX w ^ 2 + 1) ^ 2 / (4 * weierX w * (weierX w ^ 2 - 1)) := by
    filter_upwards [hopen_2w] with w hw
    exact (hdup_X w hw).2.2
  have hd_lhs : HasDerivAt (fun w : ℂ => weierX (2 * w))
      (2 * (℘'[L₀] (2 * z) / unitSquareE1)) z := by
    have hdP : HasDerivAt ℘[L₀] (℘'[L₀] (2 * z)) (2 * z) := by
      rw [← L₀.deriv_weierstrassP]
      exact (L₀.analyticOnNhd_weierstrassP (2 * z) h2z).differentiableAt.hasDerivAt
    have hdX : HasDerivAt weierX (℘'[L₀] (2 * z) / unitSquareE1) (2 * z) :=
      hdP.div_const unitSquareE1
    convert hdX.comp z ((hasDerivAt_id z).const_mul 2) using 1
    dsimp; ring
  have hd_X : HasDerivAt weierX (℘'[L₀] z / unitSquareE1) z := by
    have hdP : HasDerivAt ℘[L₀] (℘'[L₀] z) z := by
      rw [← L₀.deriv_weierstrassP]
      exact (L₀.analyticOnNhd_weierstrassP z hz_not).differentiableAt.hasDerivAt
    exact hdP.div_const unitSquareE1
  have hden_ne : 4 * weierX z * (weierX z ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hXz_ne) hXz2_ne
  have hd_rhs : HasDerivAt (fun w : ℂ => (weierX w ^ 2 + 1) ^ 2 / (4 * weierX w * (weierX w ^ 2 - 1)))
      ((℘'[L₀] z / unitSquareE1) * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) /
        (4 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2)) z := by
    have hnum_d : HasDerivAt (fun w : ℂ => (weierX w ^ 2 + 1) ^ 2)
        (2 * (weierX z ^ 2 + 1) * (2 * weierX z * (℘'[L₀] z / unitSquareE1))) z := by
      convert (((hd_X.pow 2).add_const (1 : ℂ)).pow 2) using 1
      dsimp; ring
    have hden_d : HasDerivAt (fun w : ℂ => 4 * weierX w * (weierX w ^ 2 - 1))
        ((4 * (℘'[L₀] z / unitSquareE1)) * (weierX z ^ 2 - 1) +
          (4 * weierX z) * (2 * weierX z * (℘'[L₀] z / unitSquareE1))) z := by
      convert ((hd_X.const_mul 4).mul ((hd_X.pow 2).sub_const 1)) using 1
      dsimp; ring
    convert hnum_d.div hden_d hden_ne using 1
    field_simp [hXz_ne, hXz2_ne]
    ring
  have hderiv_eq : 2 * (℘'[L₀] (2 * z) / unitSquareE1) =
      (℘'[L₀] z / unitSquareE1) * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) /
        (4 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2) := by
    rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
  dsimp [weierY]
  have h8den_ne : 8 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXz_ne)) (pow_ne_zero 2 hXz2_ne)
  have h4den_ne : 4 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXz_ne)) (pow_ne_zero 2 hXz2_ne)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (div_ne_zero hs_ne he1_ne))
  calc (2 * (weierYScale / unitSquareE1)) * (℘'[L₀] (2 * z) / weierYScale)
      = 2 * (℘'[L₀] (2 * z) / unitSquareE1) := by field_simp [hs_ne, he1_ne]
    _ = (℘'[L₀] z / unitSquareE1) * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) /
          (4 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2) := hderiv_eq
    _ = (2 * (weierYScale / unitSquareE1)) *
          ((℘'[L₀] z / weierYScale) * (weierX z ^ 2 + 1) * (weierX z ^ 4 - 6 * weierX z ^ 2 + 1) /
            (8 * weierX z ^ 2 * (weierX z ^ 2 - 1) ^ 2)) := by
        field_simp [hs_ne, he1_ne, h4den_ne, h8den_ne]; ring

/-- Coprimality of `17` with `2, 4, 8` on `L₀.lattice`: if `17 * z ∈ L₀.lattice` and `z ∉ L₀.lattice`,
then `weierX z ≠ 0`, `weierX z ^ 2 - 1 ≠ 0`, `weierX z ^ 2 + 1 ≠ 0`, and `z` is not a pole of
`plaquetteEllipticH ((2 + 2i) ·)`. -/
private lemma torsion17_general_position {z : ℂ}
    (h17 : 17 * z ∈ L₀.lattice) (hnz : z ∉ L₀.lattice) :
    2 * z ∉ L₀.lattice ∧
    4 * z ∉ L₀.lattice ∧
    8 * z ∉ L₀.lattice ∧
    ¬ ((2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) ∧
    weierX z ≠ 0 ∧
    weierX z ^ 2 - 1 ≠ 0 ∧
    weierX z ^ 2 + 1 ≠ 0 := by
  have hnot8 : 8 * z ∉ L₀.lattice := fun h8 =>
    hnz (by
      have h16 : 16 * z ∈ L₀.lattice :=
        unitSquare_mul_gauss_eq_mem 2 0 h8 (by push_cast; ring)
      have := L₀.lattice.sub_mem h17 h16
      rwa [show 17 * z - 16 * z = z by ring] at this)
  have hnot4 : 4 * z ∉ L₀.lattice := fun h4 =>
    hnot8 (unitSquare_mul_gauss_eq_mem 2 0 h4 (by push_cast; ring))
  have hnot2 : 2 * z ∉ L₀.lattice := fun h2 =>
    hnot4 (unitSquare_mul_gauss_eq_mem 2 0 h2 (by push_cast; ring))
  have hnot_2p2i : (2 + 2 * Complex.I) * z ∉ L₀.lattice := fun hm =>
    hnot8 (unitSquare_mul_gauss_eq_mem 2 (-2) hm
      (by push_cast; ring_nf; rw [Complex.I_sq]; ring))
  have hnot_pole : ¬ ((2 + 2 * Complex.I) * z ∈ L₀.lattice ∧ 2 * z ∉ L₀.lattice) :=
    fun hp => hnot_2p2i hp.1
  rcases weierXY_duplication hnot2 with ⟨hX_ne, hX2m1_ne, _, _⟩
  have hX2p1_ne := (plaquetteEllipticH_eq_zero_mul_weierX_kernel.2 z hnz hnot_pole).1
  exact ⟨hnot2, hnot4, hnot8, hnot_pole, hX_ne, hX2m1_ne, hX2p1_ne⟩

/-- **Exact `[1 + 4i]`-Torsion Quartic Vanishing Law**:
Every nontrivial `[1 + 4i]`-torsion point `z ∈ ℂ / ℤ[i]` (`(1 + 4i) z ∈ ℤ[i]`, `z ∉ ℤ[i]`)
satisfies `lem17QuarticPlus (weierX z ^ 2) = 0`, and every nontrivial `[1 - 4i]`-torsion point
satisfies `lem17QuarticMinus (weierX z ^ 2) = 0`. -/
lemma weierX_sq_lem17Quartic_eq_zero :
    (∀ z : ℂ, (1 + 4 * Complex.I) * z ∈ L₀.lattice → z ∉ L₀.lattice →
      lem17QuarticPlus (weierX z ^ 2) = 0) ∧
    (∀ z : ℂ, (1 - 4 * Complex.I) * z ∈ L₀.lattice → z ∉ L₀.lattice →
      lem17QuarticMinus (weierX z ^ 2) = 0) := by
  rcases weierXY_lemniscatic_laws with ⟨hcurve, hXY_per, hXY_neg, hXY_I, hX_star, _, _, _⟩
  have hplus : ∀ z : ℂ, (1 + 4 * Complex.I) * z ∈ L₀.lattice → z ∉ L₀.lattice →
      lem17QuarticPlus (weierX z ^ 2) = 0 := by
    intro z h14z hnz
    have h17z : 17 * z ∈ L₀.lattice :=
      unitSquare_mul_gauss_eq_mem 1 (-4) h14z
        (by push_cast; ring_nf; rw [Complex.I_sq]; ring)
    rcases torsion17_general_position h17z hnz with ⟨hnot2, hnot4, _, _, hXz_ne, hXz2_ne, _⟩
    have h2iz_not : 2 * Complex.I * z ∉ L₀.lattice := fun hm =>
      hnot2 (unitSquare_mul_gauss_eq_mem 0 (-1) hm
        (by push_cast; apply Complex.ext <;> simp))
    have h1p2iz_not : (z + 2 * Complex.I * z) ∉ L₀.lattice := by
      have hrew : z + 2 * Complex.I * z = (-2 * Complex.I * z) + (1 + 4 * Complex.I) * z := by ring
      rw [hrew]
      intro hm
      have := L₀.lattice.sub_mem hm h14z
      rw [add_sub_cancel_right] at this
      exact h2iz_not (by simpa using L₀.lattice.neg_mem this)
    have hadd := weierXY_addition_law hnz h2iz_not h1p2iz_not
    -- Evaluate `weierX (z + 2i z) = weierX (-2i z + (1 + 4i) z) = -weierX (2 z)`!
    have hX_sum : weierX (z + 2 * Complex.I * z) = -weierX (2 * z) := by
      have hrew : z + 2 * Complex.I * z = -(Complex.I * (2 * z)) + (1 + 4 * Complex.I) * z := by ring
      rw [hrew, (hXY_per _ ⟨_, h14z⟩).1, (hXY_neg _).1, (hXY_I _).1]
    have hX_2iz : weierX (2 * Complex.I * z) = -weierX (2 * z) := by
      rw [show 2 * Complex.I * z = Complex.I * (2 * z) by ring, (hXY_I _).1]
    have hY_2iz : weierY (2 * Complex.I * z) = Complex.I * weierY (2 * z) := by
      rw [show 2 * Complex.I * z = Complex.I * (2 * z) by ring, (hXY_I _).2]
    rw [hX_sum, hX_2iz, hY_2iz] at hadd
    rcases weierXY_duplication hnot2 with ⟨_, _, hX2, hY2⟩
    have hYz_sq := hcurve z hnz
    -- Clear denominators in `hadd`:
    -- `(weierY z - I * weierY (2 * z))^2 = weierY z ^ 2 * (1 - I * g₂(X))^2`
    set X : ℂ := weierX z
    set Z : ℂ := X ^ 2
    have hY_diff_sq : (weierY z - Complex.I * weierY (2 * z)) ^ 2 =
        (X ^ 3 - X) *
          (1 - Complex.I * ((X ^ 2 + 1) * (X ^ 4 - 6 * X ^ 2 + 1) /
            (8 * X ^ 2 * (X ^ 2 - 1) ^ 2))) ^ 2 := by
      rw [hY2]
      calc (weierY z - Complex.I *
              (weierY z * (X ^ 2 + 1) * (X ^ 4 - 6 * X ^ 2 + 1) /
                (8 * X ^ 2 * (X ^ 2 - 1) ^ 2))) ^ 2
          = weierY z ^ 2 *
              (1 - Complex.I * ((X ^ 2 + 1) * (X ^ 4 - 6 * X ^ 2 + 1) /
                (8 * X ^ 2 * (X ^ 2 - 1) ^ 2))) ^ 2 := by ring
        _ = _ := by rw [hYz_sq]
    rw [hY_diff_sq, hX2] at hadd
    -- Multiply by `64 * X ^ 3 * (X ^ 2 - 1) ^ 3` to obtain `((2 + I) Z - I)^2 * lem17QuarticPlus Z = 0`!
    have hpoly_zero : ((2 + Complex.I) * Z - Complex.I) ^ 2 * lem17QuarticPlus Z = 0 := by
      have h4den_ne : 4 * X * (X ^ 2 - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hXz_ne) hXz2_ne
      have h8den_ne : 8 * X ^ 2 * (X ^ 2 - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXz_ne)) (pow_ne_zero 2 hXz2_ne)
      have hclear : (((-( (X ^ 2 + 1) ^ 2 / (4 * X * (X ^ 2 - 1))) + X +
            -((X ^ 2 + 1) ^ 2 / (4 * X * (X ^ 2 - 1)))) *
          (X - -((X ^ 2 + 1) ^ 2 / (4 * X * (X ^ 2 - 1)))) ^ 2) -
          (X ^ 3 - X) *
            (1 - Complex.I * ((X ^ 2 + 1) * (X ^ 4 - 6 * X ^ 2 + 1) /
              (8 * X ^ 2 * (X ^ 2 - 1) ^ 2))) ^ 2) *
          (64 * X ^ 3 * (X ^ 2 - 1) ^ 3) =
          ((2 + Complex.I) * Z - Complex.I) ^ 2 * lem17QuarticPlus Z := by
        let A : ℂ := (X ^ 2 + 1) ^ 2
        let D4 : ℂ := 4 * X * (X ^ 2 - 1)
        let B : ℂ := (X ^ 2 + 1) * (X ^ 4 - 6 * X ^ 2 + 1)
        let D8 : ℂ := 8 * X ^ 2 * (X ^ 2 - 1) ^ 2
        have hD4_ne : D4 ≠ 0 := h4den_ne
        have hD8_ne : D8 ≠ 0 := h8den_ne
        have h1 : (-(A / D4) + X + -(A / D4)) * (X - -(A / D4)) ^ 2 * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3) =
            (X * D4 - 2 * A) * (X * D4 + A) ^ 2 := by
          have hD4_cube : 64 * X ^ 3 * (X ^ 2 - 1) ^ 3 = D4 ^ 3 := by dsimp [D4]; ring
          have ha1 : (-(A / D4) + X + -(A / D4)) * D4 = X * D4 - 2 * A := by
            calc (-(A / D4) + X + -(A / D4)) * D4 = X * D4 - 2 * (A / D4 * D4) := by ring
              _ = X * D4 - 2 * A := by rw [div_mul_cancel₀ _ hD4_ne]
          have ha2 : (X - -(A / D4)) * D4 = X * D4 + A := by
            calc (X - -(A / D4)) * D4 = X * D4 + A / D4 * D4 := by ring
              _ = X * D4 + A := by rw [div_mul_cancel₀ _ hD4_ne]
          calc (-(A / D4) + X + -(A / D4)) * (X - -(A / D4)) ^ 2 * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3)
              = (-(A / D4) + X + -(A / D4)) * (X - -(A / D4)) ^ 2 * D4 ^ 3 := by rw [hD4_cube]
            _ = ((-(A / D4) + X + -(A / D4)) * D4) * ((X - -(A / D4)) * D4) ^ 2 := by ring
            _ = (X * D4 - 2 * A) * (X * D4 + A) ^ 2 := by rw [ha1, ha2]
        have h2 : (X ^ 3 - X) * (1 - Complex.I * (B / D8)) ^ 2 * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3) =
            (D8 - Complex.I * B) ^ 2 := by
          have hD8_sq : (X ^ 3 - X) * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3) = D8 ^ 2 := by dsimp [D8]; ring
          have hb1 : (1 - Complex.I * (B / D8)) * D8 = D8 - Complex.I * B := by
            calc (1 - Complex.I * (B / D8)) * D8 = D8 - Complex.I * (B / D8 * D8) := by ring
              _ = D8 - Complex.I * B := by rw [div_mul_cancel₀ _ hD8_ne]
          calc (X ^ 3 - X) * (1 - Complex.I * (B / D8)) ^ 2 * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3)
              = (1 - Complex.I * (B / D8)) ^ 2 * ((X ^ 3 - X) * (64 * X ^ 3 * (X ^ 2 - 1) ^ 3)) := by ring
            _ = (1 - Complex.I * (B / D8)) ^ 2 * D8 ^ 2 := by rw [hD8_sq]
            _ = ((1 - Complex.I * (B / D8)) * D8) ^ 2 := by ring
            _ = (D8 - Complex.I * B) ^ 2 := by rw [hb1]
        rw [sub_mul, h1, h2]
        dsimp [A, D4, B, D8, Z, lem17QuarticPlus]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hI3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
            _ = -Complex.I := by rw [Complex.I_sq]; ring
        ring_nf
        rw [hI3, hI2]
        ring
      rw [← hclear, sub_eq_zero.mpr hadd, zero_mul]
    -- Rule out `(2 + I) * Z - I = 0` using `weierX (4 * z) = -X` vs `f₂(-X) = +X`!
    have hnot_5tors : (2 + Complex.I) * Z - Complex.I ≠ 0 := by
      intro h5
      have hX2_neg : weierX (2 * z) = -X := by
        rw [hX2]
        have h4den_ne : 4 * X * (X ^ 2 - 1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hXz_ne) hXz2_ne
        rw [div_eq_iff h4den_ne]
        have hfac : (X ^ 2 + 1) ^ 2 + 4 * X ^ 2 * (X ^ 2 - 1) =
            ((2 + Complex.I) * Z - Complex.I) * ((2 - Complex.I) * Z + Complex.I) := by
          dsimp [Z]
          ring_nf
          rw [Complex.I_sq]
          ring
        have h0 : (X ^ 2 + 1) ^ 2 + 4 * X ^ 2 * (X ^ 2 - 1) = 0 := by
          rw [hfac, h5, zero_mul]
        linear_combination h0
      rcases weierXY_duplication (z := 2 * z) (by rwa [← mul_assoc, show (2 : ℂ) * 2 = 4 by norm_num])
        with ⟨_, _, hX4_dup, _⟩
      rw [← mul_assoc, show (2 : ℂ) * 2 = 4 by norm_num] at hX4_dup
      have hX4_pos : weierX (4 * z) = X := by
        rw [hX4_dup, hX2_neg, neg_sq]
        have h4den_ne : 4 * X * (X ^ 2 - 1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hXz_ne) hXz2_ne
        have h1 : (X ^ 2 + 1) ^ 2 / (4 * (-X) * (X ^ 2 - 1)) =
            -((X ^ 2 + 1) ^ 2 / (4 * X * (X ^ 2 - 1))) := by
          field_simp [hXz_ne, hXz2_ne]
        rw [h1, ← hX2, hX2_neg, neg_neg]
      -- On the other hand, `(1 + 4i) z ∈ L₀.lattice ⟹ 4 z = i z - i (-((1 + 4i) z))`!
      have h4z_lat : 4 * z = Complex.I * z + (-Complex.I) * ((1 + 4 * Complex.I) * z) := by
        ring_nf; rw [Complex.I_sq]; ring
      have hl_mem : (-Complex.I) * ((1 + 4 * Complex.I) * z) ∈ L₀.lattice := by
        simpa using unitSquare_mul_gauss_mem' 0 (-1) h14z
      have hX4_neg : weierX (4 * z) = -X := by
        rw [h4z_lat, (hXY_per _ ⟨_, hl_mem⟩).1, (hXY_I _).1]
      have hX0 : X = 0 := by linear_combination (hX4_pos.symm.trans hX4_neg) / 2
      exact hXz_ne hX0
    rcases mul_eq_zero.mp hpoly_zero with h5sq | hQ
    · exact False.elim (hnot_5tors (eq_zero_of_pow_eq_zero h5sq))
    · exact hQ
  refine ⟨hplus, fun z h1m4z hnz => ?_⟩
  have hst_lat : (1 + 4 * Complex.I) * star z ∈ L₀.lattice := by
    have := unitSquare_star_mem' h1m4z
    rwa [star_mul, mul_comm, show star (1 - 4 * Complex.I : ℂ) = 1 + 4 * Complex.I by
      apply Complex.ext <;> simp] at this
  have hst_not : star z ∉ L₀.lattice := fun hm =>
    hnz (by simpa using unitSquare_star_mem' hm)
  have hZp := hplus (star z) hst_lat hst_not
  rw [hX_star z, ← star_pow] at hZp
  have hconj : star (lem17QuarticPlus (star (weierX z ^ 2))) = lem17QuarticMinus (weierX z ^ 2) := by
    let W := weierX z ^ 2
    change star (lem17QuarticPlus (star W)) = lem17QuarticMinus W
    unfold lem17QuarticPlus lem17QuarticMinus
    have hss : (starRingEnd ℂ) ((starRingEnd ℂ) W) = W := star_star W
    simp only [Complex.star_def, map_add, map_sub, map_mul, map_pow, map_neg,
      Complex.conj_I, map_ofNat, map_one, hss]
    ring
  rw [← hconj, hZp, star_zero]

/-- Disjointness of `lem17QuarticPlus` and `lem17QuarticMinus` roots over `ℂ` (`Resultant ≠ 0`). -/
private lemma lem17QuarticPlus_and_Minus_disjoint {U : ℂ}
    (hp : lem17QuarticPlus U = 0) (hm : lem17QuarticMinus U = 0) : False := by
  let P0 : ℂ := U ^ 4 - 20 * U ^ 3 - 10 * U ^ 2 + 12 * U + 1
  let P1 : ℂ := 4 * U ^ 4 - 12 * U ^ 3 + 28 * U ^ 2 - 20 * U
  have hP0 : P0 = 0 := by
    have : 2 * P0 = lem17QuarticPlus U + lem17QuarticMinus U := by
      dsimp [P0, lem17QuarticPlus, lem17QuarticMinus]; ring
    rw [hp, hm, add_zero] at this
    linear_combination this / 2
  have hP1 : P1 = 0 := by
    have : 2 * P1 = (-Complex.I) * (lem17QuarticPlus U - lem17QuarticMinus U) := by
      dsimp [P1, lem17QuarticPlus, lem17QuarticMinus]
      apply Complex.ext <;> simp [pow_succ] <;> ring
    rw [hp, hm, sub_zero, mul_zero] at this
    linear_combination this / 2
  have hbezout : (-4096 + 6052 * U - 2584 * U ^ 2 + 884 * U ^ 3) * P0 +
      (-2155 + 2533 * U + 4403 * U ^ 2 - 221 * U ^ 3) * P1 = -4096 := by
    dsimp [P0, P1]; ring
  rw [hP0, hP1, mul_zero, mul_zero, add_zero] at hbezout
  norm_num at hbezout

/-- `256`-element `17`-torsion CRT indexing map `(Fin 4)^4 → Fin 17 × Fin 17` sending `(a, r, c, s)`
to the unique mod-`17` representative `(bx, by)` of `(2 + 2i) ((1 + i)^a i^r (1 - 4i) + (1 + i)^c i^s (1 + 4i))`. -/
private def crt17IndexMap (t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) : Fin 17 × Fin 17 :=
  let a := t.1.1.val
  let r := t.1.2.val
  let c := t.2.1.val
  let s := t.2.2.val
  let oneAddI : GaussianInt := ⟨1, 1⟩
  let unitI : GaussianInt := ⟨0, 1⟩
  let numZ : GaussianInt :=
    oneAddI ^ a * unitI ^ r * ⟨1, -4⟩ + oneAddI ^ c * unitI ^ s * ⟨1, 4⟩
  let gConj : GaussianInt := ⟨2, 2⟩ * numZ
  (⟨(gConj.re % 17).toNat, by
      have h0 : 0 ≤ gConj.re % 17 := Int.emod_nonneg _ (by decide)
      have h1 : gConj.re % 17 < 17 := Int.emod_lt_of_pos _ (by decide)
      omega⟩,
   ⟨((-gConj.im) % 17).toNat, by
      have h0 : 0 ≤ (-gConj.im) % 17 := Int.emod_nonneg _ (by decide)
      have h1 : (-gConj.im) % 17 < 17 := Int.emod_lt_of_pos _ (by decide)
      omega⟩)

private def allFin4Pairs : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (1, 1), (1, 2), (1, 3),
   (2, 0), (2, 1), (2, 2), (2, 3),
   (3, 0), (3, 1), (3, 2), (3, 3)]

private def crt17InvMap (b : Fin 17 × Fin 17) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  let u := (b.1.val + 13 * b.2.val) % 17
  let v := (b.1.val + 4 * b.2.val) % 17
  ((allFin4Pairs.find? fun ar => (3 * 5 ^ ar.1.val * 4 ^ ar.2.val) % 17 == u).getD (0, 0),
   (allFin4Pairs.find? fun cs => (5 * 14 ^ cs.1.val * 13 ^ cs.2.val) % 17 == v).getD (0, 0))

private abbrev crt17TupleCheck (t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) : Prop :=
  crt17InvMap (crt17IndexMap t) = t ∧
  crt17IndexMap t ≠ (0, 0) ∧
  q17Mod17 (crt17IndexMap t) =
    (⟨0, -1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.1.val ∧
  (((⟨-4, 4⟩ : GaussianInt) * ⟨((crt17IndexMap t).1.val : ℤ), -((crt17IndexMap t).2.val : ℤ)⟩).re -
    ((⟨1, 1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.1.2.val * ⟨1, -4⟩ +
      (⟨1, 1⟩ : GaussianInt) ^ t.2.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.2.val * ⟨1, 4⟩).re) % 17 = 0 ∧
  (((⟨-4, 4⟩ : GaussianInt) * ⟨((crt17IndexMap t).1.val : ℤ), -((crt17IndexMap t).2.val : ℤ)⟩).im -
    ((⟨1, 1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.1.2.val * ⟨1, -4⟩ +
      (⟨1, 1⟩ : GaussianInt) ^ t.2.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.2.val * ⟨1, 4⟩).im) % 17 = 0

private lemma crt17TupleCheck_all :
    ((List.finRange 4).all fun a => (List.finRange 4).all fun r =>
      (List.finRange 4).all fun c => (List.finRange 4).all fun s =>
        decide (crt17TupleCheck ((a, r), (c, s)))) = true := by decide

private lemma crt17RightCheck_all :
    ((List.finRange 17).all fun bx => (List.finRange 17).all fun by_ =>
      decide (q17Mod17 (bx, by_) = 0 ∨ crt17IndexMap (crt17InvMap (bx, by_)) = (bx, by_))) = true := by
  decide

private lemma crt17IndexMap_properties :
    Function.Injective crt17IndexMap ∧
    (∀ t, crt17IndexMap t ≠ (0, 0)) ∧
    (∀ b : Fin 17 × Fin 17, q17Mod17 b ≠ 0 → ∃ t, crt17IndexMap t = b) ∧
    (∀ t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
      q17Mod17 (crt17IndexMap t) =
        (⟨0, -1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.1.val) ∧
    (∀ t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
      let b := crt17IndexMap t
      ∃ m n : ℤ,
        (-4 + 4 * Complex.I) * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17 =
          ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * ((1 - 4 * Complex.I) / 17) +
            (1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * ((1 + 4 * Complex.I) / 17)) +
          ((m : ℂ) + (n : ℂ) * Complex.I)) := by
  have ht_all : ∀ t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), crt17TupleCheck t := by
    rintro ⟨⟨a, r⟩, ⟨c, s⟩⟩
    have h1 := List.all_eq_true.mp crt17TupleCheck_all a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
    have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
    have h4 := List.all_eq_true.mp h3 s (List.mem_finRange s)
    exact of_decide_eq_true h4
  have hleft : ∀ t, crt17InvMap (crt17IndexMap t) = t := fun t => (ht_all t).1
  have hinj : Function.Injective crt17IndexMap := Function.LeftInverse.injective hleft
  have hne0 : ∀ t, crt17IndexMap t ≠ (0, 0) := fun t => (ht_all t).2.1
  have hsurj : ∀ b : Fin 17 × Fin 17, q17Mod17 b ≠ 0 → ∃ t, crt17IndexMap t = b := by
    rintro ⟨bx, by_⟩ hq
    have h1 := List.all_eq_true.mp crt17RightCheck_all bx (List.mem_finRange bx)
    have h2 := List.all_eq_true.mp h1 by_ (List.mem_finRange by_)
    rcases of_decide_eq_true h2 with h0 | hinv
    · exact False.elim (hq h0)
    · exact ⟨crt17InvMap (bx, by_), hinv⟩
  have hq17 : ∀ t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
      q17Mod17 (crt17IndexMap t) =
        (⟨0, -1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.1.val :=
    fun t => (ht_all t).2.2.1
  refine ⟨hinj, hne0, hsurj, hq17, fun t => ?_⟩
  dsimp only
  have hre17 := (ht_all t).2.2.2.1
  have him17 := (ht_all t).2.2.2.2
  let b := crt17IndexMap t
  let lhs : GaussianInt := ⟨-4, 4⟩ * ⟨(b.1.val : ℤ), -(b.2.val : ℤ)⟩
  let rhs : GaussianInt :=
    (⟨1, 1⟩ : GaussianInt) ^ t.1.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.1.2.val * ⟨1, -4⟩ +
      (⟨1, 1⟩ : GaussianInt) ^ t.2.1.val * (⟨0, 1⟩ : GaussianInt) ^ t.2.2.val * ⟨1, 4⟩
  let m : ℤ := (lhs.re - rhs.re) / 17
  let n : ℤ := (lhs.im - rhs.im) / 17
  have hm_eq : lhs.re - rhs.re = 17 * m :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hre17)).symm
  have hn_eq : lhs.im - rhs.im = 17 * n :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero him17)).symm
  refine ⟨m, n, ?_⟩
  have hadd_g : ∀ u v : GaussianInt, gaussIntToC (u + v) = gaussIntToC u + gaussIntToC v := by
    intro u v; dsimp [gaussIntToC]; simp; ring
  have hmul_g : ∀ u v : GaussianInt, gaussIntToC (u * v) = gaussIntToC u * gaussIntToC v := by
    intro u v; dsimp [gaussIntToC]; apply Complex.ext <;> simp; ring
  have hpow_c : ∀ (g : GaussianInt) (k : ℕ), gaussIntToC (g ^ k) = (gaussIntToC g) ^ k := by
    intro g k; induction k with
    | zero => dsimp [gaussIntToC]; simp
    | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]; exact hmul_g (g ^ k) g
  have hgm44 : gaussIntToC ⟨-4, 4⟩ = -4 + 4 * Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_neg, Int.cast_ofNat]
  have hgb : gaussIntToC ⟨(b.1.val : ℤ), -(b.2.val : ℤ)⟩ =
      (b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_natCast, Int.cast_neg]; ring
  have hlhs_c : gaussIntToC lhs = (-4 + 4 * Complex.I) * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) := by
    dsimp only [lhs]; rw [hmul_g, hgm44, hgb]
  have hg11 : gaussIntToC ⟨1, 1⟩ = 1 + Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_one, one_mul]
  have hg01 : gaussIntToC ⟨0, 1⟩ = Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul]
  have hg1m4 : gaussIntToC ⟨1, -4⟩ = 1 - 4 * Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, neg_mul]; ring
  have hg14 : gaussIntToC ⟨1, 4⟩ = 1 + 4 * Complex.I := by
    dsimp [gaussIntToC]; simp only [Int.cast_one, Int.cast_ofNat]
  have hrhs_c : gaussIntToC rhs =
      (1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * (1 - 4 * Complex.I) +
        (1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * (1 + 4 * Complex.I) := by
    dsimp only [rhs]
    rw [hadd_g, hmul_g, hmul_g, hmul_g, hmul_g, hpow_c, hpow_c, hpow_c, hpow_c,
      hg11, hg01, hg1m4, hg14]
  have hdiff_c : gaussIntToC lhs - gaussIntToC rhs = 17 * ((m : ℂ) + (n : ℂ) * Complex.I) := by
    dsimp only [gaussIntToC]
    have h1 : (lhs.re : ℂ) - (rhs.re : ℂ) = 17 * (m : ℂ) := by
      have : ((lhs.re - rhs.re : ℤ) : ℂ) = ((17 * m : ℤ) : ℂ) := congr_arg Int.cast hm_eq
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using this
    have h2 : (lhs.im : ℂ) - (rhs.im : ℂ) = 17 * (n : ℂ) := by
      have : ((lhs.im - rhs.im : ℤ) : ℂ) = ((17 * n : ℤ) : ℂ) := congr_arg Int.cast hn_eq
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using this
    linear_combination h1 + Complex.I * h2
  rw [hlhs_c, hrhs_c] at hdiff_c
  apply mul_left_cancel₀ (by norm_num : (17 : ℂ) ≠ 0)
  linear_combination hdiff_c

set_option maxHeartbeats 600000 in
/-- **Unconditional Central Vanishing of `E_lem^(17)` (`foldedCentralL17 = 0` & `completedLambda17 1 = 0`)**:
Collapses `foldedCentralL17_eq_plaquetteEllipticH_sum` via `plaquetteEllipticH_eq_zero_mul_weierX_kernel`,
`weierXY_addition_law`, `lemniscatic_plaquette_descent_and_fourUnit_orbit_addition`, and
`weierX_sq_lem17Quartic_eq_zero` onto `(plaquetteEllipticH 0 / 17) * damerellTorsionSum17 Z_base W_base`,
discharging the last hypothesis of `damerellTorsionSum17_eq_zero_and_central_vanishing` with **zero**
external assumptions! -/
theorem unconditional_central_vanishing_cm17 :
    let z_plus : ℂ := (1 - 4 * Complex.I) / 17
    let z_minus : ℂ := (1 + 4 * Complex.I) / 17
    lem17QuarticPlus (weierX z_plus ^ 2) = 0 ∧
    lem17QuarticMinus (weierX z_minus ^ 2) = 0 ∧
    (foldedCentralL17 : ℂ) =
      (plaquetteEllipticH 0 / 17) *
        damerellTorsionSum17 (weierX z_plus ^ 2) (weierX z_minus ^ 2) ∧
    foldedCentralL17 = 0 ∧
    completedLambda17 1 = 0 ∧
    completedLambda17Deriv1AtOne = 0 ∧
    0 < completedLambda17Deriv2AtOne := by
  let z_plus : ℂ := (1 - 4 * Complex.I) / 17
  let z_minus : ℂ := (1 + 4 * Complex.I) / 17
  let Z_base : ℂ := weierX z_plus ^ 2
  let W_base : ℂ := weierX z_minus ^ 2
  have hzp_14 : (1 + 4 * Complex.I) * z_plus ∈ L₀.lattice := by
    have : (1 + 4 * Complex.I) * z_plus = 1 := by
      dsimp [z_plus]; apply Complex.ext <;> simp <;> ring
    rw [this]; exact L₀.ω₁_mem_lattice
  have hzp_not : z_plus ∉ L₀.lattice := by
    intro hm
    rcases unitSquare_mem_lattice_iff'.mp hm with ⟨m, n, hmn⟩
    have hre := congr_arg Complex.re hmn
    simp [z_plus] at hre
    have h17 : 17 * (m : ℝ) = 1 := by linarith
    have h17z : 17 * m = 1 := by exact_mod_cast h17
    omega
  have hzm_14 : (1 - 4 * Complex.I) * z_minus ∈ L₀.lattice := by
    have : (1 - 4 * Complex.I) * z_minus = 1 := by
      dsimp [z_minus]; apply Complex.ext <;> simp <;> ring
    rw [this]; exact L₀.ω₁_mem_lattice
  have hzm_not : z_minus ∉ L₀.lattice := by
    intro hm
    rcases unitSquare_mem_lattice_iff'.mp hm with ⟨m, n, hmn⟩
    have hre := congr_arg Complex.re hmn
    simp [z_minus] at hre
    have h17 : 17 * (m : ℝ) = 1 := by linarith
    have h17z : 17 * m = 1 := by exact_mod_cast h17
    omega
  have hZ_quart : lem17QuarticPlus Z_base = 0 :=
    weierX_sq_lem17Quartic_eq_zero.1 z_plus hzp_14 hzp_not
  have hW_quart : lem17QuarticMinus W_base = 0 :=
    weierX_sq_lem17Quartic_eq_zero.2 z_minus hzm_14 hzm_not
  rcases damerellTorsionSum17_eq_zero_and_central_vanishing hZ_quart hW_quart with
    ⟨_, _, hVden_ne, hdam_zero, hvanish_imp⟩
  rcases weierXY_lemniscatic_laws with ⟨hcurve, hXY_per, hXY_neg, hXY_I, _, hXY_1pI, _, _⟩
  rcases crt17IndexMap_properties with ⟨hcrt_inj, hcrt_ne0, hcrt_surj, hcrt_q17, hcrt_cong⟩
  -- `[1 + i]` iteration on `z_plus` and `z_minus`:
  have hphi_iter : ∀ {w : ℂ}, 17 * w ∈ L₀.lattice → w ∉ L₀.lattice →
      ∀ k : ℕ, k ≤ 3 →
        let wk := (1 + Complex.I) ^ k * w
        17 * wk ∈ L₀.lattice ∧ wk ∉ L₀.lattice ∧ weierX wk ^ 2 = (lemPhi^[k]) (weierX w ^ 2) := by
    intro w h17w hnw k hk
    induction k with
    | zero =>
        dsimp; rw [pow_zero, one_mul]; exact ⟨h17w, hnw, rfl⟩
    | succ k ih =>
        rcases ih (by omega) with ⟨h17k, hnk, hXk⟩
        dsimp only at h17k hnk hXk ⊢
        set wk : ℂ := (1 + Complex.I) ^ k * w
        have hwk1 : (1 + Complex.I) ^ (k + 1) * w = (1 + Complex.I) * wk := by
          rw [pow_succ']; ring
        rw [hwk1]
        have h17_next : 17 * ((1 + Complex.I) * wk) ∈ L₀.lattice := by
          rw [show 17 * ((1 + Complex.I) * wk) = (1 + Complex.I) * (17 * wk) by ring]
          simpa using unitSquare_mul_gauss_mem' 1 1 h17k
        have hnot_next : (1 + Complex.I) * wk ∉ L₀.lattice := fun hm => by
          have h2wk : 2 * wk ∈ L₀.lattice :=
            unitSquare_mul_gauss_eq_mem 1 (-1) hm
              (by push_cast; ring_nf; rw [Complex.I_sq]; ring)
          exact (torsion17_general_position h17k hnk).1 h2wk
        have hX_next : weierX ((1 + Complex.I) * wk) ^ 2 = (lemPhi^[k + 1]) (weierX w ^ 2) := by
          rw [Function.iterate_succ_apply', ← hXk]
          exact (hXY_1pI wk hnot_next).2
        exact ⟨h17_next, hnot_next, hX_next⟩
  have h17_zp : 17 * z_plus ∈ L₀.lattice :=
    unitSquare_mem_lattice_iff'.mpr ⟨1, -4, by dsimp [z_plus]; push_cast; ring⟩
  have h17_zm : 17 * z_minus ∈ L₀.lattice :=
    unitSquare_mem_lattice_iff'.mpr ⟨1, 4, by dsimp [z_minus]; push_cast; ring⟩
  -- Reindex the `256` nonzero `b ∈ Fin 17 × Fin 17` (`q17Mod17 (0, 0) = 0`) via `crt17IndexMap`!
  have hbridge : (foldedCentralL17 : ℂ) =
      (plaquetteEllipticH 0 / 17) * damerellTorsionSum17 Z_base W_base := by
    rw [foldedCentralL17_eq_plaquetteEllipticH_sum]
    have hsub_sum : (∑ b : Fin 17 × Fin 17,
          gaussIntToC (q17Mod17 b) *
            plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17)) =
        ∑ b ∈ Finset.univ.image crt17IndexMap,
          gaussIntToC (q17Mod17 b) *
            plaquetteEllipticH (-16 * ((b.1.val : ℂ) - (b.2.val : ℂ) * Complex.I) / 17) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb_not => ?_
      have hq0 : q17Mod17 b = 0 := by
        by_contra hq_ne
        rcases hcrt_surj b hq_ne with ⟨t, rfl⟩
        exact hb_not (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [hq0, show gaussIntToC 0 = 0 by dsimp [gaussIntToC]; simp, zero_mul]
    rw [hsub_sum, Finset.sum_image (fun _ _ _ _ h => hcrt_inj h)]
    -- Evaluate each term `(a, r, c, s) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)`!
    have hterm_eval : ∀ t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
        gaussIntToC (q17Mod17 (crt17IndexMap t)) *
          plaquetteEllipticH
            (-16 * (((crt17IndexMap t).1.val : ℂ) - ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17) =
        plaquetteEllipticH 0 *
          ((-Complex.I) ^ t.1.1.val * Complex.I ^ t.2.1.val *
            let z_t := (1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * z_plus +
              (1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * z_minus
            (weierX z_t ^ 2 - 1) / (weierX z_t ^ 2 + 1)) := by
      intro t
      have hq_c : gaussIntToC (q17Mod17 (crt17IndexMap t)) =
          (-Complex.I) ^ t.1.1.val * Complex.I ^ t.2.1.val := by
        rw [hcrt_q17 t]
        have hmul_g : ∀ u v : GaussianInt, gaussIntToC (u * v) = gaussIntToC u * gaussIntToC v := by
          intro u v; dsimp [gaussIntToC]; apply Complex.ext <;> simp; ring
        have hpow_g : ∀ (g : GaussianInt) (k : ℕ), gaussIntToC (g ^ k) = (gaussIntToC g) ^ k := by
          intro g k; induction k with
          | zero => dsimp [gaussIntToC]; simp
          | succ k ih =>
              rw [pow_succ, pow_succ, ← ih]; exact hmul_g (g ^ k) g
        rw [hmul_g, hpow_g, hpow_g]
        congr 1
        · congr 1; dsimp [gaussIntToC]; simp
        · congr 1; dsimp [gaussIntToC]; simp
      rcases hcrt_cong t with ⟨m, n, hcong⟩
      let z_t : ℂ := (1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * z_plus +
        (1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * z_minus
      have hw_eq : -16 * (((crt17IndexMap t).1.val : ℂ) -
            ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17 =
          (2 + 2 * Complex.I) * (z_t + ((m : ℂ) + (n : ℂ) * Complex.I)) := by
        have h16 : (-16 : ℂ) = (2 + 2 * Complex.I) * (-4 + 4 * Complex.I) := by
          ring_nf; rw [Complex.I_sq]; norm_num
        calc -16 * (((crt17IndexMap t).1.val : ℂ) -
              ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17
            = (2 + 2 * Complex.I) *
                ((-4 + 4 * Complex.I) * (((crt17IndexMap t).1.val : ℂ) -
                  ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17) := by
                rw [h16]; ring
          _ = (2 + 2 * Complex.I) * (z_t + ((m : ℂ) + (n : ℂ) * Complex.I)) := by
                rw [hcong]
      -- Verify `17 * z_t ∈ L₀.lattice` and `z_t ∉ L₀.lattice`!
      have hu_14 : (1 + 4 * Complex.I) *
          ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * z_plus) ∈ L₀.lattice := by
        have hpow_mem : ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val) ∈ L₀.lattice := by
          have hp1 : ∀ k : ℕ, (1 + Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
            induction k with
            | zero => simpa using L₀.ω₁_mem_lattice
            | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 1 1 ih
          have hp2 : ∀ k : ℕ, (Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
            induction k with
            | zero => simpa using L₀.ω₁_mem_lattice
            | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 0 1 ih
          rcases unitSquare_mem_lattice_iff'.mp (hp1 t.1.1.val) with ⟨p, q, hpq⟩
          rw [← hpq]; exact unitSquare_mul_gauss_mem' p q (hp2 t.1.2.val)
        rcases unitSquare_mem_lattice_iff'.mp hpow_mem with ⟨p, q, hpq⟩
        rw [show (1 + 4 * Complex.I) *
            ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * z_plus) =
            ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val) * ((1 + 4 * Complex.I) * z_plus) by
          ring, ← hpq]
        exact unitSquare_mul_gauss_mem' p q hzp_14
      have hv_14 : (1 - 4 * Complex.I) *
          ((1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * z_minus) ∈ L₀.lattice := by
        have hpow_mem : ((1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val) ∈ L₀.lattice := by
          have hp1 : ∀ k : ℕ, (1 + Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
            induction k with
            | zero => simpa using L₀.ω₁_mem_lattice
            | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 1 1 ih
          have hp2 : ∀ k : ℕ, (Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
            induction k with
            | zero => simpa using L₀.ω₁_mem_lattice
            | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 0 1 ih
          rcases unitSquare_mem_lattice_iff'.mp (hp1 t.2.1.val) with ⟨p, q, hpq⟩
          rw [← hpq]; exact unitSquare_mul_gauss_mem' p q (hp2 t.2.2.val)
        rcases unitSquare_mem_lattice_iff'.mp hpow_mem with ⟨p, q, hpq⟩
        rw [show (1 - 4 * Complex.I) *
            ((1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * z_minus) =
            ((1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val) * ((1 - 4 * Complex.I) * z_minus) by
          ring, ← hpq]
        exact unitSquare_mul_gauss_mem' p q hzm_14
      have h17_zt : 17 * z_t ∈ L₀.lattice := by
        have hu17 : 17 * ((1 + Complex.I) ^ t.1.1.val * Complex.I ^ t.1.2.val * z_plus) ∈ L₀.lattice :=
          unitSquare_mul_gauss_eq_mem 1 (-4) hu_14
            (by push_cast; ring_nf; rw [Complex.I_sq]; ring)
        have hv17 : 17 * ((1 + Complex.I) ^ t.2.1.val * Complex.I ^ t.2.2.val * z_minus) ∈ L₀.lattice :=
          unitSquare_mul_gauss_eq_mem 1 4 hv_14
            (by push_cast; ring_nf; rw [Complex.I_sq]; ring)
        dsimp [z_t]; rw [mul_add]; exact L₀.lattice.add_mem hu17 hv17
      have hzt_not : z_t ∉ L₀.lattice := fun hzt_mem => by
        have hl_mem := L₀.lattice.add_mem hzt_mem (unitSquare_int_add_mul_I_mem' m n)
        rw [← hcong] at hl_mem
        have h32 : 32 * (((crt17IndexMap t).1.val : ℂ) -
            ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17 ∈ L₀.lattice :=
          unitSquare_mul_gauss_eq_mem (-4) (-4) hl_mem
            (by push_cast; apply Complex.ext <;> simp <;> ring)
        rcases unitSquare_mem_lattice_iff'.mp h32 with ⟨qx, qy, hqxy⟩
        have hre := congr_arg Complex.re hqxy
        have him := congr_arg Complex.im hqxy
        simp at hre him
        have hrx : 17 * (qx : ℝ) = 32 * ((crt17IndexMap t).1.val : ℝ) := by linarith
        have hry : 17 * (qy : ℝ) = -32 * ((crt17IndexMap t).2.val : ℝ) := by linarith
        have hzx : 17 * qx = 32 * ((crt17IndexMap t).1.val : ℤ) := by exact_mod_cast hrx
        have hzy : 17 * qy = -32 * ((crt17IndexMap t).2.val : ℤ) := by exact_mod_cast hry
        have hbx_lt : (crt17IndexMap t).1.val < 17 := (crt17IndexMap t).1.isLt
        have hby_lt : (crt17IndexMap t).2.val < 17 := (crt17IndexMap t).2.isLt
        have hbx0 : (crt17IndexMap t).1.val = 0 := by omega
        have hby0 : (crt17IndexMap t).2.val = 0 := by omega
        exact hcrt_ne0 t (Prod.ext (Fin.ext hbx0) (Fin.ext hby0))
      have hH_val : plaquetteEllipticH
          (-16 * (((crt17IndexMap t).1.val : ℂ) -
            ((crt17IndexMap t).2.val : ℂ) * Complex.I) / 17) =
          plaquetteEllipticH 0 * ((weierX z_t ^ 2 - 1) / (weierX z_t ^ 2 + 1)) := by
        rw [hw_eq, plaquetteEllipticH_symmetries.2.2.2.1 z_t
          ⟨(m : ℂ) + (n : ℂ) * Complex.I, unitSquare_int_add_mul_I_mem' m n⟩]
        exact (plaquetteEllipticH_eq_zero_mul_weierX_kernel.2 z_t hzt_not
          (torsion17_general_position h17_zt hzt_not).2.2.2.1).2
      rw [hq_c, hH_val]
      dsimp only
      ring
    simp_rw [hterm_eval]
    rw [← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Inner sum over `s : Fin 4` collapses to `damerellPairKernel ((lemPhi^[a]) Z_base) ((lemPhi^[c]) W_base)`!
    have hinner_s : ∀ (a r c : Fin 4),
        (∑ s : Fin 4,
          ((-Complex.I) ^ a.val * Complex.I ^ c.val *
            let z_t := (1 + Complex.I) ^ a.val * Complex.I ^ r.val * z_plus +
              (1 + Complex.I) ^ c.val * Complex.I ^ s.val * z_minus
            (weierX z_t ^ 2 - 1) / (weierX z_t ^ 2 + 1))) =
        (-Complex.I) ^ a.val * Complex.I ^ c.val *
          damerellPairKernel ((lemPhi^[a.val]) Z_base) ((lemPhi^[c.val]) W_base) := by
      intro a r c
      rw [← Finset.mul_sum]
      congr 1
      rcases hphi_iter h17_zp hzp_not a.val (by omega) with ⟨h17_ua, hn_ua, hX_ua⟩
      rcases hphi_iter h17_zm hzm_not c.val (by omega) with ⟨h17_vc, hn_vc, hX_vc⟩
      let u1 : ℂ := Complex.I ^ r.val * ((1 + Complex.I) ^ a.val * z_plus)
      let u2 : ℂ := (1 + Complex.I) ^ c.val * z_minus
      have hpow_I_mem : ∀ k : ℕ, (Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
        induction k with
        | zero => simpa using L₀.ω₁_mem_lattice
        | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 0 1 ih
      have h17_u1 : 17 * u1 ∈ L₀.lattice := by
        rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem r.val) with ⟨p, q, hpq⟩
        dsimp [u1]
        rw [show 17 * (Complex.I ^ r.val * ((1 + Complex.I) ^ a.val * z_plus)) =
            Complex.I ^ r.val * (17 * ((1 + Complex.I) ^ a.val * z_plus)) by ring, ← hpq]
        exact unitSquare_mul_gauss_mem' p q h17_ua
      have hn_u1 : u1 ∉ L₀.lattice := fun hm => by
        rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem (4 - r.val)) with ⟨p, q, hpq⟩
        have hback := unitSquare_mul_gauss_mem' p q hm
        rw [hpq] at hback
        dsimp [u1] at hback
        have hI4 : Complex.I ^ (4 - r.val) * Complex.I ^ r.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : r.val ≤ 4)]
          calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = 1 := by rw [Complex.I_sq]; norm_num
        rw [← mul_assoc, hI4, one_mul] at hback
        exact hn_ua hback
      have hX_u1_sq : weierX u1 ^ 2 = (lemPhi^[a.val]) Z_base := by
        have hI_sq : ∀ (k : ℕ) (w : ℂ), weierX (Complex.I ^ k * w) ^ 2 = weierX w ^ 2 := by
          intro k; induction k with
          | zero => intro w; simp
          | succ k ih =>
              intro w
              rw [show Complex.I ^ (k + 1) * w = Complex.I * (Complex.I ^ k * w) by ring,
                (hXY_I _).1, neg_sq, ih]
        dsimp [u1]; rw [hI_sq]; exact hX_ua
      -- Prove `u1` is `[1 + 4i]`-torsion and `u2` is `[1 - 4i]`-torsion, so `weierX u1 ^ 2 ≠ weierX u2 ^ 2`!
      have hu1_14 : (1 + 4 * Complex.I) * u1 ∈ L₀.lattice := by
        have hpow_mem : (Complex.I ^ r.val * (1 + Complex.I) ^ a.val) ∈ L₀.lattice := by
          have hp1 : ∀ k : ℕ, (1 + Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
            induction k with
            | zero => simpa using L₀.ω₁_mem_lattice
            | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 1 1 ih
          rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem r.val) with ⟨p, q, hpq⟩
          rw [← hpq]; exact unitSquare_mul_gauss_mem' p q (hp1 a.val)
        rcases unitSquare_mem_lattice_iff'.mp hpow_mem with ⟨p, q, hpq⟩
        dsimp [u1]
        rw [show (1 + 4 * Complex.I) * (Complex.I ^ r.val * ((1 + Complex.I) ^ a.val * z_plus)) =
            (Complex.I ^ r.val * (1 + Complex.I) ^ a.val) * ((1 + 4 * Complex.I) * z_plus) by ring,
          ← hpq]
        exact unitSquare_mul_gauss_mem' p q hzp_14
      have hu2_14 : (1 - 4 * Complex.I) * u2 ∈ L₀.lattice := by
        have hp1 : ∀ k : ℕ, (1 + Complex.I : ℂ) ^ k ∈ L₀.lattice := fun k => by
          induction k with
          | zero => simpa using L₀.ω₁_mem_lattice
          | succ k ih => rw [pow_succ']; simpa using unitSquare_mul_gauss_mem' 1 1 ih
        rcases unitSquare_mem_lattice_iff'.mp (hp1 c.val) with ⟨p, q, hpq⟩
        dsimp [u2]
        rw [show (1 - 4 * Complex.I) * ((1 + Complex.I) ^ c.val * z_minus) =
            (1 + Complex.I) ^ c.val * ((1 - 4 * Complex.I) * z_minus) by ring, ← hpq]
        exact unitSquare_mul_gauss_mem' p q hzm_14
      have hX_sq_ne : weierX u1 ^ 2 ≠ weierX u2 ^ 2 := fun heq_sq =>
        lem17QuarticPlus_and_Minus_disjoint
          (weierX_sq_lem17Quartic_eq_zero.1 u1 hu1_14 hn_u1)
          (heq_sq ▸ weierX_sq_lem17Quartic_eq_zero.2 u2 hu2_14 hn_vc)
      have hX_sub_ne : weierX u1 - weierX u2 ≠ 0 := fun h0 =>
        hX_sq_ne (by rw [sub_eq_zero.mp h0])
      have hX_add_ne : weierX u1 + weierX u2 ≠ 0 := fun h0 =>
        hX_sq_ne (by rw [eq_neg_of_add_eq_zero_left h0, neg_sq])
      rcases torsion17_general_position h17_u1 hn_u1 with ⟨_, _, _, _, hX1_ne, hX1m_ne, _⟩
      rcases torsion17_general_position h17_vc hn_vc with ⟨_, _, _, _, hX2_ne, hX2m_ne, _⟩
      -- Addition-law identification for each `s ∈ {0, 1, 2, 3}`!
      have hsum_not_lat : ∀ s : Fin 4, u1 + Complex.I ^ s.val * u2 ∉ L₀.lattice := by
        intro s hmem
        -- `17 = (1 + 4i)(1 - 4i)`: multiply `u1 + i^s u2 ∈ L₀.lattice` by `(1 - 4i)`:
        -- `(1 - 4i) u1 + i^s (1 - 4i) u2 ∈ L₀.lattice`, so `(1 - 4i) u1 ∈ L₀.lattice`!
        -- Together with `(1 + 4i) u1 ∈ L₀.lattice`, `2 * u1 = (1 + 4i) u1 + (1 - 4i) u1 ∈ L₀.lattice`, contradiction!
        have h1m4_sum := unitSquare_mul_gauss_mem' 1 (-4) hmem
        rw [show (((1 : ℤ) : ℂ) + ((-4 : ℤ) : ℂ) * Complex.I) = 1 - 4 * Complex.I by push_cast; ring,
          mul_add] at h1m4_sum
        rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem s.val) with ⟨p, q, hpq⟩
        have h2_term : (1 - 4 * Complex.I) * (Complex.I ^ s.val * u2) ∈ L₀.lattice := by
          rw [show (1 - 4 * Complex.I) * (Complex.I ^ s.val * u2) =
              Complex.I ^ s.val * ((1 - 4 * Complex.I) * u2) by ring, ← hpq]
          exact unitSquare_mul_gauss_mem' p q hu2_14
        have hu1_1m4 := L₀.lattice.sub_mem h1m4_sum h2_term
        rw [add_sub_cancel_right] at hu1_1m4
        have h2u1 := L₀.lattice.add_mem hu1_14 hu1_1m4
        rw [show (1 + 4 * Complex.I) * u1 + (1 - 4 * Complex.I) * u1 = 2 * u1 by ring] at h2u1
        exact (torsion17_general_position h17_u1 hn_u1).1 h2u1
      have h17_sum : ∀ s : Fin 4, 17 * (u1 + Complex.I ^ s.val * u2) ∈ L₀.lattice := by
        intro s
        rw [mul_add]
        rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem s.val) with ⟨p, q, hpq⟩
        have h2 : 17 * (Complex.I ^ s.val * u2) ∈ L₀.lattice := by
          rw [show 17 * (Complex.I ^ s.val * u2) = Complex.I ^ s.val * (17 * u2) by ring, ← hpq]
          exact unitSquare_mul_gauss_mem' p q h17_vc
        exact L₀.lattice.add_mem h17_u1 h2
      have hxs_p1_ne : ∀ s : Fin 4, weierX (u1 + Complex.I ^ s.val * u2) ^ 2 + 1 ≠ 0 := fun s =>
        (torsion17_general_position (h17_sum s) (hsum_not_lat s)).2.2.2.2.2.2
      -- Express `weierX (u1 + I^s * u2)` for `s = 0, 1, 2, 3` via `weierXY_addition_law`!
      have hnu2_not : ∀ s : Fin 4, Complex.I ^ s.val * u2 ∉ L₀.lattice := fun s hm => by
        rcases unitSquare_mem_lattice_iff'.mp (hpow_I_mem (4 - s.val)) with ⟨p, q, hpq⟩
        have hback := unitSquare_mul_gauss_mem' p q hm
        rw [hpq, ← mul_assoc] at hback
        have hI4 : Complex.I ^ (4 - s.val) * Complex.I ^ s.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : s.val ≤ 4)]
          calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = 1 := by rw [Complex.I_sq]; norm_num
        rw [hI4, one_mul] at hback
        exact hn_vc hback
      have hI_sq_all : ∀ (k : ℕ) (w : ℂ), weierX (Complex.I ^ k * w) ^ 2 = weierX w ^ 2 := by
        intro k; induction k with
        | zero => intro w; simp
        | succ k ih =>
            intro w
            rw [show Complex.I ^ (k + 1) * w = Complex.I * (Complex.I ^ k * w) by ring,
              (hXY_I _).1, neg_sq, ih]
      have hadd_formula : ∀ s : Fin 4,
          weierX (u1 + Complex.I ^ s.val * u2) =
            ((weierY (Complex.I ^ s.val * u2) - weierY u1) /
              (weierX (Complex.I ^ s.val * u2) - weierX u1)) ^ 2 -
            weierX u1 - weierX (Complex.I ^ s.val * u2) := by
        intro s
        have hlaw := weierXY_addition_law hn_u1 (hnu2_not s) (hsum_not_lat s)
        have hX_s_sq : weierX (Complex.I ^ s.val * u2) ^ 2 = weierX u2 ^ 2 := hI_sq_all s.val u2
        have hden_s : weierX u1 - weierX (Complex.I ^ s.val * u2) ≠ 0 := fun h0 =>
          hX_sq_ne (by rw [sub_eq_zero.mp h0, hX_s_sq])
        have hden_s' : weierX (Complex.I ^ s.val * u2) - weierX u1 ≠ 0 := fun h0 =>
          hden_s (by linear_combination -h0)
        apply mul_right_cancel₀ (pow_ne_zero 2 hden_s)
        rw [div_pow]
        have hsq1 : (weierX (Complex.I ^ s.val * u2) - weierX u1) ^ 2 =
            (weierX u1 - weierX (Complex.I ^ s.val * u2)) ^ 2 := by ring
        have hsq2 : (weierY (Complex.I ^ s.val * u2) - weierY u1) ^ 2 =
            (weierY u1 - weierY (Complex.I ^ s.val * u2)) ^ 2 := by ring
        rw [hsq1, hsq2]
        field_simp [pow_ne_zero 2 hden_s]
        linear_combination hlaw
      let x₀ := ((weierY u2 - weierY u1) / (weierX u2 - weierX u1)) ^ 2 - weierX u1 - weierX u2
      let x₂ := ((-weierY u2 - weierY u1) / (weierX u2 - weierX u1)) ^ 2 - weierX u1 - weierX u2
      let x₁ := ((-Complex.I * weierY u2 - weierY u1) / (-weierX u2 - weierX u1)) ^ 2 - weierX u1 + weierX u2
      let x₃ := ((Complex.I * weierY u2 - weierY u1) / (-weierX u2 - weierX u1)) ^ 2 - weierX u1 + weierX u2
      have hs0 : weierX (u1 + Complex.I ^ (0 : Fin 4).val * u2) = x₀ := by
        rw [hadd_formula 0]; simp [x₀]
      have hs1 : weierX (u1 + Complex.I ^ (1 : Fin 4).val * u2) = x₃ := by
        rw [hadd_formula 1]
        simp only [show (1 : Fin 4).val = 1 from rfl, pow_one, (hXY_I u2).1, (hXY_I u2).2]
        dsimp [x₃]; ring
      have hs2 : weierX (u1 + Complex.I ^ (2 : Fin 4).val * u2) = x₂ := by
        rw [hadd_formula 2]
        have hI2 : Complex.I ^ (2 : Fin 4).val * u2 = -u2 := by
          change Complex.I ^ 2 * u2 = -u2
          rw [Complex.I_sq]; ring
        rw [hI2, (hXY_neg u2).1, (hXY_neg u2).2]
      have hs3 : weierX (u1 + Complex.I ^ (3 : Fin 4).val * u2) = x₁ := by
        rw [hadd_formula 3]
        have hI3 : Complex.I ^ (3 : Fin 4).val * u2 = -(Complex.I * u2) := by
          change Complex.I ^ 3 * u2 = -(Complex.I * u2)
          calc Complex.I ^ 3 * u2 = Complex.I ^ 2 * (Complex.I * u2) := by ring
            _ = -(Complex.I * u2) := by rw [Complex.I_sq]; ring
        rw [hI3, (hXY_neg _).1, (hXY_neg _).2, (hXY_I u2).1, (hXY_I u2).2]
        dsimp [x₁]; ring
      have hcomm_u1 : ∀ s : Fin 4,
          (1 + Complex.I) ^ a.val * Complex.I ^ r.val * z_plus +
            (1 + Complex.I) ^ c.val * Complex.I ^ s.val * z_minus =
          u1 + Complex.I ^ s.val * u2 := by
        intro s; dsimp [u1, u2]; ring
      simp_rw [hcomm_u1]
      rw [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
      have hcollapse := lemniscatic_plaquette_descent_and_fourUnit_orbit_addition.2.2
        (weierX u1) (weierY u1) (weierX u2) (weierY u2)
        (hcurve u1 hn_u1) (hcurve u2 hn_vc)
        hX1_ne hX2_ne hX1m_ne hX2m_ne hX_sub_ne hX_add_ne
        (by dsimp [x₀] at hs0; rw [← hs0]; exact hxs_p1_ne 0)
        (by dsimp [x₂] at hs2; rw [← hs2]; exact hxs_p1_ne 2)
        (by dsimp [x₁] at hs3; rw [← hs3]; exact hxs_p1_ne 3)
        (by dsimp [x₃] at hs1; rw [← hs1]; exact hxs_p1_ne 1)
        (by rw [hX_u1_sq, hX_vc]; exact hVden_ne a c)
      rw [hX_u1_sq, hX_vc] at hcollapse
      linear_combination hcollapse
    simp_rw [hinner_s]
    -- Sum over `r : Fin 4` multiplies by `4`, and `4 / 68 = 1 / 17`!
    have hsum_r : ∀ a : Fin 4,
        (∑ _r : Fin 4, ∑ c : Fin 4,
          (-Complex.I) ^ a.val * Complex.I ^ c.val *
            damerellPairKernel ((lemPhi^[a.val]) Z_base) ((lemPhi^[c.val]) W_base)) =
        4 * ∑ c : Fin 4,
          (-Complex.I) ^ a.val * Complex.I ^ c.val *
            damerellPairKernel ((lemPhi^[a.val]) Z_base) ((lemPhi^[c.val]) W_base) := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hsum_r, ← Finset.mul_sum]
    have hdam_fin : (∑ a : Fin 4, ∑ c : Fin 4,
        (-Complex.I) ^ a.val * Complex.I ^ c.val *
          damerellPairKernel ((lemPhi^[a.val]) Z_base) ((lemPhi^[c.val]) W_base)) =
        damerellTorsionSum17 Z_base W_base := by
      unfold damerellTorsionSum17
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hdam_fin]
    ring
  rcases hvanish_imp ⟨plaquetteEllipticH 0 / 17, hbridge⟩ with ⟨hL0, hLam0, hD1, hD2⟩
  exact ⟨hZ_quart, hW_quart, hbridge, hL0, hLam0, hD1, hD2⟩


/-!
## 4. Genuine Complex Holomorphicity of `completedLambda17`, Exact Vanishing Order `ord_{s=1} Λ₁₇(s) = 2 = rk_ℤ E_lem^(17)(ℚ)`, Tightened `(1 / 2, 2)` BSD Part II Leading-Term Ratio Enclosure, & Master Unconditional Rank-`2` BSD Theorem
-/

/-- First complex derivative kernel `∫_{t > 1} e^{-n t / A₁₇} (ln t) (t^{s - 1} - t^{1 - s}) dt` of `foldedMode17`. -/
private def foldedMode17Deriv1 (s : ℂ) (n : ℕ) : ℂ :=
  ∫ t in Ioi (1 : ℝ),
    (Real.exp (-(n : ℝ) * t / heckeScale17) : ℂ) *
      ((Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)))

/-- Second complex derivative kernel `∫_{t > 1} e^{-n t / A₁₇} (ln t)² (t^{s - 1} + t^{1 - s}) dt` of `foldedMode17`. -/
private def foldedMode17Deriv2 (s : ℂ) (n : ℕ) : ℂ :=
  ∫ t in Ioi (1 : ℝ),
    (Real.exp (-(n : ℝ) * t / heckeScale17) : ℂ) *
      ((Real.log t : ℂ) ^ 2 * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)))

private lemma integral_Ioi_exp_neg_simple {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi (1 : ℝ)) ∧
    (∫ t in Ioi (1 : ℝ), Real.exp (-c * t)) = Real.exp (-c) / c := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-c * t) / c)
  have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-c * t)) t := fun t => by
    dsimp [F]
    convert (((Real.hasDerivAt_exp (-c * t)).comp t
      ((hasDerivAt_id t).const_mul (-c))).div_const c).neg using 1
    field_simp [hc.ne']
  have hscale : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨b / c, fun t ht => by
        have hm := mul_le_mul_of_nonneg_left ht hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at hm⟩
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale using 1
      ext t; dsimp; rw [neg_mul]
    dsimp [F]
    simpa using (h0.div_const c).neg
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 1).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) (fun _ _ => (Real.exp_pos _).le) htend
  have hval : (∫ t in Ioi (1 : ℝ), Real.exp (-c * t)) = 0 - F 1 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint htend
  refine ⟨hint, ?_⟩
  rw [hval]; dsimp [F]; ring

/-- Uniform geometric majorant & termwise complex differentiability of `foldedMode17` and
`foldedMode17Deriv1` on every ball `Metric.ball s₀ 1`. -/
private lemma foldedMode17_local_bounds_and_derivs (s₀ : ℂ) :
    let K : ℕ := Nat.ceil ‖s₀‖ + 4
    let C_K : ℝ := (K.factorial : ℝ) * (2 * heckeScale17) ^ K
    let u : ℕ → ℝ := fun m =>
      (4 * heckeScale17 * C_K) * Real.exp (-((m + 1 : ℕ) : ℝ) / (2 * heckeScale17))
    Summable u ∧
    (∀ (m : ℕ) (s : ℂ), s ∈ Metric.ball s₀ 1 →
      HasDerivAt (fun w => foldedMode17 w (m + 1)) (foldedMode17Deriv1 s (m + 1)) s ∧
      HasDerivAt (fun w => foldedMode17Deriv1 w (m + 1)) (foldedMode17Deriv2 s (m + 1)) s ∧
      ‖(heckeCoeff17 (m + 1) : ℂ) * foldedMode17 s (m + 1)‖ ≤ u m ∧
      ‖(heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 s (m + 1)‖ ≤ u m) := by
  intro K C_K u
  have hA_pos : 0 < heckeScale17 := by linarith [heckeScale17_and_5_bounds.1]
  have hCK_pos : 0 < C_K := by
    dsimp [C_K]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (pow_pos (by positivity) K)
  have hu_sum : Summable u := by
    let r : ℝ := Real.exp (-1 / (2 * heckeScale17))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    have hrew : u = fun m : ℕ => ((4 * heckeScale17 * C_K) * r) * r ^ m := by
      ext m; dsimp [u, r]
      rw [← Real.exp_nat_mul, mul_assoc (4 * heckeScale17 * C_K), ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine ⟨hu_sum, fun m s hs => ?_⟩
  have hK_ge : ‖s₀‖ + 4 ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.le_ceil ‖s₀‖]
  have hKm2_cast : (((K - 2 : ℕ) : ℝ)) = (K : ℝ) - 2 := by
    have h2 : 2 ≤ K := by dsimp [K]; omega
    exact Nat.cast_sub h2
  -- Pointwise `(t : ℂ) ^ w` exponential rewrite & norm bound for `t > 1` and `w ∈ Metric.ball s₀ 1`!
  have hcpow_exp : ∀ {t : ℝ}, 1 < t → ∀ w : ℂ,
      (t : ℂ) ^ w = Complex.exp ((Real.log t : ℂ) * w) := by
    intro t ht1 w
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le, mul_comm]
  have hkernel_bound : ∀ {t : ℝ}, 1 < t → ∀ w ∈ Metric.ball s₀ 1,
      let e_mt : ℝ := Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17)
      let dom_t : ℝ := (2 * C_K) * Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t)
      ‖(e_mt : ℂ) * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w))‖ ≤ dom_t ∧
      ‖(e_mt : ℂ) * ((Real.log t : ℂ) * ((t : ℂ) ^ (w - 1) - (t : ℂ) ^ (1 - w)))‖ ≤ dom_t ∧
      ‖(e_mt : ℂ) * ((Real.log t : ℂ) ^ 2 * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)))‖ ≤ dom_t := by
    intro t ht1 w hw e_mt dom_t
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hw_dist : ‖w - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_sub1 : ‖w - 1‖ ≤ ((K - 2 : ℕ) : ℝ) := by
      have h1 := norm_add_le (w - s₀) (s₀ - 1)
      have h2 := norm_sub_le s₀ 1
      rw [norm_one] at h2
      have hrew : (w - s₀) + (s₀ - 1) = w - 1 := by ring
      rw [hrew] at h1
      rw [hKm2_cast]; linarith
    have hpow_le : ∀ z : ℂ, ‖z‖ ≤ ((K - 2 : ℕ) : ℝ) → ‖(t : ℂ) ^ z‖ ≤ t ^ (K - 2) := by
      intro z hz
      rw [hcpow_exp ht1 z, Complex.norm_exp]
      have hre : ((Real.log t : ℂ) * z).re = Real.log t * z.re := by simp
      rw [hre]
      have hz_re : z.re ≤ ((K - 2 : ℕ) : ℝ) := le_trans (Complex.re_le_norm z) hz
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      calc Real.exp (Real.log t * z.re)
          ≤ Real.exp (Real.log t * ((K - 2 : ℕ) : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_re hlog_nn)
        _ = (Real.exp (Real.log t)) ^ (K - 2) := by
            rw [mul_comm, Real.exp_nat_mul]
        _ = t ^ (K - 2) := by rw [Real.exp_log ht_pos]
    have hp1 : ‖(t : ℂ) ^ (w - 1)‖ ≤ t ^ (K - 2) := hpow_le (w - 1) hw_sub1
    have hp2 : ‖(t : ℂ) ^ (1 - w)‖ ≤ t ^ (K - 2) :=
      hpow_le (1 - w) (by rw [← norm_neg, neg_sub]; exact hw_sub1)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog_le_t : Real.log t ≤ t := by
      have h := Real.log_le_sub_one_of_pos ht_pos
      linarith
    have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
    have h1_le_t2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have hlog_norm : ‖(Real.log t : ℂ)‖ = Real.log t := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have he_norm : ‖(e_mt : ℂ)‖ = e_mt := by
      dsimp [e_mt]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hK_split : t ^ 2 * t ^ (K - 2) = t ^ K := by
      rw [← pow_add, Nat.add_sub_of_le (by dsimp [K]; omega : 2 ≤ K)]
    -- `e_mt * t ^ K ≤ C_K * Real.exp (-(((m + 1) / (2 * A₁₇)) * t))`!
    have he_tK : e_mt * t ^ K ≤ C_K * Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t) := by
      have hfact := Real.pow_div_factorial_le_exp (t / (2 * heckeScale17)) (by positivity) K
      have hdiv_pow : (t / (2 * heckeScale17)) ^ K / (K.factorial : ℝ) =
          t ^ K / C_K := by
        dsimp [C_K]
        rw [div_pow, div_div, mul_comm ((2 * heckeScale17) ^ K)]
      rw [hdiv_pow, div_le_iff₀ hCK_pos] at hfact
      have htK_exp : t ^ K * Real.exp (-(t / (2 * heckeScale17))) ≤ C_K := by
        have hm := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(t / (2 * heckeScale17)))).le
        have hrhs : (Real.exp (t / (2 * heckeScale17)) * C_K) * Real.exp (-(t / (2 * heckeScale17))) =
            C_K * (Real.exp (t / (2 * heckeScale17)) * Real.exp (-(t / (2 * heckeScale17)))) := by ring
        rw [hrhs, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
        exact hm
      have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hexp_split : e_mt =
          Real.exp (-(((m + 1 : ℕ) : ℝ) * (t / (2 * heckeScale17)))) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t) := by
        dsimp [e_mt]; rw [← Real.exp_add]; congr 1; field_simp [hA_pos.ne']; ring
      have hexp_le1 : Real.exp (-(((m + 1 : ℕ) : ℝ) * (t / (2 * heckeScale17)))) ≤
          Real.exp (-(t / (2 * heckeScale17))) := by
        apply Real.exp_le_exp.mpr
        have : t / (2 * heckeScale17) ≤ ((m + 1 : ℕ) : ℝ) * (t / (2 * heckeScale17)) := by
          nlinarith [show 0 < t / (2 * heckeScale17) by positivity]
        linarith
      rw [hexp_split]
      calc (Real.exp (-(((m + 1 : ℕ) : ℝ) * (t / (2 * heckeScale17)))) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t)) * t ^ K
          = (t ^ K * Real.exp (-(((m + 1 : ℕ) : ℝ) * (t / (2 * heckeScale17))))) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t) := by ring
        _ ≤ (t ^ K * Real.exp (-(t / (2 * heckeScale17)))) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le1 (pow_nonneg ht_pos.le K))
              (Real.exp_pos _).le
        _ ≤ C_K * Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) * t) :=
            mul_le_mul_of_nonneg_right htK_exp (Real.exp_pos _).le
    have hsum_add : ‖(t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)‖ ≤ 2 * t ^ (K - 2) :=
      le_trans (norm_add_le _ _) (by linarith)
    have hsum_sub : ‖(t : ℂ) ^ (w - 1) - (t : ℂ) ^ (1 - w)‖ ≤ 2 * t ^ (K - 2) :=
      le_trans (norm_sub_le _ _) (by linarith)
    have hpow_nn : 0 ≤ t ^ (K - 2) := pow_nonneg ht_pos.le _
    have he_nn : 0 ≤ e_mt := (Real.exp_pos _).le
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, he_norm]
      have h1_mul : ‖(t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)‖ ≤ t ^ 2 * (2 * t ^ (K - 2)) :=
        le_trans (by linarith [hsum_add] : ‖(t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)‖ ≤ 1 * (2 * t ^ (K - 2)))
          (mul_le_mul_of_nonneg_right h1_le_t2 (by positivity))
      calc e_mt * ‖(t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)‖
          ≤ e_mt * (t ^ 2 * (2 * t ^ (K - 2))) := mul_le_mul_of_nonneg_left h1_mul he_nn
        _ = 2 * (e_mt * (t ^ 2 * t ^ (K - 2))) := by ring
        _ = 2 * (e_mt * t ^ K) := by rw [hK_split]
        _ ≤ dom_t := by dsimp [dom_t]; linarith
    · rw [norm_mul, norm_mul, he_norm, hlog_norm]
      have hlt2 : Real.log t ≤ t ^ 2 := le_trans hlog_le_t ht_le_t2
      calc e_mt * (Real.log t * ‖(t : ℂ) ^ (w - 1) - (t : ℂ) ^ (1 - w)‖)
          ≤ e_mt * (t ^ 2 * (2 * t ^ (K - 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hlt2 hsum_sub (norm_nonneg _) (by positivity)) he_nn
        _ = 2 * (e_mt * (t ^ 2 * t ^ (K - 2))) := by ring
        _ = 2 * (e_mt * t ^ K) := by rw [hK_split]
        _ ≤ dom_t := by dsimp [dom_t]; linarith
    · rw [norm_mul, norm_mul, norm_pow, he_norm, hlog_norm]
      have hsq_le : (Real.log t) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le_t 2
      calc e_mt * ((Real.log t) ^ 2 * ‖(t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)‖)
          ≤ e_mt * (t ^ 2 * (2 * t ^ (K - 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsq_le hsum_add (norm_nonneg _) (by positivity)) he_nn
        _ = 2 * (e_mt * (t ^ 2 * t ^ (K - 2))) := by ring
        _ = 2 * (e_mt * t ^ K) := by rw [hK_split]
        _ ≤ dom_t := by dsimp [dom_t]; linarith
  -- Integrable dominating function `dom_t` on `Ioi (1 : ℝ)`!
  let cm_half : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)
  have hcm_pos : 0 < cm_half := by dsimp [cm_half]; positivity
  rcases integral_Ioi_exp_neg_simple hcm_pos with ⟨hint_exp, hval_exp⟩
  let bound_fn : ℝ → ℝ := fun t => (2 * C_K) * Real.exp (-cm_half * t)
  have hbound_int : IntegrableOn bound_fn (Ioi (1 : ℝ)) := hint_exp.const_mul (2 * C_K)
  have hbound_val : (∫ t in Ioi (1 : ℝ), bound_fn t) =
      (4 * heckeScale17 * C_K / ((m + 1 : ℕ) : ℝ)) *
        Real.exp (-((m + 1 : ℕ) : ℝ) / (2 * heckeScale17)) := by
    dsimp [bound_fn]
    rw [integral_const_mul, hval_exp]
    dsimp [cm_half]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hA_pos.ne', hm1_ne]
    ring
  -- Measurability of the 3 kernels on `Ioi (1 : ℝ)`:
  let F0 : ℂ → ℝ → ℂ := fun w t =>
    (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ) *
      ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w))
  let F1 : ℂ → ℝ → ℂ := fun w t =>
    (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ) *
      ((Real.log t : ℂ) * ((t : ℂ) ^ (w - 1) - (t : ℂ) ^ (1 - w)))
  let F2 : ℂ → ℝ → ℂ := fun w t =>
    (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ) *
      ((Real.log t : ℂ) ^ 2 * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w)))
  have hcont_cpow : ∀ z : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Ioi (1 : ℝ)) := by
    intro z
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ z)
        (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * z)) (Ioi (1 : ℝ)) := fun t ht => hcpow_exp ht z
    refine ContinuousOn.congr ?_ hcongr
    have hlog_c : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Ioi (1 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_trans zero_lt_one ht))
    exact Complex.continuous_exp.comp_continuousOn (hlog_c.mul continuousOn_const)
  have hmeas0 : ∀ w : ℂ, AEStronglyMeasurable (F0 w) (volume.restrict (Ioi (1 : ℝ))) := fun w => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    dsimp [F0]
    exact (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).mul
      ((hcont_cpow (w - 1)).add (hcont_cpow (1 - w)))
  have hmeas1 : ∀ w : ℂ, AEStronglyMeasurable (F1 w) (volume.restrict (Ioi (1 : ℝ))) := fun w => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    dsimp [F1]
    have hlog_c : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Ioi (1 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_trans zero_lt_one ht))
    exact (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).mul
      (hlog_c.mul ((hcont_cpow (w - 1)).sub (hcont_cpow (1 - w))))
  have hmeas2 : ∀ w : ℂ, AEStronglyMeasurable (F2 w) (volume.restrict (Ioi (1 : ℝ))) := fun w => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    dsimp [F2]
    have hlog_c : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Ioi (1 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_trans zero_lt_one ht))
    exact (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).mul
      ((hlog_c.pow 2).mul ((hcont_cpow (w - 1)).add (hcont_cpow (1 - w))))
  -- Pointwise `HasDerivAt` of `w ↦ F0 w t` and `w ↦ F1 w t` for `t > 1`:
  have hpt_deriv : ∀ {t : ℝ}, 1 < t → ∀ w : ℂ,
      HasDerivAt (fun z => F0 z t) (F1 w t) w ∧
      HasDerivAt (fun z => F1 z t) (F2 w t) w := by
    intro t ht1 w
    have hd_p : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1))
        ((Real.log t : ℂ) * (t : ℂ) ^ (w - 1)) w := by
      have heq : (fun z : ℂ => (t : ℂ) ^ (z - 1)) =
          fun z : ℂ => Complex.exp ((Real.log t : ℂ) * (z - 1)) := by
        ext z; exact hcpow_exp ht1 (z - 1)
      rw [heq, hcpow_exp ht1 (w - 1)]
      convert (Complex.hasDerivAt_exp ((Real.log t : ℂ) * (w - 1))).comp w
        (((hasDerivAt_id w).sub_const 1).const_mul (Real.log t : ℂ)) using 1
      ring
    have hd_m : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (1 - z))
        (-(Real.log t : ℂ) * (t : ℂ) ^ (1 - w)) w := by
      have heq : (fun z : ℂ => (t : ℂ) ^ (1 - z)) =
          fun z : ℂ => Complex.exp ((Real.log t : ℂ) * (1 - z)) := by
        ext z; exact hcpow_exp ht1 (1 - z)
      rw [heq, hcpow_exp ht1 (1 - w)]
      convert (Complex.hasDerivAt_exp ((Real.log t : ℂ) * (1 - w))).comp w
        (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).const_mul (Real.log t : ℂ)) using 1
      ring
    refine ⟨?_, ?_⟩
    · dsimp [F0, F1]
      convert ((hd_p.add hd_m).const_mul
        (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ)) using 1
      ring
    · dsimp [F1, F2]
      convert (((hd_p.sub hd_m).const_mul (Real.log t : ℂ)).const_mul
        (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ)) using 1
      ring
  have hint_F0 : IntegrableOn (F0 s) (Ioi (1 : ℝ)) := by
    refine hbound_int.mono' (hmeas0 s) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (hkernel_bound ht s hs).1
  have hint_F1 : IntegrableOn (F1 s) (Ioi (1 : ℝ)) := by
    refine hbound_int.mono' (hmeas1 s) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (hkernel_bound ht s hs).2.1
  have hball_nhds : Metric.ball s₀ 1 ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
    (Eventually.of_forall hmeas0) hint_F0 (hmeas1 s)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht w hw
      exact (hkernel_bound ht w hw).2.1)
    hbound_int
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht w _
      exact (hpt_deriv ht w).1)).2
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
    (Eventually.of_forall hmeas1) hint_F1 (hmeas2 s)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht w hw
      exact (hkernel_bound ht w hw).2.2)
    hbound_int
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht w _
      exact (hpt_deriv ht w).2)).2
  -- Norm bounds `‖(heckeCoeff17 (m + 1) : ℂ) * foldedMode17 s (m + 1)‖ ≤ u m` and `Deriv1 ≤ u m`!
  have ha_le : ‖(heckeCoeff17 (m + 1) : ℂ)‖ ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (m + 1)).1
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hu_cancel : ((m + 1 : ℕ) : ℝ) * (∫ t in Ioi (1 : ℝ), bound_fn t) = u m := by
    rw [hbound_val]; dsimp [u]; field_simp [hm1_ne]
  have hnorm0 : ‖(heckeCoeff17 (m + 1) : ℂ) * foldedMode17 s (m + 1)‖ ≤ u m := by
    rw [norm_mul, ← hu_cancel]
    refine mul_le_mul ha_le ?_ (norm_nonneg _) (by positivity)
    calc ‖foldedMode17 s (m + 1)‖
        ≤ ∫ t in Ioi (1 : ℝ), ‖F0 s t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1 : ℝ), bound_fn t :=
          setIntegral_mono_on hint_F0.norm hbound_int measurableSet_Ioi fun t ht =>
            (hkernel_bound ht s hs).1
  have hnorm1 : ‖(heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 s (m + 1)‖ ≤ u m := by
    rw [norm_mul, ← hu_cancel]
    refine mul_le_mul ha_le ?_ (norm_nonneg _) (by positivity)
    calc ‖foldedMode17Deriv1 s (m + 1)‖
        ≤ ∫ t in Ioi (1 : ℝ), ‖F1 s t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1 : ℝ), bound_fn t :=
          setIntegral_mono_on hint_F1.norm hbound_int measurableSet_Ioi fun t ht =>
            (hkernel_bound ht s hs).2.1
  exact ⟨hd1, hd2, hnorm0, hnorm1⟩

/-- **Entire Holomorphicity & Exact Complex Vanishing Order `ord_{s=1} Λ₁₇(s) = 2 = rk_ℤ E_lem^(17)(ℚ)`**:
Proves completely unconditionally (zero external hypotheses) that `completedLambda17 : ℂ → ℂ` is
entire on `ℂ`, with entire derivative `deriv completedLambda17`, and exact `iteratedDeriv` Taylor
order `= 2` at the central point `s = 1`:
- `Differentiable ℂ completedLambda17` and `Differentiable ℂ (deriv completedLambda17)`,
- `completedLambda17 1 = 0`, `deriv completedLambda17 1 = 0`, `iteratedDeriv 1 completedLambda17 1 = 0`,
- `deriv (deriv completedLambda17) 1 = (completedLambda17Deriv2AtOne : ℂ)`,
- `iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) ≠ 0`. -/
theorem completedLambda17_entire_and_order_two_at_one :
    Differentiable ℂ completedLambda17 ∧
    Differentiable ℂ (deriv completedLambda17) ∧
    completedLambda17 1 = 0 ∧
    deriv completedLambda17 1 = 0 ∧
    iteratedDeriv 1 completedLambda17 1 = 0 ∧
    deriv (deriv completedLambda17) 1 = (completedLambda17Deriv2AtOne : ℂ) ∧
    iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) ∧
    iteratedDeriv 2 completedLambda17 1 ≠ 0 := by
  have hdiff : Differentiable ℂ completedLambda17 := by
    intro s₀
    rcases foldedMode17_local_bounds_and_derivs s₀ with ⟨hu, hloc⟩
    have hdiff_on : DifferentiableOn ℂ completedLambda17 (Metric.ball s₀ 1) := by
      unfold completedLambda17
      refine differentiableOn_tsum_of_summable_norm hu (fun m s hs => ?_)
        Metric.isOpen_ball (fun m s hs => (hloc m s hs).2.2.1)
      exact ((hloc m s hs).1.const_mul (heckeCoeff17 (m + 1) : ℂ)).differentiableAt.differentiableWithinAt
    exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hdiff_deriv : Differentiable ℂ (deriv completedLambda17) := fun s₀ =>
    (hdiff.analyticAt s₀).deriv.differentiableAt
  -- Series representation of `deriv completedLambda17` on all of `ℂ`:
  have hderiv1_eq : ∀ s : ℂ,
      deriv completedLambda17 s =
        ∑' m : ℕ, (heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 s (m + 1) := by
    intro s₀
    rcases foldedMode17_local_bounds_and_derivs s₀ with ⟨hu, hloc⟩
    have hhs := hasSum_deriv_of_summable_norm
      (F := fun (m : ℕ) (w : ℂ) => (heckeCoeff17 (m + 1) : ℂ) * foldedMode17 w (m + 1))
      hu
      (fun m w hw =>
        ((hloc m w hw).1.const_mul (heckeCoeff17 (m + 1) : ℂ)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun m w hw => (hloc m w hw).2.2.1)
      (Metric.mem_ball_self zero_lt_one)
    have hterm : ∀ m : ℕ,
        deriv (fun w : ℂ => (heckeCoeff17 (m + 1) : ℂ) * foldedMode17 w (m + 1)) s₀ =
          (heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 s₀ (m + 1) := fun m => by
      have hd := (hloc m s₀ (Metric.mem_ball_self zero_lt_one)).1.const_mul
        (heckeCoeff17 (m + 1) : ℂ)
      exact hd.deriv
    simp_rw [hterm] at hhs
    exact hhs.tsum_eq.symm
  have hd1_at_one : deriv completedLambda17 1 = 0 := by
    rw [hderiv1_eq 1]
    have h0 : ∀ m : ℕ, foldedMode17Deriv1 1 (m + 1) = 0 := fun m => by
      unfold foldedMode17Deriv1
      simp [sub_self]
    simp [h0]
  -- Second derivative at `s = 1`:
  have hd2_at_one : deriv (deriv completedLambda17) 1 = (completedLambda17Deriv2AtOne : ℂ) := by
    have hfun_eq : deriv completedLambda17 =
        fun w : ℂ => ∑' m : ℕ, (heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 w (m + 1) :=
      funext hderiv1_eq
    rw [hfun_eq]
    rcases foldedMode17_local_bounds_and_derivs 1 with ⟨hu, hloc⟩
    have hhs2 := hasSum_deriv_of_summable_norm
      (F := fun (m : ℕ) (w : ℂ) => (heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 w (m + 1))
      hu
      (fun m w hw =>
        ((hloc m w hw).2.1.const_mul (heckeCoeff17 (m + 1) : ℂ)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun m w hw => (hloc m w hw).2.2.2)
      (Metric.mem_ball_self zero_lt_one)
    have hterm2 : ∀ m : ℕ,
        deriv (fun w : ℂ => (heckeCoeff17 (m + 1) : ℂ) * foldedMode17Deriv1 w (m + 1)) 1 =
          (2 : ℂ) * (((heckeCoeff17 (m + 1) : ℝ) *
            ∫ t in Ioi (1 : ℝ),
              Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) * (Real.log t) ^ 2 : ℝ) : ℂ) := by
      intro m
      have hd := (hloc m 1 (Metric.mem_ball_self zero_lt_one)).2.1.const_mul
        (heckeCoeff17 (m + 1) : ℂ)
      rw [hd.deriv]
      have hf2 : foldedMode17Deriv2 1 (m + 1) =
          (2 : ℂ) * ((∫ t in Ioi (1 : ℝ),
            Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) * (Real.log t) ^ 2 : ℝ) : ℂ) := by
        unfold foldedMode17Deriv2
        simp only [sub_self, Complex.cpow_zero]
        have hrew : (fun t : ℝ =>
            (Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) : ℂ) *
              ((Real.log t : ℂ) ^ 2 * (1 + 1))) =
            fun t : ℝ => (2 : ℂ) *
              (((Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) * (Real.log t) ^ 2 : ℝ)) : ℂ) := by
          ext t; push_cast; ring
        rw [hrew, integral_const_mul]
        exact congr_arg ((2 : ℂ) * ·) integral_ofReal
      rw [hf2]; push_cast; ring
    simp_rw [hterm2] at hhs2
    rw [← hhs2.tsum_eq, tsum_mul_left, ← Complex.ofReal_tsum]
    unfold completedLambda17Deriv2AtOne
    push_cast; rfl
  have hLam1 := unconditional_central_vanishing_cm17.2.2.2.2.1
  have hD2_pos := unconditional_central_vanishing_cm17.2.2.2.2.2.2
  have hit1 : iteratedDeriv 1 completedLambda17 1 = 0 := by
    rw [iteratedDeriv_one]; exact hd1_at_one
  have hit2 : iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd2_at_one
  have hit2_ne : iteratedDeriv 2 completedLambda17 1 ≠ 0 := by
    rw [hit2]
    exact Complex.ofReal_ne_zero.mpr hD2_pos.ne'
  exact ⟨hdiff, hdiff_deriv, hLam1, hd1_at_one, hit1, hd2_at_one, hit2, hit2_ne⟩

/-- **Unconditional Real Néron Period Upper Bound `Ω_ℝ(E_lem^(17)) < 529 / 200` (`2.5826… < 2.645`)**:
Proved purely algebraically from Bohr–Mollerup logarithmic convexity of `Real.Gamma` at
`13 / 4 = (1 / 2) · 3 + (1 / 2) · (7 / 2)` (`Γ(1 / 4)² ≤ (1024 / 135) √π`), with `√π` cancelling
identically in `Ω_ℝ = Γ(1 / 4)² / (17^(1 / 4) √(2 π))`. -/
theorem lemniscaticTwist17RealPeriod_lt_529_div_200 :
    lemniscaticTwist17RealPeriod < (529 / 200 : ℝ) := by
  have hconv := Real.convexOn_log_Gamma.2
    (show (3 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (7 / 2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpt : (1 / 2 : ℝ) • (3 : ℝ) + (1 / 2 : ℝ) • (7 / 2 : ℝ) = 13 / 4 := by norm_num
  rw [hpt] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hG72 : Real.Gamma (7 / 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG134 : Real.Gamma (13 / 4) = (45 / 64 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (13 / 4 : ℝ) = 9 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have h2log : Real.log (Real.Gamma (13 / 4) ^ 2) ≤
      Real.log (Real.Gamma 3 * Real.Gamma (7 / 2)) := by
    rw [Real.log_pow, Real.log_mul (by rw [hG3]; norm_num) (by rw [hG72]; positivity)]
    push_cast; linarith
  have hG134_sq : Real.Gamma (13 / 4) ^ 2 ≤ Real.Gamma 3 * Real.Gamma (7 / 2) :=
    (Real.log_le_log_iff (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 2)
      (by rw [hG3, hG72]; positivity)).mp h2log
  rw [hG134, hG3, hG72] at hG134_sq
  have hG14_sq : Real.Gamma (1 / 4) ^ 2 ≤ (1024 / 135 : ℝ) * Real.sqrt Real.pi := by
    nlinarith
  have hr17_lo : (203 / 100 : ℝ) < (17 : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : (203 / 100 : ℝ) ^ (4 : ℕ) < ((17 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      have hr4 : ((17 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 17 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17)]; norm_num
      rw [hr4]; norm_num
    by_contra hle
    have hge : ((17 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (203 / 100 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (not_lt.mp hle) 4
    linarith
  have hs2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr17_pos : 0 < (17 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  dsimp [lemniscaticTwist17RealPeriod]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_lt_iff₀ (by positivity)]
  have hprod_gt : (203 / 100 : ℝ) * (14142 / 10000 : ℝ) <
      (17 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 :=
    mul_lt_mul'' hr17_lo hs2_lo (by norm_num) (by norm_num)
  have hcoef : (1024 / 135 : ℝ) <
      (529 / 200 : ℝ) * ((203 / 100 : ℝ) * (14142 / 10000 : ℝ)) := by norm_num
  nlinarith [hsp_pos, hG14_sq, hprod_gt, hcoef]

private lemma rat_quadHeight17_of_bezout' {a b : ℕ} {s t : ℤ} (hb : 0 < b)
    (hbez : s * (a : ℤ) + t * (b : ℤ) = 1) :
    ((a : ℚ) / (b : ℚ)).num.natAbs ^ 2 + 17 * ((a : ℚ) / (b : ℚ)).den ^ 2 =
      a ^ 2 + 17 * b ^ 2 := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hq_nn : 0 ≤ q := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    exact (div_eq_div_iff hqd_ne hbq).mp h1
  have hcross_z : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_n : q.num.natAbs * b = a * q.den := by
    have hz : (q.num.natAbs : ℤ) * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by
      rwa [Int.natAbs_of_nonneg hnum_nn]
    exact_mod_cast hz
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.Coprime]
    have ha_z : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b)
    have hb_z : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a b)
    have h1_z : ((Nat.gcd a b : ℕ) : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right ha_z s) (dvd_mul_of_dvd_right hb_z t)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp h1_z)
  have hden_dvd_b : q.den ∣ b :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a, by rw [hcross_n, mul_comm]⟩
  have hb_dvd_den : b ∣ q.den :=
    hcop_ab.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hcross_n, mul_comm]⟩
  have hden_eq : q.den = b := Nat.dvd_antisymm hden_dvd_b hb_dvd_den
  have hnum_eq : q.num.natAbs = a := by
    rw [hden_eq] at hcross_n
    exact Nat.mul_right_cancel hb hcross_n
  change q.num.natAbs ^ 2 + 17 * q.den ^ 2 = a ^ 2 + 17 * b ^ 2
  rw [hnum_eq, hden_eq]

private lemma log_sandwich_of_cube_powers' {S p : ℕ} (hS : 1 ≤ S)
    (hlo : 2 ^ p < S ^ 3) (hhi : S ^ 3 < 2 ^ (p + 1)) :
    (p : ℝ) / 24 * Real.log 2 < Real.log (S : ℝ) / 8 ∧
    Real.log (S : ℝ) / 8 < ((p + 1 : ℕ) : ℝ) / 24 * Real.log 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hlo_r : (2 : ℝ) ^ p < (S : ℝ) ^ 3 := by exact_mod_cast hlo
  have hhi_r : (S : ℝ) ^ 3 < (2 : ℝ) ^ (p + 1) := by exact_mod_cast hhi
  have hlog_lo := Real.log_lt_log (by positivity) hlo_r
  have hlog_hi := Real.log_lt_log (pow_pos hS_pos 3) hhi_r
  rw [Real.log_pow, Real.log_pow] at hlog_lo hlog_hi
  push_cast at hlog_hi ⊢
  norm_num at hlog_lo hlog_hi
  exact ⟨by linarith, by linarith⟩

private lemma lem17_fourMul_quadHeights :
    quadHeight17 ((2 : ℕ) • ((2 : ℕ) • lem17Q1)) = 16412587533996673 ∧
    quadHeight17 ((2 : ℕ) • ((2 : ℕ) • lem17Q2)) = 2122467691878665729029633 ∧
    quadHeight17 ((2 : ℕ) • ((2 : ℕ) • (lem17Q1 + lem17Q2))) =
      16927288314743836767587826433 := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hpt2_1 : (2 : ℕ) • lem17Q1 =
      .some ((lemniscaticTwist_nonsingular_iff hd17 (81 / 16) (423 / 64)).mpr (by norm_num)) := by
    rw [two_nsmul, ← dualPhi17Hom_R2]
    dsimp [dualPhi17Hom, dualLem17R2]
    rw [cmDualTwoIsogenyHom_apply_some hd17, dif_neg (by norm_num : (16 : ℚ) ≠ 0),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num
  have hpt2_2 : (2 : ℕ) • lem17Q2 =
      .some ((lemniscaticTwist_nonsingular_iff hd17 (1089 / 16) (35871 / 64)).mpr (by norm_num)) := by
    rw [two_nsmul]; dsimp [lem17Q2]
    have hne : (-2 : ℚ) ≠ (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY (-4) (-2) := by
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hpt2_12 : (2 : ℕ) • (lem17Q1 + lem17Q2) =
      .some ((lemniscaticTwist_nonsingular_iff hd17 (2401 / 576) (17297 / 13824)).mpr (by norm_num)) := by
    rw [two_nsmul, lem17Q1_add_Q2_eq]
    have hne : (-24 : ℚ) ≠ (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY 9 (-24) := by
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hpt4_1 : (2 : ℕ) • ((2 : ℕ) • lem17Q1) =
      .some ((lemniscaticTwist_nonsingular_iff hd17
        (119093569 / 11451456) (-1193164200991 / 38751727104)).mpr (by norm_num)) := by
    rw [two_nsmul, hpt2_1]
    have hne : (423 / 64 : ℚ) ≠ (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY (81 / 16) (423 / 64) := by
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hpt4_2 : (2 : ℕ) • ((2 : ℕ) • lem17Q2) =
      .some ((lemniscaticTwist_nonsingular_iff hd17
        (1416749814529 / 82350633024) (1637173839697065089 / 23631996457631232)).mpr (by norm_num)) := by
    rw [two_nsmul, hpt2_2]
    have hne : (35871 / 64 : ℚ) ≠ (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY (1089 / 16) (35871 / 64) := by
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hpt4_12 : (2 : ℕ) • ((2 : ℕ) • (lem17Q1 + lem17Q2)) =
      .some ((lemniscaticTwist_nonsingular_iff hd17
        (130073865330049 / 689325025536) (-1483137343729819564991 / 572316238401417216)).mpr
        (by norm_num)) := by
    rw [two_nsmul, hpt2_12]
    have hne : (17297 / 13824 : ℚ) ≠
        (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY (2401 / 576) (17297 / 13824) := by
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hpt4_1]; dsimp [quadHeight17]
    have hc : (119093569 / 11451456 : ℚ) =
        ((119093569 : ℕ) : ℚ) / ((11451456 : ℕ) : ℚ) := by norm_num
    rw [if_neg (by norm_num), hc,
      rat_quadHeight17_of_bezout' (a := 119093569) (b := 11451456)
        (s := -1269311) (t := 13200660) (by norm_num) (by norm_num)]
    norm_num
  · rw [hpt4_2]; dsimp [quadHeight17]
    have hc : (1416749814529 / 82350633024 : ℚ) =
        ((1416749814529 : ℕ) : ℚ) / ((82350633024 : ℕ) : ℚ) := by norm_num
    rw [if_neg (by norm_num), hc,
      rat_quadHeight17_of_bezout' (a := 1416749814529) (b := 82350633024)
        (s := -5523890495) (t := 95032309369) (by norm_num) (by norm_num)]
    norm_num
  · rw [hpt4_12]; dsimp [quadHeight17]
    have hc : (130073865330049 / 689325025536 : ℚ) =
        ((130073865330049 : ℕ) : ℚ) / ((689325025536 : ℕ) : ℚ) := by norm_num
    rw [if_neg (by norm_num), hc,
      rat_quadHeight17_of_bezout' (a := 130073865330049) (b := 689325025536)
        (s := -197041840511) (t := 37181290215140) (by norm_num) (by norm_num)]
    norm_num

set_option exponentiation.threshold 512 in
/-- **Tightened Two-Sided Canonical Néron–Tate Regulator Enclosure (`1.63 < Reg_NT < 1.933`)**:
Evaluates `quadHeight17` on `[4] Q₁`, `[4] Q₂`, `[4] (Q₁ + Q₂)` via exact Bezout coprimality
certificates and cube-power sandwiches (`2^161 < S₁³ < 2^162`, `2^242 < S₂³ < 2^243`,
`2^281 < S₁₂³ < 2^282`), tightening `Reg_NT(E_lem^(17)) ≈ 1.85638` to `(163 / 100, 1933 / 1000)`. -/
theorem neronTateRegulator17_tight_enclosure :
    (163 / 100 : ℝ) < neronTateRegulator17 ∧
    neronTateRegulator17 < (1933 / 1000 : ℝ) := by
  rcases lem17_fourMul_quadHeights with ⟨hq4_1, hq4_2, hq4_12⟩
  -- Non-`2`-power-torsion of `[2] Q₁`, `[2] Q₂`, `[2] (Q₁ + Q₂)` from `lemniscaticTwist17_unconditional_mordellWeil_equiv`!
  have hcomb0 : ∀ {c₀ c₁ : ℤ}, c₀ • lem17Q1 + c₁ • lem17Q2 = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ h0
    have heq : lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![c₀, c₁]) =
        lemniscaticTwist17_unconditional_mordellWeil_equiv 0 := by
      rw [map_zero]
      change (0 : ZMod 2).val • lem17T0 + c₀ • lem17Q1 + c₁ • lem17Q2 = 0
      rw [ZMod.val_zero, zero_nsmul, zero_add]
      exact h0
    have hinj :=
      congr_arg Prod.snd (lemniscaticTwist17_unconditional_mordellWeil_equiv.injective heq)
    exact ⟨congr_fun hinj 0, congr_fun hinj 1⟩
  have hnt1 : ∀ k : ℕ, (2 ^ k) • ((2 : ℕ) • lem17Q1) ≠ 0 := by
    intro k h0
    rw [← mul_nsmul', ← pow_succ] at h0
    have hz : ((2 ^ (k + 1) : ℕ) : ℤ) • lem17Q1 + (0 : ℤ) • lem17Q2 = 0 := by
      rw [natCast_zsmul, h0, zero_zsmul, add_zero]
    have h20 : 2 ^ (k + 1) = 0 := by exact_mod_cast (hcomb0 hz).1
    exact pow_ne_zero (k + 1) (by decide) h20
  have hnt2 : ∀ k : ℕ, (2 ^ k) • ((2 : ℕ) • lem17Q2) ≠ 0 := by
    intro k h0
    rw [← mul_nsmul', ← pow_succ] at h0
    have hz : (0 : ℤ) • lem17Q1 + ((2 ^ (k + 1) : ℕ) : ℤ) • lem17Q2 = 0 := by
      rw [natCast_zsmul, h0, zero_zsmul, zero_add]
    have h20 : 2 ^ (k + 1) = 0 := by exact_mod_cast (hcomb0 hz).2
    exact pow_ne_zero (k + 1) (by decide) h20
  have hnt12 : ∀ k : ℕ, (2 ^ k) • ((2 : ℕ) • (lem17Q1 + lem17Q2)) ≠ 0 := by
    intro k h0
    rw [← mul_nsmul', ← pow_succ] at h0
    have hz : ((2 ^ (k + 1) : ℕ) : ℤ) • lem17Q1 + ((2 ^ (k + 1) : ℕ) : ℤ) • lem17Q2 = 0 := by
      rw [← zsmul_add, natCast_zsmul, h0]
    have h20 : 2 ^ (k + 1) = 0 := by exact_mod_cast (hcomb0 hz).1
    exact pow_ne_zero (k + 1) (by decide) h20
  have h4mul : ∀ P, neronTateHeight17 ((2 : ℕ) • P) = 4 * neronTateHeight17 P := fun P => by
    rw [two_nsmul]; exact neronTateHeight17_basic_properties.2.2.2.2 P
  have hseq1 : ∀ P, neronTateSeq17 P 1 =
      Real.log ((max 1 (quadHeight17 ((2 : ℕ) • P)) : ℕ) : ℝ) / 8 := fun P => by
    unfold neronTateSeq17; rw [pow_one]; norm_num
  rcases neronTateHeight17_enclosure_at_one ((2 : ℕ) • lem17Q1) hnt1 with ⟨he1_lo, he1_hi⟩
  rcases neronTateHeight17_enclosure_at_one ((2 : ℕ) • lem17Q2) hnt2 with ⟨he2_lo, he2_hi⟩
  rcases neronTateHeight17_enclosure_at_one ((2 : ℕ) • (lem17Q1 + lem17Q2)) hnt12 with ⟨he12_lo, he12_hi⟩
  rw [h4mul, hseq1, hq4_1, max_eq_right (by decide)] at he1_lo he1_hi
  rw [h4mul, hseq1, hq4_2, max_eq_right (by decide)] at he2_lo he2_hi
  rw [h4mul, hseq1, hq4_12, max_eq_right (by decide)] at he12_lo he12_hi
  push_cast at he1_lo he1_hi he2_lo he2_hi he12_lo he12_hi
  rcases log_sandwich_of_cube_powers' (S := 16412587533996673) (p := 161)
    (by decide) (by decide) (by decide) with ⟨hl1_lo, hl1_hi⟩
  rcases log_sandwich_of_cube_powers' (S := 2122467691878665729029633) (p := 242)
    (by decide) (by decide) (by decide) with ⟨hl2_lo, hl2_hi⟩
  rcases log_sandwich_of_cube_powers' (S := 16927288314743836767587826433) (p := 281)
    (by decide) (by decide) (by decide) with ⟨hl12_lo, hl12_hi⟩
  push_cast at hl1_lo hl1_hi hl2_lo hl2_hi hl12_lo hl12_hi
  norm_num at hl1_lo hl1_hi hl2_lo hl2_hi hl12_lo hl12_hi
  set h1 := neronTateHeight17 lem17Q1
  set h2 := neronTateHeight17 lem17Q2
  set h12 := neronTateHeight17 (lem17Q1 + lem17Q2)
  have hh1_lo : (51 / 32 : ℝ) * Real.log 2 < h1 := by linarith only [he1_lo, hl1_lo]
  have hh1_hi : h1 < (163 / 96 : ℝ) * Real.log 2 := by linarith only [he1_hi, hl1_hi]
  have hh2_lo : (39 / 16 : ℝ) * Real.log 2 < h2 := by linarith only [he2_lo, hl2_lo]
  have hh2_hi : h2 < (61 / 24 : ℝ) * Real.log 2 := by linarith only [he2_hi, hl2_hi]
  have hh12_lo : (91 / 32 : ℝ) * Real.log 2 < h12 := by linarith only [he12_lo, hl12_lo]
  have hh12_hi : h12 < (283 / 96 : ℝ) * Real.log 2 := by linarith only [he12_hi, hl12_hi]
  have hln2_lo : (693147 / 1000000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < (693148 / 1000000 : ℝ) :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_lo : -(67 / 96 : ℝ) * Real.log 2 < (h12 - h1 - h2) / 2 := by
    linarith only [hh12_lo, hh1_hi, hh2_hi]
  have hp_hi : (h12 - h1 - h2) / 2 < -(13 / 24 : ℝ) * Real.log 2 := by
    linarith only [hh12_hi, hh1_lo, hh2_lo]
  have hp_sq_hi : ((h12 - h1 - h2) / 2) ^ 2 < ((67 / 96 : ℝ) * Real.log 2) ^ 2 := by
    nlinarith only [hp_lo, hp_hi, hln2_pos]
  have hp_sq_lo : ((13 / 24 : ℝ) * Real.log 2) ^ 2 < ((h12 - h1 - h2) / 2) ^ 2 := by
    nlinarith only [hp_lo, hp_hi, hln2_pos]
  have hprod_lo : ((51 / 32 : ℝ) * Real.log 2) * ((39 / 16 : ℝ) * Real.log 2) < h1 * h2 :=
    mul_lt_mul'' hh1_lo hh2_lo (by positivity) (by positivity)
  have hprod_hi : h1 * h2 < ((163 / 96 : ℝ) * Real.log 2) * ((61 / 24 : ℝ) * Real.log 2) :=
    mul_lt_mul'' hh1_hi hh2_hi (by linarith only [hh1_lo, hln2_pos]) (by linarith only [hh2_lo, hln2_pos])
  unfold neronTateRegulator17 neronTatePairing17
  change (163 / 100 : ℝ) < h1 * h2 - ((h12 - h1 - h2) / 2) ^ 2 ∧
    h1 * h2 - ((h12 - h1 - h2) / 2) ^ 2 < (1933 / 1000 : ℝ)
  have hreg_lo : (31313 / 9216 : ℝ) * Real.log 2 ^ 2 < h1 * h2 - ((h12 - h1 - h2) / 2) ^ 2 := by
    have hid : ((51 / 32 : ℝ) * Real.log 2) * ((39 / 16 : ℝ) * Real.log 2) -
      ((67 / 96 : ℝ) * Real.log 2) ^ 2 = (31313 / 9216 : ℝ) * Real.log 2 ^ 2 := by ring
    linarith only [hprod_lo, hp_sq_hi, hid]
  have hreg_hi : h1 * h2 - ((h12 - h1 - h2) / 2) ^ 2 < (3089 / 768 : ℝ) * Real.log 2 ^ 2 := by
    have hid : ((163 / 96 : ℝ) * Real.log 2) * ((61 / 24 : ℝ) * Real.log 2) -
      ((13 / 24 : ℝ) * Real.log 2) ^ 2 = (3089 / 768 : ℝ) * Real.log 2 ^ 2 := by ring
    linarith only [hprod_hi, hp_sq_lo, hid]
  have hln2_sq_lo : (693147 / 1000000 : ℝ) ^ 2 < Real.log 2 ^ 2 :=
    pow_lt_pow_left₀ hln2_lo (by norm_num) (by decide)
  have hln2_sq_hi : Real.log 2 ^ 2 < (693148 / 1000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hln2_hi hln2_pos.le (by decide)
  refine ⟨?_, ?_⟩
  · have hnum : (163 / 100 : ℝ) < (31313 / 9216 : ℝ) * (693147 / 1000000 : ℝ) ^ 2 := by norm_num
    nlinarith only [hnum, hreg_lo, hln2_sq_lo]
  · have hnum : (3089 / 768 : ℝ) * (693148 / 1000000 : ℝ) ^ 2 < (1933 / 1000 : ℝ) := by norm_num
    nlinarith only [hnum, hreg_hi, hln2_sq_hi]

private lemma integral_Ioi_poly2_mul_exp_neg {A₀ B₀ C₀ c a : ℝ} (hc : 0 < c)
    (hnn : ∀ t ∈ Ioi a, 0 ≤ A₀ + B₀ * t + C₀ * t ^ 2) :
    let γ := C₀ / c
    let β := (B₀ + 2 * γ) / c
    let α := (A₀ + β) / c
    IntegrableOn (fun t : ℝ => (A₀ + B₀ * t + C₀ * t ^ 2) * Real.exp (-c * t)) (Ioi a) ∧
    (∫ t in Ioi a, (A₀ + B₀ * t + C₀ * t ^ 2) * Real.exp (-c * t)) =
      (α + β * a + γ * a ^ 2) * Real.exp (-c * a) := by
  intro γ β α
  let F : ℝ → ℝ := fun t => -((α + β * t + γ * t ^ 2) * Real.exp (-c * t))
  let f : ℝ → ℝ := fun t => (A₀ + B₀ * t + C₀ * t ^ 2) * Real.exp (-c * t)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t => by
    dsimp [F, f]
    have hp : HasDerivAt (fun x : ℝ => α + β * x + γ * x ^ 2) (β + 2 * γ * t) t := by
      convert (((hasDerivAt_const t α).add ((hasDerivAt_id t).const_mul β)).add
        ((hasDerivAt_pow 2 t).const_mul γ)) using 1
      ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c * Real.exp (-c * t)) t := by
      convert (Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c)) using 1
      ring
    convert (hp.mul he).neg using 1
    dsimp [α, β, γ]; field_simp [hc.ne']; ring
  have hscale : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨b / c, fun t ht => by
        have hm := mul_le_mul_of_nonneg_left ht hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at hm⟩
  have ht0 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale using 1
    ext t; dsimp; rw [neg_mul]
  have ht1 : Tendsto (fun t : ℝ => t * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
    have hrew : (fun t : ℝ => t * Real.exp (-c * t)) =
        fun t : ℝ => c⁻¹ * ((c * t) ^ 1 * Real.exp (-(c * t))) := by
      ext t; dsimp; rw [show -(c * t) = -c * t by ring]; field_simp [hc.ne']
    rw [hrew]; simpa using h1.const_mul c⁻¹
  have ht2 : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hscale
    have hrew : (fun t : ℝ => t ^ 2 * Real.exp (-c * t)) =
        fun t : ℝ => (c ^ 2)⁻¹ * ((c * t) ^ 2 * Real.exp (-(c * t))) := by
      ext t; dsimp; rw [show -(c * t) = -c * t by ring]; field_simp [hc.ne']
    rw [hrew]; simpa using h2.const_mul (c ^ 2)⁻¹
  have htend : Tendsto F atTop (𝓝 0) := by
    have hcomb : F = fun t : ℝ => -(α * Real.exp (-c * t) + β * (t * Real.exp (-c * t)) +
        γ * (t ^ 2 * Real.exp (-c * t))) := by ext t; dsimp [F]; ring
    rw [hcomb]
    simpa using (((ht0.const_mul α).add (ht1.const_mul β)).add (ht2.const_mul γ)).neg
  have hint : IntegrableOn f (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv a).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) (fun t ht => mul_nonneg (hnn t ht) (Real.exp_pos _).le) htend
  have hval : ∫ t in Ioi a, f t = 0 - F a :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint htend
  exact ⟨hint, by rw [hval]; dsimp [F]; ring⟩

private lemma integral_Ioi_exp_neg_mul_log_sq_le {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t) * (Real.log t) ^ 2) (Ioi (1 : ℝ)) ∧
    (∫ t in Ioi (1 : ℝ), Real.exp (-c * t) * (Real.log t) ^ 2) ≤
      Real.exp (-c) * ((13 / 20 : ℝ) ^ 2 / c + (13 / 40 : ℝ) / c ^ 2 + (1 / 8 : ℝ) / c ^ 3) := by
  have hln2 : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hln4 : Real.log 4 < (7 / 5 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hdom : ∀ t ∈ Ioi (1 : ℝ),
      Real.exp (-c * t) * (Real.log t) ^ 2 ≤
        ((2 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) * t + (1 / 16 : ℝ) * t ^ 2) * Real.exp (-c * t) := by
    intro t ht
    have ht1 : 1 < t := ht
    have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_trans zero_lt_one ht1) (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div (lt_trans zero_lt_one ht1).ne' (by norm_num)] at h1
    have hsq : (Real.log t) ^ 2 ≤ ((2 / 5 : ℝ) + t / 4) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg ht1.le) (by linarith) 2
    have hexp : ((2 / 5 : ℝ) + t / 4) ^ 2 =
        (2 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) * t + (1 / 16 : ℝ) * t ^ 2 := by ring
    rw [← hexp, mul_comm _ (Real.exp (-c * t))]
    exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  rcases integral_Ioi_poly2_mul_exp_neg (A₀ := (2 / 5 : ℝ) ^ 2) (B₀ := 1 / 5) (C₀ := 1 / 16) (a := 1) hc
    (fun t _ => by
      rw [show (2 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) * t + (1 / 16 : ℝ) * t ^ 2 =
        ((2 / 5 : ℝ) + t / 4) ^ 2 by ring]; positivity) with ⟨hint_dom, hval_dom⟩
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-c * t) * (Real.log t) ^ 2) (volume.restrict (Ioi (1 : ℝ))) :=
    (ContinuousOn.mul (by fun_prop)
      ((Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_trans zero_lt_one ht)).pow 2)).aestronglyMeasurable
      measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t) * (Real.log t) ^ 2) (Ioi (1 : ℝ)) := by
    refine hint_dom.mono' hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact hdom t ht
  refine ⟨hint, le_trans (setIntegral_mono_on hint hint_dom measurableSet_Ioi hdom) ?_⟩
  rw [hval_dom]; apply le_of_eq; field_simp [hc.ne']; ring

private abbrev hecke17Deriv2Mode (m : ℕ) : ℝ :=
  ((heckeCoeff17 (m + 1) : ℝ) / heckeScale17) *
    ∫ t in Ioi (1 : ℝ), Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) * (Real.log t) ^ 2

set_option maxHeartbeats 400000 in
private lemma hecke17Deriv2Mode_zero_gt_534_div_100 :
    (534 / 100 : ℝ) < hecke17Deriv2Mode 0 := by
  rcases heckeScale17_and_5_bounds with ⟨hA_lo, hA_hi, _, _⟩
  have hA_pos : 0 < heckeScale17 := by linarith
  let c1 : ℝ := 1 / heckeScale17
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  have hc1_lo : (100 / 1531 : ℝ) ≤ c1 := by
    dsimp [c1]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hA_pos hA_hi.le
    linarith [show (1 : ℝ) / (1531 / 100) = 100 / 1531 by norm_num]
  have hc1_hi : c1 ≤ (10 / 153 : ℝ) := by
    dsimp [c1]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hA_lo.le
    linarith [show (1 : ℝ) / (153 / 10) = 10 / 153 by norm_num]
  have he1_lo : (93673 / 100000 : ℝ) ≤ Real.exp (-c1) :=
    le_trans (by dsimp [expNegLo8]; norm_num)
      (le_trans (expNeg8_enclosure (y := 10 / 153) (by norm_num)).2.1
        (Real.exp_le_exp.mpr (neg_le_neg hc1_hi)))
  have he1_hi : Real.exp (-c1) ≤ (93678 / 100000 : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (neg_le_neg hc1_lo))
      (le_trans (expNeg8_enclosure (y := 100 / 1531) (by norm_num)).2.2
        (by dsimp [expNegHi8]; norm_num))
  have hexp_k : ∀ k : ℕ,
      (93673 / 100000 : ℝ) ^ k ≤ Real.exp (-c1 * (k : ℝ)) ∧
      Real.exp (-c1 * (k : ℝ)) ≤ (93678 / 100000 : ℝ) ^ k := fun k => by
    have hrew : Real.exp (-c1 * (k : ℝ)) = (Real.exp (-c1)) ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [hrew]
    exact ⟨pow_le_pow_left₀ (by norm_num) he1_lo k,
      pow_le_pow_left₀ (Real.exp_pos _).le he1_hi k⟩
  have hint_c1 := (integral_Ioi_exp_neg_mul_log_sq_le hc1_pos).1
  have hln2_lo : (693147 / 1000000 : ℝ) ≤ Real.log 2 :=
    le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hbox_k : ∀ (a b p : ℕ), 1 ≤ a → a ≤ b → 2 ^ p ≤ a ^ 6 →
      c1 * ∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 ≥
        ((p : ℝ) / 6 * (693147 / 1000000 : ℝ)) ^ 2 *
          ((93673 / 100000 : ℝ) ^ a - (93678 / 100000 : ℝ) ^ b) := by
    intro a b p ha1 hab hpow6
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rcases integral_Ioi_poly2_mul_exp_neg (A₀ := 1) (B₀ := 0) (C₀ := 0) (a := (a : ℝ)) hc1_pos
      (fun _ _ => by norm_num) with ⟨hinta, hvala⟩
    rcases integral_Ioi_poly2_mul_exp_neg (A₀ := 1) (B₀ := 0) (C₀ := 0) (a := (b : ℝ)) hc1_pos
      (fun _ _ => by norm_num) with ⟨hintb, hvalb⟩
    have hsf : (fun t : ℝ => (1 + 0 * t + 0 * t ^ 2) * Real.exp (-c1 * t)) =
        fun t : ℝ => Real.exp (-c1 * t) := by ext t; ring
    rw [hsf] at hinta hintb hvala hvalb
    have hint_ab : IntegrableOn (fun t : ℝ => Real.exp (-c1 * t)) (Ioc (a : ℝ) (b : ℝ)) :=
      hinta.mono_set Ioc_subset_Ioi_self
    have hioc_val : c1 * (∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t)) =
        Real.exp (-c1 * (a : ℝ)) - Real.exp (-c1 * (b : ℝ)) := by
      have hsp : (∫ t in Ioi (a : ℝ), Real.exp (-c1 * t)) =
          (∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t)) +
            (∫ t in Ioi (b : ℝ), Real.exp (-c1 * t)) := by
        rw [← Ioc_union_Ioi_eq_Ioi hab_r,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ab hintb]
      rw [hvala, hvalb] at hsp
      simp only [zero_div, mul_zero, add_zero] at hsp
      have hm := congr_arg (c1 * ·) hsp
      have h1 : c1 * ((1 / c1) * Real.exp (-c1 * (a : ℝ))) = Real.exp (-c1 * (a : ℝ)) := by
        field_simp [hc1_pos.ne']
      have h2 : c1 * ((1 / c1) * Real.exp (-c1 * (b : ℝ))) = Real.exp (-c1 * (b : ℝ)) := by
        field_simp [hc1_pos.ne']
      linarith
    have hL_le : (p : ℝ) / 6 * (693147 / 1000000 : ℝ) ≤ Real.log (a : ℝ) := by
      have hp_r : (2 : ℝ) ^ p ≤ (a : ℝ) ^ 6 := by exact_mod_cast hpow6
      have hlog6 := Real.log_le_log (by positivity) hp_r
      rw [Real.log_pow, Real.log_pow] at hlog6
      push_cast at hlog6
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) / 6 := by positivity
      calc (p : ℝ) / 6 * (693147 / 1000000 : ℝ)
          ≤ (p : ℝ) / 6 * Real.log 2 := mul_le_mul_of_nonneg_left hln2_lo hp_nn
        _ ≤ Real.log (a : ℝ) := by linarith
    let L : ℝ := (p : ℝ) / 6 * (693147 / 1000000 : ℝ)
    have hL0 : 0 ≤ L := by dsimp [L]; positivity
    have hint_j2_ab : IntegrableOn (fun t : ℝ => Real.exp (-c1 * t) * (Real.log t) ^ 2)
        (Ioc (a : ℝ) (b : ℝ)) :=
      hint_c1.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by exact_mod_cast ha1)))
    have hmono : L ^ 2 * (∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t)) ≤
        ∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_ab.const_mul (L ^ 2)) hint_j2_ab measurableSet_Ioc
        fun t ht => ?_
      have hlt : L ≤ Real.log t := le_trans hL_le (Real.log_le_log ha_pos ht.1.le)
      rw [mul_comm (L ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hlt 2) (Real.exp_pos _).le
    have hdiff_ge : (93673 / 100000 : ℝ) ^ a - (93678 / 100000 : ℝ) ^ b ≤
        Real.exp (-c1 * (a : ℝ)) - Real.exp (-c1 * (b : ℝ)) := by
      linarith [(hexp_k a).1, (hexp_k b).2]
    calc ((p : ℝ) / 6 * (693147 / 1000000 : ℝ)) ^ 2 *
            ((93673 / 100000 : ℝ) ^ a - (93678 / 100000 : ℝ) ^ b)
        ≤ L ^ 2 * (Real.exp (-c1 * (a : ℝ)) - Real.exp (-c1 * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg L)
      _ = c1 * (L ^ 2 * ∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t)) := by
          rw [← hioc_val]; ring
      _ ≤ c1 * ∫ t in Ioc (a : ℝ) (b : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono hc1_pos.le
  have hsplit_step : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      c1 * (∫ t in Ioi a, Real.exp (-c1 * t) * (Real.log t) ^ 2) =
        c1 * (∫ t in Ioc a b, Real.exp (-c1 * t) * (Real.log t) ^ 2) +
          c1 * (∫ t in Ioi b, Real.exp (-c1 * t) * (Real.log t) ^ 2) := by
    intro a b ha1 hab
    rw [← mul_add, ← Ioc_union_Ioi_eq_Ioi hab]
    congr 1
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_c1.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha1)))
      (hint_c1.mono_set (Ioi_subset_Ioi (le_trans ha1 hab)))
  have hge_3 : c1 * (∫ t in Ioi (3 : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2) ≤
      c1 * ∫ t in Ioi (1 : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint_c1
        (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 3)).eventuallyLE)
      hc1_pos.le
  have htail112_nn : 0 ≤ c1 * ∫ t in Ioi (112 : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 :=
    mul_nonneg hc1_pos.le
      (setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have b1 := hbox_k 3 4 9 (by decide) (by decide) (by decide)
  have b2 := hbox_k 4 5 12 (by decide) (by decide) (by decide)
  have b3 := hbox_k 5 6 13 (by decide) (by decide) (by decide)
  have b4 := hbox_k 6 8 15 (by decide) (by decide) (by decide)
  have b5 := hbox_k 8 10 18 (by decide) (by decide) (by decide)
  have b6 := hbox_k 10 12 19 (by decide) (by decide) (by decide)
  have b7 := hbox_k 12 16 21 (by decide) (by decide) (by decide)
  have b8 := hbox_k 16 20 24 (by decide) (by decide) (by decide)
  have b9 := hbox_k 20 24 25 (by decide) (by decide) (by decide)
  have b10 := hbox_k 24 32 27 (by decide) (by decide) (by decide)
  have b11 := hbox_k 32 40 30 (by decide) (by decide) (by decide)
  have b12 := hbox_k 40 48 31 (by decide) (by decide) (by decide)
  have b13 := hbox_k 48 64 33 (by decide) (by decide) (by decide)
  have b14 := hbox_k 64 80 36 (by decide) (by decide) (by decide)
  have b15 := hbox_k 80 112 37 (by decide) (by decide) (by decide)
  push_cast at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  rw [hsplit_step (a := 3) (b := 4) (by norm_num) (by norm_num),
    hsplit_step (a := 4) (b := 5) (by norm_num) (by norm_num),
    hsplit_step (a := 5) (b := 6) (by norm_num) (by norm_num),
    hsplit_step (a := 6) (b := 8) (by norm_num) (by norm_num),
    hsplit_step (a := 8) (b := 10) (by norm_num) (by norm_num),
    hsplit_step (a := 10) (b := 12) (by norm_num) (by norm_num),
    hsplit_step (a := 12) (b := 16) (by norm_num) (by norm_num),
    hsplit_step (a := 16) (b := 20) (by norm_num) (by norm_num),
    hsplit_step (a := 20) (b := 24) (by norm_num) (by norm_num),
    hsplit_step (a := 24) (b := 32) (by norm_num) (by norm_num),
    hsplit_step (a := 32) (b := 40) (by norm_num) (by norm_num),
    hsplit_step (a := 40) (b := 48) (by norm_num) (by norm_num),
    hsplit_step (a := 48) (b := 64) (by norm_num) (by norm_num),
    hsplit_step (a := 64) (b := 80) (by norm_num) (by norm_num),
    hsplit_step (a := 80) (b := 112) (by norm_num) (by norm_num)] at hge_3
  have hrat_sum : (534 / 100 : ℝ) <
      ((9 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 3 - (93678 / 100000) ^ 4) +
      ((12 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 4 - (93678 / 100000) ^ 5) +
      ((13 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 5 - (93678 / 100000) ^ 6) +
      ((15 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 6 - (93678 / 100000) ^ 8) +
      ((18 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 8 - (93678 / 100000) ^ 10) +
      ((19 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 10 - (93678 / 100000) ^ 12) +
      ((21 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 12 - (93678 / 100000) ^ 16) +
      ((24 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 16 - (93678 / 100000) ^ 20) +
      ((25 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 20 - (93678 / 100000) ^ 24) +
      ((27 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 24 - (93678 / 100000) ^ 32) +
      ((30 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 32 - (93678 / 100000) ^ 40) +
      ((31 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 40 - (93678 / 100000) ^ 48) +
      ((33 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 48 - (93678 / 100000) ^ 64) +
      ((36 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 64 - (93678 / 100000) ^ 80) +
      ((37 : ℝ) / 6 * (693147 / 1000000)) ^ 2 * ((93673 / 100000) ^ 80 - (93678 / 100000) ^ 112) := by
    norm_num
  have hmode0_eq : hecke17Deriv2Mode 0 =
      c1 * ∫ t in Ioi (1 : ℝ), Real.exp (-c1 * t) * (Real.log t) ^ 2 := by
    dsimp [hecke17Deriv2Mode, c1]
    rw [heckeCoeff17_and_5_deuring_trace_table.1.1]; push_cast
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp; congr 1; congr 1; ring
  rw [hmode0_eq]
  linarith only [hrat_sum, hge_3, htail112_nn, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

set_option maxHeartbeats 400000 in
/-- Self-contained 15-box `Mode 1` + negative-mode + geometric-tail lower bound
`(26 / 10 : ℝ) < completedLambda17Deriv2AtOne / (2 * heckeScale17)`. -/
private lemma completedLambda17Deriv2_div_two_heckeScale_gt_260_div_100 :
    (260 / 100 : ℝ) < completedLambda17Deriv2AtOne / (2 * heckeScale17) := by
  rcases heckeScale17_and_5_bounds with ⟨hA_lo, hA_hi, _, _⟩
  have hA_pos : 0 < heckeScale17 := by linarith
  let mode := hecke17Deriv2Mode
  have hmode0_gt : (534 / 100 : ℝ) < mode 0 := hecke17Deriv2Mode_zero_gt_534_div_100
  -- Negative modes `m ∈ {4, 8, 12}` lower bound `-(210 / 100) ≤ mode 4 + mode 8 + mode 12`:
  rcases heckeCoeff17_and_5_deuring_trace_table.1 with
    ⟨_, hc5, hc9, hc13, hc17, hc21, _, _, _, _, _, _, _⟩
  have hneg_lo : ∀ {m : ℕ} {a : ℤ} {eh : ℝ},
      heckeCoeff17 (m + 1) = -a → 0 < a → 0 ≤ eh →
      expNegHi8 (((m + 1 : ℕ) : ℝ) / (1531 / 100)) ≤ eh →
      -((a : ℝ) / (153 / 10)) *
        (eh * ((13 / 20 : ℝ) ^ 2 / (((m + 1 : ℕ) : ℝ) / (1531 / 100)) +
          (13 / 40 : ℝ) / (((m + 1 : ℕ) : ℝ) / (1531 / 100)) ^ 2 +
          (1 / 8 : ℝ) / (((m + 1 : ℕ) : ℝ) / (1531 / 100)) ^ 3)) ≤ mode m := by
    intro m a eh hcoeff ha_pos heh0 heh
    let cm := ((m + 1 : ℕ) : ℝ) / heckeScale17
    let cm_lo := ((m + 1 : ℕ) : ℝ) / (1531 / 100)
    have hcm_pos : 0 < cm := by dsimp [cm]; positivity
    have hcm_lo_pos : 0 < cm_lo := by dsimp [cm_lo]; positivity
    have hcm_ge : cm_lo ≤ cm := div_le_div_of_nonneg_left (by positivity) hA_pos hA_hi.le
    have hterm_eq : mode m =
        -((a : ℝ) / heckeScale17) *
          ∫ t in Ioi (1 : ℝ), Real.exp (-cm * t) * (Real.log t) ^ 2 := by
      dsimp [mode, hecke17Deriv2Mode, cm]; rw [hcoeff]; push_cast; rw [neg_div]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp; congr 1; congr 1; ring
    rw [hterm_eq]
    have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-cm * t) * (Real.log t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have he_hi : Real.exp (-cm) ≤ eh :=
      le_trans (Real.exp_le_exp.mpr (neg_le_neg hcm_ge))
        (le_trans (expNeg8_enclosure hcm_lo_pos.le).2.2 heh)
    have hpoly_hi :
        (13 / 20 : ℝ) ^ 2 / cm + (13 / 40 : ℝ) / cm ^ 2 + (1 / 8 : ℝ) / cm ^ 3 ≤
        (13 / 20 : ℝ) ^ 2 / cm_lo + (13 / 40 : ℝ) / cm_lo ^ 2 + (1 / 8 : ℝ) / cm_lo ^ 3 := by
      have d1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (13 / 20) ^ 2) hcm_lo_pos hcm_ge
      have d2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 13 / 40)
        (pow_pos hcm_lo_pos 2) (pow_le_pow_left₀ hcm_lo_pos.le hcm_ge 2)
      have d3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (pow_pos hcm_lo_pos 3) (pow_le_pow_left₀ hcm_lo_pos.le hcm_ge 3)
      linarith only [d1, d2, d3]
    have hJ_hi : (∫ t in Ioi (1 : ℝ), Real.exp (-cm * t) * (Real.log t) ^ 2) ≤
        eh * ((13 / 20 : ℝ) ^ 2 / cm_lo + (13 / 40 : ℝ) / cm_lo ^ 2 + (1 / 8 : ℝ) / cm_lo ^ 3) :=
      le_trans (integral_Ioi_exp_neg_mul_log_sq_le hcm_pos).2 (mul_le_mul he_hi hpoly_hi (by positivity) heh0)
    have ha_nn : 0 ≤ (a : ℝ) := by exact_mod_cast ha_pos.le
    have hmul := mul_le_mul (div_le_div_of_nonneg_left ha_nn (by norm_num) hA_lo.le) hJ_hi
      hint_nn (div_nonneg ha_nn (by norm_num))
    dsimp [cm_lo] at hmul
    linarith only [hmul]
  have ht4_lo := hneg_lo (m := 4) (a := 4) (eh := 1443 / 2000) hc5 (by decide) (by norm_num)
    (by dsimp [expNegHi8]; norm_num)
  have ht8_lo := hneg_lo (m := 8) (a := 3) (eh := 5557 / 10000) hc9 (by decide) (by norm_num)
    (by dsimp [expNegHi8]; norm_num)
  have ht12_lo := hneg_lo (m := 12) (a := 6) (eh := 107 / 250) hc13 (by decide) (by norm_num)
    (by dsimp [expNegHi8]; norm_num)
  push_cast at ht4_lo ht8_lo ht12_lo
  norm_num at ht4_lo ht8_lo ht12_lo
  have h5_9_13_lo : -(210 / 100 : ℝ) ≤ mode 4 + mode 8 + mode 12 := by
    linarith only [ht4_lo, ht8_lo, ht12_lo]
  -- Tail `m ≥ 24` geometric bound `|∑'_{k ≥ 0} mode (k + 24)| ≤ 64 / 100`:
  have hmode_tail : ∀ m : ℕ, 24 ≤ m →
      |mode m| ≤
        if (m + 1) % 4 = 1 then (3 / 4 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / heckeScale17)
        else 0 := by
    intro m hm24
    by_cases hm4 : (m + 1) % 4 = 1
    · rw [if_pos hm4]; dsimp [mode, hecke17Deriv2Mode]
      let c := ((m + 1 : ℕ) : ℝ) / heckeScale17
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hc_ge : (25 / (1531 / 100) : ℝ) ≤ c := by
        dsimp [c]
        have hm25 : (25 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 25 ≤ m + 1)
        exact div_le_div₀ (by positivity) hm25 (by positivity) hA_hi.le
      have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-c * t) * (Real.log t) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hrew_c : (fun t : ℝ => Real.exp (-((m + 1 : ℕ) : ℝ) * t / heckeScale17) * (Real.log t) ^ 2) =
          fun t : ℝ => Real.exp (-c * t) * (Real.log t) ^ 2 := by
        ext t; dsimp [c]; congr 1; congr 1; ring
      rw [hrew_c, abs_mul, abs_div, abs_of_pos hA_pos, abs_of_nonneg hint_nn]
      have ha_le : |(heckeCoeff17 (m + 1) : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (m + 1)).1
      have hca_le : |(heckeCoeff17 (m + 1) : ℝ)| / heckeScale17 ≤ c :=
        div_le_div_of_nonneg_right ha_le hA_pos.le
      calc (|(heckeCoeff17 (m + 1) : ℝ)| / heckeScale17) *
              (∫ t in Ioi (1 : ℝ), Real.exp (-c * t) * (Real.log t) ^ 2)
          ≤ c * (Real.exp (-c) *
              ((13 / 20 : ℝ) ^ 2 / c + (13 / 40 : ℝ) / c ^ 2 + (1 / 8 : ℝ) / c ^ 3)) :=
            mul_le_mul hca_le (integral_Ioi_exp_neg_mul_log_sq_le hc_pos).2 hint_nn hc_pos.le
        _ = Real.exp (-c) * ((13 / 20 : ℝ) ^ 2 + (13 / 40 : ℝ) / c + (1 / 8 : ℝ) / c ^ 2) := by
            field_simp [hc_pos.ne']
        _ ≤ Real.exp (-c) * (3 / 4 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 13 / 40) (by norm_num) hc_ge
            have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
              (pow_le_pow_left₀ (by norm_num) hc_ge 2)
            linarith only [h1, h2]
        _ = (3 / 4 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / heckeScale17) := by dsimp [c]; ring
    · rw [if_neg hm4]; dsimp [mode, hecke17Deriv2Mode]
      rw [(heckeCoeff17_and_5_support_and_norm_le.1 (m + 1) hm4).1]; simp
  have hsum_geom : Summable (fun m : ℕ => (3 / 4 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / heckeScale17)) := by
    let r := Real.exp (-1 / heckeScale17)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hA_pos)
    have hrew : (fun m : ℕ => (3 / 4 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / heckeScale17)) =
        fun m : ℕ => ((3 / 4 : ℝ) * r) * r ^ m := by
      ext m; dsimp [r]; rw [← Real.exp_nat_mul, mul_assoc ((3 / 4 : ℝ)), ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hrew]; exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum_mode : Summable mode := by
    rw [← summable_nat_add_iff 24]
    refine Summable.of_norm_bounded ((summable_nat_add_iff 24).mpr hsum_geom) fun k => ?_
    rw [Real.norm_eq_abs]
    refine le_trans (hmode_tail (k + 24) (by omega)) ?_
    split_ifs
    · exact le_rfl
    · positivity
  let q4 := Real.exp (-4 / heckeScale17)
  have hq4_0 : 0 ≤ q4 := (Real.exp_pos _).le
  have hq4_1 : q4 < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hA_pos)
  have htail_rat : |∑' k : ℕ, mode (k + 24)| ≤ (64 / 100 : ℝ) := by
    let maj : ℕ → ℝ := fun k =>
      if (k + 25) % 4 = 1 then (3 / 4 : ℝ) * Real.exp (-((k + 25 : ℕ) : ℝ) / heckeScale17) else 0
    have hsum_maj : Summable maj := by
      refine Summable.of_nonneg_of_le (fun k => by dsimp [maj]; split_ifs <;> positivity)
        (fun k => ?_) ((summable_nat_add_iff 24).mpr hsum_geom)
      dsimp [maj]; split_ifs
      · exact le_of_eq (by congr 2)
      · positivity
    have hsum_norm : Summable (fun k => ‖mode (k + 24)‖) :=
      ((summable_nat_add_iff 24).mpr hsum_mode).norm
    have habs_le : |∑' k : ℕ, mode (k + 24)| ≤ ∑' k : ℕ, maj k := by
      rw [← Real.norm_eq_abs]
      refine le_trans (norm_tsum_le_tsum_norm hsum_norm)
        (Summable.tsum_le_tsum (fun k => ?_) hsum_norm hsum_maj)
      rw [Real.norm_eq_abs]; convert hmode_tail (k + 24) (by omega) using 2
    have hblock4 : ∀ N : ℕ, (∑ k ∈ Finset.range (4 * N), maj k) =
        ∑ j ∈ Finset.range N, ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17)) * q4 ^ j := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hm0 : maj (4 * N) = ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17)) * q4 ^ N := by
            dsimp [maj, q4]; rw [if_pos (by omega), ← Real.exp_nat_mul,
              mul_assoc ((3 / 4 : ℝ)), ← Real.exp_add]; congr 1; push_cast; ring
          have hm1 : maj (4 * N + 1) = 0 := by dsimp [maj]; rw [if_neg (by omega)]
          have hm2 : maj (4 * N + 2) = 0 := by dsimp [maj]; rw [if_neg (by omega)]
          have hm3 : maj (4 * N + 3) = 0 := by dsimp [maj]; rw [if_neg (by omega)]
          rw [hm0, hm1, hm2, hm3]; ring
    have hlim1 : Tendsto (fun N => ∑ k ∈ Finset.range (4 * N), maj k) atTop (𝓝 (∑' k, maj k)) :=
      (hsum_maj.hasSum.tendsto_sum_nat).comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ hab => by omega) fun b => ⟨b, by omega⟩)
    have hsum_q4 : HasSum (fun j : ℕ => ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17)) * q4 ^ j)
        ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17) / (1 - q4)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq4_0 hq4_1).mul_left
        ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17))
    have hlim2 : Tendsto (fun N => ∑ k ∈ Finset.range (4 * N), maj k) atTop
        (𝓝 ((3 / 4 : ℝ) * Real.exp (-25 / heckeScale17) / (1 - q4))) := by
      simp_rw [hblock4]; exact hsum_q4.tendsto_sum_nat
    have hmaj_eq := tendsto_nhds_unique hlim1 hlim2
    have he25 : Real.exp (-25 / heckeScale17) ≤ (489 / 2500 : ℝ) := by
      rw [show (-25 : ℝ) / heckeScale17 = -(25 / heckeScale17) by ring]
      exact le_trans
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hA_pos hA_hi.le)))
        (le_trans (expNeg8_enclosure (y := 25 / (1531 / 100)) (by norm_num)).2.2
          (by dsimp [expNegHi8]; norm_num))
    have hq4_hi : q4 ≤ (3851 / 5000 : ℝ) := by
      dsimp [q4]; rw [show (-4 : ℝ) / heckeScale17 = -(4 / heckeScale17) by ring]
      exact le_trans
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hA_pos hA_hi.le)))
        (le_trans (expNeg8_enclosure (y := 4 / (1531 / 100)) (by norm_num)).2.2
          (by dsimp [expNegHi8]; norm_num))
    refine le_trans habs_le (le_trans (le_of_eq hmaj_eq) ?_)
    refine le_trans (div_le_div₀ (by norm_num)
      (mul_le_mul_of_nonneg_left he25 (by norm_num)) (by norm_num)
      (by linarith only [hq4_hi] : (1149 / 5000 : ℝ) ≤ 1 - q4)) ?_
    norm_num
  have hfin24 : (∑ m ∈ Finset.range 24, mode m) = mode 0 + mode 4 + mode 8 + mode 12 := by
    have hzero : ∀ m ∈ Finset.range 24, m ∉ ({0, 4, 8, 12} : Finset ℕ) → mode m = 0 := by
      intro m hm hnot
      have hm_lt : m < 24 := Finset.mem_range.mp hm
      by_cases hm4 : (m + 1) % 4 = 1
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hm16_20 : m = 16 ∨ m = 20 := by omega
        dsimp [mode, hecke17Deriv2Mode]
        rcases hm16_20 with rfl | rfl
        · rw [hc17]; simp
        · rw [hc21]; simp
      · dsimp [mode, hecke17Deriv2Mode]
        rw [(heckeCoeff17_and_5_support_and_norm_le.1 (m + 1) hm4).1]; simp
    rw [← Finset.sum_subset (show ({0, 4, 8, 12} : Finset ℕ) ⊆ Finset.range 24 by decide) hzero]
    simp only [Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  have hrel : completedLambda17Deriv2AtOne / (2 * heckeScale17) = ∑' m : ℕ, mode m := by
    dsimp [completedLambda17Deriv2AtOne]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← tsum_div_const]
    congr 1; ext m; dsimp [mode, hecke17Deriv2Mode]; ring
  rw [hrel, ← hsum_mode.sum_add_tsum_nat_add 24, hfin24]
  linarith [hmode0_gt, h5_9_13_lo, (abs_le.mp htail_rat).1]

/-- **Tightened `(1 / 2, 2)` BSD Part II Leading-Term Ratio Enclosure & Unique `shaOrder = 1` Over All `ℕ`**:
1. `(completedLambda17Deriv2AtOne / (2 * heckeScale17)) / (lemniscaticTwist17RealPeriod * neronTateRegulator17)`
   lies unconditionally in the open interval **`(1 / 2, 2)`** around `1`;
2. Consequently, **`shaOrder = 1` is the unique natural number in `ℕ`** (requiring zero parity,
   positivity, or `2`-primary assumptions!) compatible with the BSD Part II leading-term identity
   `(completedLambda17Deriv2AtOne / heckeScale17) / 2 = Ω_ℝ · Reg_NT · shaOrder`. -/
theorem bsd_partTwo_leading_ratio_between_half_and_two_cm17 :
    (1 / 2 : ℝ) <
      (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
        (lemniscaticTwist17RealPeriod * neronTateRegulator17) ∧
    (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
        (lemniscaticTwist17RealPeriod * neronTateRegulator17) < 2 ∧
    (∀ shaOrder : ℕ,
      (completedLambda17Deriv2AtOne / heckeScale17) / 2 =
        lemniscaticTwist17RealPeriod * neronTateRegulator17 * (shaOrder : ℝ) →
      shaOrder = 1) := by
  have hΩ_lo : (5 / 2 : ℝ) < lemniscaticTwist17RealPeriod :=
    lemniscaticTwist17RealPeriod_gt_five_halves
  have hΩ_hi : lemniscaticTwist17RealPeriod < (529 / 200 : ℝ) :=
    lemniscaticTwist17RealPeriod_lt_529_div_200
  rcases neronTateRegulator17_tight_enclosure with ⟨hR_lo, hR_hi⟩
  have hL_lo := completedLambda17Deriv2_div_two_heckeScale_gt_260_div_100
  have hL_hi := completedLambda17Deriv2_pos_and_shaOdd_eq_one.2.1
  have hden_pos : 0 < lemniscaticTwist17RealPeriod * neronTateRegulator17 := by
    nlinarith
  have hden_hi : lemniscaticTwist17RealPeriod * neronTateRegulator17 <
      (529 / 200 : ℝ) * (1933 / 1000 : ℝ) :=
    mul_lt_mul'' hΩ_hi hR_hi (by linarith) (by linarith)
  have hden_lo : (5 / 2 : ℝ) * (163 / 100 : ℝ) <
      lemniscaticTwist17RealPeriod * neronTateRegulator17 :=
    mul_lt_mul'' hΩ_lo hR_lo (by norm_num) (by norm_num)
  have hgt_half : (1 / 2 : ℝ) <
      (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
        (lemniscaticTwist17RealPeriod * neronTateRegulator17) := by
    rw [lt_div_iff₀ hden_pos]
    have hnum : (1 / 2 : ℝ) * ((529 / 200 : ℝ) * (1933 / 1000 : ℝ)) < (260 / 100 : ℝ) := by
      norm_num
    linarith
  have hlt_two :
      (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
        (lemniscaticTwist17RealPeriod * neronTateRegulator17) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hnum : (15 / 2 : ℝ) < 2 * ((5 / 2 : ℝ) * (163 / 100 : ℝ)) := by norm_num
    linarith
  refine ⟨hgt_half, hlt_two, fun shaOrder hbsd => ?_⟩
  have hrew : (completedLambda17Deriv2AtOne / heckeScale17) / 2 =
      completedLambda17Deriv2AtOne / (2 * heckeScale17) := by ring
  rw [hrew] at hbsd
  have hsha_eq : (shaOrder : ℝ) =
      (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
        (lemniscaticTwist17RealPeriod * neronTateRegulator17) := by
    rw [hbsd, mul_div_cancel_left₀ _ hden_pos.ne']
  rw [← hsha_eq] at hgt_half hlt_two
  have hgt0 : (0 : ℝ) < (shaOrder : ℝ) := by linarith
  have hlt2 : (shaOrder : ℝ) < (2 : ℝ) := hlt_two
  have hnat_gt0 : 0 < shaOrder := by exact_mod_cast hgt0
  have hnat_lt2 : shaOrder < 2 := by exact_mod_cast hlt2
  omega

/-- **Master Zero-Hypothesis Theorem: Unconditional Rank-`2` BSD Part I Over `ℚ` & Tightened `(1 / 2, 2)` BSD Part II Enclosure on `E_lem^(17) : y² = x³ - 17 x`**:
Unifies in one zero-hypothesis theorem:
1. **Unconditional Saturated Rank-`2` Mordell–Weil Isomorphisms (`rk_ℤ E_lem^(17)(ℚ) = 2`, `I = 1`)**:
   `ZMod 2 × (Fin 2 → ℤ) ≃+ E_lem^(17)(ℚ)` and `ZMod 2 × (Fin 2 → ℤ) ≃+ Ê_lem^(17)(ℚ)`;
2. **Unconditional `2`-Primary Tate–Shafarevich Vanishing `Sha(E_lem^(17)/ℚ)[2^∞] = 0` & Global Minimality**:
   Surjective Kummer maps on `E` and `Ê`, global Hasse principle (`z = 1`) on all `8` quartic
   `2`-coverings, and `padicValNat p 314432 < 12` at every prime `p`;
3. **Entire Completed Hecke `L`-Function, Theta Functional Equation `Θ₁₇(1 / t) = t² Θ₁₇(t)`, &
   Exact Complex Vanishing Order `ord_{s=1} Λ₁₇(s) = 2 = rk_ℤ E_lem^(17)(ℚ)` (BSD Part I Closed)**:
   `Differentiable ℂ completedLambda17`, `Differentiable ℂ (deriv completedLambda17)`,
   `completedLambda17 (2 - s) = completedLambda17 s`, `foldedCentralL17 = 0`,
   `completedLambda17 1 = 0`, `iteratedDeriv 1 completedLambda17 1 = 0`, and
   `iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) ≠ 0`;
4. **Tightened `(1 / 2, 2)` BSD Part II Leading-Term Ratio Enclosure & Unique `shaOrder = 1` Over All `ℕ`**:
   `5 / 2 < Ω_ℝ < 529 / 200`, `163 / 100 < Reg_NT < 1933 / 1000`,
   `1 / 2 < (L''(E, 1) / 2) / (Ω_ℝ · Reg_NT) < 2`, and unique `shaOrder = 1` over all `ℕ`. -/
theorem unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17 :
    (Nonempty (ZMod 2 × (Fin 2 → ℤ) ≃+ (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point) ∧
      Nonempty (ZMod 2 × (Fin 2 → ℤ) ≃+ (lemniscaticTwistCurve dualParam17).toAffine.Point)) ∧
    (Function.Surjective kummerAlpha17 ∧
      Function.Surjective kummerDualAlpha17 ∧
      (∀ p : ℕ, Nat.Prime p → padicValNat p 314432 < 12)) ∧
    ((∀ t : ℝ, 0 < t → theta17 (1 / t) = t ^ 2 * theta17 t) ∧
      Differentiable ℂ completedLambda17 ∧
      Differentiable ℂ (deriv completedLambda17) ∧
      (∀ s : ℂ, completedLambda17 (2 - s) = completedLambda17 s) ∧
      foldedCentralL17 = 0 ∧
      completedLambda17 1 = 0 ∧
      iteratedDeriv 1 completedLambda17 1 = 0 ∧
      iteratedDeriv 2 completedLambda17 1 = (completedLambda17Deriv2AtOne : ℂ) ∧
      iteratedDeriv 2 completedLambda17 1 ≠ 0) ∧
    ((5 / 2 : ℝ) < lemniscaticTwist17RealPeriod ∧
      lemniscaticTwist17RealPeriod < (529 / 200 : ℝ) ∧
      (163 / 100 : ℝ) < neronTateRegulator17 ∧
      neronTateRegulator17 < (1933 / 1000 : ℝ) ∧
      (1 / 2 : ℝ) <
        (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
          (lemniscaticTwist17RealPeriod * neronTateRegulator17) ∧
      (completedLambda17Deriv2AtOne / (2 * heckeScale17)) /
          (lemniscaticTwist17RealPeriod * neronTateRegulator17) < 2 ∧
      (∀ shaOrder : ℕ,
        (completedLambda17Deriv2AtOne / heckeScale17) / 2 =
          lemniscaticTwist17RealPeriod * neronTateRegulator17 * (shaOrder : ℝ) →
        shaOrder = 1)) := by
  rcases completedLambda17_entire_and_order_two_at_one with
    ⟨hdiff0, hdiff1, hLam0, _, hit1, _, hit2, hit2_ne⟩
  rcases neronTateRegulator17_tight_enclosure with ⟨hR_lo, hR_hi⟩
  rcases bsd_partTwo_leading_ratio_between_half_and_two_cm17 with ⟨hrat_lo, hrat_hi, hsha_uniq⟩
  exact ⟨⟨⟨lemniscaticTwist17_unconditional_mordellWeil_equiv⟩,
      ⟨dualLemniscaticTwist17_unconditional_mordellWeil_equiv⟩⟩,
    ⟨kummer17_exactness_and_selmer_surjectivity.2.2.2.1,
      kummer17_exactness_and_selmer_surjectivity.2.2.2.2.2,
      lemniscaticTwist17_globally_minimal_discriminant.2.2⟩,
    ⟨fun t ht => theta17_functional_equation ht,
      hdiff0, hdiff1,
      completedLambda17_functional_equation_and_deriv1_zero.1,
      unconditional_central_vanishing_cm17.2.2.2.1,
      hLam0, hit1, hit2, hit2_ne⟩,
    ⟨lemniscaticTwist17RealPeriod_gt_five_halves,
      lemniscaticTwist17RealPeriod_lt_529_div_200,
      hR_lo, hR_hi, hrat_lo, hrat_hi, hsha_uniq⟩⟩


end

end F1.ThetaLinkModel
