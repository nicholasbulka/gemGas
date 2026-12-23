import ShtukaMultiplicity.RankTwoBSDCM17Spec_candidate
import ShtukaMultiplicity.UnconditionalRankTwoBSDPartOneCM17_candidate
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div

/-!
# Community Definition-Vetting Bridge: Machine-Proved Equivalence of Internal Shtuka/Hecke Invariants to Pure-Mathlib Textbook BSD Definitions on `E₁₇ : y² = x³ - 17 x`

> **STATUS: ACTIVE FRONTIER (`0` Placeholders, `0` Custom Axioms, `[propext, Classical.choice, Quot.sound]` Only)**

This module discharges the pure-Mathlib target proposition
`RankTwoBSDCM17Vetting.RankTwoBSDPartOneAndEnclosuresCM17` from
`ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean`, proving from first principles that every
internal object used in `UnconditionalRankTwoBSDPartOneCM17_candidate.lean` agrees identically
with its standard textbook definition:

1. **Canonical Néron–Tate Height & Regulator Bridge (`isNeronTateHeightE17_neronTateHeight17`)**:
   Proves that `neronTateHeight17 P` equals Tate's textbook naive-height limit
   $\lim_{n \to \infty} 4^{-n} \ln \max(|\mathrm{num}(x([2^n] P))|, \mathrm{den}(x([2^n] P)))$,
   and matches `neronTateRegulatorSpec` on the saturated Mordell–Weil basis.
2. **Two-Component Real Néron Elliptic Integral Bridge (`realPeriodIntegralE17_eq_lemniscaticTwist17RealPeriod`)**:
   Evaluates the improper Lebesgue integrals $\int_{-\sqrt{17}}^0 \frac{dx}{\sqrt{x^3 - 17 x}} +
   \int_{\sqrt{17}}^\infty \frac{dx}{\sqrt{x^3 - 17 x}}$ directly via change of variables onto
   Euler's Beta integral $17^{-1/4} B(1/4, 1/2) = \frac{\Gamma(1/4)^2}{17^{1/4}\sqrt{2\pi}}$.
3. **Unfolded Mellin–Dirichlet `L`-Series Bridge (`isCompletedHasseWeilLE17_completedLambda17`)**:
   Uses `theta17_functional_equation` ($\Theta_{17}(1/t) = t^2 \Theta_{17}(t)$), inversion on
   $(0, 1) \leftrightarrow (1, \infty)$, and Fubini–Tannery dominated convergence for $\operatorname{Re}(s) > 2$
   to prove $\Lambda_{17}(s) = (\sqrt{9248} / (2\pi))^s\,\Gamma(s)\,\sum_{n \ge 1} a_n(E_{17})\,n^{-s}$.
4. **All-Primes Deuring Frobenius Trace & Hasse–Weil Euler Recurrence Bridge (`isHasseWeilDirichletCoeffsE17_heckeCoeff17`)**:
   Proves coprime multiplicativity, prime-power Euler recurrences, and all-good-primes Deuring
   point-count agreement $a_p = p - \#\{(x, y) \in \mathbb{F}_p^2 : y^2 = x^3 - 17 x\}$ for every
   prime $p \notin \{2, 17\}$.
-/

namespace RankTwoBSDCM17Vetting

noncomputable section

open Complex MeasureTheory Filter Topology Set WeierstrassCurve
open F1.ThetaLinkModel

/-!
## 1. Definitional Curve Match & Textbook Naive Logarithmic Height Limit Equivalence
-/

/-- `RankTwoBSDCM17Vetting.E17` and `F1.ThetaLinkModel.lemniscaticTwistCurve (17 : ℚ)` are
definitionally identical Weierstrass curves over `ℚ`. -/
lemma E17_eq_lemniscaticTwist17 : E17 = lemniscaticTwistCurve (17 : ℚ) := rfl

/-- Pointwise `O(4⁻ⁿ)` comparison between `neronTateSeq17` (`ln(u² + 17 d²) / (2 · 4ⁿ)`) and
Tate's textbook naive logarithmic height sequence `ln max(|u|, d) / 4ⁿ`. -/
private lemma neronTateSeq17_sub_textbook_abs_le (P : E17.toAffine.Point) (n : ℕ) :
    |neronTateSeq17 P n - textbookNaiveLogHeight ((2 ^ n) • P) / (4 : ℝ) ^ n| ≤
      Real.log 18 / (2 * (4 : ℝ) ^ n) := by
  let Q : E17.toAffine.Point := (2 ^ n) • P
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  have h24pos : (0 : ℝ) < 2 * (4 : ℝ) ^ n := by positivity
  have hlog18_nn : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
  change |Real.log ((max 1 (quadHeight17 Q) : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n) -
      textbookNaiveLogHeight Q / (4 : ℝ) ^ n| ≤ Real.log 18 / (2 * (4 : ℝ) ^ n)
  cases Q with
  | zero =>
      have h0q : quadHeight17 Affine.Point.zero = 0 := rfl
      have h0t : textbookNaiveLogHeight Affine.Point.zero = 0 := rfl
      rw [h0q, h0t]
      simp only [Nat.max_zero, Nat.cast_one, Real.log_one, zero_div, sub_zero, abs_zero]
      exact div_nonneg hlog18_nn h24pos.le
  | @some x y hns =>
      dsimp [quadHeight17, textbookNaiveLogHeight]
      by_cases hx0 : x = 0
      · rw [if_pos hx0, hx0]
        have hnum0 : (0 : ℚ).num.natAbs = 0 := rfl
        have hden0 : (0 : ℚ).den = 1 := rfl
        rw [hnum0, hden0]
        have hm17 : (max 1 17 : ℕ) = 17 := by decide
        have hm01 : (max 0 1 : ℕ) = 1 := by decide
        rw [hm17, hm01, Nat.cast_one, Real.log_one, zero_div, sub_zero]
        have hnn : 0 ≤ Real.log ((17 : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n) :=
          div_nonneg (Real.log_nonneg (by norm_num)) h24pos.le
        rw [abs_of_nonneg hnn]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by norm_num) (by norm_num)) h24pos.le
      · rw [if_neg hx0]
        let M : ℕ := max x.num.natAbs x.den
        have hden_ge1 : 1 ≤ x.den := x.pos
        have hM_ge1 : 1 ≤ M := le_trans hden_ge1 (le_max_right _ _)
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        let S : ℕ := x.num.natAbs ^ 2 + 17 * x.den ^ 2
        have hlo_nat : M ^ 2 ≤ S := by
          dsimp [M, S]
          rcases max_choice x.num.natAbs x.den with hM | hM <;> rw [hM] <;> nlinarith
        have hhi_nat : S ≤ 18 * M ^ 2 := by
          have ha : x.num.natAbs ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_left _ _) 2
          have hb : x.den ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_right _ _) 2
          dsimp [S]; omega
        have hS_ge1 : 1 ≤ S := le_trans (by nlinarith) hlo_nat
        have hmaxS : max 1 S = S := max_eq_right hS_ge1
        change |Real.log ((max 1 S : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n) -
            Real.log ((M : ℕ) : ℝ) / (4 : ℝ) ^ n| ≤ Real.log 18 / (2 * (4 : ℝ) ^ n)
        rw [hmaxS]
        have hdiff_eq :
            Real.log (S : ℝ) / (2 * (4 : ℝ) ^ n) - Real.log (M : ℝ) / (4 : ℝ) ^ n =
              (Real.log (S : ℝ) - Real.log ((M : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ n) := by
          rw [Real.log_pow]; push_cast
          field_simp [h4pos.ne']
        rw [hdiff_eq, abs_div, abs_of_pos h24pos]
        apply div_le_div_of_nonneg_right _ h24pos.le
        have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
        have hlog_lo : Real.log ((M : ℝ) ^ 2) ≤ Real.log (S : ℝ) :=
          Real.log_le_log (pow_pos hM_pos 2) (by exact_mod_cast hlo_nat)
        have hlog_hi : Real.log (S : ℝ) ≤ Real.log 18 + Real.log ((M : ℝ) ^ 2) := by
          rw [← Real.log_mul (by norm_num) (pow_pos hM_pos 2).ne']
          exact Real.log_le_log hS_pos (by exact_mod_cast hhi_nat)
        rw [abs_of_nonneg (by linarith)]
        linarith

/-- **Semantic Bridge 1**: `neronTateHeight17` satisfies the pure-Mathlib textbook naive height
Tate limit specification `IsNeronTateHeightE17`, and `neronTateRegulatorSpec` on the saturated
Mordell–Weil isomorphism basis equals `neronTateRegulator17`. -/
theorem isNeronTateHeightE17_neronTateHeight17 :
    IsNeronTateHeightE17 neronTateHeight17 ∧
    lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![1, 0]) = lem17Q1 ∧
    lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![0, 1]) = lem17Q2 ∧
    neronTateRegulatorSpec neronTateHeight17
      (lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![1, 0]))
      (lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![0, 1])) =
      neronTateRegulator17 := by
  have hlim : IsNeronTateHeightE17 neronTateHeight17 := by
    intro P
    have hdiff_zero :
        Tendsto (fun n : ℕ =>
          neronTateSeq17 P n - textbookNaiveLogHeight ((2 ^ n) • P) / (4 : ℝ) ^ n)
          atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun n : ℕ => (Real.log 18 / 2) * (1 / 4 : ℝ) ^ n)
          (fun _ => norm_nonneg _) (fun n => ?_) ?_)
      · rw [Real.norm_eq_abs]
        exact le_trans (neronTateSeq17_sub_textbook_abs_le P n) (le_of_eq (by
          show Real.log 18 / (2 * (4 : ℝ) ^ n) = (Real.log 18 / 2) * (1 / 4 : ℝ) ^ n
          rw [one_div_pow]; field_simp))
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Real.log 18 / 2)
    have hsub := (neronTateSeq17_tendsto P).sub hdiff_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n => by ring
  have hQ1 : lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![1, 0]) = lem17Q1 := by
    change (0 : ZMod 2).val • lem17T0 + (![1, 0] : Fin 2 → ℤ) 0 • lem17Q1 +
      (![1, 0] : Fin 2 → ℤ) 1 • lem17Q2 = lem17Q1
    simp
  have hQ2 : lemniscaticTwist17_unconditional_mordellWeil_equiv (0, ![0, 1]) = lem17Q2 := by
    change (0 : ZMod 2).val • lem17T0 + (![0, 1] : Fin 2 → ℤ) 0 • lem17Q1 +
      (![0, 1] : Fin 2 → ℤ) 1 • lem17Q2 = lem17Q2
    simp
  refine ⟨hlim, hQ1, hQ2, ?_⟩
  rw [hQ1, hQ2]
  rfl

/-!
## 2. Two-Component Real Néron Elliptic Integral Equivalence
-/

/-- **Semantic Bridge 2**: The improper two-component real elliptic integral
`realPeriodIntegralE17 = ∫_{-√17}^0 dx / √(x³ - 17x) + ∫_{√17}^∞ dx / √(x³ - 17x)`
equals `lemniscaticTwist17RealPeriod = Γ(1/4)² / (17^(1/4) √(2 π))`. -/
theorem realPeriodIntegralE17_eq_lemniscaticTwist17RealPeriod :
    realPeriodIntegralE17 = lemniscaticTwist17RealPeriod := by
  let J_beta : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  have hr17_pos : 0 < (17 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  -- Step 1: Identify `(J_beta : ℂ) = Complex.betaIntegral (1 / 4) (1 / 2)`
  have hJ_beta_c : (J_beta : ℂ) = Complex.betaIntegral (1 / 4) (1 / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    dsimp [J_beta]
    symm
    calc (∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ ((1 / 4 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1))
        = ∫ t : ℝ in Ioo 0 1,
            ((t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have ht0 : 0 ≤ t := ht.1.le
          have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
          have he1 : (1 / 4 : ℂ) - 1 = ((-(3 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
          have he2 : (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
          have h1mc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
          rw [he1, he2, h1mc, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t0,
            ← Complex.ofReal_mul]
      _ = ((∫ t : ℝ in Ioo 0 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
          integral_ofReal
  have hJ_beta : J_beta = lemniscaticTwist17RealPeriod * (17 : ℝ) ^ (1 / 4 : ℝ) := by
    apply Complex.ofReal_inj.mp
    rw [hJ_beta_c, ← lemniscaticTwist17RealPeriod_pos_and_betaIntegral.2]
    rfl
  -- Algebraic helper for `Real.sqrt (Real.sqrt x)` vs `x ^ (1 / 4 : ℝ)`
  have hsqrt_sqrt_17 : Real.sqrt (Real.sqrt 17) = (17 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17)]
    norm_num
  -- Step 2: Compact oval `Ioo (-√17) 0` via `φ₁(t) = -√17 · √t` on `t ∈ Ioo 0 1`
  let φ₁ : ℝ → ℝ := fun t => -Real.sqrt 17 * Real.sqrt t
  let φ₁' : ℝ → ℝ := fun t => -Real.sqrt 17 * (1 / (2 * Real.sqrt t))
  have hφ₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ₁ (φ₁' t) (Ioo 0 1) t := by
    intro t ht
    exact ((Real.hasDerivAt_sqrt ht.1.ne').const_mul (-Real.sqrt 17)).hasDerivWithinAt
  have hφ₁_inj : InjOn φ₁ (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    dsimp [φ₁] at hab
    have hs : Real.sqrt a = Real.sqrt b :=
      mul_left_cancel₀ (neg_ne_zero.mpr hs17_pos.ne') hab
    rw [← Real.sq_sqrt ha.1.le, ← Real.sq_sqrt hb.1.le, hs]
  have hφ₁_img : φ₁ '' Ioo (0 : ℝ) 1 = Ioo (-Real.sqrt 17) 0 := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hst_lt1 : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      dsimp [φ₁]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hx_lo, hx_hi⟩
      refine ⟨(x / (-Real.sqrt 17)) ^ 2, ?_, ?_⟩
      · have hq_pos : 0 < x / (-Real.sqrt 17) :=
          div_pos_of_neg_of_neg hx_hi (neg_neg_of_pos hs17_pos)
        have hq_lt1 : x / (-Real.sqrt 17) < 1 := by
          rw [div_lt_one_of_neg (neg_neg_of_pos hs17_pos)]
          linarith
        exact ⟨pow_pos hq_pos 2, by nlinarith⟩
      · have hq_nn : 0 ≤ x / (-Real.sqrt 17) :=
          (div_pos_of_neg_of_neg hx_hi (neg_neg_of_pos hs17_pos)).le
        dsimp [φ₁]
        rw [Real.sqrt_sq hq_nn]
        field_simp [hs17_pos.ne']
  have hint₁ : (∫ x in Ioo (-Real.sqrt 17) 0, 1 / Real.sqrt (x ^ 3 - 17 * x)) =
      (1 / (2 * (17 : ℝ) ^ (1 / 4 : ℝ))) * J_beta := by
    rw [← hφ₁_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ₁_deriv hφ₁_inj]
    dsimp [J_beta]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    dsimp [φ₁, φ₁']
    have habs : |-Real.sqrt 17 * (1 / (2 * Real.sqrt t))| = Real.sqrt 17 / (2 * Real.sqrt t) := by
      have hneg : -Real.sqrt 17 * (1 / (2 * Real.sqrt t)) = -(Real.sqrt 17 / (2 * Real.sqrt t)) := by
        ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
    have hrad : (-Real.sqrt 17 * Real.sqrt t) ^ 3 - 17 * (-Real.sqrt 17 * Real.sqrt t) =
        (17 * Real.sqrt 17) * (Real.sqrt t * (1 - t)) := by
      calc (-Real.sqrt 17 * Real.sqrt t) ^ 3 - 17 * (-Real.sqrt 17 * Real.sqrt t)
          = (-Real.sqrt 17 * Real.sqrt t) * ((Real.sqrt 17) ^ 2 * (Real.sqrt t) ^ 2 - 17) := by ring
        _ = (-Real.sqrt 17 * Real.sqrt t) * (17 * t - 17) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt ht0.le]
        _ = (17 * Real.sqrt 17) * (Real.sqrt t * (1 - t)) := by ring
    have hsq_rad : Real.sqrt ((-Real.sqrt 17 * Real.sqrt t) ^ 3 - 17 * (-Real.sqrt 17 * Real.sqrt t)) =
        Real.sqrt 17 * (17 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.sqrt t) * Real.sqrt (1 - t) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 17),
        Real.sqrt_mul hst_pos.le, hsqrt_sqrt_17]
      ring
    have ht_rpow : 1 / (Real.sqrt t * Real.sqrt (Real.sqrt t)) = t ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, one_div, ← Real.rpow_neg ht0.le]
      norm_num
    have h1t_rpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1t.le]
    rw [habs, hsq_rad, ← ht_rpow, ← h1t_rpow]
    field_simp [hs17_pos.ne', hr17_pos.ne', hst_pos.ne',
      (Real.sqrt_pos.mpr hst_pos).ne', (Real.sqrt_pos.mpr h1t).ne']
  -- Step 3: Identity component `Ioi √17` via `φ₂(t) = √17 / √t` on `t ∈ Ioo 0 1`
  let φ₂ : ℝ → ℝ := fun t => Real.sqrt 17 * (Real.sqrt t)⁻¹
  let φ₂' : ℝ → ℝ := fun t => Real.sqrt 17 * (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2)
  have hφ₂_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ₂ (φ₂' t) (Ioo 0 1) t := by
    intro t ht
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    exact (((Real.hasDerivAt_sqrt ht.1.ne').inv hst_ne).const_mul (Real.sqrt 17)).hasDerivWithinAt
  have hφ₂_inj : InjOn φ₂ (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    dsimp [φ₂] at hab
    have hinv : (Real.sqrt a)⁻¹ = (Real.sqrt b)⁻¹ := mul_left_cancel₀ hs17_pos.ne' hab
    have hs : Real.sqrt a = Real.sqrt b := inv_inj.mp hinv
    rw [← Real.sq_sqrt ha.1.le, ← Real.sq_sqrt hb.1.le, hs]
  have hφ₂_img : φ₂ '' Ioo (0 : ℝ) 1 = Ioi (Real.sqrt 17) := by
    ext x
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hst_lt1 : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      dsimp [φ₂]
      rw [← div_eq_mul_inv, lt_div_iff₀ hst_pos]
      nlinarith
    · intro hx
      have hx_pos : 0 < x := lt_trans hs17_pos hx
      refine ⟨(Real.sqrt 17 / x) ^ 2, ?_, ?_⟩
      · have hq_pos : 0 < Real.sqrt 17 / x := div_pos hs17_pos hx_pos
        have hq_lt1 : Real.sqrt 17 / x < 1 := (div_lt_one hx_pos).mpr hx
        exact ⟨pow_pos hq_pos 2, by nlinarith⟩
      · dsimp [φ₂]
        rw [Real.sqrt_sq (div_pos hs17_pos hx_pos).le]
        field_simp [hs17_pos.ne', hx_pos.ne']
  have hint₂ : (∫ x in Ioi (Real.sqrt 17), 1 / Real.sqrt (x ^ 3 - 17 * x)) =
      (1 / (2 * (17 : ℝ) ^ (1 / 4 : ℝ))) * J_beta := by
    rw [← hφ₂_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ₂_deriv hφ₂_inj]
    dsimp [J_beta]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    dsimp [φ₂, φ₂']
    have habs : |Real.sqrt 17 * (-(1 / (2 * Real.sqrt t)) / Real.sqrt t ^ 2)| =
        Real.sqrt 17 / (2 * t * Real.sqrt t) := by
      rw [hst_sq]
      have hneg : Real.sqrt 17 * (-(1 / (2 * Real.sqrt t)) / t) =
          -(Real.sqrt 17 / (2 * t * Real.sqrt t)) := by
        field_simp [ht0.ne', hst_pos.ne']
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
    have hrad : (Real.sqrt 17 * (Real.sqrt t)⁻¹) ^ 3 - 17 * (Real.sqrt 17 * (Real.sqrt t)⁻¹) =
        ((17 * Real.sqrt 17) * (1 - t)) / (t * Real.sqrt t) := by
      have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 17 * (Real.sqrt t)⁻¹) ^ 3 - 17 * (Real.sqrt 17 * (Real.sqrt t)⁻¹)
          = Real.sqrt 17 * (Real.sqrt t)⁻¹ *
              (Real.sqrt 17 ^ 2 * ((Real.sqrt t) ^ 2)⁻¹ - 17) := by ring
        _ = Real.sqrt 17 * (Real.sqrt t)⁻¹ * (17 * t⁻¹ - 17) := by rw [hs17_sq, hst_sq]
        _ = ((17 * Real.sqrt 17) * (1 - t)) / (t * Real.sqrt t) := by
            field_simp [ht0.ne', hst_pos.ne']
    have hsq_rad :
        Real.sqrt ((Real.sqrt 17 * (Real.sqrt t)⁻¹) ^ 3 - 17 * (Real.sqrt 17 * (Real.sqrt t)⁻¹)) =
        (Real.sqrt 17 * (17 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 - t)) /
          (Real.sqrt t * Real.sqrt (Real.sqrt t)) := by
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_mul ht0.le, hsqrt_sqrt_17]
    have ht_rpow : 1 / (Real.sqrt t * Real.sqrt (Real.sqrt t)) = t ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, one_div, ← Real.rpow_neg ht0.le]
      norm_num
    have h1t_rpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1t.le]
    rw [habs, hsq_rad, ← ht_rpow, ← h1t_rpow]
    have hsst_pos : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hst_pos
    have hs1t_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
    have hst_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [hs17_pos.ne', hr17_pos.ne', ht0.ne', hst_pos.ne', hsst_pos.ne', hs1t_pos.ne']
    rw [Real.sq_sqrt hst_pos.le, hst_mul]
  unfold realPeriodIntegralE17
  rw [hint₁, hint₂, hJ_beta]
  field_simp [hr17_pos.ne']
  ring

/-!
## 3. Unfolded Mellin–Dirichlet `L`-Series Bridge on `Re(s) > 2`
-/

/-- Single-mode complex Mellin–Gamma identity:
for `c > 0` and `0 < s.re`, `∫_{u > 0} e^{-c u} u^{s - 1} du = c^{-s} Γ(s)`. -/
private lemma complex_mellin_exp_neg_mul {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    (∫ u in Ioi (0 : ℝ), (Real.exp (-c * u) : ℂ) * (u : ℂ) ^ (s - 1)) =
      ((c⁻¹ : ℝ) : ℂ) ^ s * Complex.Gamma s := by
  let g : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ) * (((c⁻¹ * x : ℝ) : ℂ) ^ (s - 1))
  have hrew_lhs :
      (∫ u in Ioi (0 : ℝ), (Real.exp (-c * u) : ℂ) * (u : ℂ) ^ (s - 1)) =
        ∫ u in Ioi (0 : ℝ), g (c * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp [g]
    have hcu : c⁻¹ * (c * u) = u := inv_mul_cancel_left₀ hc.ne' u
    have hneg : -(c * u) = -c * u := by ring
    rw [hcu, hneg]
  rw [hrew_lhs, MeasureTheory.integral_comp_mul_left_Ioi g 0 hc, mul_zero]
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hpull :
      (∫ x in Ioi (0 : ℝ), g x) =
        ((c⁻¹ : ℝ) : ℂ) ^ (s - 1) *
          ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp [g]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hcinv_pos.le (mem_Ioi.mp hx).le]
    ring
  rw [hpull, Complex.real_smul, ← mul_assoc]
  have hcinv_ne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcinv_pos.ne'
  have hpow : ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) ^ (s - 1) = ((c⁻¹ : ℝ) : ℂ) ^ s := by
    calc ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) ^ (s - 1)
        = ((c⁻¹ : ℝ) : ℂ) ^ (1 : ℂ) * ((c⁻¹ : ℝ) : ℂ) ^ (s - 1) := by
          rw [Complex.cpow_one]
      _ = ((c⁻¹ : ℝ) : ℂ) ^ s := by
          rw [← Complex.cpow_add _ _ hcinv_ne]
          congr 1; ring
  rw [hpow, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]

/-- Closed-form derivative-geometric series `∑_{n ≥ 0} (n + 1) r^{n + 1} = r / (1 - r)²` for `0 ≤ r < 1`. -/
private lemma hasSum_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
    (by rwa [Real.norm_of_nonneg hr0] : ‖r‖ < 1)
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have hcomb := (hd.mul_left r).add (hg.mul_left r)
  have hval : r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ = r / (1 - r) ^ 2 := by
    have h1r : 1 - r ≠ 0 := by linarith
    field_simp [h1r]; ring
  rw [hval] at hcomb
  have hfun : (fun n : ℕ => r * ((n : ℝ) * r ^ n) + r * r ^ n) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by
    ext n; rw [pow_succ']; push_cast; ring
  rwa [hfun] at hcomb

/-- Integrability of the geometric-derivative Mellin majorant
`u ↦ 2 · (e^{-u/A} / (1 - e^{-u/A})²) · u^{σ - 1}` across all of `(0, ∞)` when `2 < σ`. -/
private lemma integrableOn_theta_mellin_majorant {A σ : ℝ} (hA : 0 < A) (hσ : 2 < σ) :
    IntegrableOn
      (fun u : ℝ =>
        2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1))
      (Ioi (0 : ℝ)) := by
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · -- Near `0`: on `(0, 1]`, `e^{u/A} ≥ 1 + u/A ⟹ e^{-u/A} / (1 - e^{-u/A})² ≤ (A² + A u) / u² ≤ (A² + A) u⁻²`
    have hdom_near : IntegrableOn (fun u : ℝ => (2 * (A ^ 2 + A)) * u ^ (σ - 3)) (Ioc (0 : ℝ) 1) := by
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (σ - 3)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 3)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hint.const_mul (2 * (A ^ 2 + A)))
    have hmeas_near : AEStronglyMeasurable
        (fun u : ℝ => 2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1))
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (ContinuousOn.pow (by fun_prop) 2) ?_)) ?_
      · intro u hu
        apply pow_ne_zero 2
        have : Real.exp (-u / A) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hu.1) hA)
        linarith
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl hu.1.ne'
    refine hdom_near.mono' hmeas_near ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    let r : ℝ := Real.exp (-u / A)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hu0) hA)
    have hnn : 0 ≤ 2 * (r / (1 - r) ^ 2) * u ^ (σ - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hr_pos.le (sq_nonneg _)))
        (Real.rpow_nonneg hu0.le _)
    rw [Real.norm_of_nonneg hnn]
    -- `r * exp(u/A) = 1` and `1 + u/A ≤ exp(u/A)`, so `r ≤ A / (A + u)` and `r / (1 - r)² ≤ A (A + u) / u²`!
    have hexp_ge : 1 + u / A ≤ Real.exp (u / A) := by
      linarith [Real.add_one_le_exp (u / A)]
    have hprod1 : r * Real.exp (u / A) = 1 := by
      dsimp [r]; rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have hr_le : r ≤ A / (A + u) := by
      have h1 : 1 + u / A = (A + u) / A := by field_simp [hA.ne']
      rw [h1] at hexp_ge
      have hm := mul_le_mul_of_nonneg_left hexp_ge hr_pos.le
      rw [hprod1] at hm
      rw [le_div_iff₀ (by positivity)]
      have hm2 := mul_le_mul_of_nonneg_right hm hA.le
      have hsimp : r * ((A + u) / A) * A = r * (A + u) := by field_simp [hA.ne']
      linarith
    have h1mr_ge : u / (A + u) ≤ 1 - r := by
      have : 1 - A / (A + u) = u / (A + u) := by field_simp [(by positivity : A + u ≠ 0)]; ring
      linarith
    have hquot_le : r / (1 - r) ^ 2 ≤ (A ^ 2 + A) / u ^ 2 := by
      have hsq : (u / (A + u)) ^ 2 ≤ (1 - r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1mr_ge 2
      have hdiv1 : r / (1 - r) ^ 2 ≤ (A / (A + u)) / (u / (A + u)) ^ 2 :=
        div_le_div₀ (by positivity) hr_le (by positivity) hsq
      have halg : (A / (A + u)) / (u / (A + u)) ^ 2 = (A ^ 2 + A * u) / u ^ 2 := by
        field_simp [(by positivity : A + u ≠ 0), hu0.ne']
      rw [halg] at hdiv1
      exact le_trans hdiv1 (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg u))
    have hrpow_eq : u ^ (σ - 1) / u ^ 2 = u ^ (σ - 3) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu0]
      congr 1; push_cast; ring
    calc 2 * (r / (1 - r) ^ 2) * u ^ (σ - 1)
        ≤ 2 * ((A ^ 2 + A) / u ^ 2) * u ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot_le (by norm_num))
            (Real.rpow_nonneg hu0.le _)
      _ = (2 * (A ^ 2 + A)) * (u ^ (σ - 1) / u ^ 2) := by ring
      _ = (2 * (A ^ 2 + A)) * u ^ (σ - 3) := by rw [hrpow_eq]
  · -- Far `(1, ∞)`: `1 - e^{-u/A} ≥ 1 - e^{-1/A} > 0`, dominated by `C · u^{σ - 1} e^{-u/A}`!
    let c₀ : ℝ := 1 - Real.exp (-1 / A)
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      have : Real.exp (-1 / A) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hA)
      linarith
    have hgamma_int : IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Real.exp (-(1 / A) * u)) (Ioi (0 : ℝ)) := by
      -- Integrable because its integral on `Ioi 0` is positive (`A^σ Γ(σ) > 0`) and integrand is nonneg
      by_contra hnot
      have hzero : (∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / A) * u)) = 0 :=
        integral_undef hnot
      have hval : (∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / A) * u)) =
          (1 / A) ^ (-(σ - 1 + 1) / (1 : ℝ)) * (1 / (1 : ℝ)) *
            Real.Gamma ((σ - 1 + 1) / (1 : ℝ)) := by
        calc (∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / A) * u))
            = ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / A) * u ^ (1 : ℝ)) :=
              setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Real.rpow_one]
          _ = _ := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith) (one_div_pos.mpr hA)
      rw [hzero] at hval
      have hpos : 0 < (1 / A) ^ (-(σ - 1 + 1) / (1 : ℝ)) * (1 / (1 : ℝ)) *
          Real.Gamma ((σ - 1 + 1) / (1 : ℝ)) := by
        refine mul_pos (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hA) _) (by norm_num)) ?_
        exact Real.Gamma_pos_of_pos (by linarith)
      linarith
    have hdom_far : IntegrableOn
        (fun u : ℝ => (2 / c₀ ^ 2) * (u ^ (σ - 1) * Real.exp (-(1 / A) * u))) (Ioi (1 : ℝ)) :=
      (hgamma_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (2 / c₀ ^ 2)
    have hmeas_far : AEStronglyMeasurable
        (fun u : ℝ => 2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1))
        (volume.restrict (Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (ContinuousOn.pow (by fun_prop) 2) ?_)) ?_
      · intro u hu
        apply pow_ne_zero 2
        have hu1 : (1 : ℝ) < u := hu
        have : Real.exp (-u / A) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hA)
        linarith
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu =>
          Or.inl (lt_trans zero_lt_one hu).ne'
    refine hdom_far.mono' hmeas_far ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hc₀_le : c₀ ≤ 1 - Real.exp (-u / A) := by
      dsimp [c₀]
      have : Real.exp (-u / A) ≤ Real.exp (-1 / A) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hA.le)
      linarith
    have hnn : 0 ≤ 2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos _).le (sq_nonneg _)))
        (Real.rpow_nonneg hu0.le _)
    rw [Real.norm_of_nonneg hnn]
    have hdiv : Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2 ≤
        Real.exp (-u / A) / c₀ ^ 2 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hc₀_pos 2)
        (pow_le_pow_left₀ hc₀_pos.le hc₀_le 2)
    have hexp_eq : Real.exp (-(1 / A) * u) = Real.exp (-u / A) := by congr 1; ring
    rw [hexp_eq]
    calc 2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1)
        ≤ 2 * (Real.exp (-u / A) / c₀ ^ 2) * u ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num))
            (Real.rpow_nonneg hu0.le _)
      _ = (2 / c₀ ^ 2) * (u ^ (σ - 1) * Real.exp (-u / A)) := by ring

/-- **Semantic Bridge 3**: `completedLambda17` satisfies `IsCompletedHasseWeilLE17 heckeCoeff17`:
it is entire on `ℂ` and equals `((√9248 / (2 π)) : ℂ)^s · Γ(s) · ∑'_{n ≥ 1} a_n(E₁₇) / n^s`
on the absolute-convergence half-plane `2 < s.re`. -/
theorem isCompletedHasseWeilLE17_completedLambda17 :
    IsCompletedHasseWeilLE17 heckeCoeff17 completedLambda17 := by
  refine ⟨unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17.2.2.1.2.1, fun s hs => ?_⟩
  let A : ℝ := heckeScale17
  have hA_pos : 0 < A := by dsimp [A]; linarith [heckeScale17_and_5_bounds.1]
  let σ : ℝ := s.re
  have hσ2 : 2 < σ := hs
  let bound : ℕ → ℝ → ℝ := fun n u =>
    2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1)
  have hbound_hasSum : ∀ u ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ => bound n u)
        (2 * (Real.exp (-u / A) / (1 - Real.exp (-u / A)) ^ 2) * u ^ (σ - 1)) := by
    intro u hu
    let r : ℝ := Real.exp (-u / A)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hu) hA_pos)
    have hpow_r : ∀ n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) = r ^ (n + 1) := fun n => by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hs1 := ((hasSum_succ_mul_pow hr0 hr1).mul_left 2).mul_right (u ^ (σ - 1))
    have hfun : (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) * u ^ (σ - 1)) =
        (fun n : ℕ => bound n u) := by
      ext n; dsimp [bound]; rw [hpow_r n]; ring
    rwa [hfun] at hs1
  have hbound_int0 : IntegrableOn (fun u : ℝ => ∑' n : ℕ, bound n u) (Ioi (0 : ℝ)) := by
    refine (integrableOn_theta_mellin_majorant hA_pos hσ2).congr_fun (fun u hu => ?_) measurableSet_Ioi
    exact (hbound_hasSum u hu).tsum_eq.symm
  -- Norm bound helper for `(t : ℂ) ^ z` when `t > 0`
  have hnorm_cpow : ∀ {t : ℝ}, 0 < t → ∀ z : ℂ, ‖(t : ℂ) ^ z‖ = t ^ z.re := by
    intro t ht z
    exact Complex.norm_cpow_eq_rpow_re_of_pos ht z
  -- Step 1: Swap `∑' n` and `∫_{t > 1}` in `completedLambda17 s`
  let F₁ : ℕ → ℝ → ℂ := fun n t =>
    (heckeCoeff17 (n + 1) : ℂ) *
      ((Real.exp (-((n + 1 : ℕ) : ℝ) * t / A) : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)))
  have hF₁_meas : ∀ n : ℕ, AEStronglyMeasurable (F₁ n) (volume.restrict (Ioi (1 : ℝ))) := fun n => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.add ?_ ?_))
    · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun t ht => Or.inl (by simp; linarith [mem_Ioi.mp ht])
    · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun t ht => Or.inl (by simp; linarith [mem_Ioi.mp ht])
  have hF₁_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), ‖F₁ n t‖ ≤ bound n t := fun n => by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    dsimp [F₁, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have ha_le : ‖(heckeCoeff17 (n + 1) : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
    have hp_le : ‖(t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)‖ ≤ 2 * t ^ (σ - 1) := by
      have h1 : ‖(t : ℂ) ^ (s - 1)‖ = t ^ (σ - 1) := by
        rw [hnorm_cpow ht0 (s - 1)]; simp [σ]
      have h2 : ‖(t : ℂ) ^ (1 - s)‖ = t ^ (1 - σ) := by
        rw [hnorm_cpow ht0 (1 - s)]; simp [σ]
      have hmono : t ^ (1 - σ) ≤ t ^ (σ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      calc ‖(t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)‖
          ≤ ‖(t : ℂ) ^ (s - 1)‖ + ‖(t : ℂ) ^ (1 - s)‖ := norm_add_le _ _
        _ = t ^ (σ - 1) + t ^ (1 - σ) := by rw [h1, h2]
        _ ≤ 2 * t ^ (σ - 1) := by linarith
    calc ‖(heckeCoeff17 (n + 1) : ℂ)‖ *
            (Real.exp (-((n + 1 : ℕ) : ℝ) * t / A) * ‖(t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)‖)
        ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * t / A) * (2 * t ^ (σ - 1))) :=
          mul_le_mul ha_le
            (mul_le_mul_of_nonneg_left hp_le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = 2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t / A) * t ^ (σ - 1) := by ring
  have htheta_sum : ∀ u > (0 : ℝ),
      HasSum (fun n : ℕ =>
        (heckeCoeff17 (n + 1) : ℂ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ))
        (theta17 u : ℂ) := by
    intro u hu
    have hsum_r : Summable (fun n : ℕ =>
        (heckeCoeff17 (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A))
        (by
          have hs0 := hbound_hasSum u hu
          have hu_ne : 2 * u ^ (σ - 1) ≠ 0 := by positivity
          have hs2 := hs0.mul_left (2 * u ^ (σ - 1))⁻¹
          have hfun2 : (fun n : ℕ => (2 * u ^ (σ - 1))⁻¹ * bound n u) =
              (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A)) := by
            ext n; dsimp [bound]; field_simp [hu_ne]
          rw [hfun2] at hs2
          exact hs2.summable
          ) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
    have hc := Complex.ofRealCLM.hasSum hsum_r.hasSum
    have hfc : (fun n : ℕ =>
          Complex.ofRealCLM ((heckeCoeff17 (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A))) =
        (fun n : ℕ =>
          (heckeCoeff17 (n + 1) : ℂ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ)) := by
      ext n; simp
    rw [hfc] at hc
    simpa [theta17, A] using hc
  have hswap₁ : completedLambda17 s =
      ∫ t in Ioi (1 : ℝ), (theta17 t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)) := by
    have hhs := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Ioi (1 : ℝ))) bound hF₁_meas hF₁_bound
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht1 : (1 : ℝ) < t := ht
        exact (hbound_hasSum t (mem_Ioi.mpr (lt_trans zero_lt_one ht1))).summable)
      (hbound_int0.mono_set (Ioi_subset_Ioi zero_le_one))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have hts := (htheta_sum t (lt_trans zero_lt_one ht)).mul_right
          ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))
        have hf1 : (fun n : ℕ =>
              (heckeCoeff17 (n + 1) : ℂ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * t / A) : ℂ) *
                ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) =
            (fun n : ℕ => F₁ n t) := by
          ext n; dsimp [F₁]; ring
        rwa [hf1] at hts)
    unfold completedLambda17 foldedMode17
    have htsum_eq := hhs.tsum_eq
    rw [← htsum_eq]
    congr 1; ext n
    dsimp [F₁, A]
    rw [integral_const_mul]
  -- Step 2: Unfold `(1, ∞)` to `(0, ∞)` using `theta17 (1 / u) = u² theta17 u`!
  let F₂ : ℕ → ℝ → ℂ := fun n u =>
    (heckeCoeff17 (n + 1) : ℂ) *
      ((Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ) * (u : ℂ) ^ (s - 1))
  have hF₂_meas : ∀ n : ℕ, AEStronglyMeasurable (F₂ n) (volume.restrict (Ioi (0 : ℝ))) := fun n => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop) ?_)
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun u hu => Or.inl (by simp; linarith [mem_Ioi.mp hu])
  have hF₂_bound : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖F₂ n u‖ ≤ bound n u := fun n => by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    dsimp [F₂, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hnorm_cpow hu0 (s - 1)]
    have hre : (s - 1).re = σ - 1 := by simp [σ]
    rw [hre]
    have ha_le : ‖(heckeCoeff17 (n + 1) : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
    calc ‖(heckeCoeff17 (n + 1) : ℂ)‖ * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1))
        ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1)) :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) := by
          nlinarith [show 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) by
            positivity]
  have hhs₂ := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) bound hF₂_meas hF₂_bound
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact (hbound_hasSum u hu).summable)
    hbound_int0
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hts := (htheta_sum u hu).mul_right ((u : ℂ) ^ (s - 1))
      have hf2 : (fun n : ℕ =>
            (heckeCoeff17 (n + 1) : ℂ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ) *
              (u : ℂ) ^ (s - 1)) =
          (fun n : ℕ => F₂ n u) := by
        ext n; dsimp [F₂]; ring
      rwa [hf2] at hts)
  -- Check `IntegrableOn (fun u => (theta17 u : ℂ) * u^(s - 1)) (Ioi 0)` from `hbound_int0`
  have hF₂_hasSum : ∀ u ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ => F₂ n u) ((theta17 u : ℂ) * (u : ℂ) ^ (s - 1)) := by
    intro u hu
    have hts := (htheta_sum u hu).mul_right ((u : ℂ) ^ (s - 1))
    have hf2 : (fun n : ℕ =>
          (heckeCoeff17 (n + 1) : ℂ) * (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ) *
            (u : ℂ) ^ (s - 1)) =
        (fun n : ℕ => F₂ n u) := by
      ext n; dsimp [F₂]; ring
    rwa [hf2] at hts
  have htheta_int0 : IntegrableOn (fun u : ℝ => (theta17 u : ℂ) * (u : ℂ) ^ (s - 1)) (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => (theta17 u : ℂ) * (u : ℂ) ^ (s - 1))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hseq : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
          Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, F₂ n u) atTop
            (𝓝 ((theta17 u : ℂ) * (u : ℂ) ^ (s - 1))) := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        exact (hF₂_hasSum u hu).tendsto_sum_nat
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ => hF₂_meas n) hseq
    refine Integrable.mono' hbound_int0 hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [← (hF₂_hasSum u hu).tsum_eq]
    have hsum_norm : Summable (fun n : ℕ => ‖F₂ n u‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by
          have hu0 : 0 < u := hu
          dsimp [F₂, bound]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            hnorm_cpow hu0 (s - 1), show (s - 1).re = σ - 1 by simp [σ]]
          have ha_le : ‖(heckeCoeff17 (n + 1) : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
            rw [Complex.norm_intCast]
            exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
          nlinarith [mul_le_mul_of_nonneg_right ha_le
            (show 0 ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) by positivity),
            show 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) by
              positivity])
        (hbound_hasSum u hu).summable
    refine le_trans (norm_tsum_le_tsum_norm hsum_norm)
      (Summable.tsum_le_tsum (fun n => ?_) hsum_norm (hbound_hasSum u hu).summable)
    have hu0 : 0 < u := hu
    dsimp [F₂, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hnorm_cpow hu0 (s - 1), show (s - 1).re = σ - 1 by simp [σ]]
    have ha_le : ‖(heckeCoeff17 (n + 1) : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast (heckeCoeff17_and_5_support_and_norm_le.2 (n + 1)).1
    nlinarith [mul_le_mul_of_nonneg_right ha_le
      (show 0 ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) by positivity),
      show 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) * u ^ (σ - 1) by
        positivity]
  -- Inversion `t = u⁻¹` maps `Ioo 0 1` onto `Ioi 1` and transforms `theta17 t * t^(1 - s)` into `theta17 u * u^(s - 1)`!
  have hinv_img : (fun u : ℝ => u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact one_lt_inv_iff₀.mpr ⟨hu0, hu1⟩
    · intro ht1
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      exact ⟨t⁻¹, ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht1⟩, inv_inv t⟩
  have hinv_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Ioo 0 1) u := fun u hu =>
    (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  have hinv_inj : InjOn (fun u : ℝ => u⁻¹) (Ioo (0 : ℝ) 1) := fun _ _ _ _ h => inv_inj.mp h
  have hinv_eq :
      (∫ t in Ioi (1 : ℝ), (theta17 t : ℂ) * (t : ℂ) ^ (1 - s)) =
        ∫ u in Ioc (0 : ℝ) 1, (theta17 u : ℂ) * (u : ℂ) ^ (s - 1) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hinv_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hinv_deriv hinv_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    dsimp
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2))]
    have hfunc := unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17.2.2.1.1 u hu0
    rw [one_div] at hfunc
    rw [hfunc]
    have hpow_inv : ((u⁻¹ : ℝ) : ℂ) ^ (1 - s) = (u : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        if_neg (by rw [Complex.arg_ofReal_of_nonneg hu0.le]; linarith [Real.pi_pos]),
        ← Complex.cpow_neg]
      congr 1; ring
    rw [hpow_inv]
    push_cast
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    field_simp [hu_c]
  have htheta_int_far1 : IntegrableOn (fun t : ℝ => (theta17 t : ℂ) * (t : ℂ) ^ (s - 1)) (Ioi (1 : ℝ)) :=
    htheta_int0.mono_set (Ioi_subset_Ioi zero_le_one)
  have htheta_int_far2 : IntegrableOn (fun t : ℝ => (theta17 t : ℂ) * (t : ℂ) ^ (1 - s)) (Ioi (1 : ℝ)) := by
    refine Integrable.mono htheta_int_far1 ?_ ?_
    · have hmeas_rew :
          EqOn (fun t : ℝ => ((theta17 t : ℂ) * (t : ℂ) ^ (s - 1)) * (t : ℂ) ^ (2 - 2 * s))
            (fun t : ℝ => (theta17 t : ℂ) * (t : ℂ) ^ (1 - s)) (Ioi (1 : ℝ)) := by
        intro t ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
        dsimp
        rw [mul_assoc, ← Complex.cpow_add _ _ ht_ne]
        congr 2; ring
      refine (AEStronglyMeasurable.mul htheta_int_far1.aestronglyMeasurable ?_).congr
        (eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, self_mem_ae_restrict measurableSet_Ioi, hmeas_rew⟩)
      refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [norm_mul, norm_mul, hnorm_cpow ht0 (1 - s), hnorm_cpow ht0 (s - 1)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1.le (by simp; linarith [hs])) (norm_nonneg _)
  have hunfold :
      completedLambda17 s = ∫ u in Ioi (0 : ℝ), (theta17 u : ℂ) * (u : ℂ) ^ (s - 1) := by
    have hsplit_add :
        (∫ t in Ioi (1 : ℝ), (theta17 t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) =
          (∫ t in Ioi (1 : ℝ), (theta17 t : ℂ) * (t : ℂ) ^ (s - 1)) +
            (∫ t in Ioi (1 : ℝ), (theta17 t : ℂ) * (t : ℂ) ^ (1 - s)) := by
      rw [← integral_add htheta_int_far1 htheta_int_far2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_add _ _ _
    rw [hswap₁, hsplit_add, hinv_eq, add_comm,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (htheta_int0.mono_set Ioc_subset_Ioi_self) htheta_int_far1,
      Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [hunfold, ← hhs₂.tsum_eq]
  have hterm : ∀ n : ℕ,
      (∫ u in Ioi (0 : ℝ), F₂ n u) =
        (((A : ℂ) ^ s * Complex.Gamma s) *
          ((heckeCoeff17 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)) := by
    intro n
    dsimp [F₂]
    rw [integral_const_mul]
    let c : ℝ := ((n + 1 : ℕ) : ℝ) / A
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hrew_c :
        (∫ u in Ioi (0 : ℝ),
          (Real.exp (-((n + 1 : ℕ) : ℝ) * u / A) : ℂ) * (u : ℂ) ^ (s - 1)) =
        ∫ u in Ioi (0 : ℝ), (Real.exp (-c * u) : ℂ) * (u : ℂ) ^ (s - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      dsimp [c]; congr 2; congr 1; ring
    rw [hrew_c, complex_mellin_exp_neg_mul hc_pos (by linarith : 0 < s.re)]
    have hcinv : c⁻¹ = A / ((n + 1 : ℕ) : ℝ) := by dsimp [c]; rw [inv_div]
    have hdiv_pow : ((A / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s =
        (A : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s := by
      have hm := Complex.mul_cpow_ofReal_nonneg
        (div_nonneg hA_pos.le (Nat.cast_nonneg (n + 1))) (Nat.cast_nonneg (n + 1)) s
      have hmul_cancel : (A / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) = A :=
        div_mul_cancel₀ A (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      rw [← Complex.ofReal_mul, hmul_cancel, Complex.ofReal_natCast] at hm
      have hden_ne : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
        intro h0
        have := congr_arg Norm.norm h0
        rw [norm_zero, ← Complex.ofReal_natCast,
          hnorm_cpow (Nat.cast_pos.mpr (Nat.succ_pos n)) s] at this
        linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) s.re]
      exact (eq_div_iff hden_ne).mpr hm.symm
    rw [hcinv, hdiv_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  rfl

end

/-!
## 4. All-Primes Deuring Frobenius Trace, Coprime Multiplicativity, & Hasse–Weil Euler Recurrences
-/

noncomputable section

open F1.ThetaLinkModel
open scoped Polynomial

/-!
## Part A: Norm-Shell Inclusion–Exclusion, Prime-Power Euler Recurrences, & Coprime Multiplicativity
-/

private def psi17 (γ : GaussianInt) : GaussianInt :=
  chi17Gauss γ * γ

private def psi17Pair (p : ℤ × ℤ) : GaussianInt :=
  psi17 ⟨p.1, p.2⟩

private lemma psi17_mul (a b : GaussianInt) : psi17 (a * b) = psi17 a * psi17 b := by
  dsimp [psi17]
  rw [chi17Gauss_multiplicative_and_plaquette_laws.1 a b]
  ring

private lemma psi17_mul_i (γ : GaussianInt) : psi17 (⟨0, 1⟩ * γ) = psi17 γ :=
  (chi17Gauss_multiplicative_and_plaquette_laws.2.1 γ).2

private lemma psi17_neg (γ : GaussianInt) : psi17 (-γ) = psi17 γ := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) * (⟨0, 1⟩ * γ) = -γ := by
    ext <;> simp
  rw [← hi2, psi17_mul_i, psi17_mul_i]

private lemma psi17_mul_neg_i (γ : GaussianInt) : psi17 (⟨0, -1⟩ * γ) = psi17 γ := by
  have h : (⟨0, -1⟩ : GaussianInt) * γ = -(⟨0, 1⟩ * γ) := by ext <;> simp
  rw [h, psi17_neg, psi17_mul_i]

private lemma psi17_star (γ : GaussianInt) : psi17 (star γ) = star (psi17 γ) := by
  dsimp [psi17]
  rw [chi17Gauss_multiplicative_and_plaquette_laws.2.2.1 γ, star_mul]
  ring

private lemma zsqrtd_re_sum {α : Type*} (s : Finset α) (f : α → GaussianInt) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum (AddMonoidHom.mk' Zsqrtd.re fun _ _ => rfl) f s

private lemma zsqrtd_im_sum {α : Type*} (s : Finset α) (f : α → GaussianInt) :
    (∑ x ∈ s, f x).im = ∑ x ∈ s, (f x).im :=
  map_sum (AddMonoidHom.mk' Zsqrtd.im fun _ _ => rfl) f s

/-- Full norm-`n` lattice shell `{(x, y) ∈ ℤ² : x² + y² = n}`. -/
private def normShell (n : ℕ) : Finset (ℤ × ℤ) :=
  let S : ℤ := (Nat.sqrt n : ℤ)
  (Finset.Icc (-S) S ×ˢ Finset.Icc (-S) S).filter fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)

private lemma mem_normShell_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ normShell n ↔ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by
  dsimp [normShell]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hxy
  have hlt_nat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hlt_z : (n : ℤ) < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by
    have : ((Nat.sqrt n + 1 : ℕ) : ℤ) * ((Nat.sqrt n + 1 : ℕ) : ℤ) =
        ((Nat.sqrt n : ℤ) + 1) ^ 2 := by push_cast; ring
    rw [← this]; exact_mod_cast hlt_nat
  have hx2 : p.1 ^ 2 < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.2]
  have hy2 : p.2 ^ 2 < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.1]
  have hS0 : (0 : ℤ) ≤ (Nat.sqrt n : ℤ) := Nat.cast_nonneg _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith

private def shellSum17 (n : ℕ) : GaussianInt :=
  ∑ p ∈ normShell n, psi17Pair p

private lemma shellSum17_eq_four_heckeCoeff17 {n : ℕ} (hn : 1 ≤ n) :
    shellSum17 n = ⟨4 * heckeCoeff17 n, 0⟩ := by
  -- First show `(shellSum17 n).im = 0` via conjugation involution `(x, y) ↦ (x, -y)`
  have him0 : (shellSum17 n).im = 0 := by
    have hbij : (∑ p ∈ normShell n, psi17Pair p) =
        ∑ p ∈ normShell n, star (psi17Pair p) := by
      refine Finset.sum_bij (fun p _ => (p.1, -p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_normShell_iff] at hp ⊢
        dsimp; rw [neg_sq]; exact hp
      · intro a _ b _ h
        dsimp at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h1 (neg_inj.mp h2)
      · intro b hb
        refine ⟨(b.1, -b.2), ?_, by ext <;> simp⟩
        rw [mem_normShell_iff] at hb ⊢
        dsimp; rw [neg_sq]; exact hb
      · intro p _
        dsimp [psi17Pair]
        have hst : (⟨p.1, -p.2⟩ : GaussianInt) = star ⟨p.1, p.2⟩ := rfl
        rw [hst, psi17_star, star_star]
    have hc := congr_arg Zsqrtd.im hbij
    rw [zsqrtd_im_sum, zsqrtd_im_sum] at hc
    have hstar_im : (∑ p ∈ normShell n, (star (psi17Pair p)).im) =
        -(∑ p ∈ normShell n, (psi17Pair p).im) := by
      rw [← Finset.sum_neg_distrib]; rfl
    rw [hstar_im] at hc
    unfold shellSum17
    rw [zsqrtd_im_sum]
    omega
  -- Next partition `normShell n` into the `4` disjoint quadrants matching `heckeCoeff17 n`
  let qBase : Finset (ℕ × ℕ) :=
    (Finset.range (Nat.sqrt n) ×ˢ Finset.range (Nat.sqrt n + 1)).filter
      fun xy => (xy.1 + 1) ^ 2 + xy.2 ^ 2 = n
  let rot0 : ℕ × ℕ ↪ ℤ × ℤ :=
    ⟨fun xy => ((xy.1 : ℤ) + 1, (xy.2 : ℤ)), fun a b h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      dsimp at h1 h2; exact Prod.ext (by omega) (by omega)⟩
  let rot1 : ℕ × ℕ ↪ ℤ × ℤ :=
    ⟨fun xy => (-(xy.2 : ℤ), (xy.1 : ℤ) + 1), fun a b h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      dsimp at h1 h2; exact Prod.ext (by omega) (by omega)⟩
  let rot2 : ℕ × ℕ ↪ ℤ × ℤ :=
    ⟨fun xy => (-((xy.1 : ℤ) + 1), -(xy.2 : ℤ)), fun a b h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      dsimp at h1 h2; exact Prod.ext (by omega) (by omega)⟩
  let rot3 : ℕ × ℕ ↪ ℤ × ℤ :=
    ⟨fun xy => ((xy.2 : ℤ), -((xy.1 : ℤ) + 1)), fun a b h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      dsimp at h1 h2; exact Prod.ext (by omega) (by omega)⟩
  have hpart : normShell n =
      qBase.map rot0 ∪ qBase.map rot1 ∪ qBase.map rot2 ∪ qBase.map rot3 := by
    ext ⟨x, y⟩
    simp only [mem_normShell_iff, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, qBase]
    constructor
    · intro hxy
      have hne00 : ¬ (x = 0 ∧ y = 0) := by
        rintro ⟨rfl, rfl⟩; norm_num at hxy; omega
      have hbound_nat : ∀ {a b : ℕ}, 1 ≤ a → a ^ 2 + b ^ 2 = n →
          ((a - 1 < Nat.sqrt n ∧ b < Nat.sqrt n + 1) ∧ ((a - 1) + 1) ^ 2 + b ^ 2 = n) := by
        intro a b ha1 hab
        have ha2 : a * a ≤ n := by nlinarith
        have hb2 : b * b ≤ n := by nlinarith
        have has : a ≤ Nat.sqrt n := Nat.le_sqrt.mpr ha2
        have hbs : b ≤ Nat.sqrt n := Nat.le_sqrt.mpr hb2
        have hsub : a - 1 + 1 = a := by omega
        exact ⟨⟨by omega, by omega⟩, by rw [hsub]; exact hab⟩
      by_cases hx_pos : 0 < x
      · by_cases hy_nn : 0 ≤ y
        · left; left; left
          let a := x.toNat
          let b := y.toNat
          have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
          have hb : (b : ℤ) = y := Int.toNat_of_nonneg hy_nn
          have ha1 : 1 ≤ a := by omega
          have hab : a ^ 2 + b ^ 2 = n := by
            have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [ha, hb, hxy]
            exact_mod_cast this
          refine ⟨(a - 1, b), hbound_nat ha1 hab, ?_⟩
          dsimp [rot0]; apply Prod.ext <;> omega
        · right
          let a := (-y).toNat
          let b := x.toNat
          have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
          have hb : (b : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
          have ha1 : 1 ≤ a := by omega
          have hab : a ^ 2 + b ^ 2 = n := by
            have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [ha, hb]; linarith
            exact_mod_cast this
          refine ⟨(a - 1, b), hbound_nat ha1 hab, ?_⟩
          dsimp [rot3]; apply Prod.ext <;> omega
      · by_cases hy_pos : 0 < y
        · left; left; right
          let a := y.toNat
          let b := (-x).toNat
          have ha : (a : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
          have hb : (b : ℤ) = -x := Int.toNat_of_nonneg (by omega)
          have ha1 : 1 ≤ a := by omega
          have hab : a ^ 2 + b ^ 2 = n := by
            have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [ha, hb]; linarith
            exact_mod_cast this
          refine ⟨(a - 1, b), hbound_nat ha1 hab, ?_⟩
          dsimp [rot1]; apply Prod.ext <;> omega
        · by_cases hx0 : x = 0
          · right
            let a := (-y).toNat
            have hy_neg : y < 0 := by omega
            have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
            have ha1 : 1 ≤ a := by omega
            have hab : a ^ 2 + 0 ^ 2 = n := by
              have : ((a ^ 2 + 0 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
                push_cast; linarith [show (a : ℤ) ^ 2 = y ^ 2 by rw [ha]; ring, show x ^ 2 = 0 by rw [hx0]; ring]
              exact_mod_cast this
            refine ⟨(a - 1, 0), hbound_nat ha1 hab, ?_⟩
            dsimp [rot3]; apply Prod.ext <;> omega
          · left; right
            let a := (-x).toNat
            let b := (-y).toNat
            have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
            have hb : (b : ℤ) = -y := Int.toNat_of_nonneg (by omega)
            have ha1 : 1 ≤ a := by omega
            have hab : a ^ 2 + b ^ 2 = n := by
              have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [ha, hb]; linarith
              exact_mod_cast this
            refine ⟨(a - 1, b), hbound_nat ha1 hab, ?_⟩
            dsimp [rot2]; apply Prod.ext <;> omega
    · rintro (((⟨⟨u, v⟩, ⟨_, huv⟩, h⟩ | ⟨⟨u, v⟩, ⟨_, huv⟩, h⟩) | ⟨⟨u, v⟩, ⟨_, huv⟩, h⟩) |
        ⟨⟨u, v⟩, ⟨_, huv⟩, h⟩) <;>
      · have hx := congr_arg Prod.fst h
        have hy := congr_arg Prod.snd h
        dsimp [rot0, rot1, rot2, rot3] at hx hy huv
        rw [← hx, ← hy]
        have hz : (((u + 1) ^ 2 + v ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast huv
        push_cast at hz
        linarith
  have hd01 : Disjoint (qBase.map rot0) (qBase.map rot1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨a, _, rfl⟩
    rcases hp2 with ⟨b, _, hb⟩
    have h1 := congr_arg Prod.fst hb; dsimp [rot0, rot1] at h1; omega
  have hd01_2 : Disjoint (qBase.map rot0 ∪ qBase.map rot1) (qBase.map rot2) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_union, Finset.mem_map] at hp hq
    rcases hq with ⟨b, _, rfl⟩
    rcases hp with ⟨a, _, ha⟩ | ⟨a, _, ha⟩
    · have h1 := congr_arg Prod.fst ha; dsimp [rot0, rot2] at h1; omega
    · have h2 := congr_arg Prod.snd ha; dsimp [rot1, rot2] at h2; omega
  have hd012_3 : Disjoint (qBase.map rot0 ∪ qBase.map rot1 ∪ qBase.map rot2) (qBase.map rot3) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_union, Finset.mem_map] at hp hq
    rcases hq with ⟨b, _, rfl⟩
    rcases hp with (⟨a, _, ha⟩ | ⟨a, _, ha⟩) | ⟨a, _, ha⟩
    · have h2 := congr_arg Prod.snd ha; dsimp [rot0, rot3] at h2; omega
    · have h2 := congr_arg Prod.snd ha; dsimp [rot1, rot3] at h2; omega
    · have h1 := congr_arg Prod.fst ha; dsimp [rot2, rot3] at h1; omega
  have hq0_re : (∑ xy ∈ qBase, psi17Pair (rot0 xy)).re = heckeCoeff17 n := by
    rw [zsqrtd_re_sum]
    dsimp [qBase]
    rw [Finset.sum_filter, Finset.sum_product]
    unfold heckeCoeff17
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp [rot0, psi17Pair, psi17]
  have hrot_eq :
      (∑ xy ∈ qBase, psi17Pair (rot1 xy)) = ∑ xy ∈ qBase, psi17Pair (rot0 xy) ∧
      (∑ xy ∈ qBase, psi17Pair (rot2 xy)) = ∑ xy ∈ qBase, psi17Pair (rot0 xy) ∧
      (∑ xy ∈ qBase, psi17Pair (rot3 xy)) = ∑ xy ∈ qBase, psi17Pair (rot0 xy) := by
    refine ⟨Finset.sum_congr rfl fun xy _ => ?_, Finset.sum_congr rfl fun xy _ => ?_,
      Finset.sum_congr rfl fun xy _ => ?_⟩
    · dsimp [rot0, rot1, psi17Pair]
      have : (⟨-(xy.2 : ℤ), (xy.1 : ℤ) + 1⟩ : GaussianInt) =
          ⟨0, 1⟩ * ⟨(xy.1 : ℤ) + 1, (xy.2 : ℤ)⟩ := by ext <;> simp
      rw [this, psi17_mul_i]
    · dsimp [rot0, rot2, psi17Pair]
      have : (⟨-((xy.1 : ℤ) + 1), -(xy.2 : ℤ)⟩ : GaussianInt) =
          -⟨(xy.1 : ℤ) + 1, (xy.2 : ℤ)⟩ := by ext <;> simp
      rw [this, psi17_neg]
    · dsimp [rot0, rot3, psi17Pair]
      have : (⟨(xy.2 : ℤ), -((xy.1 : ℤ) + 1)⟩ : GaussianInt) =
          ⟨0, -1⟩ * ⟨(xy.1 : ℤ) + 1, (xy.2 : ℤ)⟩ := by ext <;> simp
      rw [this, psi17_mul_neg_i]
  have hre4 : (shellSum17 n).re = 4 * heckeCoeff17 n := by
    dsimp [shellSum17]
    rw [hpart, Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01,
      Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map,
      hrot_eq.1, hrot_eq.2.1, hrot_eq.2.2]
    simp only [Zsqrtd.re_add, hq0_re]
    ring
  ext
  · exact hre4
  · exact him0

private lemma qsym17Plus_mul_Minus_self :
    ∀ v : ZMod 17, v ≠ 0 → qsym17PlusInv v * qsym17MinusInv v = 1 := by decide

private lemma heckeCoeff17_mul_17 (m : ℕ) : heckeCoeff17 (17 * m) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [heckeCoeff17]
  · have h1 : 1 ≤ 17 * m := by omega
    have hsum0 : shellSum17 (17 * m) = 0 := by
      dsimp [shellSum17]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_normShell_iff] at hp
      dsimp [psi17Pair, psi17]
      have hmod17 : gaussMod17Plus ⟨p.1, p.2⟩ * gaussMod17Minus ⟨p.1, p.2⟩ = 0 := by
        dsimp [gaussMod17Plus, gaussMod17Minus]
        have h17_0 : (17 : ZMod 17) = 0 := by decide
        have h52_1 : (52 : ZMod 17) = 1 := by decide
        calc ((p.1 : ZMod 17) + 4 * (p.2 : ZMod 17)) * ((p.1 : ZMod 17) + 13 * (p.2 : ZMod 17))
            = ((p.1 : ZMod 17) ^ 2 + 52 * (p.2 : ZMod 17) ^ 2) +
                17 * ((p.1 : ZMod 17) * (p.2 : ZMod 17)) := by ring
          _ = ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ZMod 17) := by
                rw [h17_0, h52_1]; push_cast; ring
          _ = (((17 * m : ℕ) : ℤ) : ZMod 17) := by rw [hp]
          _ = 0 := by push_cast; rw [h17_0, zero_mul]
      rcases mul_eq_zero.mp hmod17 with hp0 | hm0'
      · unfold chi17Gauss; rw [hp0]; have : qsym17PlusInv 0 = 0 := by decide
        rw [this]; simp
      · unfold chi17Gauss; rw [hm0']; have : qsym17MinusInv 0 = 0 := by decide
        rw [this]; simp
    have h4 := shellSum17_eq_four_heckeCoeff17 h1
    rw [hsum0] at h4
    have hre := congr_arg Zsqrtd.re h4
    dsimp at hre; omega

private lemma heckeCoeff17_inert_prime_mul {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    (∀ N : ℕ, ¬ p ∣ N → heckeCoeff17 (p * N) = 0) ∧
    (∀ M : ℕ, heckeCoeff17 (p ^ 2 * M) = -(p : ℤ) * heckeCoeff17 M) := by
  have hp_dvd_both : ∀ {x y : ℤ}, ((p : ℤ) ∣ x ^ 2 + y ^ 2) → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
    intro x y hdvd
    have hz : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz
    have hy0 : (y : ZMod p) = 0 := by
      by_contra hne
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
        have hx2 : (x : ZMod p) ^ 2 = -(y : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hz
        symm
        calc ((x : ZMod p) * (y : ZMod p)⁻¹) * ((x : ZMod p) * (y : ZMod p)⁻¹)
            = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 := by ring
          _ = -(y : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹ := by rw [hx2, inv_pow]
          _ = -1 := by rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hne)]
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) (by omega)
    have hx0 : (x : ZMod p) = 0 := by
      rw [hy0, zero_pow (by decide), add_zero] at hz
      exact eq_zero_of_pow_eq_zero hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩
  refine ⟨fun N hnot => ?_, fun M => ?_⟩
  · by_cases hN0 : N = 0
    · subst hN0; exact (hnot (dvd_zero p)).elim
    · have h1 : 1 ≤ p * N := Nat.mul_pos hp.out.pos (Nat.pos_of_ne_zero hN0)
      have hemp : normShell (p * N) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [mem_normShell_iff] at hq
        rcases hp_dvd_both ⟨(N : ℤ), by rw [hq]; push_cast; ring⟩ with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        have hdiv_z : (p : ℤ) ^ 2 ∣ ((p * N : ℕ) : ℤ) :=
          ⟨u ^ 2 + v ^ 2, by rw [← hq, hu, hv]; ring⟩
        have hdiv_n : p ^ 2 ∣ p * N := by exact_mod_cast hdiv_z
        rcases hdiv_n with ⟨k, hk⟩
        have : N = p * k := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith [show p ^ 2 * k = p * (p * k) by ring])
        exact hnot ⟨k, this⟩
      have h4 := shellSum17_eq_four_heckeCoeff17 h1
      dsimp [shellSum17] at h4
      rw [hemp, Finset.sum_empty] at h4
      have hre := congr_arg Zsqrtd.re h4; dsimp at hre; omega
  · by_cases hM0 : M = 0
    · subst hM0; simp [heckeCoeff17]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hp2M1 : 1 ≤ p ^ 2 * M := Nat.mul_pos (pow_pos hp.out.pos 2) hM1
      have hpsi_p : psi17 ⟨(p : ℤ), 0⟩ = ⟨-(p : ℤ), 0⟩ := by
        have hp17 : p ≠ 17 := by omega
        have hp_mod17 : ((p : ℤ) : ZMod 17) ≠ 0 := by
          intro h0
          have hdvd : 17 ∣ p := by
            simpa using (ZMod.natCast_eq_zero_iff p 17).mp (by simpa using h0)
          exact hp17 ((Nat.dvd_prime hp.out).mp hdvd |>.resolve_left (by decide)).symm
        have hchi : chi17Gauss ⟨(p : ℤ), 0⟩ = ⟨-1, 0⟩ := by
          unfold chi17Gauss
          have hr4 : (((p : ℤ) : ZMod 4)) = 3 := by
            change (p : ZMod 4) = 3
            have hdiv : p = 4 * (p / 4) + 3 := by omega
            have h40 : (4 : ZMod 4) = 0 := by decide
            conv_lhs => rw [hdiv]
            push_cast; rw [h40, zero_mul, zero_add]
          have heps : eps2p2iInvMod4 (3, 0) = ⟨-1, 0⟩ := by decide
          have hgp : gaussMod17Plus ⟨(p : ℤ), 0⟩ = ((p : ℤ) : ZMod 17) := by
            dsimp [gaussMod17Plus]; simp
          have hgm : gaussMod17Minus ⟨(p : ℤ), 0⟩ = ((p : ℤ) : ZMod 17) := by
            dsimp [gaussMod17Minus]; simp
          rw [hr4]
          change eps2p2iInvMod4 (3, 0) * qsym17PlusInv (gaussMod17Plus ⟨(p : ℤ), 0⟩) *
              qsym17MinusInv (gaussMod17Minus ⟨(p : ℤ), 0⟩) = ⟨-1, 0⟩
          rw [heps, hgp, hgm, mul_assoc, qsym17Plus_mul_Minus_self _ hp_mod17, mul_one]
        dsimp [psi17]; rw [hchi]; ext <;> simp
      have hshell : shellSum17 (p ^ 2 * M) = ⟨-(p : ℤ), 0⟩ * shellSum17 M := by
        dsimp [shellSum17]
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun q _ => ((p : ℤ) * q.1, (p : ℤ) * q.2)) ?_ ?_ ?_ ?_
        · intro q hq
          rw [mem_normShell_iff] at hq ⊢
          dsimp
          calc ((p : ℤ) * q.1) ^ 2 + ((p : ℤ) * q.2) ^ 2
              = (p : ℤ) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
            _ = (p : ℤ) ^ 2 * (M : ℤ) := by rw [hq]
            _ = ((p ^ 2 * M : ℕ) : ℤ) := by push_cast; rfl
        · intro a _ b _ h
          have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          exact Prod.ext (mul_left_cancel₀ hpz (congr_arg Prod.fst h))
            (mul_left_cancel₀ hpz (congr_arg Prod.snd h))
        · intro b hb
          rw [mem_normShell_iff] at hb
          rcases hp_dvd_both ⟨(p : ℤ) * (M : ℤ), by rw [hb]; push_cast; ring⟩ with
            ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
          refine ⟨(u, v), ?_, Prod.ext hu.symm hv.symm⟩
          rw [mem_normShell_iff]
          have hp2z : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          apply mul_left_cancel₀ hp2z
          calc (p : ℤ) ^ 2 * (u ^ 2 + v ^ 2)
              = ((p : ℤ) * u) ^ 2 + ((p : ℤ) * v) ^ 2 := by ring
            _ = ((p ^ 2 * M : ℕ) : ℤ) := by rw [← hu, ← hv, hb]
            _ = (p : ℤ) ^ 2 * (M : ℤ) := by push_cast; rfl
        · intro q _
          dsimp [psi17Pair]
          have hmul_g : (⟨(p : ℤ) * q.1, (p : ℤ) * q.2⟩ : GaussianInt) =
              ⟨(p : ℤ), 0⟩ * ⟨q.1, q.2⟩ := by ext <;> simp
          rw [hmul_g, psi17_mul, hpsi_p]
      rw [shellSum17_eq_four_heckeCoeff17 hp2M1, shellSum17_eq_four_heckeCoeff17 hM1] at hshell
      have hre := congr_arg Zsqrtd.re hshell
      dsimp at hre
      linarith

private lemma heckeCoeff17_split_prime_mul {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) (hp17 : p ≠ 17) :
    (∀ N : ℕ, ¬ p ∣ N → heckeCoeff17 (p * N) = heckeCoeff17 p * heckeCoeff17 N) ∧
    (∀ M : ℕ,
      heckeCoeff17 (p ^ 2 * M) =
        heckeCoeff17 p * heckeCoeff17 (p * M) - (p : ℤ) * heckeCoeff17 M) := by
  rcases Nat.Prime.sq_add_sq (p := p) (by omega) with ⟨a₀, b₀, hab₀⟩
  have hp_ge5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  have ha₀_pos : 0 < a₀ := by
    by_contra h0
    have ha0 : a₀ = 0 := by omega
    rw [ha0, zero_pow (by decide), zero_add] at hab₀
    have hdvd : b₀ ∣ p := ⟨b₀, by rw [← hab₀]; ring⟩
    rcases (Nat.dvd_prime hp.out).mp hdvd with rfl | rfl <;> nlinarith
  have hb₀_pos : 0 < b₀ := by
    by_contra h0
    have hb0 : b₀ = 0 := by omega
    rw [hb0, zero_pow (by decide), add_zero] at hab₀
    have hdvd : a₀ ∣ p := ⟨a₀, by rw [← hab₀]; ring⟩
    rcases (Nat.dvd_prime hp.out).mp hdvd with rfl | rfl <;> nlinarith
  have ha₀_lt : a₀ < p := by nlinarith
  have hb₀_lt : b₀ < p := by nlinarith
  let a : ℤ := (a₀ : ℤ)
  let b : ℤ := (b₀ : ℤ)
  have hab_z : a ^ 2 + b ^ 2 = (p : ℤ) := by dsimp [a, b]; exact_mod_cast hab₀
  let π : GaussianInt := ⟨a, b⟩
  let π_bar : GaussianInt := ⟨a, -b⟩
  let fPi : ℤ × ℤ ↪ ℤ × ℤ :=
    ⟨fun q => (a * q.1 - b * q.2, b * q.1 + a * q.2), fun q₁ q₂ h => by
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      dsimp at h1 h2
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hu : (p : ℤ) * q₁.1 = (p : ℤ) * q₂.1 := by
        calc (p : ℤ) * q₁.1 = (a ^ 2 + b ^ 2) * q₁.1 := by rw [hab_z]
          _ = a * (a * q₁.1 - b * q₁.2) + b * (b * q₁.1 + a * q₁.2) := by ring
          _ = a * (a * q₂.1 - b * q₂.2) + b * (b * q₂.1 + a * q₂.2) := by rw [h1, h2]
          _ = (a ^ 2 + b ^ 2) * q₂.1 := by ring
          _ = (p : ℤ) * q₂.1 := by rw [hab_z]
      have hv : (p : ℤ) * q₁.2 = (p : ℤ) * q₂.2 := by
        calc (p : ℤ) * q₁.2 = (a ^ 2 + b ^ 2) * q₁.2 := by rw [hab_z]
          _ = a * (b * q₁.1 + a * q₁.2) - b * (a * q₁.1 - b * q₁.2) := by ring
          _ = a * (b * q₂.1 + a * q₂.2) - b * (a * q₂.1 - b * q₂.2) := by rw [h1, h2]
          _ = (a ^ 2 + b ^ 2) * q₂.2 := by ring
          _ = (p : ℤ) * q₂.2 := by rw [hab_z]
      exact Prod.ext (mul_left_cancel₀ hpz hu) (mul_left_cancel₀ hpz hv)⟩
  let fPiBar : ℤ × ℤ ↪ ℤ × ℤ :=
    ⟨fun q => (a * q.1 + b * q.2, a * q.2 - b * q.1), fun q₁ q₂ h => by
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      dsimp at h1 h2
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hu : (p : ℤ) * q₁.1 = (p : ℤ) * q₂.1 := by
        calc (p : ℤ) * q₁.1 = (a ^ 2 + b ^ 2) * q₁.1 := by rw [hab_z]
          _ = a * (a * q₁.1 + b * q₁.2) - b * (a * q₁.2 - b * q₁.1) := by ring
          _ = a * (a * q₂.1 + b * q₂.2) - b * (a * q₂.2 - b * q₂.1) := by rw [h1, h2]
          _ = (a ^ 2 + b ^ 2) * q₂.1 := by ring
          _ = (p : ℤ) * q₂.1 := by rw [hab_z]
      have hv : (p : ℤ) * q₁.2 = (p : ℤ) * q₂.2 := by
        calc (p : ℤ) * q₁.2 = (a ^ 2 + b ^ 2) * q₁.2 := by rw [hab_z]
          _ = b * (a * q₁.1 + b * q₁.2) + a * (a * q₁.2 - b * q₁.1) := by ring
          _ = b * (a * q₂.1 + b * q₂.2) + a * (a * q₂.2 - b * q₂.1) := by rw [h1, h2]
          _ = (a ^ 2 + b ^ 2) * q₂.2 := by ring
          _ = (p : ℤ) * q₂.2 := by rw [hab_z]
      exact Prod.ext (mul_left_cancel₀ hpz hu) (mul_left_cancel₀ hpz hv)⟩
  have hp_not_dvd_a : ¬ (p : ℤ) ∣ a := by
    intro hd
    have hnat : p ∣ a₀ := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd ha₀_pos hnat; omega
  have hp_not_dvd_b : ¬ (p : ℤ) ∣ b := by
    intro hd
    have hnat : p ∣ b₀ := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd hb₀_pos hnat; omega
  have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hcover : ∀ N : ℕ,
      normShell (p * N) = (normShell N).map fPi ∪ (normShell N).map fPiBar := by
    intro N
    ext ⟨x, y⟩
    simp only [mem_normShell_iff, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hxy
      have hprod_dvd : (p : ℤ) ∣ (b * x + a * y) * (b * x - a * y) := by
        refine ⟨b ^ 2 * (N : ℤ) - y ^ 2, ?_⟩
        calc (b * x + a * y) * (b * x - a * y)
            = b ^ 2 * (x ^ 2 + y ^ 2) - (a ^ 2 + b ^ 2) * y ^ 2 := by ring
          _ = b ^ 2 * ((p * N : ℕ) : ℤ) - (p : ℤ) * y ^ 2 := by rw [hxy, hab_z]
          _ = (p : ℤ) * (b ^ 2 * (N : ℤ) - y ^ 2) := by push_cast; ring
      rcases hp_prime_z.dvd_or_dvd hprod_dvd with hplus | hminus
      · -- `p ∣ b x + a y ⟹ (x, y) ∈ map fPiBar`!
        right
        rcases hplus with ⟨v, hv⟩
        have hax_by : (p : ℤ) ∣ a * x - b * y := by
          have hmul_b : (p : ℤ) ∣ b * (a * x - b * y) := by
            refine ⟨a * v - y, ?_⟩
            calc b * (a * x - b * y)
                = a * (b * x + a * y) - (a ^ 2 + b ^ 2) * y := by ring
              _ = a * ((p : ℤ) * v) - (p : ℤ) * y := by rw [hv, hab_z]
              _ = (p : ℤ) * (a * v - y) := by ring
          exact (hp_prime_z.dvd_or_dvd hmul_b).resolve_left hp_not_dvd_b
        rcases hax_by with ⟨u, hu⟩
        -- Wait: `a x - b y = p u` and `b x + a y = p v` gives `x = a u + b v`, `y = a v - b u` (`fPiBar (u, v)`)!
        have hx_eq : x = a * u + b * v := by
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
          calc (p : ℤ) * x = (a ^ 2 + b ^ 2) * x := by rw [hab_z]
            _ = a * (a * x - b * y) + b * (b * x + a * y) := by ring
            _ = a * ((p : ℤ) * u) + b * ((p : ℤ) * v) := by rw [hu, hv]
            _ = (p : ℤ) * (a * u + b * v) := by ring
        have hy_eq : y = a * v - b * u := by
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
          calc (p : ℤ) * y = (a ^ 2 + b ^ 2) * y := by rw [hab_z]
            _ = a * (b * x + a * y) - b * (a * x - b * y) := by ring
            _ = a * ((p : ℤ) * v) - b * ((p : ℤ) * u) := by rw [hv, hu]
            _ = (p : ℤ) * (a * v - b * u) := by ring
        refine ⟨(u, v), ?_, Prod.ext hx_eq.symm hy_eq.symm⟩
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
        calc (p : ℤ) * (u ^ 2 + v ^ 2)
            = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by rw [hab_z]
          _ = (a * u + b * v) ^ 2 + (a * v - b * u) ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [← hx_eq, ← hy_eq]
          _ = (p : ℤ) * (N : ℤ) := by rw [hxy]; push_cast; rfl
      · -- `p ∣ b x - a y ⟹ (x, y) ∈ map fPi`!
        left
        rcases hminus with ⟨w, hw⟩
        -- Let `v = -w`, so `a y - b x = p v`? Wait: for `fPi (u, v) = (a u - b v, b u + a v)`:
        -- `a x + b y = p u` and `a y - b x = p v`! Here `b x - a y = p w`, so `v = -w` gives `a y - b x = p (-w)`!
        let v : ℤ := -w
        have hv : a * y - b * x = (p : ℤ) * v := by dsimp [v]; linarith
        have hax_by : (p : ℤ) ∣ a * x + b * y := by
          have hmul_b : (p : ℤ) ∣ b * (a * x + b * y) := by
            refine ⟨y - a * v, ?_⟩
            calc b * (a * x + b * y)
                = (a ^ 2 + b ^ 2) * y - a * (a * y - b * x) := by ring
              _ = (p : ℤ) * y - a * ((p : ℤ) * v) := by rw [hab_z, hv]
              _ = (p : ℤ) * (y - a * v) := by ring
          exact (hp_prime_z.dvd_or_dvd hmul_b).resolve_left hp_not_dvd_b
        rcases hax_by with ⟨u, hu⟩
        have hx_eq : x = a * u - b * v := by
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
          calc (p : ℤ) * x = (a ^ 2 + b ^ 2) * x := by rw [hab_z]
            _ = a * (a * x + b * y) - b * (a * y - b * x) := by ring
            _ = a * ((p : ℤ) * u) - b * ((p : ℤ) * v) := by rw [hu, hv]
            _ = (p : ℤ) * (a * u - b * v) := by ring
        have hy_eq : y = b * u + a * v := by
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
          calc (p : ℤ) * y = (a ^ 2 + b ^ 2) * y := by rw [hab_z]
            _ = b * (a * x + b * y) + a * (a * y - b * x) := by ring
            _ = b * ((p : ℤ) * u) + a * ((p : ℤ) * v) := by rw [hu, hv]
            _ = (p : ℤ) * (b * u + a * v) := by ring
        refine ⟨(u, v), ?_, Prod.ext hx_eq.symm hy_eq.symm⟩
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
        calc (p : ℤ) * (u ^ 2 + v ^ 2)
            = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by rw [hab_z]
          _ = (a * u - b * v) ^ 2 + (b * u + a * v) ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [← hx_eq, ← hy_eq]
          _ = (p : ℤ) * (N : ℤ) := by rw [hxy]; push_cast; rfl
    · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
      · have hx := congr_arg Prod.fst h; have hy := congr_arg Prod.snd h
        dsimp [fPi] at hx hy
        rw [← hx, ← hy]
        calc (a * q.1 - b * q.2) ^ 2 + (b * q.1 + a * q.2) ^ 2
            = (a ^ 2 + b ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by ring
          _ = (p : ℤ) * (N : ℤ) := by rw [hab_z, hq]
          _ = ((p * N : ℕ) : ℤ) := by push_cast; rfl
      · have hx := congr_arg Prod.fst h; have hy := congr_arg Prod.snd h
        dsimp [fPiBar] at hx hy
        rw [← hx, ← hy]
        calc (a * q.1 + b * q.2) ^ 2 + (a * q.2 - b * q.1) ^ 2
            = (a ^ 2 + b ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by ring
          _ = (p : ℤ) * (N : ℤ) := by rw [hab_z, hq]
          _ = ((p * N : ℕ) : ℤ) := by push_cast; rfl
  -- Intersection lemma: `(x, y) ∈ map fPi ∩ map fPiBar ⟹ p ∣ x ∧ p ∣ y`!
  have hinter_dvd : ∀ {N : ℕ} {q : ℤ × ℤ},
      q ∈ (normShell N).map fPi ∩ (normShell N).map fPiBar →
      (p : ℤ) ∣ q.1 ∧ (p : ℤ) ∣ q.2 := by
    intro N ⟨x, y⟩ hmem
    rw [Finset.mem_inter, Finset.mem_map, Finset.mem_map] at hmem
    rcases hmem with ⟨⟨q₁, _, h1⟩, ⟨q₂, _, h2⟩⟩
    have hx1 := congr_arg Prod.fst h1; have hy1 := congr_arg Prod.snd h1
    have hx2 := congr_arg Prod.fst h2; have hy2 := congr_arg Prod.snd h2
    dsimp [fPi, fPiBar] at hx1 hy1 hx2 hy2
    have hdiff : (p : ℤ) ∣ b * x - a * y := by
      refine ⟨-q₁.2, ?_⟩
      calc b * x - a * y = b * (a * q₁.1 - b * q₁.2) - a * (b * q₁.1 + a * q₁.2) := by rw [← hx1, ← hy1]
        _ = -(a ^ 2 + b ^ 2) * q₁.2 := by ring
        _ = (p : ℤ) * (-q₁.2) := by rw [hab_z]; ring
    have hsum : (p : ℤ) ∣ b * x + a * y := by
      refine ⟨q₂.2, ?_⟩
      calc b * x + a * y = b * (a * q₂.1 + b * q₂.2) + a * (a * q₂.2 - b * q₂.1) := by rw [← hx2, ← hy2]
        _ = (a ^ 2 + b ^ 2) * q₂.2 := by ring
        _ = (p : ℤ) * q₂.2 := by rw [hab_z]
    have h2bx : (p : ℤ) ∣ 2 * (b * x) := by
      convert dvd_add hdiff hsum using 1; ring
    have h2ay : (p : ℤ) ∣ 2 * (a * y) := by
      convert dvd_sub hsum hdiff using 1; ring
    have hp_not_dvd_2 : ¬ (p : ℤ) ∣ 2 := by
      intro hd; have : p ∣ 2 := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd (by decide) this; omega
    have hbx : (p : ℤ) ∣ b * x := (hp_prime_z.dvd_or_dvd h2bx).resolve_left hp_not_dvd_2
    have hay : (p : ℤ) ∣ a * y := (hp_prime_z.dvd_or_dvd h2ay).resolve_left hp_not_dvd_2
    exact ⟨(hp_prime_z.dvd_or_dvd hbx).resolve_left hp_not_dvd_b,
      (hp_prime_z.dvd_or_dvd hay).resolve_left hp_not_dvd_a⟩
  have hsum_pi : ∀ N : ℕ,
      (∑ q ∈ (normShell N).map fPi, psi17Pair q) = psi17 π * shellSum17 N ∧
      (∑ q ∈ (normShell N).map fPiBar, psi17Pair q) = psi17 π_bar * shellSum17 N := by
    intro N
    dsimp [shellSum17]
    rw [Finset.sum_map, Finset.sum_map, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_congr rfl fun q _ => ?_, Finset.sum_congr rfl fun q _ => ?_⟩
    · dsimp [fPi, psi17Pair]
      have : (⟨a * q.1 - b * q.2, b * q.1 + a * q.2⟩ : GaussianInt) = π * ⟨q.1, q.2⟩ := by
        dsimp [π]; ext <;> simp <;> ring
      rw [this, psi17_mul]
    · dsimp [fPiBar, psi17Pair]
      have : (⟨a * q.1 + b * q.2, a * q.2 - b * q.1⟩ : GaussianInt) = π_bar * ⟨q.1, q.2⟩ := by
        dsimp [π_bar]
        ext
        · simp
        · simp; ring
      rw [this, psi17_mul]
  -- Evaluate `psi17 π + psi17 π_bar = ⟨heckeCoeff17 p, 0⟩` via `N = 1`!
  have hdisj_of_not_dvd : ∀ {N : ℕ}, ¬ p ∣ N →
      Disjoint ((normShell N).map fPi) ((normShell N).map fPiBar) := by
    intro N hnot
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rcases hinter_dvd hq with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hmem : q ∈ normShell (p * N) := by
      rw [hcover N]
      exact Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hq)
    rw [mem_normShell_iff] at hmem
    have hdiv_z : (p : ℤ) ^ 2 ∣ ((p * N : ℕ) : ℤ) :=
      ⟨u ^ 2 + v ^ 2, by rw [← hmem, hu, hv]; ring⟩
    have hdiv_n : p ^ 2 ∣ p * N := by exact_mod_cast hdiv_z
    rcases hdiv_n with ⟨k, hk⟩
    have hN_eq : N = p * k :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith [show p ^ 2 * k = p * (p * k) by ring])
    exact hnot ⟨k, hN_eq⟩
  have htrace_pi : psi17 π + psi17 π_bar = ⟨heckeCoeff17 p, 0⟩ := by
    have hnd1 : ¬ p ∣ 1 := hp.out.not_dvd_one
    have h1 : shellSum17 (p * 1) = (psi17 π + psi17 π_bar) * shellSum17 1 := by
      conv_lhs => unfold shellSum17; rw [hcover 1]
      rw [Finset.sum_union (hdisj_of_not_dvd hnd1),
        (hsum_pi 1).1, (hsum_pi 1).2, add_mul]
    rw [mul_one, shellSum17_eq_four_heckeCoeff17 hp.out.pos,
      shellSum17_eq_four_heckeCoeff17 (le_refl 1), heckeCoeff17_and_5_deuring_trace_table.1.1] at h1
    ext
    · have hre := congr_arg Zsqrtd.re h1; dsimp at hre ⊢; linarith
    · have him := congr_arg Zsqrtd.im h1; dsimp at him ⊢; linarith
  have hpsi_p : psi17 ⟨(p : ℤ), 0⟩ = ⟨(p : ℤ), 0⟩ := by
    have hp_mod17 : ((p : ℤ) : ZMod 17) ≠ 0 := by
      intro h0
      have hdvd : 17 ∣ p := by
        simpa using (ZMod.natCast_eq_zero_iff p 17).mp (by simpa using h0)
      exact hp17 ((Nat.dvd_prime hp.out).mp hdvd |>.resolve_left (by decide)).symm
    have hchi : chi17Gauss ⟨(p : ℤ), 0⟩ = ⟨1, 0⟩ := by
      unfold chi17Gauss
      have hr4 : (((p : ℤ) : ZMod 4)) = 1 := by
        change (p : ZMod 4) = 1
        have hdiv : p = 4 * (p / 4) + 1 := by omega
        have h40 : (4 : ZMod 4) = 0 := by decide
        conv_lhs => rw [hdiv]
        push_cast; rw [h40, zero_mul, zero_add]
      have heps : eps2p2iInvMod4 (1, 0) = ⟨1, 0⟩ := by decide
      have hgp : gaussMod17Plus ⟨(p : ℤ), 0⟩ = ((p : ℤ) : ZMod 17) := by
        dsimp [gaussMod17Plus]; simp
      have hgm : gaussMod17Minus ⟨(p : ℤ), 0⟩ = ((p : ℤ) : ZMod 17) := by
        dsimp [gaussMod17Minus]; simp
      rw [hr4]
      change eps2p2iInvMod4 (1, 0) * qsym17PlusInv (gaussMod17Plus ⟨(p : ℤ), 0⟩) *
          qsym17MinusInv (gaussMod17Minus ⟨(p : ℤ), 0⟩) = ⟨1, 0⟩
      rw [heps, hgp, hgm, mul_assoc, qsym17Plus_mul_Minus_self _ hp_mod17, mul_one]
    dsimp [psi17]; rw [hchi]; ext <;> simp
  refine ⟨fun N hnot => ?_, fun M => ?_⟩
  · by_cases hN0 : N = 0
    · subst hN0; exact (hnot (dvd_zero p)).elim
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hpN1 : 1 ≤ p * N := Nat.mul_pos hp.out.pos hN1
      have hsh : shellSum17 (p * N) = (psi17 π + psi17 π_bar) * shellSum17 N := by
        conv_lhs => unfold shellSum17; rw [hcover N]
        rw [Finset.sum_union (hdisj_of_not_dvd hnot),
          (hsum_pi N).1, (hsum_pi N).2, add_mul]
      rw [htrace_pi, shellSum17_eq_four_heckeCoeff17 hpN1,
        shellSum17_eq_four_heckeCoeff17 hN1] at hsh
      have hre := congr_arg Zsqrtd.re hsh; dsimp at hre; linarith
  · by_cases hM0 : M = 0
    · subst hM0; simp [heckeCoeff17]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hpM1 : 1 ≤ p * M := Nat.mul_pos hp.out.pos hM1
      have hp2M1 : 1 ≤ p ^ 2 * M := Nat.mul_pos (pow_pos hp.out.pos 2) hM1
      let fP : ℤ × ℤ ↪ ℤ × ℤ :=
        ⟨fun q => ((p : ℤ) * q.1, (p : ℤ) * q.2), fun q₁ q₂ h => by
          have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          exact Prod.ext (mul_left_cancel₀ hpz (congr_arg Prod.fst h))
            (mul_left_cancel₀ hpz (congr_arg Prod.snd h))⟩
      have hinter_eq :
          ((normShell (p * M)).map fPi) ∩ ((normShell (p * M)).map fPiBar) =
            (normShell M).map fP := by
        ext q
        constructor
        · intro hq
          rcases hinter_dvd hq with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
          rw [Finset.mem_map]
          refine ⟨(u, v), ?_, Prod.ext hu.symm hv.symm⟩
          rw [mem_normShell_iff]
          have hmem : q ∈ normShell (p * (p * M)) := by
            rw [hcover (p * M)]
            exact Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hq)
          rw [mem_normShell_iff] at hmem
          have hp2z : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          apply mul_left_cancel₀ hp2z
          calc (p : ℤ) ^ 2 * (u ^ 2 + v ^ 2)
              = ((p : ℤ) * u) ^ 2 + ((p : ℤ) * v) ^ 2 := by ring
            _ = ((p * (p * M) : ℕ) : ℤ) := by rw [← hu, ← hv, hmem]
            _ = (p : ℤ) ^ 2 * (M : ℤ) := by push_cast; ring
        · rw [Finset.mem_map]
          rintro ⟨⟨u, v⟩, huv, rfl⟩
          rw [mem_normShell_iff] at huv
          rw [Finset.mem_inter, Finset.mem_map, Finset.mem_map]
          constructor
          · -- `fP (u, v) = fPi (fPiBar (u, v))`!
            refine ⟨fPiBar (u, v), ?_, ?_⟩
            · rw [mem_normShell_iff]; dsimp [fPiBar]
              calc (a * u + b * v) ^ 2 + (a * v - b * u) ^ 2
                  = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by ring
                _ = ((p * M : ℕ) : ℤ) := by rw [hab_z, huv]; push_cast; rfl
            · dsimp [fPi, fPiBar, fP]
              apply Prod.ext
              · calc a * (a * u + b * v) - b * (a * v - b * u) = (a ^ 2 + b ^ 2) * u := by ring
                  _ = (p : ℤ) * u := by rw [hab_z]
              · calc b * (a * u + b * v) + a * (a * v - b * u) = (a ^ 2 + b ^ 2) * v := by ring
                  _ = (p : ℤ) * v := by rw [hab_z]
          · -- `fP (u, v) = fPiBar (fPi (u, v))`!
            refine ⟨fPi (u, v), ?_, ?_⟩
            · rw [mem_normShell_iff]; dsimp [fPi]
              calc (a * u - b * v) ^ 2 + (b * u + a * v) ^ 2
                  = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by ring
                _ = ((p * M : ℕ) : ℤ) := by rw [hab_z, huv]; push_cast; rfl
            · dsimp [fPi, fPiBar, fP]
              apply Prod.ext
              · calc a * (a * u - b * v) + b * (b * u + a * v) = (a ^ 2 + b ^ 2) * u := by ring
                  _ = (p : ℤ) * u := by rw [hab_z]
              · calc a * (b * u + a * v) - b * (a * u - b * v) = (a ^ 2 + b ^ 2) * v := by ring
                  _ = (p : ℤ) * v := by rw [hab_z]
      have hsum_inter :
          (∑ q ∈ (normShell M).map fP, psi17Pair q) = ⟨(p : ℤ), 0⟩ * shellSum17 M := by
        dsimp [shellSum17]
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp [fP, psi17Pair]
        have : (⟨(p : ℤ) * q.1, (p : ℤ) * q.2⟩ : GaussianInt) = ⟨(p : ℤ), 0⟩ * ⟨q.1, q.2⟩ := by
          ext <;> simp
        rw [this, psi17_mul, hpsi_p]
      have hp2M_eq : p ^ 2 * M = p * (p * M) := by ring
      have hinc_exc :
          shellSum17 (p ^ 2 * M) + ⟨(p : ℤ), 0⟩ * shellSum17 M =
            (psi17 π + psi17 π_bar) * shellSum17 (p * M) := by
        rw [hp2M_eq]
        conv_lhs => enter [1]; unfold shellSum17; rw [hcover (p * M)]
        rw [← hsum_inter, ← hinter_eq, Finset.sum_union_inter,
          (hsum_pi (p * M)).1, (hsum_pi (p * M)).2, add_mul]
      rw [htrace_pi, shellSum17_eq_four_heckeCoeff17 hp2M1,
        shellSum17_eq_four_heckeCoeff17 hpM1,
        shellSum17_eq_four_heckeCoeff17 hM1] at hinc_exc
      have hre := congr_arg Zsqrtd.re hinc_exc
      dsimp at hre
      linarith

private lemma heckeCoeff17_prime_pow_mul {p : ℕ} (hp : p.Prime) (k m : ℕ) (hnot : ¬ p ∣ m) :
    heckeCoeff17 (p ^ k * m) = heckeCoeff17 (p ^ k) * heckeCoeff17 m := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    cases k with
    | zero => simp [heckeCoeff17_and_5_deuring_trace_table.1.1]
    | succ k =>
        have hev1 : (2 ^ (k + 1) * m) % 4 ≠ 1 := by
          have : 2 ∣ 2 ^ (k + 1) * m := ⟨2 ^ k * m, by ring⟩
          omega
        have hev2 : (2 ^ (k + 1)) % 4 ≠ 1 := by
          have : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
          omega
        rw [(heckeCoeff17_and_5_support_and_norm_le.1 _ hev1).1,
          (heckeCoeff17_and_5_support_and_norm_le.1 _ hev2).1, zero_mul]
  · by_cases hp17 : p = 17
    · subst hp17
      cases k with
      | zero => simp [heckeCoeff17_and_5_deuring_trace_table.1.1]
      | succ k =>
          have h1 : 17 ^ (k + 1) * m = 17 * (17 ^ k * m) := by ring
          have h2 : 17 ^ (k + 1) = 17 * 17 ^ k := by ring
          rw [h1, h2, heckeCoeff17_mul_17, heckeCoeff17_mul_17, zero_mul]
    · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        have := hp.eq_two_or_odd'
        rcases this with rfl | hodd
        · exact (hp2 rfl).elim
        · rcases Nat.odd_iff.mp hodd with h2
          omega
      rcases hmod4 with hp1 | hp3
      · rcases heckeCoeff17_split_prime_mul hp1 hp17 with ⟨h1, h2⟩
        induction k using Nat.strongRecOn with
        | ind k ih =>
          match k with
          | 0 => simp [heckeCoeff17_and_5_deuring_trace_table.1.1]
          | 1 => simpa using h1 m hnot
          | k + 2 =>
              have hr1 : p ^ (k + 2) * m = p ^ 2 * (p ^ k * m) := by ring
              have hr2 : p * (p ^ k * m) = p ^ (k + 1) * m := by ring
              have hr3 : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
              have hr4 : p * p ^ k = p ^ (k + 1) := by ring
              rw [hr1, h2 (p ^ k * m), hr2, ih (k + 1) (by omega), ih k (by omega),
                hr3, h2 (p ^ k), hr4]
              ring
      · rcases heckeCoeff17_inert_prime_mul hp3 with ⟨h1, h2⟩
        induction k using Nat.strongRecOn with
        | ind k ih =>
          match k with
          | 0 => simp [heckeCoeff17_and_5_deuring_trace_table.1.1]
          | 1 =>
              have hp0 : heckeCoeff17 p = 0 :=
                (heckeCoeff17_and_5_support_and_norm_le.1 p (by omega)).1
              simpa [hp0] using h1 m hnot
          | k + 2 =>
              have hr1 : p ^ (k + 2) * m = p ^ 2 * (p ^ k * m) := by ring
              have hr2 : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
              rw [hr1, h2 (p ^ k * m), ih k (by omega), hr2, h2 (p ^ k)]
              ring

private lemma heckeCoeff17_coprime_mul (m n : ℕ) (hcop : Nat.Coprime m n) :
    heckeCoeff17 (m * n) = heckeCoeff17 m * heckeCoeff17 n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hcop
      subst hn1; simp [heckeCoeff17]
    · by_cases hm1 : m = 1
      · subst hm1; simp [heckeCoeff17_and_5_deuring_trace_table.1.1]
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        haveI : Fact p.Prime := ⟨hp⟩
        let k := padicValNat p m
        have hk1 : 1 ≤ k := one_le_padicValNat_of_dvd hm0 (Nat.minFac_dvd m)
        have hdvd : p ^ k ∣ m := pow_padicValNat_dvd
        let m' := m / p ^ k
        have hmul : p ^ k * m' = m := Nat.mul_div_cancel' hdvd
        have hm'0 : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hm0 hmul.symm
        have hnot_m' : ¬ p ∣ m' := by
          intro hpm
          rcases hpm with ⟨q, hmq⟩
          have hpk1 : p ^ (k + 1) ∣ m := ⟨q, by rw [← hmul, hmq, pow_succ]; ring⟩
          have hle : k + 1 ≤ padicValNat p m := (padicValNat_dvd_iff_le hm0).mp hpk1
          omega
        have hnot_n : ¬ p ∣ n := by
          intro hpn
          have hpm : p ∣ m := Nat.minFac_dvd m
          have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpm hpn
          exact hp.not_dvd_one hp1
        have hnot_m'n : ¬ p ∣ m' * n := fun h =>
          (hp.dvd_mul.mp h).elim hnot_m' hnot_n
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm'_lt : m' < m := by
          calc m' = 1 * m' := (one_mul m').symm
            _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right hpk_gt1 (Nat.pos_of_ne_zero hm'0)
            _ = m := hmul
        have hcop' : Nat.Coprime m' n :=
          hcop.coprime_dvd_left ⟨p ^ k, by rw [← hmul, mul_comm]⟩
        calc heckeCoeff17 (m * n)
            = heckeCoeff17 (p ^ k * (m' * n)) := by rw [← hmul, mul_assoc]
          _ = heckeCoeff17 (p ^ k) * heckeCoeff17 (m' * n) :=
              heckeCoeff17_prime_pow_mul hp k (m' * n) hnot_m'n
          _ = heckeCoeff17 (p ^ k) * (heckeCoeff17 m' * heckeCoeff17 n) := by
              rw [ih m' hm'_lt hcop']
          _ = (heckeCoeff17 (p ^ k) * heckeCoeff17 m') * heckeCoeff17 n := by ring
          _ = heckeCoeff17 m * heckeCoeff17 n := by
              rw [← heckeCoeff17_prime_pow_mul hp k m' hnot_m', hmul]


/-!
## Part B1: Computable `17`-Point Quartic Gauss Convolution & Zero-Sign-Flip Jacobi Reciprocity
-/

private def conv17G (f g : ZMod 17 → GaussianInt) (k : ZMod 17) : GaussianInt :=
  ∑ i : ZMod 17, f i * g (k - i)

private def gaussG0 (k : ZMod 17) : GaussianInt :=
  qsym17PlusInv k

private lemma gaussG0_pow5_eq :
    ∀ k : ZMod 17,
      conv17G (conv17G (conv17G (conv17G gaussG0 gaussG0) gaussG0) gaussG0) gaussG0 k =
        (⟨-255, -136⟩ : GaussianInt) * gaussG0 k := by
  decide

private lemma alpha17_gauss_eq :
    (⟨-255, -136⟩ : GaussianInt) = ⟨17, 0⟩ * ⟨1, -4⟩ ^ 2 := by
  decide

private lemma qsym17Minus_sq_eq_jacobi :
    ∀ n : ℤ, (n : ZMod 17) ≠ 0 →
      (qsym17MinusInv (n : ZMod 17)) ^ 2 = ⟨jacobiSym n 17, 0⟩ := by
  have htable : ∀ v : ZMod 17, v ≠ 0 →
      ((qsym17MinusInv v) ^ 2 = ⟨1, 0⟩ ∧ v ^ 8 = 1) ∨
      ((qsym17MinusInv v) ^ 2 = ⟨-1, 0⟩ ∧ v ^ 8 = -1) := by decide
  have h1_ne_m1 : ((-1 : ℤ) : ZMod 17) ≠ 1 := by decide
  have hm1_ne_1 : ((1 : ℤ) : ZMod 17) ≠ -1 := by decide
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro n hn
  have hpow : (jacobiSym n 17 : ZMod 17) = (n : ZMod 17) ^ 8 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym 17 n, legendreSym.eq_pow 17 n]
  have hdich := legendreSym.eq_one_or_neg_one 17 hn
  rw [jacobiSym.legendreSym.to_jacobiSym 17 n] at hdich
  rcases htable (n : ZMod 17) hn with ⟨hq, hv8⟩ | ⟨hq, hv8⟩
  · rw [hq]
    rcases hdich with hj1 | hjm1
    · rw [hj1]
    · exfalso; rw [hjm1, hv8] at hpow; exact h1_ne_m1 hpow
  · rw [hq]
    rcases hdich with hj1 | hjm1
    · exfalso; rw [hj1, hv8] at hpow; exact hm1_ne_1 hpow
    · rw [hjm1]

/-- **Zero-Sign-Flip Rational Jacobi Reciprocity Identity on `17 p = (b + 4 a)² + (a - 4 b)²`**:
For any split prime `p ≡ 1 (mod 4)` (`p ≠ 17`) with `a² + b² = p`, `b` even, `a` odd, `b ≠ 0`,
`¬ p ∣ a`, and `¬ p ∣ b`:
`jacobiSym b p * jacobiSym (b + 4 * a) p = jacobiSym (a + 13 * b) 17`. -/
private lemma jacobi_reciprocity_17_split {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) (hp17 : p ≠ 17) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (p : ℤ)) (hb_even : b % 2 = 0) (ha_odd : a % 2 ≠ 0)
    (hb_ne0 : b ≠ 0) (hp_nd_a : ¬ (p : ℤ) ∣ a) (hp_nd_b : ¬ (p : ℤ) ∣ b) :
    jacobiSym b p * jacobiSym (b + 4 * a) p = jacobiSym (a + 13 * b) 17 := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  -- `J(-1 | p) = 1`, so `J(x | p) = J(x.natAbs | p)` for any `x : ℤ`
  have hj_neg1_p : jacobiSym (-1) p = 1 := by
    rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp1]
  have hj_natAbs_p : ∀ x : ℤ, jacobiSym x p = jacobiSym (x.natAbs : ℤ) p := by
    intro x
    rcases Int.natAbs_eq x with hx | hx
    · conv_lhs => rw [hx]
    · conv_lhs => rw [hx]
      rw [show -((x.natAbs : ℤ)) = (-1 : ℤ) * (x.natAbs : ℤ) by ring,
        jacobiSym.mul_left, hj_neg1_p, one_mul]
  -- Check `b + 4 * a ≠ 0`
  have hba_ne0 : b + 4 * a ≠ 0 := by
    intro h0
    have hb4 : b = -4 * a := by linarith
    have h17p : (17 : ℤ) ∣ (p : ℤ) := ⟨a ^ 2, by rw [← hab, hb4]; ring⟩
    have h17p_n : 17 ∣ p := Int.ofNat_dvd.mp h17p
    exact hp17 ((Nat.dvd_prime hp.out).mp h17p_n |>.resolve_left (by decide)).symm
  -- Extract odd parts `b.natAbs = 2 ^ k * b₀` and `(b + 4 * a).natAbs = 2 ^ m * c₀`
  rcases Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hb_ne0) with ⟨k, b₀, hb₀_odd, hbk⟩
  rcases Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hba_ne0) with ⟨m, c₀, hc₀_odd, hcm⟩
  -- Step 1: `J(b₀ | p) = 1`
  have hcop_a_b0 : a.gcd b₀ = 1 := by
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨q, hq_prime, hq_dvd⟩
    have hq_a : (q : ℤ) ∣ a :=
      dvd_trans (Int.ofNat_dvd.mpr hq_dvd) (Int.gcd_dvd_left a b₀)
    have hq_b0 : q ∣ b₀ := dvd_trans hq_dvd (Int.ofNat_dvd.mp (Int.gcd_dvd_right a b₀))
    have hq_b : (q : ℤ) ∣ b :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_trans hq_b0 ⟨2 ^ k, by rw [hbk, mul_comm]⟩))
        (Int.natAbs_dvd_self)
    have hq_p_z : (q : ℤ) ∣ (p : ℤ) := by
      rw [← hab]
      exact dvd_add (dvd_pow hq_a (by decide)) (dvd_pow hq_b (by decide))
    have hqp : q = p :=
      ((Nat.dvd_prime hp.out).mp (Int.ofNat_dvd.mp hq_p_z)).resolve_left hq_prime.ne_one
    subst hqp
    exact hp_nd_a hq_a
  have hj_b0_p : jacobiSym (b₀ : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hb₀_odd hp1]
    have hb0_dvd_b2 : (b₀ : ℤ) ∣ b ^ 2 := by
      have h1 : (b₀ : ℤ) ∣ (b.natAbs : ℤ) := Int.ofNat_dvd.mpr ⟨2 ^ k, by rw [hbk, mul_comm]⟩
      exact dvd_trans h1 ⟨b.natAbs, by rw [← sq, Int.natAbs_sq]⟩
    rcases hb0_dvd_b2 with ⟨t, ht⟩
    have hmod : (p : ℤ) % (b₀ : ℤ) = (a ^ 2) % (b₀ : ℤ) := by
      rw [← hab, ht, mul_comm (b₀ : ℤ) t, Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' hmod, jacobiSym.sq_one' hcop_a_b0]
  -- Step 2: `J(2 | p) ^ k * J(2 | p) ^ m = 1`
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero, one_mul] at hbk
    have : b.natAbs % 2 = 1 := Nat.odd_iff.mp (hbk ▸ hb₀_odd)
    have hb2 : (b.natAbs : ℤ) % 2 = 0 := by
      rcases Int.natAbs_eq b with h | h <;> omega
    omega
  have hj2_cancel : jacobiSym 2 p ^ k * jacobiSym 2 p ^ m = 1 := by
    by_cases hk1 : k = 1
    · -- `k = 1 ⟹ b = 2 * β` with `β` odd `⟹ b + 4 * a = 2 * (β + 2 * a)` with `β + 2 * a` odd `⟹ m = 1`!
      have hb_mod4 : b % 4 = 2 ∨ b % 4 = -2 := by
        have hna : b.natAbs % 4 = 2 := by
          rw [hbk, hk1, pow_one]
          rcases hb₀_odd with ⟨r, rfl⟩
          omega
        rcases Int.natAbs_eq b with h | h <;> omega
      have hba_na_mod4 : (b + 4 * a).natAbs % 4 = 2 := by
        rcases Int.natAbs_eq (b + 4 * a) with h | h <;> omega
      have hm1 : m = 1 := by
        by_cases hm0 : m = 0
        · rw [hm0, pow_zero, one_mul] at hcm
          have := Nat.odd_iff.mp (hcm ▸ hc₀_odd)
          omega
        · by_cases hm2 : 2 ≤ m
          · have h4 : 4 ∣ (b + 4 * a).natAbs := by
              rw [hcm]
              exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hm2) c₀
            omega
          · omega
      rw [hk1, hm1, pow_one, ← sq]
      exact jacobiSym.sq_one (a := 2) (b := p) (by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p => by
          have := Nat.odd_iff.mp hp_odd; omega)
    · -- `2 ≤ k ⟹ 4 ∣ b ⟹ 8 ∣ b²`, and `a` odd `⟹ a² % 8 = 1`, so `p % 8 = 1` and `J(2 | p) = 1`!
      have hk2 : 2 ≤ k := by omega
      have h4_na : 4 ∣ b.natAbs := by
        rw [hbk]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk2) b₀
      have h4_b : (4 : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr h4_na) Int.natAbs_dvd_self
      rcases h4_b with ⟨β, rfl⟩
      have ha2_8 : a ^ 2 % 8 = 1 := by
        have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rcases h1 with h | h
        · have : a = 4 * (a / 4) + 1 := by omega
          conv_lhs => rw [this]
          ring_nf; omega
        · have : a = 4 * (a / 4) + 3 := by omega
          conv_lhs => rw [this]
          ring_nf; omega
      have hp8 : p % 8 = 1 := by
        have hz : (p : ℤ) % 8 = 1 := by
          rw [← hab]
          have : (4 * β) ^ 2 = 8 * (2 * β ^ 2) := by ring
          rw [this]; omega
        omega
      have hj2_1 : jacobiSym 2 p = 1 := by
        rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_mod_eight, hp8]; decide
      rw [hj2_1, one_pow, one_pow, one_mul]
  -- Combine Steps 1 & 2: `J(b | p) * J(b + 4 * a | p) = J(c₀ | p)`!
  have hlhs_c0 : jacobiSym b p * jacobiSym (b + 4 * a) p = jacobiSym (c₀ : ℤ) p := by
    rw [hj_natAbs_p b, hj_natAbs_p (b + 4 * a), hbk, hcm]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left,
      hj_b0_p, mul_one]
    calc jacobiSym 2 p ^ k * (jacobiSym 2 p ^ m * jacobiSym (c₀ : ℤ) p)
        = (jacobiSym 2 p ^ k * jacobiSym 2 p ^ m) * jacobiSym (c₀ : ℤ) p := by ring
      _ = jacobiSym (c₀ : ℤ) p := by rw [hj2_cancel, one_mul]
  rw [hlhs_c0, jacobiSym.quadratic_reciprocity_one_mod_four' hc₀_odd hp1]
  -- Step 3: Use `17 * p = (b + 4 * a)² + (a - 4 * b)²`!
  have h17p_id : 17 * (p : ℤ) = (b + 4 * a) ^ 2 + (a - 4 * b) ^ 2 := by
    rw [← hab]; ring
  have hc0_dvd_ba : (c₀ : ℤ) ∣ b + 4 * a :=
    dvd_trans (Int.ofNat_dvd.mpr ⟨2 ^ m, by rw [hcm, mul_comm]⟩) Int.natAbs_dvd_self
  have hcop_17_c0 : (17 : ℤ).gcd c₀ = 1 := by
    change Nat.gcd 17 c₀ = 1
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr fun h17c => ?_
    have h17_ba : (17 : ℤ) ∣ b + 4 * a := dvd_trans (Int.ofNat_dvd.mpr h17c) hc0_dvd_ba
    have h17_ab2 : (17 : ℤ) ∣ (a - 4 * b) ^ 2 := by
      have h1 : (a - 4 * b) ^ 2 = 17 * (p : ℤ) - (b + 4 * a) ^ 2 := by linarith
      rw [h1]
      exact dvd_sub ⟨(p : ℤ), rfl⟩ (dvd_pow h17_ba (by decide))
    have h17_prime_z : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have h17_ab : (17 : ℤ) ∣ a - 4 * b := h17_prime_z.dvd_of_dvd_pow h17_ab2
    rcases h17_ba with ⟨u, hu⟩
    rcases h17_ab with ⟨v, hv⟩
    have h17sq_dvd : (17 : ℤ) ∣ (p : ℤ) :=
      ⟨u ^ 2 + v ^ 2, by
        have hsum : 17 * (p : ℤ) = 17 * (17 * (u ^ 2 + v ^ 2)) := by
          rw [h17p_id, hu, hv]; ring
        linarith⟩
    have h17_p_n : 17 ∣ p := Int.ofNat_dvd.mp h17sq_dvd
    exact hp17 ((Nat.dvd_prime hp.out).mp h17_p_n |>.resolve_left (by decide)).symm
  have hcop_ab_c0 : (a - 4 * b).gcd c₀ = 1 := by
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨q, hq_prime, hq_dvd⟩
    have hq_ab : (q : ℤ) ∣ a - 4 * b :=
      dvd_trans (Int.ofNat_dvd.mpr hq_dvd) (Int.gcd_dvd_left _ c₀)
    have hq_c0 : q ∣ c₀ := dvd_trans hq_dvd (Int.ofNat_dvd.mp (Int.gcd_dvd_right _ c₀))
    have hq_ba : (q : ℤ) ∣ b + 4 * a := dvd_trans (Int.ofNat_dvd.mpr hq_c0) hc0_dvd_ba
    have hq_17p : (q : ℤ) ∣ 17 * (p : ℤ) := by
      rw [h17p_id]
      exact dvd_add (dvd_pow hq_ba (by decide)) (dvd_pow hq_ab (by decide))
    have hq_17p_n : q ∣ 17 * p := Int.ofNat_dvd.mp hq_17p
    rcases hq_prime.dvd_mul.mp hq_17p_n with hq17 | hqp
    · have hq_eq17 : q = 17 :=
        ((Nat.dvd_prime (by decide)).mp hq17).resolve_left hq_prime.ne_one
      subst hq_eq17
      have : Nat.gcd 17 c₀ = 1 := hcop_17_c0
      have hd1 : 17 ∣ 1 := this ▸ Nat.dvd_gcd (dvd_refl 17) hq_c0
      omega
    · have hq_eq_p : q = p :=
        ((Nat.dvd_prime hp.out).mp hqp).resolve_left hq_prime.ne_one
      rw [hq_eq_p] at hq_ba hq_ab
      have hp_17a : (p : ℤ) ∣ 17 * a := by
        have : 17 * a = 4 * (b + 4 * a) + (a - 4 * b) := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hq_ba 4) hq_ab
      rcases hp_prime_z.dvd_or_dvd hp_17a with hp17z | hpa
      · have : p ∣ 17 := Int.ofNat_dvd.mp hp17z
        exact hp17 (((Nat.dvd_prime (by decide)).mp this).resolve_left hp.out.ne_one)
      · exact hp_nd_a hpa
  have hj_17p_c0 : jacobiSym (17 * (p : ℤ)) c₀ = 1 := by
    have hc0_dvd_ba2 : (c₀ : ℤ) ∣ (b + 4 * a) ^ 2 := dvd_pow hc0_dvd_ba (by decide)
    rcases hc0_dvd_ba2 with ⟨t, ht⟩
    have hmod : (17 * (p : ℤ)) % (c₀ : ℤ) = ((a - 4 * b) ^ 2) % (c₀ : ℤ) := by
      rw [h17p_id, add_comm, ht, mul_comm (c₀ : ℤ) t, Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' hmod, jacobiSym.sq_one' hcop_ab_c0]
  have hj_p_eq : jacobiSym (p : ℤ) c₀ = jacobiSym ((17 : ℕ) : ℤ) c₀ := by
    change jacobiSym (p : ℤ) c₀ = jacobiSym 17 c₀
    calc jacobiSym (p : ℤ) c₀
        = (jacobiSym 17 c₀ ^ 2) * jacobiSym (p : ℤ) c₀ := by
            rw [jacobiSym.sq_one hcop_17_c0, one_mul]
      _ = jacobiSym 17 c₀ * jacobiSym (17 * (p : ℤ)) c₀ := by
            rw [sq, mul_assoc, ← jacobiSym.mul_left]
      _ = jacobiSym 17 c₀ := by rw [hj_17p_c0, mul_one]
  rw [hj_p_eq, jacobiSym.quadratic_reciprocity_one_mod_four (a := 17) (by decide) hc₀_odd]
  -- Step 4: Reduce `J(c₀ | 17)` back to `J(b + 4 * a | 17) = J(a + 13 * b | 17)`!
  have hj2_17 : jacobiSym 2 17 = 1 := by
    have h28 : ((2 : ℤ) : ZMod 17) ^ 8 = 1 := by decide
    have h2_ne0 : ((2 : ℤ) : ZMod 17) ≠ 0 := by decide
    have hm1_ne1 : ((-1 : ℤ) : ZMod 17) ≠ 1 := by decide
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    have hpow : (jacobiSym 2 17 : ZMod 17) = ((2 : ℤ) : ZMod 17) ^ 8 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym 17 2, legendreSym.eq_pow 17 2]
    have hd := legendreSym.eq_one_or_neg_one 17 h2_ne0
    rw [jacobiSym.legendreSym.to_jacobiSym 17 2] at hd
    rcases hd with h1 | hm1
    · exact h1
    · exfalso; rw [hm1, h28] at hpow; exact hm1_ne1 hpow
  have hjneg1_17 : jacobiSym (-1) 17 = 1 := by
    rw [jacobiSym.at_neg_one (by decide : Odd 17)]; decide
  have hj_ba_17 : jacobiSym (b + 4 * a) 17 = jacobiSym (c₀ : ℤ) 17 := by
    have hna : jacobiSym (b + 4 * a) 17 = jacobiSym ((b + 4 * a).natAbs : ℤ) 17 := by
      rcases Int.natAbs_eq (b + 4 * a) with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        rw [show -(((b + 4 * a).natAbs : ℤ)) = (-1 : ℤ) * ((b + 4 * a).natAbs : ℤ) by ring,
          jacobiSym.mul_left, hjneg1_17, one_mul]
    rw [hna, hcm]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hj2_17, one_pow, one_mul]
  rw [← hj_ba_17]
  have hmod17 : (b + 4 * a) % 17 = (4 * (a + 13 * b)) % 17 := by omega
  rw [jacobiSym.mod_left' hmod17]
  have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
  rw [h4, jacobiSym.mul_left, jacobiSym.pow_left, hj2_17, one_pow, one_mul]

/-!
## Part B2: Polynomial Frobenius on `(ZMod p)[X]`, Jacobi Sum `J = -π`, & All-Split-Primes Deuring Trace
-/

private lemma qsym17PlusInv_mul_local :
    ∀ u v : ZMod 17, qsym17PlusInv (u * v) = qsym17PlusInv u * qsym17PlusInv v := by decide

private lemma qsym17PlusInv_inv_eq_star :
    ∀ v : ZMod 17, v ≠ 0 → qsym17PlusInv v⁻¹ = star (qsym17PlusInv v) := by decide

private lemma eps2p2iInvMod4_primary :
    ∀ ra rb : ZMod 4, rb.val % 2 = 0 → ra + rb = 1 → eps2p2iInvMod4 (ra, rb) = ⟨1, 0⟩ := by
  decide

private lemma mod2p2i_product_mem :
    ∀ (u v : GaussianInt),
      (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) →
      (v = ⟨1, 0⟩ ∨ v = ⟨-1, 0⟩) →
      let d := (u - 1) * (v - 1)
      ((d.re : ZMod 4), (d.im : ZMod 4)) = (0, 0) ∨
      ((d.re : ZMod 4), (d.im : ZMod 4)) = (2, 2) := by
  intro u v hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> decide

private lemma mod2p2i_unit_pin :
    ∀ (ra rb : ZMod 4) (u : GaussianInt),
      rb.val % 2 = 0 → ra + rb = 1 →
      (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) →
      (((u.re : ZMod 4) * ra - (u.im : ZMod 4) * rb + 1,
        (u.re : ZMod 4) * rb + (u.im : ZMod 4) * ra) = ((0 : ZMod 4), (0 : ZMod 4)) ∨
       ((u.re : ZMod 4) * ra - (u.im : ZMod 4) * rb + 1,
        (u.re : ZMod 4) * rb + (u.im : ZMod 4) * ra) = ((2 : ZMod 4), (2 : ZMod 4))) →
      u = ⟨-1, 0⟩ := by
  intro ra rb u hrb hrab hu hmem
  rcases hu with rfl | rfl | rfl | rfl
  · exfalso; revert ra rb hrb hrab hmem; decide
  · rfl
  · exfalso; revert ra rb hrb hrab hmem; decide
  · exfalso; revert ra rb hrb hrab hmem; decide

private lemma gauss_eq_zero_of_nat_mul {c : ℤ} (hc : c ≠ 0) {S : GaussianInt}
    (h : (⟨c, 0⟩ : GaussianInt) * S = 0) : S = 0 := by
  ext
  · have hr := congr_arg Zsqrtd.re h
    dsimp at hr ⊢
    have hr0 : c * S.re = 0 := by linarith
    exact (mul_eq_zero.mp hr0).resolve_left hc
  · have hi := congr_arg Zsqrtd.im h
    dsimp at hi ⊢
    have hi0 : c * S.im = 0 := by linarith
    exact (mul_eq_zero.mp hi0).resolve_left hc

private lemma gauss_eq_zero_of_unit_ne_one_mul {u S : GaussianInt}
    (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩)
    (hne : u ≠ 1) (h : S = u * S) : S = 0 := by
  have hkill : ((u - 1) * star (u - 1)) * S = 0 := by
    calc ((u - 1) * star (u - 1)) * S
        = star (u - 1) * (u * S - S) := by ring
      _ = 0 := by rw [← h, sub_self, mul_zero]
  rcases hu with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · have hc : ((⟨-1, 0⟩ - 1 : GaussianInt) * star (⟨-1, 0⟩ - 1)) = ⟨4, 0⟩ := by decide
    rw [hc] at hkill; exact gauss_eq_zero_of_nat_mul (by decide) hkill
  · have hc : ((⟨0, 1⟩ - 1 : GaussianInt) * star (⟨0, 1⟩ - 1)) = ⟨2, 0⟩ := by decide
    rw [hc] at hkill; exact gauss_eq_zero_of_nat_mul (by decide) hkill
  · have hc : ((⟨0, -1⟩ - 1 : GaussianInt) * star (⟨0, -1⟩ - 1)) = ⟨2, 0⟩ := by decide
    rw [hc] at hkill; exact gauss_eq_zero_of_nat_mul (by decide) hkill

private lemma mod2p2i_pair_add_closed :
    ∀ (px ps : ZMod 4 × ZMod 4),
      (px = (0, 0) ∨ px = (2, 2)) →
      (ps = (0, 0) ∨ ps = (2, 2)) →
      (px.1 + ps.1, px.2 + ps.2) = (0, 0) ∨ (px.1 + ps.1, px.2 + ps.2) = (2, 2) := by
  decide

private lemma qsym17Minus_sq_norm_le_one :
    ∀ v : ZMod 17, ((qsym17MinusInv v) ^ 2).re ^ 2 + ((qsym17MinusInv v) ^ 2).im ^ 2 ≤ 1 := by
  decide

private lemma qsym17Plus_star_norm_le_one :
    ∀ w : ZMod 17, (star (qsym17PlusInv w)).re ^ 2 + (star (qsym17PlusInv w)).im ^ 2 ≤ 1 := by
  decide

private lemma qsym17Minus_sq_star_mul_self :
    ∀ v : ZMod 17, v ≠ 0 → star ((qsym17MinusInv v) ^ 2) * (qsym17MinusInv v) ^ 2 = 1 := by
  decide

private lemma qsym17_unswap_helper :
    ∀ u v : ZMod 17, v ≠ 0 →
      star (star (qsym17PlusInv (u * v))) * (qsym17MinusInv v) ^ 2 =
        qsym17PlusInv u * qsym17MinusInv v := by
  decide

/-- Frobenius Gauss-sum power identity in `(ZMod p)[X]` modulo `X¹⁷ - 1`:
for any prime `p ≡ 1 (mod 4)` (`p ≠ 17`) and any ring homomorphism `ι : GaussianInt →+* ZMod p`,
`(ι ⟨-255, -136⟩) ^ ((p - 1) / 4) = ι (star (qsym17PlusInv (p : ZMod 17)))`. -/
private lemma frobenius_gauss_poly17 {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) (hp17 : p ≠ 17) (ι : GaussianInt →+* ZMod p) :
    (ι ⟨-255, -136⟩) ^ ((p - 1) / 4) = ι (star (qsym17PlusInv (p : ZMod 17))) := by
  have h1val : (1 : ZMod 17).val = 1 := rfl
  have hq1 : qsym17PlusInv 1 = 1 := by decide
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  let M : (ZMod p)[X] := Polynomial.X ^ 17 - 1
  have hX_mod : ∀ a : ℕ, M ∣ Polynomial.X ^ a - Polynomial.X ^ (a % 17) := by
    intro a
    have ha : a = 17 * (a / 17) + a % 17 := (Nat.div_add_mod a 17).symm
    have hrew : (Polynomial.X : (ZMod p)[X]) ^ a - Polynomial.X ^ (a % 17) =
        Polynomial.X ^ (a % 17) * ((Polynomial.X ^ 17) ^ (a / 17) - 1 ^ (a / 17)) := by
      conv_lhs => enter [1, 2]; rw [ha]
      rw [pow_add, pow_mul, one_pow]; ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ 17) 1 (a / 17)) _
  let toPoly : (ZMod 17 → ZMod p) → (ZMod p)[X] := fun f =>
    ∑ k : ZMod 17, Polynomial.C (f k) * Polynomial.X ^ k.val
  let convFp : (ZMod 17 → ZMod p) → (ZMod 17 → ZMod p) → (ZMod 17 → ZMod p) := fun f g k =>
    ∑ i : ZMod 17, f i * g (k - i)
  have hconv_dvd : ∀ f g : ZMod 17 → ZMod p,
      M ∣ toPoly f * toPoly g - toPoly (convFp f g) := by
    intro f g
    have h1 : toPoly f * toPoly g =
        ∑ i : ZMod 17, ∑ j : ZMod 17,
          Polynomial.C (f i * g j) * Polynomial.X ^ (i.val + j.val) := by
      dsimp [toPoly]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.C_mul, pow_add]; ring
    have h2 : toPoly (convFp f g) =
        ∑ i : ZMod 17, ∑ j : ZMod 17,
          Polynomial.C (f i * g j) * Polynomial.X ^ ((i + j).val) := by
      dsimp [toPoly, convFp]
      simp_rw [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_bij (fun k _ => k - i) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => sub_left_inj.mp h)
        (fun b _ => ⟨b + i, Finset.mem_univ _, add_sub_cancel_right b i⟩) fun k _ => ?_
      dsimp
      have hk : i + (k - i) = k := add_sub_cancel i k
      rw [hk]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub, ZMod.val_add i j]
    exact dvd_mul_of_dvd_right (hX_mod (i.val + j.val)) _
  let gp : ZMod 17 → ZMod p := fun k => ι (gaussG0 k)
  let Gp : (ZMod p)[X] := toPoly gp
  have hconv_map : ∀ f g : ZMod 17 → GaussianInt,
      convFp (fun k => ι (f k)) (fun k => ι (g k)) = fun k => ι (conv17G f g k) := by
    intro f g; ext k; dsimp [convFp, conv17G]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_mul ι _ _).symm
  let g2 := conv17G gaussG0 gaussG0
  let g3 := conv17G g2 gaussG0
  let g4 := conv17G g3 gaussG0
  let g5 := conv17G g4 gaussG0
  have hd2 : M ∣ Gp ^ 2 - toPoly (fun k => ι (g2 k)) := by
    rw [sq, ← hconv_map gaussG0 gaussG0]; exact hconv_dvd gp gp
  have hd3 : M ∣ Gp ^ 3 - toPoly (fun k => ι (g3 k)) := by
    have hsplit : Gp ^ 3 - toPoly (fun k => ι (g3 k)) =
        (Gp ^ 2 - toPoly (fun k => ι (g2 k))) * Gp +
          (toPoly (fun k => ι (g2 k)) * Gp - toPoly (fun k => ι (g3 k))) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hd2 Gp) ?_
    dsimp [g3, Gp, gp]; rw [← hconv_map g2 gaussG0]; exact hconv_dvd _ _
  have hd4 : M ∣ Gp ^ 4 - toPoly (fun k => ι (g4 k)) := by
    have hsplit : Gp ^ 4 - toPoly (fun k => ι (g4 k)) =
        (Gp ^ 3 - toPoly (fun k => ι (g3 k))) * Gp +
          (toPoly (fun k => ι (g3 k)) * Gp - toPoly (fun k => ι (g4 k))) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hd3 Gp) ?_
    dsimp [g4, Gp, gp]; rw [← hconv_map g3 gaussG0]; exact hconv_dvd _ _
  have hd5 : M ∣ Gp ^ 5 - Polynomial.C (ι ⟨-255, -136⟩) * Gp := by
    have hg5_eq : toPoly (fun k => ι (g5 k)) = Polynomial.C (ι ⟨-255, -136⟩) * Gp := by
      dsimp [toPoly, g5, Gp, gp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gaussG0_pow5_eq k, map_mul, Polynomial.C_mul, mul_assoc]
    rw [← hg5_eq]
    have hsplit : Gp ^ 5 - toPoly (fun k => ι (g5 k)) =
        (Gp ^ 4 - toPoly (fun k => ι (g4 k))) * Gp +
          (toPoly (fun k => ι (g4 k)) * Gp - toPoly (fun k => ι (g5 k))) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hd4 Gp) ?_
    dsimp [g5, Gp, gp]; rw [← hconv_map g4 gaussG0]; exact hconv_dvd _ _
  let α : ZMod p := ι ⟨-255, -136⟩
  have hd_iter : ∀ m : ℕ, M ∣ Gp ^ (4 * m + 1) - Polynomial.C (α ^ m) * Gp := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hsplit : Gp ^ (4 * (m + 1) + 1) - Polynomial.C (α ^ (m + 1)) * Gp =
            Gp ^ 4 * (Gp ^ (4 * m + 1) - Polynomial.C (α ^ m) * Gp) +
              Polynomial.C (α ^ m) * (Gp ^ 5 - Polynomial.C α * Gp) := by
          rw [pow_succ α, Polynomial.C_mul]
          have he : 4 * (m + 1) + 1 = 4 + (4 * m + 1) := by omega
          rw [he, pow_add]; ring
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right hd5 _)
  -- Frobenius `Gp ^ p`
  have hp_mod17 : (p : ZMod 17) ≠ 0 := by
    intro h0
    have hdvd : 17 ∣ p := (ZMod.natCast_eq_zero_iff p 17).mp h0
    exact hp17 ((Nat.dvd_prime hp.out).mp hdvd |>.resolve_left (by decide)).symm
  have hd_frob : M ∣ Gp ^ p - Polynomial.C (ι (star (qsym17PlusInv (p : ZMod 17)))) * Gp := by
    have hchar : Gp ^ p = ∑ k : ZMod 17, Polynomial.C (gp k) * Polynomial.X ^ (p * k.val) := by
      dsimp [Gp, toPoly]
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul, mul_comm k.val p]
    have hreindex :
        (∑ k : ZMod 17, Polynomial.C (gp k) * Polynomial.X ^ (((p : ZMod 17) * k).val)) =
          Polynomial.C (ι (star (qsym17PlusInv (p : ZMod 17)))) * Gp := by
      dsimp [Gp, toPoly]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => (p : ZMod 17) * k) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => mul_left_cancel₀ hp_mod17 h)
        (fun j _ => ⟨(p : ZMod 17)⁻¹ * j, Finset.mem_univ _, mul_inv_cancel_left₀ hp_mod17 j⟩)
        fun k _ => ?_
      have hk_eq : k = (p : ZMod 17)⁻¹ * ((p : ZMod 17) * k) :=
        (inv_mul_cancel_left₀ hp_mod17 k).symm
      have hgp_k : gp k =
          ι (star (qsym17PlusInv (p : ZMod 17))) * gp ((p : ZMod 17) * k) := by
        dsimp [gp, gaussG0]
        conv_lhs => rw [hk_eq]
        rw [qsym17PlusInv_mul_local, qsym17PlusInv_inv_eq_star _ hp_mod17, map_mul]
      dsimp
      rw [hgp_k, Polynomial.C_mul, mul_assoc]
    rw [hchar, ← hreindex, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← mul_sub]
    have hval_mod : ((p : ZMod 17) * k).val = (p * k.val) % 17 := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hval_mod]
    exact dvd_mul_of_dvd_right (hX_mod (p * k.val)) _
  -- Combine at `m = (p - 1) / 4` (`4 * m + 1 = p`)!
  have hm_eq : 4 * ((p - 1) / 4) + 1 = p := by omega
  have hd_m := hd_iter ((p - 1) / 4)
  rw [hm_eq] at hd_m
  let c : ZMod p := α ^ ((p - 1) / 4) - ι (star (qsym17PlusInv (p : ZMod 17)))
  have hd_diff : M ∣ toPoly (fun k => c * gp k) := by
    have hrew : toPoly (fun k => c * gp k) =
        (Gp ^ p - Polynomial.C (ι (star (qsym17PlusInv (p : ZMod 17)))) * Gp) -
          (Gp ^ p - Polynomial.C (α ^ ((p - 1) / 4)) * Gp) := by
      have hpt : ∀ k : ZMod 17,
          Polynomial.C (c * gp k) * Polynomial.X ^ k.val =
            Polynomial.C (α ^ ((p - 1) / 4)) * (Polynomial.C (gp k) * Polynomial.X ^ k.val) -
              Polynomial.C (ι (star (qsym17PlusInv (p : ZMod 17)))) *
                (Polynomial.C (gp k) * Polynomial.X ^ k.val) := fun k => by
        dsimp [c]; rw [sub_mul, map_sub, map_mul, map_mul]; ring
      dsimp [toPoly, Gp]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hrew]
    exact dvd_sub hd_frob hd_m
  rcases hd_diff with ⟨Q, hQ⟩
  have hcoeff_high : ∀ n : ℕ, 17 ≤ n → (toPoly (fun k => c * gp k)).coeff n = 0 := by
    intro n hn
    dsimp [toPoly]
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (by have := k.val_lt; omega), mul_zero]
  have hQ0 : Q = 0 := by
    by_contra hQ_ne
    let d := Q.natDegree
    have hhigh := hcoeff_high (d + 17) (by omega)
    rw [hQ] at hhigh
    dsimp [M] at hhigh
    have hexp : (Polynomial.X ^ 17 - 1) * Q = Q * Polynomial.X ^ 17 - Q := by ring
    have hc_1 : (Q * Polynomial.X ^ 17).coeff (d + 17) = Q.leadingCoeff := by
      rw [Polynomial.coeff_mul_X_pow]; rfl
    have hc_2 : Q.coeff (d + 17) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega)
    rw [hexp, Polynomial.coeff_sub, hc_1, hc_2, sub_zero] at hhigh
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hhigh
  rw [hQ0, mul_zero] at hQ
  have hc1 := congr_arg (fun P => P.coeff 1) hQ
  dsimp [toPoly] at hc1
  rw [Polynomial.finset_sum_coeff] at hc1
  change (∑ k : ZMod 17, (Polynomial.C (c * gp k) * Polynomial.X ^ k.val).coeff 1) = 0 at hc1
  have hsum1 : (∑ k : ZMod 17, (Polynomial.C (c * gp k) * Polynomial.X ^ k.val).coeff 1) =
      c * gp 1 := by
    rw [Finset.sum_eq_single (1 : ZMod 17)]
    · rw [h1val, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · intro k _ hk_ne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
      intro hval1
      exact hk_ne (ZMod.val_injective 17 (hval1.symm.trans h1val.symm))
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hsum1] at hc1
  have hgp1 : gp 1 = 1 := by
    dsimp [gp, gaussG0]
    rw [hq1, map_one]
  rw [hgp1, mul_one] at hc1
  exact sub_eq_zero.mp hc1

/-- Zero-sum of `x ^ k` over `ZMod p` for `1 ≤ k < p - 1`. -/
private lemma zmod_sum_pow_eq_zero {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    (∑ x : ZMod p, x ^ k) = 0 := by
  -- The polynomial `X ^ k - 1` has degree `k < p - 1`, so there exists `g ≠ 0` with `g ^ k ≠ 1`!
  have hex_g : ∃ g : ZMod p, g ≠ 0 ∧ g ^ k ≠ 1 := by
    by_contra hall
    push_neg at hall
    let P : (ZMod p)[X] := Polynomial.X ^ k - 1
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have hc := congr_arg (fun Q => Q.coeff 0) h0
      dsimp [P] at hc
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega),
        Polynomial.coeff_one_zero, zero_sub] at hc
      exact one_ne_zero (neg_eq_zero.mp hc)
    let S : Finset (ZMod p) := Finset.univ.erase 0
    have hsub : S ⊆ P.roots.toFinset := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      dsimp [P]
      simp [hall x hx0]
    have hcard_le : S.card ≤ P.roots.card :=
      le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le P.roots)
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hdeg_le : P.natDegree ≤ k := by
      dsimp [P]
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    have hS_card : S.card = p - 1 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  rcases hex_g with ⟨g, hg0, hgk⟩
  have hbij : (∑ x : ZMod p, x ^ k) = g ^ k * ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x _ => g * x) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel₀ hg0 h)
      (fun b _ => ⟨g⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left₀ hg0 b⟩)
      fun x _ => by dsimp; rw [mul_pow]
  have hsub0 : (g ^ k - 1) * (∑ x : ZMod p, x ^ k) = 0 := by
    calc (g ^ k - 1) * (∑ x : ZMod p, x ^ k)
        = g ^ k * (∑ x : ZMod p, x ^ k) - (∑ x : ZMod p, x ^ k) := by ring
      _ = 0 := sub_eq_zero.mpr hbij.symm
  exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hgk)

/-- Standalone split-prime evaluation `heckeCoeff17 p = 2 * (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩).re`
for `a² + b² = p`, `a` odd, `b` even, `0 < b`. -/
private lemma heckeCoeff17_split_prime_eq_two_re {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (p : ℤ)) (ha_odd : a % 2 ≠ 0) (hb_even : b % 2 = 0)
    (hb_pos : 0 < b) :
    heckeCoeff17 p = 2 * (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩).re := by
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; norm_num at ha_odd
  have hb_ne0 : b ≠ 0 := hb_pos.ne'
  let x₀ : ℕ := a.natAbs
  let y₀ : ℕ := b.natAbs
  have hx₀_pos : 1 ≤ x₀ := Int.natAbs_pos.mpr ha_ne0
  have hy₀_pos : 1 ≤ y₀ := Int.natAbs_pos.mpr hb_ne0
  have hxy₀ : x₀ ^ 2 + y₀ ^ 2 = p := by
    have hz : ((x₀ ^ 2 + y₀ ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      dsimp [x₀, y₀]; push_cast; rw [sq_abs, sq_abs, hab]
    exact_mod_cast hz
  have hx₀_odd : x₀ % 2 = 1 := by rcases Int.natAbs_eq a with h | h <;> omega
  have hy₀_even : y₀ % 2 = 0 := by rcases Int.natAbs_eq b with h | h <;> omega
  have hxy_ne : x₀ ≠ y₀ := by omega
  have htwo_sols : ∀ u v : ℕ, (u + 1) ^ 2 + v ^ 2 = p →
      (u = x₀ - 1 ∧ v = y₀) ∨ (u = y₀ - 1 ∧ v = x₀) := by
    intro u v huv
    have hp_pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have h1 : ((x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2) = (p : ℤ) := by exact_mod_cast hxy₀
    have h2 : ((u + 1 : ℤ) ^ 2 + (v : ℤ) ^ 2) = (p : ℤ) := by exact_mod_cast huv
    have hprod : (p : ℤ) ∣ ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) *
        ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) := by
      refine ⟨(y₀ : ℤ) ^ 2 - (v : ℤ) ^ 2, ?_⟩
      calc ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) *
            ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ))
          = (y₀ : ℤ) ^ 2 * ((u + 1 : ℤ) ^ 2 + (v : ℤ) ^ 2) -
              ((x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2) * (v : ℤ) ^ 2 := by ring
        _ = (p : ℤ) * ((y₀ : ℤ) ^ 2 - (v : ℤ) ^ 2) := by rw [h1, h2]; ring
    rcases hp_pz.dvd_or_dvd hprod with hplus | hminus
    · rcases hplus with ⟨k, hk⟩
      have hpos_s : 0 < (y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ) := by positivity
      have hcs : ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) ^ 2 ≤ (p : ℤ) ^ 2 := by
        have hlag : ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) ^ 2 +
            ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by
          calc ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) ^ 2 +
                ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) ^ 2
              = ((x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2) * ((u + 1 : ℤ) ^ 2 + (v : ℤ) ^ 2) := by ring
            _ = (p : ℤ) ^ 2 := by rw [h1, h2]; ring
        linarith [sq_nonneg ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ))]
      have hk1 : k = 1 := by
        rw [hk] at hpos_s hcs
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.out.pos
        have hk_pos : 0 < k := pos_of_mul_pos_right hpos_s hp_pos.le
        by_contra hkne1
        have hk_ge2 : 2 ≤ k := by omega
        have hk2 : 4 ≤ k ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hp_pos]
      rw [hk1, mul_one] at hk
      have hcs_eq : ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) ^ 2 = 0 := by
        calc ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) ^ 2
            = ((x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2) * ((u + 1 : ℤ) ^ 2 + (v : ℤ) ^ 2) -
                ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) ^ 2 := by ring
          _ = (p : ℤ) * (p : ℤ) - (p : ℤ) ^ 2 := by rw [h1, h2, hk]
          _ = 0 := by ring
      have hdiff0 : (x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ) = 0 :=
        eq_zero_of_pow_eq_zero hcs_eq
      have hu_eq : (p : ℤ) * (u + 1 : ℤ) = (p : ℤ) * (y₀ : ℤ) := by
        calc (p : ℤ) * (u + 1 : ℤ)
            = (x₀ : ℤ) * ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) +
                (y₀ : ℤ) * ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) := by
                  rw [← h1]; ring
          _ = (p : ℤ) * (y₀ : ℤ) := by rw [hdiff0, hk]; ring
      have hv_eq : (p : ℤ) * (v : ℤ) = (p : ℤ) * (x₀ : ℤ) := by
        calc (p : ℤ) * (v : ℤ)
            = (x₀ : ℤ) * ((y₀ : ℤ) * (u + 1 : ℤ) + (x₀ : ℤ) * (v : ℤ)) -
                (y₀ : ℤ) * ((x₀ : ℤ) * (u + 1 : ℤ) - (y₀ : ℤ) * (v : ℤ)) := by
                  rw [← h1]; ring
          _ = (p : ℤ) * (x₀ : ℤ) := by rw [hdiff0, hk]; ring
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hu' : (u + 1 : ℤ) = (y₀ : ℤ) := mul_left_cancel₀ hpz hu_eq
      have hv' : (v : ℤ) = (x₀ : ℤ) := mul_left_cancel₀ hpz hv_eq
      right; omega
    · rcases hminus with ⟨k, hk⟩
      have hpos : 0 < (x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ) := by positivity
      have hlag : ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) ^ 2 +
          ((x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by
        calc ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) ^ 2 +
              ((x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ)) ^ 2
            = ((x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2) * ((u + 1 : ℤ) ^ 2 + (v : ℤ) ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [h1, h2]; ring
      have hlt_p : ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) ^ 2 < (p : ℤ) ^ 2 := by
        have hpos2 : 0 < ((x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ)) ^ 2 := sq_pos_of_pos hpos
        linarith
      have hk0 : k = 0 := by
        rw [hk] at hlt_p
        by_contra hkne
        have hk2 : 1 ≤ k ^ 2 := by
          have : k ≤ -1 ∨ 1 ≤ k := by omega
          rcases this with h | h <;> nlinarith
        have hge : (p : ℤ) ^ 2 ≤ ((p : ℤ) * k) ^ 2 := by
          calc (p : ℤ) ^ 2 = 1 * (p : ℤ) ^ 2 := (one_mul _).symm
            _ ≤ k ^ 2 * (p : ℤ) ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
            _ = ((p : ℤ) * k) ^ 2 := by ring
        linarith
      rw [hk0, mul_zero] at hk
      rw [hk, zero_pow (by decide), zero_add] at hlag
      have hsum_p : (x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ) = (p : ℤ) :=
        (sq_eq_sq₀ hpos.le (Nat.cast_nonneg p)).mp hlag
      have hu_eq : (p : ℤ) * (u + 1 : ℤ) = (p : ℤ) * (x₀ : ℤ) := by
        calc (p : ℤ) * (u + 1 : ℤ)
            = (x₀ : ℤ) * ((x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ)) +
                (y₀ : ℤ) * ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) := by
                  rw [← h1]; ring
          _ = (p : ℤ) * (x₀ : ℤ) := by rw [hsum_p, hk]; ring
      have hv_eq : (p : ℤ) * (v : ℤ) = (p : ℤ) * (y₀ : ℤ) := by
        calc (p : ℤ) * (v : ℤ)
            = (y₀ : ℤ) * ((x₀ : ℤ) * (u + 1 : ℤ) + (y₀ : ℤ) * (v : ℤ)) -
                (x₀ : ℤ) * ((y₀ : ℤ) * (u + 1 : ℤ) - (x₀ : ℤ) * (v : ℤ)) := by
                  rw [← h1]; ring
          _ = (p : ℤ) * (y₀ : ℤ) := by rw [hsum_p, hk]; ring
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hu' : (u + 1 : ℤ) = (x₀ : ℤ) := mul_left_cancel₀ hpz hu_eq
      have hv' : (v : ℤ) = (y₀ : ℤ) := mul_left_cancel₀ hpz hv_eq
      left; omega
  unfold heckeCoeff17
  rw [← Finset.sum_product']
  have hsub_pair :
      ({(x₀ - 1, y₀), (y₀ - 1, x₀)} : Finset (ℕ × ℕ)) ⊆
        Finset.range (Nat.sqrt p) ×ˢ Finset.range (Nat.sqrt p + 1) := by
    intro q hq
    have hx_le : x₀ ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by rw [← hxy₀, sq]; omega)
    have hy_le : y₀ ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by rw [← hxy₀, sq y₀]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_product, Finset.mem_range]
    rcases hq with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub_pair (fun q _ hnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [if_neg]
    intro hsol
    rcases htwo_sols q.1 q.2 hsol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot.1 (Prod.ext h1 h2)
    · exact hnot.2 (Prod.ext h1 h2))]
  rw [Finset.sum_pair (fun heq => hxy_ne (by have := congr_arg Prod.snd heq; dsimp at this; omega))]
  dsimp only
  have hs1 : x₀ - 1 + 1 = x₀ := by omega
  have hs2 : y₀ - 1 + 1 = y₀ := by omega
  rw [hs1, hs2, if_pos hxy₀, if_pos (by rw [add_comm]; exact hxy₀)]
  have hpsi_re : ∀ γ : GaussianInt,
      (chi17Gauss (⟨0, 1⟩ * γ) * (⟨0, 1⟩ * γ)).re = (chi17Gauss γ * γ).re ∧
      (chi17Gauss (-γ) * (-γ)).re = (chi17Gauss γ * γ).re ∧
      (chi17Gauss (star γ) * star γ).re = (chi17Gauss γ * γ).re := by
    intro γ
    have hi : chi17Gauss (⟨0, 1⟩ * γ) * (⟨0, 1⟩ * γ) = chi17Gauss γ * γ :=
      (chi17Gauss_multiplicative_and_plaquette_laws.2.1 γ).2
    have hneg : (-γ : GaussianInt) = ⟨0, 1⟩ * (⟨0, 1⟩ * γ) := by ext <;> simp
    have hn : chi17Gauss (-γ) * (-γ) = chi17Gauss γ * γ := by
      rw [hneg, (chi17Gauss_multiplicative_and_plaquette_laws.2.1 _).2, hi]
    have hst : (chi17Gauss (star γ) * star γ).re = (chi17Gauss γ * γ).re := by
      rw [chi17Gauss_multiplicative_and_plaquette_laws.2.2.1 γ]
      have : (star (chi17Gauss γ) * star γ).re = (star (chi17Gauss γ * γ)).re := by
        rw [star_mul, mul_comm]
      rw [this]; rfl
    exact ⟨congr_arg Zsqrtd.re hi, congr_arg Zsqrtd.re hn, hst⟩
  have hy₀_eq : (y₀ : ℤ) = b := Int.natAbs_of_nonneg hb_pos.le
  have hterm1 : (chi17Gauss ⟨(x₀ : ℤ), (y₀ : ℤ)⟩ * ⟨(x₀ : ℤ), (y₀ : ℤ)⟩).re =
      (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩).re := by
    rw [hy₀_eq]
    rcases Int.natAbs_eq a with ha_eq | ha_eq
    · have hx : (x₀ : ℤ) = a := ha_eq.symm
      rw [hx]
    · have hx : (x₀ : ℤ) = -a := by
        have hneg : -a = -(-(a.natAbs : ℤ)) := congr_arg Neg.neg ha_eq
        rw [neg_neg] at hneg
        exact hneg.symm
      rw [hx]
      have : (⟨-a, b⟩ : GaussianInt) = -(star (⟨a, b⟩ : GaussianInt)) := by ext <;> simp
      rw [this, (hpsi_re (star ⟨a, b⟩)).2.1, (hpsi_re ⟨a, b⟩).2.2]
  have hterm2 : (chi17Gauss ⟨(y₀ : ℤ), (x₀ : ℤ)⟩ * ⟨(y₀ : ℤ), (x₀ : ℤ)⟩).re =
      (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩).re := by
    have hrot : (⟨(y₀ : ℤ), (x₀ : ℤ)⟩ : GaussianInt) =
        ⟨0, 1⟩ * star ⟨(x₀ : ℤ), (y₀ : ℤ)⟩ := by ext <;> simp
    rw [hrot, (hpsi_re _).1, (hpsi_re _).2.2, hterm1]
  rw [hterm1, hterm2]; ring

private lemma exists_primary_split_gaussianPrime {p : ℕ} [hp : Fact p.Prime] (hp1 : p % 4 = 1) :
    ∃ (a b : ℤ) (Ip : ZMod p) (ι : GaussianInt →+* ZMod p),
      a ^ 2 + b ^ 2 = (p : ℤ) ∧
      a % 2 ≠ 0 ∧
      b % 2 = 0 ∧
      (a + b) % 4 = 1 ∧
      b ≠ 0 ∧
      ¬ (p : ℤ) ∣ a ∧
      ¬ (p : ℤ) ∣ b ∧
      eps2p2iInvMod4 ((a : ZMod 4), (b : ZMod 4)) = ⟨1, 0⟩ ∧
      heckeCoeff17 p = 2 * (chi17Gauss ⟨a, b⟩ * ⟨a, b⟩).re ∧
      (b : ZMod p) ≠ 0 ∧
      Ip = -(a : ZMod p) * (b : ZMod p)⁻¹ ∧
      Ip ^ 2 = -1 ∧
      (∀ z : GaussianInt, ι z = (z.re : ZMod p) + (z.im : ZMod p) * Ip) ∧
      (∀ u v : GaussianInt,
        u.re ^ 2 + u.im ^ 2 ≤ 1 → v.re ^ 2 + v.im ^ 2 ≤ 1 → ι u = ι v → u = v) := by
  have hp_ge5 : 5 ≤ p := by have := hp.out.two_le; omega
  -- Step 1: Primary Gaussian prime `π = ⟨a, b⟩` with `a² + b² = p`, `b` even, `(a + b) % 4 = 1`
  rcases Nat.Prime.sq_add_sq (p := p) (by omega) with ⟨a₀, b₀, hab₀⟩
  have ha₀_pos : 0 < a₀ := by
    by_contra h0; have ha0 : a₀ = 0 := by omega
    rw [ha0, zero_pow (by decide), zero_add] at hab₀
    rcases (Nat.dvd_prime hp.out).mp ⟨b₀, by rw [← hab₀]; ring⟩ with rfl | rfl <;> nlinarith
  have hb₀_pos : 0 < b₀ := by
    by_contra h0; have hb0 : b₀ = 0 := by omega
    rw [hb0, zero_pow (by decide), add_zero] at hab₀
    rcases (Nat.dvd_prime hp.out).mp ⟨a₀, by rw [← hab₀]; ring⟩ with rfl | rfl <;> nlinarith
  have ha₀_lt : a₀ < p := by nlinarith
  have hb₀_lt : b₀ < p := by nlinarith
  let a₁ : ℤ := if a₀ % 2 = 1 then (a₀ : ℤ) else (b₀ : ℤ)
  let b : ℤ := if a₀ % 2 = 1 then (b₀ : ℤ) else (a₀ : ℤ)
  have hab₁ : a₁ ^ 2 + b ^ 2 = (p : ℤ) := by
    dsimp [a₁, b]; split_ifs <;> exact_mod_cast (by linarith : _ = p)
  have ha₁_odd : a₁ % 2 = 1 := by
    dsimp [a₁]; split_ifs with h
    · omega
    · have : (a₀ ^ 2 + b₀ ^ 2) % 2 = 1 := by rw [hab₀]; omega
      have ha2 : a₀ % 2 = 0 := by omega
      have hb2 : b₀ % 2 = 1 := by
        by_contra hb0'
        have hb2' : b₀ % 2 = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero ha2 with ⟨ka, rfl⟩
        rcases Nat.dvd_of_mod_eq_zero hb2' with ⟨kb, rfl⟩
        have : (2 * ka) ^ 2 + (2 * kb) ^ 2 = 2 * (2 * ka ^ 2 + 2 * kb ^ 2) := by ring
        omega
      omega
  have hb_even : b % 2 = 0 := by
    dsimp [b]; split_ifs with h
    · by_contra hb1
      have hb1' : b₀ % 2 = 1 := by omega
      have h1 : a₀ = 2 * (a₀ / 2) + 1 := by omega
      have h2 : b₀ = 2 * (b₀ / 2) + 1 := by omega
      have : (a₀ ^ 2 + b₀ ^ 2) % 4 = 2 := by rw [h1, h2]; ring_nf; omega
      rw [hab₀] at this; omega
    · omega
  let a : ℤ := if (a₁ + b) % 4 = 1 then a₁ else -a₁
  have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
    dsimp [a]; split_ifs <;> simp [hab₁]
  have ha_odd : a % 2 ≠ 0 := by dsimp [a]; split_ifs <;> omega
  have hab_mod4 : (a + b) % 4 = 1 := by dsimp [a]; split_ifs <;> omega
  have hb_ne0 : b ≠ 0 := by dsimp [b]; split_ifs <;> omega
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; norm_num at ha_odd
  have ha_na_lt : a.natAbs < p := by
    have ha2 : a ^ 2 < (p : ℤ) ^ 2 := by nlinarith [sq_pos_of_ne_zero hb_ne0]
    have hna2 : a.natAbs ^ 2 < p ^ 2 := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by push_cast; exact sq_abs a
      exact_mod_cast (this.symm ▸ ha2)
    nlinarith
  have hb_na_lt : b.natAbs < p := by
    have hb2 : b ^ 2 < (p : ℤ) ^ 2 := by nlinarith [sq_pos_of_ne_zero ha_ne0]
    have hnb2 : b.natAbs ^ 2 < p ^ 2 := by
      have : ((b.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 := by push_cast; exact sq_abs b
      exact_mod_cast (this.symm ▸ hb2)
    nlinarith
  have hp_nd_a : ¬ (p : ℤ) ∣ a := by
    intro hd
    have h1 : p ∣ a.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne0) h1; omega
  have hp_nd_b : ¬ (p : ℤ) ∣ b := by
    intro hd
    have h1 : p ∣ b.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb_ne0) h1; omega
  let π : GaussianInt := ⟨a, b⟩
  -- Check `eps2p2iInvMod4 ((a : ZMod 4), (b : ZMod 4)) = 1`
  have heps_pi : eps2p2iInvMod4 ((a : ZMod 4), (b : ZMod 4)) = ⟨1, 0⟩ := by
    apply eps2p2iInvMod4_primary
    · have hb_div : b = 2 * (b / 2) := by omega
      have hcast : (b : ZMod 4) = ((b % 4).toNat : ZMod 4) := by
        have hnn : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
        conv_lhs => rw [← Int.mul_ediv_add_emod b 4]
        have h40 : (4 : ZMod 4) = 0 := by decide
        have hto : ((b % 4).toNat : ℤ) = b % 4 := Int.toNat_of_nonneg hnn
        push_cast; rw [h40, zero_mul, zero_add, ← hto]; push_cast; rfl
      rw [hcast, ZMod.val_natCast]
      have hnn : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
      have hlt : b % 4 < 4 := Int.emod_lt_of_pos b (by decide)
      omega
    · have hsum : (a : ZMod 4) + (b : ZMod 4) = ((a + b : ℤ) : ZMod 4) := by push_cast; rfl
      rw [hsum]
      conv_lhs => rw [← Int.mul_ediv_add_emod (a + b) 4, hab_mod4]
      have h40 : (4 : ZMod 4) = 0 := by decide
      push_cast; rw [h40, zero_mul, zero_add]
  -- Evaluate `heckeCoeff17 p = 2 * (chi17Gauss π * π).re` directly from `heckeCoeff17_split_prime_eq_two_re`!
  have hb_pos : 0 < b := by dsimp [b]; split_ifs <;> positivity
  have hhecke_p : heckeCoeff17 p = 2 * (chi17Gauss π * π).re :=
    heckeCoeff17_split_prime_eq_two_re hab ha_odd hb_even hb_pos
  -- Step 2: Residue field homomorphism `ι : GaussianInt →+* ZMod p` with `ker ∋ π`
  have hb_modp_ne0 : (b : ZMod p) ≠ 0 :=
    fun h0 => hp_nd_b ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  let Ip : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹
  have hIp_sq : Ip ^ 2 = -1 := by
    dsimp [Ip]
    have hp0 : ((p : ℤ) : ZMod p) = 0 := by simp
    have hab_mod : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 := by rw [hab, hp0]
      simpa using this
    have ha2 : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hab_mod
    calc (-(a : ZMod p) * (b : ZMod p)⁻¹) ^ 2
        = (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by rw [mul_pow, neg_sq, inv_pow]
      _ = -(b : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by rw [ha2]
      _ = -1 := by rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb_modp_ne0)]
  let ι : GaussianInt →+* ZMod p :=
    { toFun := fun z => (z.re : ZMod p) + (z.im : ZMod p) * Ip
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun u v => by simp; ring
      map_mul' := fun u v => by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
          Int.cast_one]
        calc ((u.re : ZMod p) * v.re + -1 * u.im * v.im) +
              (u.re * v.im + u.im * v.re) * Ip
            = ((u.re : ZMod p) + u.im * Ip) * (v.re + v.im * Ip) -
                u.im * v.im * (Ip ^ 2 + 1) := by ring
          _ = ((u.re : ZMod p) + u.im * Ip) * (v.re + v.im * Ip) := by
                rw [hIp_sq]; ring }
  have hι_inj_unit : ∀ u v : GaussianInt,
      u.re ^ 2 + u.im ^ 2 ≤ 1 → v.re ^ 2 + v.im ^ 2 ≤ 1 → ι u = ι v → u = v := by
    intro u v hu hv huv
    have heq : (u.re : ZMod p) - (v.re : ZMod p) =
        -(((u.im : ZMod p) - (v.im : ZMod p)) * Ip) := by
      dsimp [ι] at huv
      linear_combination huv
    have hsq_mod : (((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [heq]
      calc (-(((u.im : ZMod p) - v.im) * Ip)) ^ 2 + ((u.im : ZMod p) - v.im) ^ 2
          = ((u.im : ZMod p) - v.im) ^ 2 * (Ip ^ 2 + 1) := by ring
        _ = 0 := by rw [hIp_sq]; ring
    have hdvd : (p : ℤ) ∣ (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsq_mod
    have hle4 : (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 ≤ 4 := by
      have hpar : (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 +
          ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) =
          2 * ((u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2)) := by ring
      linarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im + v.im)]
    have hnn : 0 ≤ (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by positivity
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      have hpk_nn : 0 ≤ (p : ℤ) * k := hk ▸ hnn
      have hpk_le4 : (p : ℤ) * k ≤ 4 := hk ▸ hle4
      have hp_ge5z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge5
      by_contra hkne
      rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with hneg | hpos
      · have : (p : ℤ) * k ≤ (p : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hneg (by linarith)
        linarith
      · have : (p : ℤ) * 1 ≤ (p : ℤ) * k :=
          mul_le_mul_of_nonneg_left hpos (by linarith)
        linarith
    rw [hk0, mul_zero] at hk
    have hr2 : (u.re - v.re) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u.im - v.im)]) (sq_nonneg _)
    have hi2 : (u.im - v.im) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u.re - v.re)]) (sq_nonneg _)
    ext
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr2)
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi2)
  exact ⟨a, b, Ip, ι, hab, ha_odd, hb_even, hab_mod4, hb_ne0, hp_nd_a, hp_nd_b, heps_pi,
    hhecke_p, hb_modp_ne0, rfl, hIp_sq, fun _ => rfl, hι_inj_unit⟩

private lemma exists_quartic_quadratic_chars_mod_p {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) (Ip : ZMod p) (hIp_sq : Ip ^ 2 = -1) (ι : GaussianInt →+* ZMod p)
    (hι_apply : ∀ z : GaussianInt, ι z = (z.re : ZMod p) + (z.im : ZMod p) * Ip)
    (hι_inj_unit : ∀ u v : GaussianInt,
      u.re ^ 2 + u.im ^ 2 ≤ 1 → v.re ^ 2 + v.im ^ 2 ≤ 1 → ι u = ι v → u = v) :
    ∃ (χ₄ χ₂ : ZMod p → GaussianInt),
      (∀ x : ZMod p, x ≠ 0 →
        χ₄ x = ⟨1, 0⟩ ∨ χ₄ x = ⟨-1, 0⟩ ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩) ∧
      (∀ x : ZMod p, (χ₄ x).re ^ 2 + (χ₄ x).im ^ 2 ≤ 1) ∧
      (∀ x : ZMod p, ι (χ₄ x) = x ^ ((p - 1) / 4)) ∧
      (∀ x y : ZMod p, χ₄ (x * y) = χ₄ x * χ₄ y) ∧
      χ₄ 1 = 1 ∧
      χ₄ 0 = 0 ∧
      (∀ x : ZMod p, x ≠ 0 → χ₄ x * star (χ₄ x) = 1 ∧ (χ₄ x) ^ 3 = star (χ₄ x)) ∧
      (∀ x : ZMod p, χ₂ x = (χ₄ x) ^ 2) ∧
      (∀ x : ZMod p, x ≠ 0 → χ₂ x = ⟨1, 0⟩ ∨ χ₂ x = ⟨-1, 0⟩) ∧
      (∀ x : ZMod p, (χ₂ x).im = 0 ∧ star (χ₂ x) = χ₂ x) ∧
      (∀ x y : ZMod p, χ₂ (x * y) = χ₂ x * χ₂ y) ∧
      χ₂ 1 = 1 ∧
      χ₂ 0 = 0 ∧
      (∀ x : ZMod p, x ≠ 0 → χ₂ x * χ₂ x = 1) ∧
      (∀ x : ZMod p, ι (χ₂ x) = x ^ ((p - 1) / 2)) ∧
      χ₂ (-1) = 1 ∧
      (∑ x : ZMod p, χ₄ x) = 0 ∧
      (∑ x : ZMod p, χ₂ x) = 0 := by
  have hp_ge5 : 5 ≤ p := by have := hp.out.two_le; omega
  -- Step 3: Quartic & quadratic characters `χ₄, χ₂ : ZMod p → GaussianInt`
  let m : ℕ := (p - 1) / 4
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have h4m : 4 * m = p - 1 := by dsimp [m]; omega
  have h2m : 2 * m = (p - 1) / 2 := by dsimp [m]; omega
  let χ₄ : ZMod p → GaussianInt := fun x =>
    if x = 0 then 0
    else if x ^ m = 1 then ⟨1, 0⟩
    else if x ^ m = -1 then ⟨-1, 0⟩
    else if x ^ m = Ip then ⟨0, 1⟩
    else ⟨0, -1⟩
  have hχ₄_cases : ∀ x : ZMod p, x ≠ 0 →
      χ₄ x = ⟨1, 0⟩ ∨ χ₄ x = ⟨-1, 0⟩ ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩ := by
    intro x hx; dsimp [χ₄]; rw [if_neg hx]
    split_ifs <;> simp
  have hχ₄_norm : ∀ x : ZMod p, (χ₄ x).re ^ 2 + (χ₄ x).im ^ 2 ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · dsimp [χ₄]; rw [if_pos hx]; norm_num
    · rcases hχ₄_cases x hx with h | h | h | h <;> rw [h] <;> norm_num
  have hι_χ₄ : ∀ x : ZMod p, ι (χ₄ x) = x ^ m := by
    intro x
    by_cases hx : x = 0
    · subst hx; dsimp [χ₄]; rw [if_pos rfl, map_zero, zero_pow (by omega)]
    · have hw4 : (x ^ m) ^ 4 = 1 := by
        rw [← pow_mul, mul_comm m 4, h4m]
        exact ZMod.pow_card_sub_one_eq_one hx
      have hfac : (x ^ m - 1) * (x ^ m + 1) * (x ^ m - Ip) * (x ^ m + Ip) = 0 := by
        calc (x ^ m - 1) * (x ^ m + 1) * (x ^ m - Ip) * (x ^ m + Ip)
            = ((x ^ m) ^ 2 - 1) * ((x ^ m) ^ 2 - Ip ^ 2) := by ring
          _ = (x ^ m) ^ 4 - 1 := by rw [hIp_sq]; ring
          _ = 0 := by rw [hw4, sub_self]
      dsimp [χ₄]; rw [if_neg hx]
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · have hw : x ^ m = 1 := sub_eq_zero.mp h1
            rw [if_pos hw, hw, hι_apply]; simp
          · have hw : x ^ m = -1 := eq_neg_of_add_eq_zero_left h2
            split_ifs with h_1
            · rw [h_1, hι_apply]; simp
            · rw [hw, hι_apply]; simp
        · have hw : x ^ m = Ip := sub_eq_zero.mp h3
          split_ifs with h_1 h_2
          · rw [h_1, hι_apply]; simp
          · rw [h_2, hι_apply]; simp
          · rw [hw, hι_apply]; simp
      · have hw : x ^ m = -Ip := eq_neg_of_add_eq_zero_left h4
        split_ifs with h_1 h_2 h_3
        · rw [h_1, hι_apply]; simp
        · rw [h_2, hι_apply]; simp
        · rw [h_3, hι_apply]; simp
        · rw [hw, hι_apply]; simp
  have hχ₄_mul : ∀ x y : ZMod p, χ₄ (x * y) = χ₄ x * χ₄ y := by
    intro x y
    apply hι_inj_unit _ _ (hχ₄_norm _)
    · have h1 := hχ₄_norm x; have h2 := hχ₄_norm y
      have hid : (χ₄ x * χ₄ y).re ^ 2 + (χ₄ x * χ₄ y).im ^ 2 =
          ((χ₄ x).re ^ 2 + (χ₄ x).im ^ 2) * ((χ₄ y).re ^ 2 + (χ₄ y).im ^ 2) := by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [hid]; nlinarith [sq_nonneg (χ₄ x).re, sq_nonneg (χ₄ x).im]
    · rw [map_mul, hι_χ₄, hι_χ₄, hι_χ₄, mul_pow]
  have hχ₄_one : χ₄ 1 = 1 := by
    apply hι_inj_unit _ _ (hχ₄_norm 1) (by decide)
    rw [hι_χ₄, one_pow, map_one]
  have hχ₄_zero : χ₄ 0 = 0 := by dsimp [χ₄]; rw [if_pos rfl]
  have hχ₄_unit_star : ∀ x : ZMod p, x ≠ 0 →
      χ₄ x * star (χ₄ x) = 1 ∧ (χ₄ x) ^ 3 = star (χ₄ x) := by
    intro x hx
    rcases hχ₄_cases x hx with h | h | h | h <;> (rw [h]; constructor <;> decide)
  let χ₂ : ZMod p → GaussianInt := fun x => (χ₄ x) ^ 2
  have hχ₂_cases : ∀ x : ZMod p, x ≠ 0 → χ₂ x = ⟨1, 0⟩ ∨ χ₂ x = ⟨-1, 0⟩ := by
    intro x hx
    dsimp [χ₂]
    rcases hχ₄_cases x hx with h | h | h | h <;> rw [h] <;>
      (first | exact Or.inl (by decide) | exact Or.inr (by decide))
  have hχ₂_im : ∀ x : ZMod p, (χ₂ x).im = 0 ∧ star (χ₂ x) = χ₂ x := by
    intro x
    by_cases hx : x = 0
    · dsimp [χ₂]; rw [hx, hχ₄_zero]; constructor <;> decide
    · rcases hχ₂_cases x hx with h | h <;> (rw [h]; constructor <;> decide)
  have hχ₂_mul : ∀ x y : ZMod p, χ₂ (x * y) = χ₂ x * χ₂ y := by
    intro x y; dsimp [χ₂]; rw [hχ₄_mul, mul_pow]
  have hχ₂_one : χ₂ 1 = 1 := by dsimp [χ₂]; rw [hχ₄_one, one_pow]
  have hχ₂_zero : χ₂ 0 = 0 := by dsimp [χ₂]; rw [hχ₄_zero]; decide
  have hχ₂_sq : ∀ x : ZMod p, x ≠ 0 → χ₂ x * χ₂ x = 1 := by
    intro x hx; rcases hχ₂_cases x hx with h | h <;> (rw [h]; decide)
  have hι_χ₂ : ∀ x : ZMod p, ι (χ₂ x) = x ^ ((p - 1) / 2) := by
    intro x; dsimp [χ₂]; rw [map_pow, hι_χ₄, ← pow_mul, mul_comm m 2, h2m]
  have hχ₂_neg1 : χ₂ (-1) = 1 := by
    apply hι_inj_unit _ _
    · rcases hχ₂_cases (-1) (by
        intro h0
        have : (1 : ZMod p) = 0 := neg_eq_zero.mp h0
        exact one_ne_zero this) with h | h <;> rw [h] <;> norm_num
    · norm_num
    · rw [hι_χ₂, ← h2m, pow_mul, neg_one_sq, one_pow, map_one]
  -- Character sums `∑ χ₄ = 0` and `∑ χ₂ = 0`!
  have hsum_χ₄ : (∑ x : ZMod p, χ₄ x) = 0 := by
    -- Pick `g` with `g ^ m ≠ 1` and `g ≠ 0` (since `m = (p - 1) / 4 < p - 1`)
    have hsum_ι : ι (∑ x : ZMod p, χ₄ x) = 0 := by
      rw [map_sum]
      simp_rw [hι_χ₄]
      exact zmod_sum_pow_eq_zero hm_pos (by dsimp [m]; omega)
    -- Wait: `(∑ χ₄ x)` might have large entries so `hι_inj_unit` doesn't directly apply; use `g` translation!
    have hex_g : ∃ g : ZMod p, g ≠ 0 ∧ χ₄ g ≠ 1 := by
      by_contra hall; push_neg at hall
      have hpow1 : (∑ x : ZMod p, x ^ m) = ((p - 1 : ℕ) : ZMod p) := by
        rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
          Finset.sum_insert (Finset.notMem_erase 0 _), zero_pow (by omega), zero_add]
        have h1 : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ m = 1 := by
          intro x hx
          rw [← hι_χ₄, hall x (Finset.mem_erase.mp hx).1, map_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
      rw [zmod_sum_pow_eq_zero hm_pos (by dsimp [m]; omega)] at hpow1
      have hp_sub : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hp_sub] at hpow1
      exact one_ne_zero (neg_eq_zero.mp hpow1.symm)
    rcases hex_g with ⟨g, hg0, hgk⟩
    have hbij : (∑ x : ZMod p, χ₄ x) = χ₄ g * ∑ x : ZMod p, χ₄ x := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun x _ => g * x) (fun _ _ => Finset.mem_univ _)
        (fun u _ v _ h => mul_left_cancel₀ hg0 h)
        (fun b _ => ⟨g⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left₀ hg0 b⟩)
        fun x _ => by dsimp only; rw [hχ₄_mul]
    exact gauss_eq_zero_of_unit_ne_one_mul (hχ₄_cases g hg0) hgk hbij
  have hsum_χ₂ : (∑ x : ZMod p, χ₂ x) = 0 := by
    have hex_g : ∃ g : ZMod p, g ≠ 0 ∧ χ₂ g = ⟨-1, 0⟩ := by
      by_contra hall; push_neg at hall
      have hpow1 : (∑ x : ZMod p, x ^ ((p - 1) / 2)) = ((p - 1 : ℕ) : ZMod p) := by
        rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
          Finset.sum_insert (Finset.notMem_erase 0 _), zero_pow (by omega), zero_add]
        have h1 : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ ((p - 1) / 2) = 1 := by
          intro x hx
          have hx0 := (Finset.mem_erase.mp hx).1
          have hχ1 : χ₂ x = ⟨1, 0⟩ := (hχ₂_cases x hx0).resolve_right (hall x hx0)
          rw [← hι_χ₂, hχ1]; exact map_one ι
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
      rw [zmod_sum_pow_eq_zero (by omega : 1 ≤ (p - 1) / 2) (by omega)] at hpow1
      have hp_sub : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hp_sub] at hpow1
      exact one_ne_zero (neg_eq_zero.mp hpow1.symm)
    rcases hex_g with ⟨g, hg0, hgk⟩
    have hbij : (∑ x : ZMod p, χ₂ x) = χ₂ g * ∑ x : ZMod p, χ₂ x := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun x _ => g * x) (fun _ _ => Finset.mem_univ _)
        (fun u _ v _ h => mul_left_cancel₀ hg0 h)
        (fun b _ => ⟨g⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left₀ hg0 b⟩)
        fun x _ => by dsimp only; rw [hχ₂_mul]
    exact gauss_eq_zero_of_unit_ne_one_mul (by right; left; exact hgk) (by rw [hgk]; decide) hbij
  exact ⟨χ₄, χ₂, hχ₄_cases, hχ₄_norm, hι_χ₄, hχ₄_mul, hχ₄_one, hχ₄_zero, hχ₄_unit_star,
    fun _ => rfl, hχ₂_cases, hχ₂_im, hχ₂_mul, hχ₂_one, hχ₂_zero, hχ₂_sq, hι_χ₂, hχ₂_neg1,
    hsum_χ₄, hsum_χ₂⟩

set_option maxHeartbeats 400000 in
private lemma jacobi_quartic_sum_eq_neg_pi {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (p : ℤ)) (hb_even : b % 2 = 0) (hab_mod4 : (a + b) % 4 = 1)
    (hp_nd_b : ¬ (p : ℤ) ∣ b) (hb_modp_ne0 : (b : ZMod p) ≠ 0)
    (Ip : ZMod p) (hIp_def : Ip = -(a : ZMod p) * (b : ZMod p)⁻¹)
    (ι : GaussianInt →+* ZMod p)
    (hι_apply : ∀ z : GaussianInt, ι z = (z.re : ZMod p) + (z.im : ZMod p) * Ip)
    (χ₄ χ₂ : ZMod p → GaussianInt)
    (hχ₄_cases : ∀ x : ZMod p, x ≠ 0 →
      χ₄ x = ⟨1, 0⟩ ∨ χ₄ x = ⟨-1, 0⟩ ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩)
    (hι_χ₄ : ∀ x : ZMod p, ι (χ₄ x) = x ^ ((p - 1) / 4))
    (hχ₄_mul : ∀ x y : ZMod p, χ₄ (x * y) = χ₄ x * χ₄ y)
    (hχ₄_one : χ₄ 1 = 1) (hχ₄_zero : χ₄ 0 = 0)
    (hχ₄_unit_star : ∀ x : ZMod p, x ≠ 0 → χ₄ x * star (χ₄ x) = 1 ∧ (χ₄ x) ^ 3 = star (χ₄ x))
    (hχ₂_def : ∀ x : ZMod p, χ₂ x = (χ₄ x) ^ 2)
    (hχ₂_cases : ∀ x : ZMod p, x ≠ 0 → χ₂ x = ⟨1, 0⟩ ∨ χ₂ x = ⟨-1, 0⟩)
    (hχ₂_im : ∀ x : ZMod p, (χ₂ x).im = 0 ∧ star (χ₂ x) = χ₂ x)
    (hχ₂_mul : ∀ x y : ZMod p, χ₂ (x * y) = χ₂ x * χ₂ y)
    (hχ₂_one : χ₂ 1 = 1) (hχ₂_zero : χ₂ 0 = 0)
    (hχ₂_sq : ∀ x : ZMod p, x ≠ 0 → χ₂ x * χ₂ x = 1)
    (hι_χ₂ : ∀ x : ZMod p, ι (χ₂ x) = x ^ ((p - 1) / 2))
    (hsum_χ₄ : (∑ x : ZMod p, χ₄ x) = 0)
    (hsum_χ₂ : (∑ x : ZMod p, χ₂ x) = 0) :
    (∑ t : ZMod p, χ₄ t * χ₂ (1 - t)) = -⟨a, b⟩ := by
  have hp_ge5 : 5 ≤ p := by have := hp.out.two_le; omega
  let m : ℕ := (p - 1) / 4
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have h2m : 2 * m = (p - 1) / 2 := by dsimp [m]; omega
  let π : GaussianInt := ⟨a, b⟩
  obtain ⟨J, hJ_def⟩ : ∃ J : GaussianInt, J = ∑ t : ZMod p, χ₄ t * χ₂ (1 - t) := ⟨_, rfl⟩
  rw [← hJ_def]
  -- 5a: `J * star J = ⟨p, 0⟩`
  have hJ_norm : J * star J = ⟨(p : ℤ), 0⟩ := by
    let S₀ : Finset (ZMod p) := Finset.univ.erase 0
    let S₀₁ : Finset (ZMod p) := S₀.erase 1
    have hJ_S₀ : J = ∑ t ∈ S₀, χ₄ t * χ₂ (1 - t) := by
      rw [hJ_def, ← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
        Finset.sum_insert (Finset.notMem_erase 0 _), hχ₄_zero, zero_mul, zero_add]
    have hstJ_S₀ : star J = ∑ t ∈ S₀, star (χ₄ t) * χ₂ (1 - t) := by
      rw [hJ_S₀]
      calc star (∑ t ∈ S₀, χ₄ t * χ₂ (1 - t))
          = ∑ t ∈ S₀, star (χ₄ t * χ₂ (1 - t)) :=
              map_sum (AddMonoidHom.mk' star fun _ _ => star_add _ _) _ _
        _ = ∑ t ∈ S₀, star (χ₄ t) * χ₂ (1 - t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [star_mul, (hχ₂_im (1 - t)).2]; ring
    rw [hstJ_S₀, hJ_S₀, Finset.sum_mul]
    have hswap :
        (∑ t₁ ∈ S₀, χ₄ t₁ * χ₂ (1 - t₁) * ∑ t₂ ∈ S₀, star (χ₄ t₂) * χ₂ (1 - t₂)) =
          ∑ t₂ ∈ S₀, ∑ t₁ ∈ S₀, (χ₄ t₁ * star (χ₄ t₂)) * (χ₂ (1 - t₁) * χ₂ (1 - t₂)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun t₁ _ => by ring
    rw [hswap]
    have hreind_r : ∀ t₂ ∈ S₀,
        (∑ t₁ ∈ S₀, (χ₄ t₁ * star (χ₄ t₂)) * (χ₂ (1 - t₁) * χ₂ (1 - t₂))) =
          ∑ r ∈ S₀, χ₄ r * (χ₂ (1 - r * t₂) * χ₂ (1 - t₂)) := by
      intro t₂ ht₂
      have ht₂0 : t₂ ≠ 0 := (Finset.mem_erase.mp ht₂).1
      symm
      refine Finset.sum_bij (fun r _ => r * t₂)
        (fun r hr => Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hr).1 ht₂0, Finset.mem_univ _⟩)
        (fun r₁ _ r₂ _ h => mul_right_cancel₀ ht₂0 h)
        (fun t₁ ht₁ => ⟨t₁ * t₂⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp ht₁).1 (inv_ne_zero ht₂0), Finset.mem_univ _⟩,
          inv_mul_cancel_right₀ ht₂0 t₁⟩)
        fun r _ => ?_
      dsimp only
      rw [hχ₄_mul, mul_assoc (χ₄ r), (hχ₄_unit_star t₂ ht₂0).1, mul_one]
    rw [Finset.sum_congr rfl hreind_r, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h1_mem_S₀ : (1 : ZMod p) ∈ S₀ := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase S₀ (fun r => χ₄ r * ∑ t₂ ∈ S₀, χ₂ (1 - r * t₂) * χ₂ (1 - t₂))
      h1_mem_S₀, show S₀.erase 1 = S₀₁ from rfl]
    have hr1_val :
        χ₄ 1 * (∑ t₂ ∈ S₀, χ₂ (1 - 1 * t₂) * χ₂ (1 - t₂)) = ⟨(p : ℤ) - 2, 0⟩ := by
      rw [hχ₄_one, one_mul, ← Finset.insert_erase h1_mem_S₀,
        Finset.sum_insert (Finset.notMem_erase 1 _)]
      simp only [one_mul, sub_self, hχ₂_zero, zero_mul, zero_add]
      have h1_each : ∀ t₂ ∈ S₀₁, χ₂ (1 - t₂) * χ₂ (1 - t₂) = 1 := fun t₂ ht₂ => by
        have ht₂_ne1 : t₂ ≠ 1 := (Finset.mem_erase.mp ht₂).1
        exact hχ₂_sq (1 - t₂) (sub_ne_zero.mpr ht₂_ne1.symm)
      rw [Finset.sum_congr rfl h1_each, Finset.sum_const,
        Finset.card_erase_of_mem h1_mem_S₀, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      ext
      · simp only [Zsqrtd.re_natCast]; omega
      · rfl
    have hr_other : ∀ r ∈ S₀₁,
        (∑ t₂ ∈ S₀, χ₂ (1 - r * t₂) * χ₂ (1 - t₂)) = -1 - χ₂ r := by
      intro r hr
      have hr_ne1 : r ≠ 1 := (Finset.mem_erase.mp hr).1
      have hr_ne0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h1mr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne1.symm
      rw [← Finset.insert_erase h1_mem_S₀, Finset.sum_insert (Finset.notMem_erase 1 _),
        sub_self, hχ₂_zero, mul_zero, zero_add]
      have hmob_eq : ∀ t₂ ∈ S₀₁,
          χ₂ (1 - r * t₂) * χ₂ (1 - t₂) = χ₂ (r + (1 - r) * (1 - t₂)⁻¹) := by
        intro t₂ ht₂
        have ht₂_ne1 : t₂ ≠ 1 := (Finset.mem_erase.mp ht₂).1
        have h1mt_ne : 1 - t₂ ≠ 0 := sub_ne_zero.mpr ht₂_ne1.symm
        have hχ2_inv : χ₂ (1 - t₂) = χ₂ ((1 - t₂)⁻¹) := by
          have hprod1 : χ₂ (1 - t₂) * χ₂ ((1 - t₂)⁻¹) = 1 := by
            rw [← hχ₂_mul, mul_inv_cancel₀ h1mt_ne, hχ₂_one]
          calc χ₂ (1 - t₂) = χ₂ (1 - t₂) * (χ₂ (1 - t₂) * χ₂ ((1 - t₂)⁻¹)) := by rw [hprod1, mul_one]
            _ = (χ₂ (1 - t₂) * χ₂ (1 - t₂)) * χ₂ ((1 - t₂)⁻¹) := by ring
            _ = χ₂ ((1 - t₂)⁻¹) := by rw [hχ₂_sq _ h1mt_ne, one_mul]
        rw [hχ2_inv, ← hχ₂_mul]
        congr 1
        have hlin : 1 - r * t₂ = r * (1 - t₂) + (1 - r) := by ring
        rw [hlin, add_mul, mul_assoc r, mul_inv_cancel₀ h1mt_ne, mul_one]
      rw [Finset.sum_congr rfl hmob_eq]
      let T_r : Finset (ZMod p) := (Finset.univ.erase 1).erase r
      have hbij_mob :
          (∑ t₂ ∈ S₀₁, χ₂ (r + (1 - r) * (1 - t₂)⁻¹)) = ∑ w ∈ T_r, χ₂ w := by
        refine Finset.sum_bij (fun t₂ _ => r + (1 - r) * (1 - t₂)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t₂ ht₂
          have ht₂_ne1 : t₂ ≠ 1 := (Finset.mem_erase.mp ht₂).1
          have ht₂_ne0 : t₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht₂).2).1
          have h1mt_ne : 1 - t₂ ≠ 0 := sub_ne_zero.mpr ht₂_ne1.symm
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro heq
            have : (1 - r) * (1 - t₂)⁻¹ = 0 := by linear_combination heq
            exact mul_ne_zero h1mr_ne (inv_ne_zero h1mt_ne) this
          · intro heq
            have h1 : (1 - r) * (1 - t₂)⁻¹ = 1 - r := by linear_combination heq
            have hinv1 : (1 - t₂)⁻¹ = 1 := mul_left_cancel₀ h1mr_ne (by linear_combination h1)
            have : 1 - t₂ = 1 := inv_eq_one.mp hinv1
            exact ht₂_ne0 (by linear_combination -this)
        · intro a ha b hb heq
          dsimp only at heq
          have ha1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
          have hb1 : 1 - b ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
          have h1 : (1 - r) * (1 - a)⁻¹ = (1 - r) * (1 - b)⁻¹ := by linear_combination heq
          have h2 : 1 - a = 1 - b := inv_inj.mp (mul_left_cancel₀ h1mr_ne h1)
          linear_combination -h2
        · intro w hw
          have hw_ner : w ≠ r := (Finset.mem_erase.mp hw).1
          have hw_ne1 : w ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwr_ne : w - r ≠ 0 := sub_ne_zero.mpr hw_ner
          let t₂ : ZMod p := 1 - (1 - r) * (w - r)⁻¹
          have h1mt : 1 - t₂ = (1 - r) * (w - r)⁻¹ := by dsimp only [t₂]; ring
          refine ⟨t₂, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            · intro ht1
              have : 1 - t₂ = 0 := sub_eq_zero.mpr ht1.symm
              rw [h1mt] at this
              exact mul_ne_zero h1mr_ne (inv_ne_zero hwr_ne) this
            · intro ht0
              have h1 : (1 - r) * (w - r)⁻¹ = 1 := by rw [← h1mt, ht0, sub_zero]
              have h2 : 1 - r = w - r := by
                have := congr_arg (· * (w - r)) h1
                dsimp only at this
                rwa [inv_mul_cancel_right₀ hwr_ne, one_mul] at this
              exact hw_ne1 (by linear_combination -h2)
          · dsimp only
            rw [h1mt, mul_inv_rev, inv_inv, mul_comm (w - r)]
            have hcancel : (1 - r) * ((1 - r)⁻¹ * (w - r)) = w - r :=
              mul_inv_cancel_left₀ h1mr_ne (w - r)
            rw [hcancel]; ring
      rw [hbij_mob]
      have hr_mem_e1 : r ∈ Finset.univ.erase (1 : ZMod p) :=
        Finset.mem_erase.mpr ⟨hr_ne1, Finset.mem_univ _⟩
      have htot : (∑ w : ZMod p, χ₂ w) = χ₂ 1 + (χ₂ r + ∑ w ∈ T_r, χ₂ w) := by
        rw [← Finset.insert_erase (Finset.mem_univ (1 : ZMod p)),
          Finset.sum_insert (Finset.notMem_erase 1 _),
          ← Finset.insert_erase hr_mem_e1,
          Finset.sum_insert (Finset.notMem_erase r _)]
      rw [hsum_χ₂, hχ₂_one] at htot
      linear_combination -htot
    rw [hr1_val]
    have hsum_S01 :
        (∑ r ∈ S₀₁, χ₄ r * (∑ t₂ ∈ S₀, χ₂ (1 - r * t₂) * χ₂ (1 - t₂))) = ⟨2, 0⟩ := by
      have hcongr :
          (∑ r ∈ S₀₁, χ₄ r * (∑ t₂ ∈ S₀, χ₂ (1 - r * t₂) * χ₂ (1 - t₂))) =
            ∑ r ∈ S₀₁, (-χ₄ r - star (χ₄ r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hr_other r hr]
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h3 : χ₄ r * χ₂ r = star (χ₄ r) := by
          rw [hχ₂_def r, show χ₄ r * (χ₄ r) ^ 2 = (χ₄ r) ^ 3 by ring]
          exact (hχ₄_unit_star r hr0).2
        calc χ₄ r * (-1 - χ₂ r) = -χ₄ r - χ₄ r * χ₂ r := by ring
          _ = -χ₄ r - star (χ₄ r) := by rw [h3]
      rw [hcongr]
      have hS01_χ4 : (∑ r ∈ S₀₁, χ₄ r) = -1 := by
        have htot : (∑ r : ZMod p, χ₄ r) = χ₄ 0 + (χ₄ 1 + ∑ r ∈ S₀₁, χ₄ r) := by
          rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
            Finset.sum_insert (Finset.notMem_erase 0 _),
            show Finset.univ.erase (0 : ZMod p) = S₀ from rfl,
            ← Finset.insert_erase h1_mem_S₀,
            Finset.sum_insert (Finset.notMem_erase 1 _)]
        rw [hsum_χ₄, hχ₄_zero, hχ₄_one, zero_add] at htot
        linear_combination -htot
      have hS01_st : (∑ r ∈ S₀₁, star (χ₄ r)) = -1 := by
        have hmap : (∑ r ∈ S₀₁, star (χ₄ r)) = star (∑ r ∈ S₀₁, χ₄ r) :=
          (map_sum (AddMonoidHom.mk' (star : GaussianInt → GaussianInt) fun _ _ => star_add _ _) _ _).symm
        rw [hmap, hS01_χ4]; decide
      calc (∑ r ∈ S₀₁, (-χ₄ r - star (χ₄ r)))
          = -(∑ r ∈ S₀₁, χ₄ r) - (∑ r ∈ S₀₁, star (χ₄ r)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        _ = -(-1) - (-1) := by rw [hS01_χ4, hS01_st]
        _ = ⟨2, 0⟩ := by decide
    rw [hsum_S01]
    ext <;> (simp only [Zsqrtd.re_add, Zsqrtd.im_add]; omega)
  -- 5b: `ι J = 0`, so `J = u * π` for a unit `u ∈ {1, -1, i, -i}`!
  have hιJ : ι J = 0 := by
    rw [hJ_def, map_sum]
    have hpoly : ∀ t : ZMod p, ι (χ₄ t * χ₂ (1 - t)) = t ^ m * (1 - t) ^ (2 * m) := fun t => by
      rw [map_mul, hι_χ₄, hι_χ₂, h2m]
    simp_rw [hpoly]
    have hexpand : ∀ t : ZMod p,
        t ^ m * (1 - t) ^ (2 * m) =
          ∑ j ∈ Finset.range (2 * m + 1),
            ((-1 : ZMod p) ^ j * (Nat.choose (2 * m) j : ZMod p)) * t ^ (m + j) := by
      intro t
      rw [show (1 - t : ZMod p) = -t + 1 by ring, add_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, show (-t : ZMod p) = (-1) * t by ring, mul_pow, pow_add]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.mul_sum]
    have hj_lt : j < 2 * m + 1 := Finset.mem_range.mp hj
    have hdeg_lo : 1 ≤ m + j := by omega
    have hdeg_hi : m + j < p - 1 := by omega
    rw [zmod_sum_pow_eq_zero hdeg_lo hdeg_hi, mul_zero]
  have hJ_div_pi : ∃ u : GaussianInt,
      (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) ∧ J = u * π := by
    rw [hι_apply J, hIp_def] at hιJ
    have hmul_b : ((b * J.re - a * J.im : ℤ) : ZMod p) = 0 := by
      push_cast
      have h1 := congr_arg (· * (b : ZMod p)) hιJ
      dsimp only at h1
      rw [zero_mul, add_mul, mul_assoc (J.im : ZMod p), mul_assoc (-(a : ZMod p)),
        inv_mul_cancel₀ hb_modp_ne0, mul_one] at h1
      linear_combination h1
    have hdvd_im : (p : ℤ) ∣ b * J.re - a * J.im :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmul_b
    rcases hdvd_im with ⟨v_neg, hv_neg⟩
    let v : ℤ := -v_neg
    have hv : a * J.im - b * J.re = (p : ℤ) * v := by dsimp only [v]; linarith
    have hp_pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hdvd_re : (p : ℤ) ∣ a * J.re + b * J.im := by
      have hmul : (p : ℤ) ∣ b * (a * J.re + b * J.im) := by
        refine ⟨J.im - a * v, ?_⟩
        calc b * (a * J.re + b * J.im)
            = (a ^ 2 + b ^ 2) * J.im - a * (a * J.im - b * J.re) := by ring
          _ = (p : ℤ) * J.im - a * ((p : ℤ) * v) := by rw [hab, hv]
          _ = (p : ℤ) * (J.im - a * v) := by ring
      exact (hp_pz.dvd_or_dvd hmul).resolve_left hp_nd_b
    rcases hdvd_re with ⟨u₀, hu₀⟩
    let u : GaussianInt := ⟨u₀, v⟩
    have hJ_eq : J = u * π := by
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      dsimp only [u, π]
      ext
      · simp only [Zsqrtd.re_mul]
        apply mul_left_cancel₀ hpz
        calc (p : ℤ) * J.re = (a ^ 2 + b ^ 2) * J.re := by rw [hab]
          _ = a * (a * J.re + b * J.im) - b * (a * J.im - b * J.re) := by ring
          _ = a * ((p : ℤ) * u₀) - b * ((p : ℤ) * v) := by rw [hu₀, hv]
          _ = (p : ℤ) * (u₀ * a + -1 * v * b) := by ring
      · simp only [Zsqrtd.im_mul]
        apply mul_left_cancel₀ hpz
        calc (p : ℤ) * J.im = (a ^ 2 + b ^ 2) * J.im := by rw [hab]
          _ = b * (a * J.re + b * J.im) + a * (a * J.im - b * J.re) := by ring
          _ = b * ((p : ℤ) * u₀) + a * ((p : ℤ) * v) := by rw [hu₀, hv]
          _ = (p : ℤ) * (u₀ * b + v * a) := by ring
    have hu_norm : u₀ ^ 2 + v ^ 2 = 1 := by
      have hJn := congr_arg Zsqrtd.re hJ_norm
      rw [hJ_eq] at hJn
      dsimp only [u, π] at hJn
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, star] at hJn
      have hfac : ((u₀ * a + -1 * v * b) * (u₀ * a + -1 * v * b) +
          -1 * (u₀ * b + v * a) * -(u₀ * b + v * a)) =
          (a ^ 2 + b ^ 2) * (u₀ ^ 2 + v ^ 2) := by ring
      rw [hfac, hab] at hJn
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
      linarith
    have hu_cases : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
      have hr : u₀ = -1 ∨ u₀ = 0 ∨ u₀ = 1 := by
        have : u₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
        have h1 : -1 ≤ u₀ := by nlinarith
        have h2 : u₀ ≤ 1 := by nlinarith
        omega
      have hi : v = -1 ∨ v = 0 ∨ v = 1 := by
        have : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u₀]
        have h1 : -1 ≤ v := by nlinarith
        have h2 : v ≤ 1 := by nlinarith
        omega
      dsimp only [u]
      rcases hr with hr1 | hr1 | hr1 <;> rcases hi with hi1 | hi1 | hi1 <;>
        (rw [hr1, hi1] at hu_norm ⊢; try norm_num at hu_norm; try simp)
    exact ⟨u, hu_cases, hJ_eq⟩
  rcases hJ_div_pi with ⟨u, hu_cases, hJ_eq⟩
  have hu_neg1 : u = ⟨-1, 0⟩ := by
    let S₀ : Finset (ZMod p) := Finset.univ.erase 0
    let S₀₁ : Finset (ZMod p) := S₀.erase 1
    have h1_mem_S₀ : (1 : ZMod p) ∈ S₀ := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    have hJ_S01 : J = ∑ t ∈ S₀₁, χ₄ t * χ₂ (1 - t) := by
      rw [hJ_def, ← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
        Finset.sum_insert (Finset.notMem_erase 0 _), hχ₄_zero, zero_mul, zero_add,
        show Finset.univ.erase (0 : ZMod p) = S₀ from rfl,
        ← Finset.insert_erase h1_mem_S₀,
        Finset.sum_insert (Finset.notMem_erase 1 _), sub_self, hχ₂_zero, mul_zero, zero_add]
    have hS01_χ4 : (∑ t ∈ S₀₁, χ₄ t) = -1 := by
      have htot : (∑ t : ZMod p, χ₄ t) = χ₄ 0 + (χ₄ 1 + ∑ t ∈ S₀₁, χ₄ t) := by
        rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
          Finset.sum_insert (Finset.notMem_erase 0 _),
          show Finset.univ.erase (0 : ZMod p) = S₀ from rfl,
          ← Finset.insert_erase h1_mem_S₀,
          Finset.sum_insert (Finset.notMem_erase 1 _)]
      rw [hsum_χ₄, hχ₄_zero, hχ₄_one, zero_add] at htot
      linear_combination -htot
    have hS01_χ2 : (∑ t ∈ S₀₁, χ₂ (1 - t)) = -1 := by
      have hbij1 : (∑ t ∈ S₀₁, χ₂ (1 - t)) = ∑ w ∈ S₀₁, χ₂ w := by
        refine Finset.sum_bij (fun t _ => 1 - t) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht
          have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ht1.symm, Finset.mem_univ _⟩⟩
          intro h; exact ht0 (by linear_combination -h)
        · intro x _ y _ h; dsimp only at h; linear_combination -h
        · intro w hw
          have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
          have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          refine ⟨1 - w, ?_, by dsimp only; ring⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hw1.symm, Finset.mem_univ _⟩⟩
          intro h; exact hw0 (by linear_combination -h)
      rw [hbij1]
      have htot : (∑ w : ZMod p, χ₂ w) = χ₂ 0 + (χ₂ 1 + ∑ w ∈ S₀₁, χ₂ w) := by
        rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
          Finset.sum_insert (Finset.notMem_erase 0 _),
          show Finset.univ.erase (0 : ZMod p) = S₀ from rfl,
          ← Finset.insert_erase h1_mem_S₀,
          Finset.sum_insert (Finset.notMem_erase 1 _)]
      rw [hsum_χ₂, hχ₂_zero, hχ₂_one, zero_add] at htot
      linear_combination -htot
    have hS01_1 : (∑ _t ∈ S₀₁, (1 : GaussianInt)) = ⟨(p : ℤ) - 2, 0⟩ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem_S₀,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      ext
      · simp only [Zsqrtd.re_natCast]; omega
      · rfl
    obtain ⟨D, hD_def⟩ : ∃ D : GaussianInt, D = ∑ t ∈ S₀₁, (χ₄ t - 1) * (χ₂ (1 - t) - 1) :=
      ⟨_, rfl⟩
    have hD_eq : D = J + ⟨(p : ℤ), 0⟩ := by
      have hexp : D = (∑ t ∈ S₀₁, χ₄ t * χ₂ (1 - t)) - (∑ t ∈ S₀₁, χ₄ t) -
          (∑ t ∈ S₀₁, χ₂ (1 - t)) + (∑ _t ∈ S₀₁, (1 : GaussianInt)) := by
        rw [hD_def]
        have hpt : ∀ t : ZMod p, (χ₄ t - 1) * (χ₂ (1 - t) - 1) =
            ((χ₄ t * χ₂ (1 - t) - χ₄ t) - χ₂ (1 - t)) + 1 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hexp, ← hJ_S01, hS01_χ4, hS01_χ2, hS01_1]
      have hconst : (-(-1 : GaussianInt) - (-1) + ⟨(p : ℤ) - 2, 0⟩) = ⟨(p : ℤ), 0⟩ := by
        have h2_eq : (-(-1 : GaussianInt) - (-1)) = ⟨2, 0⟩ := by decide
        rw [h2_eq]
        ext <;> (simp only [Zsqrtd.re_add, Zsqrtd.im_add]; omega)
      calc J - -1 - -1 + ⟨(p : ℤ) - 2, 0⟩
          = J + (-(-1) - (-1) + ⟨(p : ℤ) - 2, 0⟩) := by ring
        _ = J + ⟨(p : ℤ), 0⟩ := by rw [hconst]
    have hD_mod4 : ((D.re : ZMod 4), (D.im : ZMod 4)) = (0, 0) ∨
        ((D.re : ZMod 4), (D.im : ZMod 4)) = (2, 2) := by
      have hterm_mem : ∀ t ∈ S₀₁,
          let d := (χ₄ t - 1) * (χ₂ (1 - t) - 1)
          ((d.re : ZMod 4), (d.im : ZMod 4)) = (0, 0) ∨
          ((d.re : ZMod 4), (d.im : ZMod 4)) = (2, 2) := by
        intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        exact mod2p2i_product_mem (χ₄ t) (χ₂ (1 - t)) (hχ₄_cases t ht0)
          (hχ₂_cases (1 - t) (sub_ne_zero.mpr ht1.symm))
      have hclosed : ∀ (s : Finset (ZMod p)),
          (∀ t ∈ s,
            let d := (χ₄ t - 1) * (χ₂ (1 - t) - 1)
            ((d.re : ZMod 4), (d.im : ZMod 4)) = (0, 0) ∨
            ((d.re : ZMod 4), (d.im : ZMod 4)) = (2, 2)) →
          let S := ∑ t ∈ s, (χ₄ t - 1) * (χ₂ (1 - t) - 1)
          ((S.re : ZMod 4), (S.im : ZMod 4)) = (0, 0) ∨
          ((S.re : ZMod 4), (S.im : ZMod 4)) = (2, 2) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; left; simp
        | cons x s hx ih =>
            intro hs
            rw [Finset.sum_cons]
            have hx_m := hs x (Finset.mem_cons_self x s)
            have hs_m := ih (fun t ht => hs t (Finset.mem_cons.mpr (Or.inr ht)))
            dsimp only at hx_m hs_m ⊢
            simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
            exact mod2p2i_pair_add_closed _ _ hx_m hs_m
      rw [hD_def]
      exact hclosed S₀₁ hterm_mem
    have hp_mod4 : ((p : ℤ) : ZMod 4) = 1 := by
      change (p : ZMod 4) = 1
      have hdiv : p = 4 * (p / 4) + 1 := by omega
      have h40 : (4 : ZMod 4) = 0 := by decide
      conv_lhs => rw [hdiv]
      push_cast; rw [h40, zero_mul, zero_add]
    rw [hD_eq, hJ_eq] at hD_mod4
    dsimp only [π] at hD_mod4
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Int.cast_add, Int.cast_mul, Int.cast_neg,
      hp_mod4, add_zero, neg_one_mul] at hD_mod4
    have hneg_mul : ∀ x y z : ZMod 4, x + -y * z = x - y * z := fun _ _ _ => by ring
    rw [hneg_mul] at hD_mod4
    apply mod2p2i_unit_pin (a : ZMod 4) (b : ZMod 4) u _ _ hu_cases hD_mod4
    · have hcast : (b : ZMod 4) = ((b % 4).toNat : ZMod 4) := by
        have hnn : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
        conv_lhs => rw [← Int.mul_ediv_add_emod b 4]
        have h40 : (4 : ZMod 4) = 0 := by decide
        have hto : ((b % 4).toNat : ℤ) = b % 4 := Int.toNat_of_nonneg hnn
        push_cast; rw [h40, zero_mul, zero_add, ← hto]; push_cast; rfl
      rw [hcast, ZMod.val_natCast]
      have hnn : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
      have hlt : b % 4 < 4 := Int.emod_lt_of_pos b (by decide)
      omega
    · have hsum : (a : ZMod 4) + (b : ZMod 4) = ((a + b : ℤ) : ZMod 4) := by push_cast; rfl
      rw [hsum]
      conv_lhs => rw [← Int.mul_ediv_add_emod (a + b) 4, hab_mod4]
      have h40 : (4 : ZMod 4) = 0 := by decide
      push_cast; rw [h40, zero_mul, zero_add]
  rw [hJ_eq, hu_neg1]; dsimp only [π]; ext <;> simp

/-- **All-Split-Primes Deuring Frobenius Point-Count Identity (`p ≡ 1 mod 4`, `p ≠ 17`)**:
`heckeCoeff17 p = traceApE17 p = (p : ℤ) - Fintype.card (E17AffineFp p)`. -/
private lemma deuring_split_prime_trace {p : ℕ} [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) (hp17 : p ≠ 17) :
    heckeCoeff17 p = traceApE17 p := by
  have hp_ge5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hp2 : p ≠ 2 := by omega
  rcases exists_primary_split_gaussianPrime (p := p) hp1 with
    ⟨a, b, Ip, ι, hab, ha_odd, hb_even, hab_mod4, hb_ne0, hp_nd_a, hp_nd_b, heps_pi,
      hhecke_p, hb_modp_ne0, hIp_def, hIp_sq, hι_apply, hι_inj_unit⟩
  rcases exists_quartic_quadratic_chars_mod_p (p := p) hp1 Ip hIp_sq ι hι_apply hι_inj_unit with
    ⟨χ₄, χ₂, hχ₄_cases, hχ₄_norm, hι_χ₄, hχ₄_mul, hχ₄_one, hχ₄_zero, hχ₄_unit_star,
      hχ₂_def, hχ₂_cases, hχ₂_im, hχ₂_mul, hχ₂_one, hχ₂_zero, hχ₂_sq, hι_χ₂, hχ₂_neg1,
      hsum_χ₄, hsum_χ₂⟩
  let π : GaussianInt := ⟨a, b⟩
  let m : ℕ := (p - 1) / 4
  -- Step 4: Point count on `E17AffineFp p` via `J = ∑ t : ZMod p, χ₄ t * χ₂ (1 - t)`
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd; omega
  have h17_ne0 : (17 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp h0
    exact hp17 (((Nat.dvd_prime (by decide)).mp hd).resolve_left hp.out.ne_one)
  have hfiber_sq : ∀ w : ZMod p,
      ((Finset.univ.filter fun y : ZMod p => y ^ 2 = w).card : ℤ) = 1 + (χ₂ w).re := by
    intro w
    by_cases hw0 : w = 0
    · subst hw0
      rw [hχ₂_zero]
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
        ext y; simp
      rw [hset, Finset.card_singleton]; rfl
    · by_cases hsq : ∃ y₀ : ZMod p, y₀ ^ 2 = w
      · rcases hsq with ⟨y₀, rfl⟩
        have hy₀_ne : y₀ ≠ 0 := fun h => hw0 (by rw [h]; ring)
        have hχ2_val : χ₂ (y₀ ^ 2) = ⟨1, 0⟩ := by
          rw [sq, hχ₂_mul, hχ₂_sq y₀ hy₀_ne]; rfl
        rw [hχ2_val]
        have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = y₀ ^ 2) = {y₀, -y₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
        have hne_neg : y₀ ≠ -y₀ := by
          intro heq
          have : (2 : ZMod p) * y₀ = 0 := by linear_combination heq
          exact hy₀_ne ((mul_eq_zero.mp this).resolve_left h2_ne0)
        rw [hset, Finset.card_pair hne_neg]; rfl
      · push_neg at hsq
        have hemp : (Finset.univ.filter fun y : ZMod p => y ^ 2 = w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_filter] at hy
          exact hsq y hy.2
        have hχ2_val : χ₂ w = ⟨-1, 0⟩ := by
          rcases hχ₂_cases w hw0 with h1 | hm1
          · exfalso
            have hw_pow : w ^ (p / 2) = 1 := by
              have hdiv : (p - 1) / 2 = p / 2 := by omega
              rw [← hdiv, ← hι_χ₂, h1]; exact map_one ι
            rcases (ZMod.euler_criterion p hw0).mpr hw_pow with ⟨y₀, hy₀⟩
            exact hsq y₀ (by rw [sq, ← hy₀])
          · exact hm1
        rw [hemp, Finset.card_empty, hχ2_val]; rfl
  -- Count `E17AffineFp p` by fibers over `x : ZMod p`
  have hcard_fp : (Fintype.card (E17AffineFp p) : ℤ) =
      (p : ℤ) + ∑ u : ZMod p, (χ₂ (u ^ 3 - 17 * u)).re := by
    have hequiv : E17AffineFp p ≃
        { q : ZMod p × ZMod p // q.2 ∈ Finset.univ.filter fun y : ZMod p => y ^ 2 = q.1 ^ 3 - 17 * q.1 } :=
      { toFun := fun ⟨q, hq⟩ => ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
        invFun := fun ⟨q, hq⟩ => ⟨q, (Finset.mem_filter.mp hq).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsigma : E17AffineFp p ≃
        (u : ZMod p) × { y : ZMod p // y ∈ Finset.univ.filter fun y : ZMod p => y ^ 2 = u ^ 3 - 17 * u } :=
      { toFun := fun ⟨⟨u, y⟩, h⟩ => ⟨u, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
        invFun := fun ⟨u, ⟨y, h⟩⟩ => ⟨(u, y), (Finset.mem_filter.mp h).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr hsigma, Fintype.card_sigma, Nat.cast_sum]
    simp_rw [Fintype.card_coe, hfiber_sq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  -- Group `∑ u, χ₂ (u³ - 17 u)` by `s = u²`!
  have hsq_char_fiber : ∀ s : ZMod p,
      (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = s), χ₂ u) = χ₄ s + star (χ₄ s) := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0
      have hset : (Finset.univ.filter fun u : ZMod p => u ^ 2 = 0) = {0} := by
        ext u; simp
      rw [hset, Finset.sum_singleton, hχ₂_zero, hχ₄_zero, star_zero, add_zero]
    · by_cases hsq : ∃ u₀ : ZMod p, u₀ ^ 2 = s
      · rcases hsq with ⟨u₀, rfl⟩
        have hu₀_ne : u₀ ≠ 0 := fun h => hs0 (by rw [h]; ring)
        have hset : (Finset.univ.filter fun u : ZMod p => u ^ 2 = u₀ ^ 2) = {u₀, -u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
        have hne_neg : u₀ ≠ -u₀ := by
          intro heq
          have : (2 : ZMod p) * u₀ = 0 := by linear_combination heq
          exact hu₀_ne ((mul_eq_zero.mp this).resolve_left h2_ne0)
        have hneg_u : χ₂ (-u₀) = χ₂ u₀ := by
          rw [show (-u₀ : ZMod p) = (-1) * u₀ by ring, hχ₂_mul, hχ₂_neg1, one_mul]
        have hχ4_sq : χ₄ (u₀ ^ 2) = χ₂ u₀ := by
          rw [sq, hχ₄_mul, ← sq, ← hχ₂_def]
        rw [hset, Finset.sum_pair hne_neg, hneg_u, hχ4_sq, (hχ₂_im u₀).2]
      · push_neg at hsq
        have hemp : (Finset.univ.filter fun u : ZMod p => u ^ 2 = s) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu; rw [Finset.mem_filter] at hu; exact hsq u hu.2
        have hχ2_s : χ₂ s = ⟨-1, 0⟩ := by
          rcases hχ₂_cases s hs0 with h1 | hm1
          · exfalso
            have hs_pow : s ^ (p / 2) = 1 := by
              have hdiv : (p - 1) / 2 = p / 2 := by omega
              rw [← hdiv, ← hι_χ₂, h1]; exact map_one ι
            rcases (ZMod.euler_criterion p hs0).mpr hs_pow with ⟨u₀, hu₀⟩
            exact hsq u₀ (by rw [sq, ← hu₀])
          · exact hm1
        have hχ4_im : χ₄ s = ⟨0, 1⟩ ∨ χ₄ s = ⟨0, -1⟩ := by
          rcases hχ₄_cases s hs0 with h | h | h | h
          · exfalso; rw [hχ₂_def, h] at hχ2_s; revert hχ2_s; decide
          · exfalso; rw [hχ₂_def, h] at hχ2_s; revert hχ2_s; decide
          · exact Or.inl h
          · exact Or.inr h
        rw [hemp, Finset.sum_empty]
        rcases hχ4_im with h | h <;> (rw [h]; decide)
  obtain ⟨J, hJ_def⟩ : ∃ J : GaussianInt, J = ∑ t : ZMod p, χ₄ t * χ₂ (1 - t) := ⟨_, rfl⟩
  have hsum_jacobsthal :
      (∑ u : ZMod p, χ₂ (u ^ 3 - 17 * u)) = star (χ₄ 17) * J + χ₄ 17 * star J := by
    have hfac : ∀ u : ZMod p, χ₂ (u ^ 3 - 17 * u) = χ₂ u * χ₂ (u ^ 2 - 17) := fun u => by
      rw [← hχ₂_mul]; congr 1; ring
    simp_rw [hfac]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod p => u ^ 2)
      (fun _ _ => Finset.mem_univ _)]
    have hpull : ∀ s : ZMod p,
        (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = s), χ₂ u * χ₂ (u ^ 2 - 17)) =
          (χ₄ s + star (χ₄ s)) * χ₂ (s - 17) := by
      intro s
      have h1 :
          (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = s), χ₂ u * χ₂ (u ^ 2 - 17)) =
            ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = s), χ₂ u * χ₂ (s - 17) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
      rw [h1, ← Finset.sum_mul, hsq_char_fiber]
    simp_rw [hpull]
    -- Reindex `s = 17 * t`!
    have hreind :
        (∑ s : ZMod p, (χ₄ s + star (χ₄ s)) * χ₂ (s - 17)) =
          ∑ t : ZMod p, (χ₄ (17 * t) + star (χ₄ (17 * t))) * χ₂ (17 * t - 17) := by
      symm
      refine Finset.sum_bij (fun t _ => 17 * t) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => mul_left_cancel₀ h17_ne0 h)
        (fun s _ => ⟨(17 : ZMod p)⁻¹ * s, Finset.mem_univ _, mul_inv_cancel_left₀ h17_ne0 s⟩)
        fun _ _ => rfl
    rw [hreind]
    have h17_3 : χ₄ 17 * χ₂ 17 = star (χ₄ 17) := by
      rw [hχ₂_def, show χ₄ 17 * (χ₄ 17) ^ 2 = (χ₄ 17) ^ 3 by ring]
      exact (hχ₄_unit_star 17 h17_ne0).2
    have h17_3_st : star (χ₄ 17) * χ₂ 17 = χ₄ 17 := by
      calc star (χ₄ 17) * χ₂ 17 = star (χ₄ 17) * star (χ₂ 17) := by rw [(hχ₂_im 17).2]
        _ = star (χ₄ 17 * χ₂ 17) := by rw [star_mul]; ring
        _ = χ₄ 17 := by rw [h17_3, star_star]
    have hterm_t : ∀ t : ZMod p,
        (χ₄ (17 * t) + star (χ₄ (17 * t))) * χ₂ (17 * t - 17) =
          star (χ₄ 17) * (χ₄ t * χ₂ (1 - t)) +
            χ₄ 17 * star (χ₄ t * χ₂ (1 - t)) := by
      intro t
      have h17t : χ₂ (17 * t - 17) = χ₂ 17 * χ₂ (1 - t) := by
        have hrew : (17 : ZMod p) * t - 17 = 17 * ((-1) * (1 - t)) := by ring
        rw [hrew, hχ₂_mul, hχ₂_mul, hχ₂_neg1, one_mul]
      rw [h17t, hχ₄_mul, star_mul, star_mul, (hχ₂_im (1 - t)).2]
      calc (χ₄ 17 * χ₄ t + star (χ₄ t) * star (χ₄ 17)) * (χ₂ 17 * χ₂ (1 - t))
          = (χ₄ 17 * χ₂ 17) * (χ₄ t * χ₂ (1 - t)) +
              (star (χ₄ 17) * χ₂ 17) * (χ₂ (1 - t) * star (χ₄ t)) := by ring
        _ = star (χ₄ 17) * (χ₄ t * χ₂ (1 - t)) +
              χ₄ 17 * (χ₂ (1 - t) * star (χ₄ t)) := by rw [h17_3, h17_3_st]
    simp_rw [hterm_t, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hJ_def]
    congr 2
    have hst_sum : star (∑ t : ZMod p, χ₄ t * χ₂ (1 - t)) =
        ∑ t : ZMod p, star (χ₄ t * χ₂ (1 - t)) :=
      map_sum (AddMonoidHom.mk' star fun _ _ => star_add _ _) _ _
    rw [hst_sum]
  -- Step 5: Evaluate `J = -π`!
  have hJ_neg_pi : J = -π := by
    rw [hJ_def]
    exact jacobi_quartic_sum_eq_neg_pi hp1 hab hb_even hab_mod4 hp_nd_b hb_modp_ne0
      Ip hIp_def ι hι_apply χ₄ χ₂ hχ₄_cases hι_χ₄ hχ₄_mul hχ₄_one hχ₄_zero hχ₄_unit_star
      hχ₂_def hχ₂_cases hχ₂_im hχ₂_mul hχ₂_one hχ₂_zero hχ₂_sq hι_χ₂ hsum_χ₄ hsum_χ₂
  -- Step 6: Biquadratic reciprocity `star (χ₄ 17) = qsym17PlusInv (gaussMod17Plus π) * qsym17MinusInv (gaussMod17Minus π)`!
  have hrec17 :
      star (χ₄ 17) =
        qsym17PlusInv (gaussMod17Plus π) * qsym17MinusInv (gaussMod17Minus π) := by
    have hp_uv : (p : ZMod 17) = gaussMod17Plus π * gaussMod17Minus π := by
      dsimp only [gaussMod17Plus, gaussMod17Minus, π, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      have h17_0 : (17 : ZMod 17) = 0 := by decide
      have hab17 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 17) = (p : ZMod 17) := by
        rw [hab]; simp
      symm
      calc ((a : ZMod 17) + 4 * (b : ZMod 17)) * ((a : ZMod 17) + 13 * (b : ZMod 17))
          = ((a : ZMod 17) ^ 2 + (b : ZMod 17) ^ 2) +
              17 * ((a : ZMod 17) * (b : ZMod 17) + 3 * (b : ZMod 17) ^ 2) := by ring
        _ = ((a ^ 2 + b ^ 2 : ℤ) : ZMod 17) := by rw [h17_0, zero_mul, add_zero]; push_cast; rfl
        _ = (p : ZMod 17) := hab17
    have hp_mod17_ne0 : (p : ZMod 17) ≠ 0 := by
      intro h0
      have hd : 17 ∣ p := (ZMod.natCast_eq_zero_iff p 17).mp h0
      exact hp17 ((Nat.dvd_prime hp.out).mp hd |>.resolve_left (by decide)).symm
    have hv_ne0 : gaussMod17Minus π ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hp_uv
      exact hp_mod17_ne0 hp_uv
    have hv_eq_cast : ((a + 13 * b : ℤ) : ZMod 17) = gaussMod17Minus π := by
      dsimp only [gaussMod17Minus, π, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      push_cast; rfl
    have hv_cast_ne0 : ((a + 13 * b : ℤ) : ZMod 17) ≠ 0 := by
      rw [hv_eq_cast]; exact hv_ne0
    -- Relate `(ι ⟨1, -4⟩) ^ (2 * m)` in `ZMod p` to `jacobiSym (a + 13 * b) 17`!
    have h2m_div : 2 * m = p / 2 := by dsimp only [m]; omega
    have h1m4_eq : ι ⟨1, -4⟩ = (b : ZMod p)⁻¹ * ((b + 4 * a : ℤ) : ZMod p) := by
      rw [hι_apply, hIp_def]
      dsimp only
      push_cast
      calc (1 : ZMod p) + -4 * (-(a : ZMod p) * (b : ZMod p)⁻¹)
          = (b : ZMod p)⁻¹ * (b : ZMod p) + 4 * (a : ZMod p) * (b : ZMod p)⁻¹ := by
              rw [inv_mul_cancel₀ hb_modp_ne0]; ring
        _ = (b : ZMod p)⁻¹ * ((b : ZMod p) + 4 * (a : ZMod p)) := by ring
    have hpow_leg : ∀ x : ℤ, ((x : ZMod p)) ^ (2 * m) = (jacobiSym x p : ZMod p) := by
      intro x
      rw [h2m_div, ← legendreSym.eq_pow p x, jacobiSym.legendreSym.to_jacobiSym p x]
    have hjb_inv : ((jacobiSym b p : ZMod p))⁻¹ = (jacobiSym b p : ZMod p) := by
      have hleg := legendreSym.eq_one_or_neg_one p hb_modp_ne0
      rw [jacobiSym.legendreSym.to_jacobiSym p b] at hleg
      rcases hleg with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; push_cast; exact inv_neg_one
    have h1m4_pow :
        (ι ⟨1, -4⟩) ^ (2 * m) = ι ((qsym17MinusInv (gaussMod17Minus π)) ^ 2) := by
      rw [h1m4_eq, mul_pow, inv_pow, hpow_leg b, hpow_leg (b + 4 * a), hjb_inv]
      have hmul_j :
          (jacobiSym b p : ZMod p) * (jacobiSym (b + 4 * a) p : ZMod p) =
            (jacobiSym (a + 13 * b) 17 : ZMod p) := by
        rw [← Int.cast_mul,
          jacobi_reciprocity_17_split hp1 hp17 hab hb_even ha_odd hb_ne0 hp_nd_a hp_nd_b]
      rw [hmul_j, ← hv_eq_cast, qsym17Minus_sq_eq_jacobi (a + 13 * b) hv_cast_ne0, hι_apply]
      simp
    -- Combine with `frobenius_gauss_poly17` and lift via `hι_inj_unit`!
    have hfrob := frobenius_gauss_poly17 hp1 hp17 ι
    have halpha_pow :
        (ι ⟨-255, -136⟩) ^ m =
          ι (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2) := by
      rw [alpha17_gauss_eq, map_mul, map_pow, mul_pow, ← pow_mul, h1m4_pow]
      have h17_ι : ι ⟨17, 0⟩ = (17 : ZMod p) := by
        rw [hι_apply]; simp
      rw [h17_ι, ← hι_χ₄ 17, ← map_mul]
    change (ι ⟨-255, -136⟩) ^ m = _ at hfrob
    rw [halpha_pow, hp_uv] at hfrob
    have hnorm_l1 :
        (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2).re ^ 2 +
          (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2).im ^ 2 ≤ 1 := by
      have h1 := hχ₄_norm 17
      have h2 := qsym17Minus_sq_norm_le_one (gaussMod17Minus π)
      have hid :
          (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2).re ^ 2 +
            (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2).im ^ 2 =
          ((χ₄ 17).re ^ 2 + (χ₄ 17).im ^ 2) *
            (((qsym17MinusInv (gaussMod17Minus π)) ^ 2).re ^ 2 +
              ((qsym17MinusInv (gaussMod17Minus π)) ^ 2).im ^ 2) := by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [hid]; nlinarith [sq_nonneg (χ₄ 17).re, sq_nonneg (χ₄ 17).im]
    have hnorm_r1 :
        (star (qsym17PlusInv (gaussMod17Plus π * gaussMod17Minus π))).re ^ 2 +
          (star (qsym17PlusInv (gaussMod17Plus π * gaussMod17Minus π))).im ^ 2 ≤ 1 :=
      qsym17Plus_star_norm_le_one _
    have hgauss_eq :
        χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2 =
          star (qsym17PlusInv (gaussMod17Plus π * gaussMod17Minus π)) :=
      hι_inj_unit _ _ hnorm_l1 hnorm_r1 hfrob
    have hst := congr_arg (fun z => star z * (qsym17MinusInv (gaussMod17Minus π)) ^ 2) hgauss_eq
    dsimp only at hst
    have hst_lhs :
        star (χ₄ 17 * (qsym17MinusInv (gaussMod17Minus π)) ^ 2) *
            (qsym17MinusInv (gaussMod17Minus π)) ^ 2 =
          star (χ₄ 17) := by
      rw [star_mul, mul_comm (star (_ ^ 2)), mul_assoc,
        qsym17Minus_sq_star_mul_self _ hv_ne0, mul_one]
    rw [hst_lhs, qsym17_unswap_helper _ _ hv_ne0] at hst
    exact hst
  -- Step 7: Assemble `heckeCoeff17 p = traceApE17 p`!
  have hchi_pi : chi17Gauss π = star (χ₄ 17) := by
    unfold chi17Gauss
    have heps' : eps2p2iInvMod4 ((π.re : ZMod 4), (π.im : ZMod 4)) = 1 := heps_pi
    rw [heps', one_mul, hrec17]
  have hsum_re :
      (∑ u : ZMod p, (χ₂ (u ^ 3 - 17 * u)).re) = -heckeCoeff17 p := by
    have hmap_re :
        (∑ u : ZMod p, (χ₂ (u ^ 3 - 17 * u)).re) =
          (∑ u : ZMod p, χ₂ (u ^ 3 - 17 * u)).re :=
      (map_sum (AddMonoidHom.mk' (Zsqrtd.re : GaussianInt → ℤ) fun _ _ => rfl) _ _).symm
    rw [hmap_re, hsum_jacobsthal, hJ_neg_pi, ← hchi_pi]
    have hst_chi : χ₄ 17 = star (chi17Gauss π) := by
      rw [hchi_pi, star_star]
    rw [hst_chi]
    have hrew_prod :
        chi17Gauss π * -π + star (chi17Gauss π) * star (-π) =
          -(chi17Gauss π * π) - star (chi17Gauss π * π) := by
      rw [star_neg, star_mul]; ring
    rw [hrew_prod]
    have hre_st : ∀ w : GaussianInt, (-(w) - star w).re = -2 * w.re := fun w => by
      dsimp [star]; ring
    rw [hre_st (chi17Gauss π * π), hhecke_p]; ring
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  unfold traceApE17
  rw [if_neg (by push_neg; exact ⟨hp2, hp17⟩), hcard_fp, hsum_re]
  ring


/-- **Semantic Bridge 4**: `heckeCoeff17` satisfies the pure-Mathlib textbook Hasse–Weil Euler-product
specification `IsHasseWeilDirichletCoeffsE17`: coprime multiplicativity, vanishing at `2^(k+1)` and
`17^(k+1)`, Deuring Frobenius trace agreement `a_p = p - #E₁₇(𝔽_p)` across every good prime
`p ∉ {2, 17}`, and the Hasse–Weil Euler recurrence `a(p^(k+2)) = a_p a(p^(k+1)) - p a(p^k)`. -/
theorem isHasseWeilDirichletCoeffsE17_heckeCoeff17 :
    IsHasseWeilDirichletCoeffsE17 heckeCoeff17 := by
  refine ⟨by simp [heckeCoeff17],
    heckeCoeff17_and_5_deuring_trace_table.1.1,
    heckeCoeff17_coprime_mul,
    fun k => ⟨(heckeCoeff17_and_5_support_and_norm_le.1 (2 ^ (k + 1))
      (by rw [pow_succ']; omega)).1,
      by rw [pow_succ']; exact heckeCoeff17_mul_17 (17 ^ k)⟩,
    ?_⟩
  intro p hp_fact hp2 hp17
  have hp : p.Prime := hp_fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact (hp2 rfl).elim
    · rcases Nat.odd_iff.mp hodd with h2
      omega
  rcases hmod4 with hp1 | hp3
  · refine ⟨deuring_split_prime_trace hp1 hp17, fun k => ?_⟩
    have hr1 : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
    have hr2 : p * p ^ k = p ^ (k + 1) := by ring
    rw [hr1, (heckeCoeff17_split_prime_mul hp1 hp17).2 (p ^ k), hr2]
  · have ha0 : heckeCoeff17 p = 0 :=
      (heckeCoeff17_and_5_support_and_norm_le.1 p (by omega)).1
    have ht0 : traceApE17 p = 0 := by
      unfold traceApE17
      rw [if_neg (by push_neg; exact ⟨hp2, hp17⟩)]
      have hcard_eq : Fintype.card (E17AffineFp p) = Fintype.card (lemniscaticTwist17FpPoints p) :=
        Fintype.card_congr
          { toFun := fun q => ⟨q.1, q.2⟩
            invFun := fun q => ⟨q.1, q.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, (card_lemniscaticTwist17_inert_prime p hp3).2.1, sub_self]
    refine ⟨ha0.trans ht0.symm, fun k => ?_⟩
    have hr1 : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
    rw [hr1, (heckeCoeff17_inert_prime_mul hp3).2 (p ^ k), ha0, zero_mul, zero_sub]
    ring

/-!
## 5. Community-Vetted Unconditional Rank-`2` BSD Part I & `(1 / 2, 2)` Part II Ratio Enclosure Theorem
-/

/-- **Palomar / `Comparator` Community-Vetted Master Theorem**:
Discharges the pure-Mathlib target proposition `RankTwoBSDPartOneAndEnclosuresCM17` from
`ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean` with zero placeholders, zero custom axioms,
and foundational Lean axioms `[propext, Classical.choice, Quot.sound]` only. -/
theorem rankTwo_bsd_cm17_vetted : RankTwoBSDPartOneAndEnclosuresCM17 := by
  rcases unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17 with
    ⟨_, ⟨_, _, hmin_p⟩,
      ⟨_, _, hdiff1, hfe, _, hL0, hit1, hit2_eq, hit2_ne⟩,
      ⟨hΩ_lo, hΩ_hi, hR_lo, hR_hi, hrat_lo, hrat_hi, hsha_uniq⟩⟩
  refine ⟨⟨lemniscaticTwist17_globally_minimal_discriminant.1, hmin_p⟩,
    lemniscaticTwist17_unconditional_mordellWeil_equiv,
    heckeCoeff17,
    completedLambda17,
    neronTateHeight17,
    isHasseWeilDirichletCoeffsE17_heckeCoeff17,
    isCompletedHasseWeilLE17_completedLambda17,
    isNeronTateHeightE17_neronTateHeight17.1,
    ?_, ?_⟩
  · have hit2_im : (iteratedDeriv 2 completedLambda17 1).im = 0 := by
      rw [hit2_eq]; exact Complex.ofReal_im _
    have hit2_re : (iteratedDeriv 2 completedLambda17 1).re = completedLambda17Deriv2AtOne := by
      rw [hit2_eq]; exact Complex.ofReal_re _
    have hit2_pos : 0 < (iteratedDeriv 2 completedLambda17 1).re := by
      rw [hit2_re]; exact completedLambda17Deriv2_pos_and_shaOdd_eq_one.1
    exact ⟨hdiff1, hfe, hL0, hit1, hit2_ne, hit2_im, hit2_pos⟩
  · dsimp only
    have hit2_re : (iteratedDeriv 2 completedLambda17 1).re = completedLambda17Deriv2AtOne := by
      rw [hit2_eq]; exact Complex.ofReal_re _
    have hA_eq : Real.sqrt 9248 / (2 * Real.pi) = heckeScale17 := rfl
    have hdiv2 :
        (completedLambda17Deriv2AtOne / heckeScale17) / 2 =
          completedLambda17Deriv2AtOne / (2 * heckeScale17) := by
      ring
    erw [realPeriodIntegralE17_eq_lemniscaticTwist17RealPeriod,
      isNeronTateHeightE17_neronTateHeight17.2.2.2,
      hit2_re, hA_eq]
    refine ⟨hΩ_lo, hΩ_hi, hR_lo, hR_hi, ?_, ?_, hsha_uniq⟩
    · rwa [hdiv2]
    · rwa [hdiv2]

end

end RankTwoBSDCM17Vetting
