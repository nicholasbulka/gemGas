import ShtukaMultiplicity.ChenMobiusSwitchingEndgame_candidate
import ShtukaMultiplicity.ArtinHasseCrossPrimeTree_candidate
import ShtukaMultiplicity.EllipticBuiumJetsRankTwoPushforward_candidate
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Adelic Shtuka Calculus, Roughness-Free Jensen–Bernoulli Multiplicity Hierarchy, Convex Height-Share Envelope, Carry FTC, & Zero-Free Half-Plane of `C(s)`

> **STATUS: ACTIVE FRONTIER (Zero Placeholders, Zero Postulates, Zero Tensor Vocabulary)**

This module formalizes the analytic, differential, and adelic calculus of the shtuka prime ordinal
operator `f(n) = shtukaOrdinalf n = ∑_{p ∣ n} v_p(n) · (ln p / (p - 1))` and couples it directly to
the two-curve `(n - 1) f(n)` shtuka / Chen–Möbius endgame:

1. **Section 1 — Universal Roughness-Free Jensen–Bernoulli Multiplicity Hierarchy, Convex Height-Share
   Envelope, & `√(p + 2)` Two-Curve Möbius Locking**:
   - Strict convexity of the Bernoulli generating kernel `ψ(t) = t / (exp t - 1)` on `(0, ∞)` via its
     exact tangent inequality `ψ(t₀) + ψ'(t₀) (t - t₀) ≤ ψ(t)` (strict `<` whenever `t ≠ t₀`).
   - `shtukaOrdinalf_jensen_multiplicity_hierarchy`: for every `n ≥ 2` with `primeOmega n = r` (`r ≥ 1`),
     `(∑_{j = 0}^{r - 1} n^(j / r)) · ln n ≤ (n - 1) f(n)`, with equality **if and only if** `n = p^r`
     is a pure prime power (and strict `<` whenever `2 ≤ n.primeFactors.card`). This stratifies the
     composite shtuka branches cleanly above `n^(1 - 1 / r) ln n` (`√n ln n` for `P_2`, `n^(2 / 3) ln n`
     for `P_3`) with **zero** minimum-prime-factor roughness hypothesis.
   - `shtukaOrdinalf_roughnessFree_sqrt_mobius_locking` &
     `weighted_roughnessFree_sqrt_shtukaSeparator_bridge`: upgrades the squarefree `P_2` Möbius locking
     floor from `1 + p^η₀ · (1 + μ(p + 2)) / 2` to **`1 + √(p + 2) · (1 + μ(p + 2)) / 2`** without any
     roughness hypothesis, and extracts `≥ δ ∑ W_p` twin-prime mass from any average `√(X + 2)`
     shtuka-ordinate separator bound.
   - `shtukaHeightShare_convex_envelope` & `twoCurve_shtukaGraph_jensen_P3_of_siegelWalfisz`: expresses
     `ln n / f(n) = ∑_{p ∣ n} λ_p (p - 1)` as an exact convex combination of `p - 1`, proves the strict
     two-smallest-factor `P_3` gap `(q₁ q₂) ln n < (n - 1) f(n)` alongside
     `(n^(2 / 3) + n^(1 / 3) + 1) ln n < (n - 1) f(n)` on every squarefree `P_3`, and upgrades our
     level-half `SiegelWalfiszTheorem` `(p, P_3)` shtuka graph theorem accordingly.

2. **Section 2 — Exact Injectivity of `shtukaOrdinalf`, Pulled-Back Arithmetic Metric `d_f`,
   Constructive Prime-Power Density on `[0, ∞)`, & Algebraic Exponent `exp(f(n))`**:
   - `exp_shtukaOrdinalf_pow_nat_and_isAlgebraic`: proves `(exp(f(n)))^D ∈ ℕ_{≥ 1}` for
     `D = ∏_{p ∣ n} (p - 1)` and deduces `IsAlgebraic ℚ (Real.exp (shtukaOrdinalf n))`.
   - `shtukaOrdinalf_eq_iff`: proves `shtukaOrdinalf m = shtukaOrdinalf n ↔ m = n` for all `m, n ≥ 1`,
     plus the pulled-back metric `shtukaPulledMetric m n = |f(m) - f(n)|` with exact multiplicative
     translation invariance `d_f(a m, a n) = d_f(m, n)` (`a ≥ 1`).
   - `shtukaOrdinalf_primePow_dense_Ici_zero`: proves constructive density of `{f(p^k) | p prime, k ∈ ℕ}`
     across `[0, ∞)`.

3. **Section 3 — Complex Adelic Family `F_s : ℚ → ℂ`, Place-Cancellation Difference `H_{r, s}`,
   Shtuka–Mangoldt Möbius Inversion, Base-`p` Carry Calculus, Buium Jet Lowering, & Factorial FTC**:
   - Defines `adelicShtukaF (s : ℂ) (x : ℚ) : ℂ` (`F_0(x) = ln |x|` for `x ≠ 0` by the adelic product
     formula; `F_1(n) = f(n)`), proves exact place-`r` annihilation `H_{r, s}(r x) = H_{r, s}(x)` for
     `H_{r, s}(x) = F_s(x) - (r - 1) F_{s + 1}(x)`, links `-H_{n, 0}(n) = (n - 1) f(n) - ln n`, proves
     the semiprime opposite-sign flip `Re H_{q₂, 0}(q₁ q₂) < 0 < Re H_{q₁, 0}(q₁ q₂)` (`q₁ < q₂`),
     proves 1-parameter Shtuka–Mangoldt Möbius inversion, base-`p` digit-carry 1st/2nd finite
     differences, the two-step twin carry law, universal Buium jet valuation lowering
     `v_p(|δ_p(n)|) = v_p(n) - 1` (`p ∣ n`), and the Factorial Checkpoint FTC with strict universal
     one-sided deficit `∑_{n = 1}^X f(n) < C(1) · X` (`X ≥ 1`).

4. **Section 4 — Complex Limiting Factorial Mean `C(s)`, Convergence `F_s(N!) / N → C(s)`,
   Trigonometric Minorants, & Zero-Free Half-Plane `Re C(s) > 7 / 100` on `Re s ≥ 3 / 4`**:
   - Proves absolute convergence of `adelicMeanC s = ∑_p (ln p) / (p - 1)^(s + 1)` on `Re s > 0`,
     `adelicMeanC 1 = shtukaMeanDivisibilityConst`, convergence `F_s(N!) / N → C(s)` across `Re s > 0`,
     exact `{3, 5}`, `{3, 5, 17}`, and `{7, 13}` trigonometric minorants, and machine-checked
     zero-free positivity `(7 / 100 : ℝ) < (adelicMeanC s).re` (`adelicMeanC s ≠ 0`) for all
     `s : ℂ` with `(3 / 4 : ℝ) ≤ s.re`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Universal Roughness-Free Jensen–Bernoulli Multiplicity Hierarchy, Convex Height-Share Envelope, & `√(p + 2)` Möbius Locking
-/

/-- The Bernoulli generating kernel `ψ(t) = t / (exp t - 1)`, which evaluates at `t = ln p` (`p ≥ 2`)
to the shtuka prime weight `primeWeight p = ln p / (p - 1)`. -/
def shtukaBernoulliPsi (t : ℝ) : ℝ :=
  t / (Real.exp t - 1)

/-- Exact first derivative `ψ'(t) = (exp t - 1 - t · exp t) / (exp t - 1)^2` of `shtukaBernoulliPsi`. -/
def shtukaBernoulliPsiDeriv (t : ℝ) : ℝ :=
  (Real.exp t - 1 - t * Real.exp t) / (Real.exp t - 1) ^ (2 : ℕ)

/-- At every integer `p ≥ 2`, `shtukaBernoulliPsi (Real.log p)` equals `primeWeight p`. -/
theorem shtukaBernoulliPsi_log_nat {p : ℕ} (hp : 2 ≤ p) :
    shtukaBernoulliPsi (Real.log (p : ℝ)) = primeWeight p := by
  unfold shtukaBernoulliPsi primeWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [Real.exp_log hp_pos]

/-- Strict positivity of the numerator `(t - 2) exp t + t + 2` of `ψ''(t)` for every `t > 0`. -/
lemma shtukaBernoulliEta_pos {t : ℝ} (ht : 0 < t) :
    0 < (t - 2) * Real.exp t + t + 2 := by
  let η₁ : ℝ → ℝ := fun x => (x - 1) * Real.exp x + 1
  have hη₁_0 : η₁ 0 = 0 := by simp [η₁]
  have hη₁_deriv : ∀ x : ℝ, HasDerivAt η₁ (x * Real.exp x) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      convert (hasDerivAt_id' x).sub_const (1 : ℝ) using 1
    have hd2 : HasDerivAt (fun y : ℝ => (y - 1) * Real.exp y)
        (1 * Real.exp x + (x - 1) * Real.exp x) x :=
      hd1.mul (Real.hasDerivAt_exp x)
    convert hd2.add_const (1 : ℝ) using 1
    ring
  have hη₁_pos : ∀ x : ℝ, 0 < x → 0 < η₁ x := by
    intro x hx
    have hcont : ContinuousOn η₁ (Set.Icc 0 x) :=
      fun y _ => (hη₁_deriv y).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope η₁
      (fun y => y * Real.exp y) hx hcont (fun y _ => hη₁_deriv y)
    rw [hη₁_0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx)] at hslope
    have hc_pos : 0 < c * Real.exp c := mul_pos hc.1 (Real.exp_pos c)
    nlinarith [hslope, hc_pos]
  let η : ℝ → ℝ := fun x => (x - 2) * Real.exp x + x + 2
  have hη_0 : η 0 = 0 := by simp [η]
  have hη_deriv : ∀ x : ℝ, HasDerivAt η (η₁ x) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => y - 2) 1 x := by
      convert (hasDerivAt_id' x).sub_const (2 : ℝ) using 1
    have hd2 : HasDerivAt (fun y : ℝ => (y - 2) * Real.exp y)
        (1 * Real.exp x + (x - 2) * Real.exp x) x :=
      hd1.mul (Real.hasDerivAt_exp x)
    convert (hd2.add (hasDerivAt_id' x)).add_const (2 : ℝ) using 1
    dsimp [η₁]
    ring
  have hcont : ContinuousOn η (Set.Icc 0 t) :=
    fun y _ => (hη_deriv y).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope η η₁ ht hcont (fun y _ => hη_deriv y)
  rw [hη_0, sub_zero, sub_zero, eq_div_iff (ne_of_gt ht)] at hslope
  have hc_pos : 0 < η₁ c := hη₁_pos c hc.1
  have hηt_pos : 0 < η t := by nlinarith [hslope, hc_pos]
  simpa [η] using hηt_pos

lemma hasDerivAt_shtukaBernoulliPsi {t : ℝ} (ht : 0 < t) :
    HasDerivAt shtukaBernoulliPsi (shtukaBernoulliPsiDeriv t) t := by
  unfold shtukaBernoulliPsi shtukaBernoulliPsiDeriv
  have hexp_gt1 : 1 < Real.exp t := by simpa using Real.exp_lt_exp.mpr ht
  have hden_ne : Real.exp t - 1 ≠ 0 := by linarith
  have hden_deriv : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).sub_const (1 : ℝ) using 1
  convert (hasDerivAt_id' t).div hden_deriv hden_ne using 1
  ring

lemma hasDerivAt_shtukaBernoulliPsiDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt shtukaBernoulliPsiDeriv
      (Real.exp t * ((t - 2) * Real.exp t + t + 2) / (Real.exp t - 1) ^ (3 : ℕ)) t := by
  unfold shtukaBernoulliPsiDeriv
  have hexp_gt1 : 1 < Real.exp t := by simpa using Real.exp_lt_exp.mpr ht
  have hden_pos : 0 < Real.exp t - 1 := by linarith
  have hden_ne : Real.exp t - 1 ≠ 0 := ne_of_gt hden_pos
  have hden2_ne : (Real.exp t - 1) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hden_ne
  have hnum_deriv :
      HasDerivAt (fun y : ℝ => Real.exp y - 1 - y * Real.exp y) (-t * Real.exp t) t := by
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp t) t := by
      convert (Real.hasDerivAt_exp t).sub_const (1 : ℝ) using 1
    have h2 : HasDerivAt (fun y : ℝ => y * Real.exp y) (1 * Real.exp t + t * Real.exp t) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_exp t)
    convert h1.sub h2 using 1
    ring
  have hden_base : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).sub_const (1 : ℝ) using 1
  have hden2_deriv :
      HasDerivAt (fun y : ℝ => (Real.exp y - 1) ^ (2 : ℕ))
        (2 * (Real.exp t - 1) * Real.exp t) t := by
    convert hden_base.pow 2 using 1
    ring
  convert hnum_deriv.div hden2_deriv hden2_ne using 1
  field_simp
  ring

/-- `shtukaBernoulliPsiDeriv` is strictly increasing on `(0, ∞)`. -/
lemma shtukaBernoulliPsiDeriv_strictMono {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    shtukaBernoulliPsiDeriv u < shtukaBernoulliPsiDeriv v := by
  let ψ₂ : ℝ → ℝ := fun x =>
    Real.exp x * ((x - 2) * Real.exp x + x + 2) / (Real.exp x - 1) ^ (3 : ℕ)
  have hcont : ContinuousOn shtukaBernoulliPsiDeriv (Set.Icc u v) :=
    fun x hx =>
      (hasDerivAt_shtukaBernoulliPsiDeriv (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shtukaBernoulliPsiDeriv ψ₂ huv hcont
    (fun x hx => hasDerivAt_shtukaBernoulliPsiDeriv (lt_trans hu hx.1))
  have hc_pos : 0 < c := lt_trans hu hc.1
  have hexp_gt1 : 1 < Real.exp c := by simpa using Real.exp_lt_exp.mpr hc_pos
  have hψ₂_pos : 0 < ψ₂ c := by
    dsimp [ψ₂]
    exact div_pos (mul_pos (Real.exp_pos c) (shtukaBernoulliEta_pos hc_pos))
      (pow_pos (by linarith) 3)
  rw [eq_div_iff (by linarith : v - u ≠ 0)] at hslope
  have hdiff_pos : 0 < shtukaBernoulliPsiDeriv v - shtukaBernoulliPsiDeriv u := by
    nlinarith [hslope, hψ₂_pos, huv]
  linarith

/-- **Strict Supporting-Tangent Inequality for `ψ(t) = t / (exp t - 1)` on `(0, ∞)`**:
For all `t₀ > 0` and `t > 0`, `ψ(t₀) + ψ'(t₀) (t - t₀) ≤ ψ(t)`, with equality **if and only if**
`t = t₀`. -/
theorem shtukaBernoulliPsi_tangent_ineq {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (t - t₀) ≤ shtukaBernoulliPsi t ∧
    (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (t - t₀) = shtukaBernoulliPsi t ↔
      t = t₀) := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn shtukaBernoulliPsi (Set.Icc t t₀) :=
      fun x hx =>
        (hasDerivAt_shtukaBernoulliPsi (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shtukaBernoulliPsi
      shtukaBernoulliPsiDeriv hlt hcont
      (fun x hx => hasDerivAt_shtukaBernoulliPsi (lt_trans ht hx.1))
    have hmono : shtukaBernoulliPsiDeriv c < shtukaBernoulliPsiDeriv t₀ :=
      shtukaBernoulliPsiDeriv_strictMono (lt_trans ht hc.1) hc.2
    rw [eq_div_iff (by linarith : t₀ - t ≠ 0)] at hslope
    have hstrict :
        shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (t - t₀) < shtukaBernoulliPsi t := by
      have hprod : shtukaBernoulliPsiDeriv c * (t₀ - t) < shtukaBernoulliPsiDeriv t₀ * (t₀ - t) :=
        mul_lt_mul_of_pos_right hmono (by linarith)
      linarith
    exact ⟨le_of_lt hstrict, ⟨fun heq => absurd heq (ne_of_lt hstrict), fun h => absurd h (ne_of_lt hlt)⟩⟩
  · simp
  · have hcont : ContinuousOn shtukaBernoulliPsi (Set.Icc t₀ t) :=
      fun x hx =>
        (hasDerivAt_shtukaBernoulliPsi (lt_of_lt_of_le ht₀ hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shtukaBernoulliPsi
      shtukaBernoulliPsiDeriv hgt hcont
      (fun x hx => hasDerivAt_shtukaBernoulliPsi (lt_trans ht₀ hx.1))
    have hmono : shtukaBernoulliPsiDeriv t₀ < shtukaBernoulliPsiDeriv c :=
      shtukaBernoulliPsiDeriv_strictMono ht₀ hc.1
    rw [eq_div_iff (by linarith : t - t₀ ≠ 0)] at hslope
    have hstrict :
        shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (t - t₀) < shtukaBernoulliPsi t := by
      have hprod : shtukaBernoulliPsiDeriv t₀ * (t - t₀) < shtukaBernoulliPsiDeriv c * (t - t₀) :=
        mul_lt_mul_of_pos_right hmono (by linarith)
      linarith
    exact ⟨le_of_lt hstrict, ⟨fun heq => absurd heq (ne_of_lt hstrict), fun h => absurd h (ne_of_gt hgt)⟩⟩

/-- **Universal Roughness-Free Jensen–Bernoulli Multiplicity Hierarchy (`shtukaOrdinalf_jensen_multiplicity_hierarchy`)**:
For every integer `n ≥ 2` with total prime multiplicity `r = primeOmega n` (`1 ≤ r`):
1. `ln n / (n^(1 / r) - 1) ≤ shtukaOrdinalf n`;
2. `(∑_{j = 0}^{r - 1} n^(j / r)) · ln n ≤ (n - 1) · shtukaOrdinalf n`;
3. Equality holds in (1) or (2) **if and only if** `n = p^r` is a pure prime power (`∃ p, Nat.Prime p ∧ n = p^r`);
4. Whenever `n` has at least two distinct prime factors (`2 ≤ n.primeFactors.card`—in particular for
   every composite squarefree integer `n`), strict inequality `<` holds in both (1) and (2). -/
theorem shtukaOrdinalf_jensen_multiplicity_hierarchy {n : ℕ} (hn : 2 ≤ n) :
    let r : ℕ := primeOmega n
    1 ≤ r ∧
    Real.log (n : ℝ) / ((n : ℝ) ^ (1 / (r : ℝ)) - 1) ≤ shtukaOrdinalf n ∧
    (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n ∧
    (((∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) =
        ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n) ↔
      ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r) ∧
    (2 ≤ n.primeFactors.card →
      (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) <
        ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n) := by
  intro r
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  -- `r = primeOmega n ≥ 1` since `n.minFac ∈ n.factorization.support`
  have hmin_pr : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmin_mem : n.minFac ∈ n.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hmin_pr, Nat.minFac_dvd n, hn0⟩
  have hr_sum_nat : r = ∑ p ∈ n.factorization.support, n.factorization p := rfl
  have hr_ge1 : 1 ≤ r := by
    have h1 : 1 ≤ n.factorization n.minFac :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmin_mem)
    exact le_trans h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmin_mem)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hr_sum_real : (r : ℝ) = ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) := by
    exact_mod_cast hr_sum_nat
  -- Mean log prime factor `t₀ = ln n / r > 0`
  let t₀ : ℝ := Real.log (n : ℝ) / (r : ℝ)
  have ht₀_pos : 0 < t₀ := div_pos hlog_n_pos hr_pos
  let u : ℝ := (n : ℝ) ^ (1 / (r : ℝ))
  have hexp_t₀ : Real.exp t₀ = u := by
    dsimp [t₀, u]
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  have hu_gt1 : 1 < u := by
    rw [← hexp_t₀]
    simpa using Real.exp_lt_exp.mpr ht₀_pos
  have hu_sub_pos : 0 < u - 1 := by linarith
  -- Sum the supporting-tangent inequality across prime factors weighted by `v_p(n)`
  have hpsi_t₀ : (r : ℝ) * shtukaBernoulliPsi t₀ = Real.log (n : ℝ) / (u - 1) := by
    unfold shtukaBernoulliPsi
    rw [hexp_t₀]
    dsimp [t₀]
    field_simp
  have hcenter_zero :
      (∑ p ∈ n.factorization.support,
        (n.factorization p : ℝ) * (Real.log (p : ℝ) - t₀)) = 0 := by
    have hsplit :
        (∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (Real.log (p : ℝ) - t₀)) =
        (∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * Real.log (p : ℝ)) -
          (∑ p ∈ n.factorization.support, (n.factorization p : ℝ)) * t₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit, ← log_nat_eq_factorization_sum hn0, ← hr_sum_real]
    dsimp [t₀]
    rw [mul_div_cancel₀ _ hr_ne, sub_self]
  have hterm_le : ∀ p ∈ n.factorization.support,
      (n.factorization p : ℝ) *
          (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀)) ≤
        (n.factorization p : ℝ) * primeWeight p := by
    intro p hp
    have hp_pr : Nat.Prime p :=
      (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
    have hlog_p_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    rw [← shtukaBernoulliPsi_log_nat hp_pr.two_le]
    exact mul_le_mul_of_nonneg_left
      (shtukaBernoulliPsi_tangent_ineq ht₀_pos hlog_p_pos).1 (Nat.cast_nonneg _)
  have hsum_tangent :
      (∑ p ∈ n.factorization.support,
        (n.factorization p : ℝ) *
          (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀))) =
      Real.log (n : ℝ) / (u - 1) := by
    calc (∑ p ∈ n.factorization.support,
            (n.factorization p : ℝ) *
              (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀)))
        = (∑ p ∈ n.factorization.support, (n.factorization p : ℝ)) * shtukaBernoulliPsi t₀ +
            shtukaBernoulliPsiDeriv t₀ *
              (∑ p ∈ n.factorization.support,
                (n.factorization p : ℝ) * (Real.log (p : ℝ) - t₀)) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = (r : ℝ) * shtukaBernoulliPsi t₀ := by rw [← hr_sum_real, hcenter_zero, mul_zero, add_zero]
      _ = Real.log (n : ℝ) / (u - 1) := hpsi_t₀
  have hf_sum :
      shtukaOrdinalf n = ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * primeWeight p := rfl
  have hjensen_f : Real.log (n : ℝ) / (u - 1) ≤ shtukaOrdinalf n := by
    rw [← hsum_tangent, hf_sum]
    exact Finset.sum_le_sum hterm_le
  -- Geometric identity `(u - 1) * ∑_{j=0}^{r-1} n^(j/r) = n - 1`
  have hu_pow_j : ∀ j : ℕ, u ^ j = (n : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
    intro j
    dsimp [u]
    rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1
    ring
  have hgeom_id :
      (u - 1) * (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) = ((n - 1 : ℕ) : ℝ) := by
    have h1 : (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) = ∑ j ∈ Finset.range r, u ^ j :=
      Finset.sum_congr rfl fun j _ => (hu_pow_j j).symm
    have hgeom_u : ∀ k : ℕ, (u - 1) * (∑ j ∈ Finset.range k, u ^ j) = u ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [h1, hgeom_u r, hu_pow_j r, div_self hr_ne, Real.rpow_one, Nat.cast_sub (by omega), Nat.cast_one]
  have hn_sub_pos : 0 < ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hgeom_factor :
      (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) / (u - 1)) := by
    rw [← hgeom_id, mul_assoc, mul_div_assoc',
      mul_div_cancel₀ ((∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ))
        (ne_of_gt hu_sub_pos)]
  have hjensen_mult :
      (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n := by
    rw [hgeom_factor]
    exact mul_le_mul_of_nonneg_left hjensen_f (le_of_lt hn_sub_pos)
  -- Equality iff pure prime power `n = p ^ r`
  have heq_iff :
      ((∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) =
          ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ r := by
    constructor
    · intro heq
      rw [hgeom_factor] at heq
      have hf_eq : Real.log (n : ℝ) / (u - 1) = shtukaOrdinalf n :=
        mul_left_cancel₀ (ne_of_gt hn_sub_pos) heq
      rw [← hsum_tangent, hf_sum] at hf_eq
      -- Since each summand satisfies `lhs ≤ rhs`, equality of sums forces termwise equality
      have hterm_eq : ∀ p ∈ n.factorization.support,
          Real.log (p : ℝ) = t₀ := by
        intro p hp
        have hnot_lt :
            ¬ ((n.factorization p : ℝ) *
                (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀)) <
              (n.factorization p : ℝ) * primeWeight p) := by
          intro hlt
          have hsum_lt :
              (∑ q ∈ n.factorization.support,
                (n.factorization q : ℝ) *
                  (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (q : ℝ) - t₀))) <
              ∑ q ∈ n.factorization.support, (n.factorization q : ℝ) * primeWeight q :=
            Finset.sum_lt_sum hterm_le ⟨p, hp, hlt⟩
          exact ne_of_lt hsum_lt hf_eq
        have heq_p :
            (n.factorization p : ℝ) *
              (shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀)) =
            (n.factorization p : ℝ) * primeWeight p :=
          le_antisymm (hterm_le p hp) (not_lt.mp hnot_lt)
        have hexp_pos : (0 : ℝ) < (n.factorization p : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
        have hp_pr : Nat.Prime p :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
        have hlog_p_pos : 0 < Real.log (p : ℝ) :=
          Real.log_pos (by exact_mod_cast hp_pr.one_lt)
        have hpsi_eq :
            shtukaBernoulliPsi t₀ + shtukaBernoulliPsiDeriv t₀ * (Real.log (p : ℝ) - t₀) =
              shtukaBernoulliPsi (Real.log (p : ℝ)) := by
          rw [shtukaBernoulliPsi_log_nat hp_pr.two_le]
          exact mul_left_cancel₀ (ne_of_gt hexp_pos) heq_p
        exact (shtukaBernoulliPsi_tangent_ineq ht₀_pos hlog_p_pos).2.mp hpsi_eq
      -- Every prime `p ∈ n.factorization.support` equals `p₀ := n.minFac`
      let p₀ := n.minFac
      have hall_eq : ∀ p ∈ n.factorization.support, p = p₀ := by
        intro p hp
        have hp_pr : Nat.Prime p :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
        have hlog_eq : Real.log (p : ℝ) = Real.log (p₀ : ℝ) :=
          (hterm_eq p hp).trans (hterm_eq p₀ hmin_mem).symm
        have hexp_eq : (p : ℝ) = (p₀ : ℝ) := by
          rw [← Real.exp_log (by exact_mod_cast hp_pr.pos : (0 : ℝ) < (p : ℝ)),
            ← Real.exp_log (by exact_mod_cast hmin_pr.pos : (0 : ℝ) < (p₀ : ℝ)), hlog_eq]
        exact_mod_cast hexp_eq
      have hsupp_eq : n.factorization.support = {p₀} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => hall_eq p hp, fun hp_eq => hp_eq ▸ hmin_mem⟩
      have hr_eq_vp₀ : r = n.factorization p₀ := by
        rw [hr_sum_nat, hsupp_eq, Finset.sum_singleton]
      have hn_eq : n = p₀ ^ r := by
        have hprod := Nat.factorization_prod_pow_eq_self hn0
        unfold Finsupp.prod at hprod
        rw [hsupp_eq, Finset.prod_singleton, ← hr_eq_vp₀] at hprod
        exact hprod.symm
      exact ⟨p₀, hmin_pr, hn_eq⟩
    · rintro ⟨p, hp, hn_eq⟩
      have hu_eq_p : u = (p : ℝ) := by
        dsimp [u]
        rw [hn_eq, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)),
          mul_one_div_cancel hr_ne, Real.rpow_one]
      have hf_pr : shtukaOrdinalf n = Real.log (n : ℝ) / (u - 1) := by
        rw [hn_eq, shtukaOrdinalf_pow, shtukaOrdinalf_prime hp, Nat.cast_pow, Real.log_pow, hu_eq_p]
        unfold primeWeight
        ring
      rw [hgeom_factor, hf_pr]
  have hstrict_card :
      2 ≤ n.primeFactors.card →
        (∑ j ∈ Finset.range r, (n : ℝ) ^ ((j : ℝ) / (r : ℝ))) * Real.log (n : ℝ) <
          ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n := by
    intro hcard2
    refine lt_of_le_of_ne hjensen_mult fun heq => ?_
    obtain ⟨p, hp, hn_eq⟩ := heq_iff.mp heq
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [hn_eq, hk, Nat.primeFactors_pow_succ, hp.primeFactors, Finset.card_singleton] at hcard2
    omega
  exact ⟨hr_ge1, hjensen_f, hjensen_mult, heq_iff, hstrict_card⟩

/-- **Roughness-Free `√n` Semiprime & `n^(2/3)` `P_3` Specializations of the Jensen–Bernoulli Hierarchy**:
1. On **every** semiprime `n` (`2 ≤ n`, `primeOmega n = 2`), `(1 + √n) ln n ≤ (n - 1) f(n)`, with
   **strict `<`** whenever `Squarefree n` (`n = q₁ q₂`, `q₁ ≠ q₂`);
2. On **every** `P_3` triple `n` (`2 ≤ n`, `primeOmega n = 3`),
   `(1 + n^(1 / 3) + n^(2 / 3)) ln n ≤ (n - 1) f(n)`, with **strict `<`** whenever `Squarefree n`. -/
theorem shtukaOrdinalf_semiprime_and_P3_jensen_floors :
    (∀ {n : ℕ}, 2 ≤ n → primeOmega n = 2 →
      (1 + Real.sqrt (n : ℝ)) * Real.log (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n ∧
      (Squarefree n →
        (1 + Real.sqrt (n : ℝ)) * Real.log (n : ℝ) < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n)) ∧
    (∀ {n : ℕ}, 2 ≤ n → primeOmega n = 3 →
      (1 + (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ)) * Real.log (n : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n ∧
      (Squarefree n →
        (1 + (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ)) * Real.log (n : ℝ) <
          ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n)) := by
  refine ⟨?_, ?_⟩
  · intro n hn hom2
    rcases shtukaOrdinalf_jensen_multiplicity_hierarchy hn with ⟨_, _, hle, _, hstrict⟩
    rw [hom2] at hle hstrict
    have hrange2 :
        (∑ j ∈ Finset.range 2, (n : ℝ) ^ ((j : ℝ) / ((2 : ℕ) : ℝ))) = 1 + Real.sqrt (n : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Real.sqrt_eq_rpow]
    rw [hrange2] at hle hstrict
    refine ⟨hle, fun hsf => hstrict ?_⟩
    have hcard := primeOmega_eq_card_primeFactors_of_squarefree (by omega : 1 ≤ n) hsf
    omega
  · intro n hn hom3
    rcases shtukaOrdinalf_jensen_multiplicity_hierarchy hn with ⟨_, _, hle, _, hstrict⟩
    rw [hom3] at hle hstrict
    have hrange3 :
        (∑ j ∈ Finset.range 3, (n : ℝ) ^ ((j : ℝ) / ((3 : ℕ) : ℝ))) =
          1 + (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hrange3] at hle hstrict
    refine ⟨hle, fun hsf => hstrict ?_⟩
    have hcard := primeOmega_eq_card_primeFactors_of_squarefree (by omega : 1 ≤ n) hsf
    omega

/-- **Roughness-Free `√(p + 2)` Two-Sided Möbius Locking on Squarefree `P_2` (`shtukaOrdinalf_roughnessFree_sqrt_mobius_locking`)**:
Upgrades `shtukaOrdinalf_mobius_locking_on_squarefree_P2` by removing any `(p : ℝ)^η₀ < (p + 2).minFac`
hypothesis and strengthening the semiprime jump floor to `Real.sqrt (p + 2)`:
for **every** prime `p` with `Squarefree (p + 2)` and `primeOmega (p + 2) ≤ 2`,
1. `1 + √(p + 2) · ((1 + μ(p + 2)) / 2) ≤ (p + 1) f(p + 2) / ln(p + 2) ≤ 1 + (p + 2) · ((1 + μ(p + 2)) / 2)`;
2. When `TwinPrimePair p` holds, all three quantities equal `1`; when `¬ Nat.Prime (p + 2)`, both
   inequalities are **strict `<`**. -/
theorem shtukaOrdinalf_roughnessFree_sqrt_mobius_locking
    {p : ℕ} (_hp : Nat.Prime p) (hp2_sf : Squarefree (p + 2))
    (hp_omega2 : primeOmega (p + 2) ≤ 2) :
    1 + Real.sqrt ((p + 2 : ℕ) : ℝ) * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) ≤
        (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ∧
      (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ≤
        1 + ((p + 2 : ℕ) : ℝ) * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) ∧
      (¬ Nat.Prime (p + 2) →
        1 + Real.sqrt ((p + 2 : ℕ) : ℝ) <
            (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ∧
          (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) <
            1 + ((p + 2 : ℕ) : ℝ)) := by
  have hp2_ge2 : 2 ≤ p + 2 := by omega
  rcases mobius_dichotomy_on_squarefree_P2 hp2_ge2 hp2_sf hp_omega2 with ⟨_, _, hsemi, _⟩
  rw [hsemi]
  have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
  by_cases hp2_pr : Nat.Prime (p + 2)
  · rw [if_pos hp2_pr, mul_zero, mul_zero, add_zero]
    have hrail : (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) = 1 := by
      rw [shtukaOrdinalf_prime hp2_pr]
      unfold primeWeight
      have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrail]
    exact ⟨le_rfl, le_rfl, fun h => absurd hp2_pr h⟩
  · rw [if_neg hp2_pr, mul_one, mul_one]
    obtain ⟨q₁, q₂, hq₁, hq₂, hlt, _, hp2_eq⟩ :=
      squarefree_semiprime_factorization hp2_ge2 hp2_sf hp2_pr hp_omega2
    have hom_eq2 : primeOmega (p + 2) = 2 := by
      rw [hp2_eq, primeOmega_mul hq₁.ne_zero hq₂.ne_zero, primeOmega_prime hq₁, primeOmega_prime hq₂]
    have hlo_strict := (shtukaOrdinalf_semiprime_and_P3_jensen_floors.1 hp2_ge2 hom_eq2).2 hp2_sf
    rw [show p + 2 - 1 = p + 1 by omega] at hlo_strict
    have hlo_div :
        1 + Real.sqrt ((p + 2 : ℕ) : ℝ) <
          (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) :=
      (lt_div_iff₀ hlog_pos).mpr hlo_strict
    rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨_, hhi⟩
    rw [← hp2_eq, show ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring] at hhi
    have hq₂_lt : q₂ < p + 2 := by
      have hq₁_ge2 : 2 ≤ q₁ := hq₁.two_le
      nlinarith [hp2_eq, hq₂.pos]
    have hhi_div :
        (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) <
          1 + ((p + 2 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hlog_pos]
      have hq₂_bound : ((q₂ + 1 : ℕ) : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast hq₂_lt
      have hq₂_lt1 : ((q₂ + 1 : ℕ) : ℝ) < 1 + ((p + 2 : ℕ) : ℝ) := by linarith
      exact lt_trans hhi (mul_lt_mul_of_pos_right hq₂_lt1 hlog_pos)
    exact ⟨le_of_lt hlo_div, le_of_lt hhi_div, fun _ => ⟨hlo_div, hhi_div⟩⟩

/-- **Roughness-Free `√(X + 2)` Weighted Shtuka Separator → Chen–Möbius & Twin-Prime Mass Theorem**:
On **any** finite set `S` of primes `p ≥ X` whose shifted neighbors `p + 2` are squarefree `P_2`
integers (**no** `minFac` roughness hypothesis required), with nonnegative weights `W_wt p ≥ 0`:
any average normalized shtuka-ordinate bound
`∑_{p ∈ S} W_wt p · ((p + 1) f(p + 2) / ln(p + 2)) ≤ (1 + (1 - δ) √(X + 2)) ∑_{p ∈ S} W_wt p`
forces both `∑_{p ∈ S} W_wt p · μ(p + 2) ≤ (1 - 2 δ) ∑_{p ∈ S} W_wt p` and
`δ · ∑_{p ∈ S} W_wt p ≤ ∑_{p ∈ S, TwinPrimePair p} W_wt p`. -/
theorem weighted_roughnessFree_sqrt_shtukaSeparator_bridge
    {S : Finset ℕ} {W_wt : ℕ → ℝ} {X : ℕ}
    (hS : ∀ p ∈ S, X ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧ primeOmega (p + 2) ≤ 2)
    (hW_nn : ∀ p ∈ S, 0 ≤ W_wt p) :
    ∀ δ : ℝ,
      (∑ p ∈ S, W_wt p *
          ((((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ))) ≤
        (1 + (1 - δ) * Real.sqrt ((X + 2 : ℕ) : ℝ)) * (∑ p ∈ S, W_wt p) →
      (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
          (1 - 2 * δ) * (∑ p ∈ S, W_wt p) ∧
        δ * (∑ p ∈ S, W_wt p) ≤ ∑ p ∈ S.filter TwinPrimePair, W_wt p := by
  intro δ hsep
  have hsqrt_pos : 0 < Real.sqrt ((X + 2 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X + 2))
  have hpointwise :
      (∑ p ∈ S, W_wt p) +
        Real.sqrt ((X + 2 : ℕ) : ℝ) *
          ((∑ p ∈ S, W_wt p) +
            (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) / 2 ≤
      ∑ p ∈ S, W_wt p *
        ((((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ)) := by
    have hlhs :
        (∑ p ∈ S, W_wt p) +
          Real.sqrt ((X + 2 : ℕ) : ℝ) *
            ((∑ p ∈ S, W_wt p) +
              (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) / 2 =
        ∑ p ∈ S, W_wt p *
          (1 + Real.sqrt ((X + 2 : ℕ) : ℝ) *
            ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2)) := by
      have h1 :
          ((∑ p ∈ S, W_wt p) +
            (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) =
          ∑ p ∈ S, W_wt p * (1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [h1, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hlhs]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases hS p hp with ⟨hpX, hp_pr, hp2_sf, hp_om2⟩
    have hlock := (shtukaOrdinalf_roughnessFree_sqrt_mobius_locking hp_pr hp2_sf hp_om2).1
    have hsemi_nn : 0 ≤ (1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2 := by
      rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_om2 with
        ⟨_, _, hsemi, _⟩
      rw [hsemi]; split_ifs <;> norm_num
    have hsqrt_le : Real.sqrt ((X + 2 : ℕ) : ℝ) ≤ Real.sqrt ((p + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : X + 2 ≤ p + 2))
    refine mul_le_mul_of_nonneg_left ?_ (hW_nn p hp)
    have hmul_le := mul_le_mul_of_nonneg_right hsqrt_le hsemi_nn
    linarith only [hmul_le, hlock]
  have hcomb :
      Real.sqrt ((X + 2 : ℕ) : ℝ) *
        ((∑ p ∈ S, W_wt p) +
          (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) / 2 ≤
      Real.sqrt ((X + 2 : ℕ) : ℝ) * ((1 - δ) * (∑ p ∈ S, W_wt p)) := by
    linarith only [hpointwise, hsep]
  have hmu_le :
      (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) ≤
        (1 - 2 * δ) * (∑ p ∈ S, W_wt p) := by
    have hdiv := le_of_mul_le_mul_left
      (by linarith only [hcomb] :
        Real.sqrt ((X + 2 : ℕ) : ℝ) *
          (((∑ p ∈ S, W_wt p) +
            (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ))) / 2) ≤
        Real.sqrt ((X + 2 : ℕ) : ℝ) * ((1 - δ) * (∑ p ∈ S, W_wt p)))
      hsqrt_pos
    linarith only [hdiv]
  have htwin_sum :
      (∑ p ∈ S, W_wt p) - (∑ p ∈ S, W_wt p * ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) =
        2 * (∑ p ∈ S.filter TwinPrimePair, W_wt p) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases hS p hp with ⟨_, hp_pr, hp2_sf, hp_om2⟩
    rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_om2 with
      ⟨hmu, _, _, _⟩
    rw [hmu]
    by_cases hp2_pr : Nat.Prime (p + 2)
    · have htp : TwinPrimePair p := ⟨hp_pr, hp2_pr⟩
      rw [if_pos hp2_pr, if_pos htp]; ring
    · have hntp : ¬ TwinPrimePair p := fun h => hp2_pr h.2
      rw [if_neg hp2_pr, if_neg hntp]; ring
  exact ⟨hmu_le, by linarith only [htwin_sum, hmu_le]⟩

/-- Prime-factor height-share weight `λ_p(n) = v_p(n) · primeWeight p / shtukaOrdinalf n`
(`0 ≤ λ_p(n)`, `∑_{p ∣ n} λ_p(n) = 1` for `n ≥ 2`). -/
def shtukaHeightShare (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * primeWeight p / shtukaOrdinalf n

/-- **Convex Height-Share Identity (`ln n / f(n) = ∑_{p ∣ n} λ_p (p - 1)`), Two-Sided Envelope, &
Squarefree `P_3` `(q₁ · q₂)` Product Gap**:
1. For every `n ≥ 2`, `{shtukaHeightShare n p}_{p ∈ n.primeFactors}` is a strictly positive
   probability distribution (`0 < λ_p`, `∑_{p ∈ n.primeFactors} λ_p = 1`) satisfying
   **`Real.log n / shtukaOrdinalf n = ∑_{p ∈ n.primeFactors} λ_p · (p - 1)`**;
2. Two-sided convex pinch: `(n.minFac : ℝ) - 1 ≤ Real.log n / shtukaOrdinalf n ≤ (n.primeFactors.sup id : ℝ) - 1`,
   with **strict `<`** on both sides whenever `2 ≤ n.primeFactors.card`;
3. For any three strictly ordered primes `q₁ < q₂ < q₃` (`n = q₁ q₂ q₃`), **both** the height-share
   two-factor product gap `((q₁ * q₂ : ℕ) : ℝ) * Real.log n < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n`
   **and** the Jensen `P_3` power floor
   `(1 + (n : ℝ) ^ (1 / 3) + (n : ℝ) ^ (2 / 3)) * Real.log n < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n`
   hold unconditionally. -/
theorem shtukaHeightShare_convex_envelope :
    (∀ {n : ℕ}, 2 ≤ n →
      (∀ p ∈ n.primeFactors, 0 < shtukaHeightShare n p) ∧
      (∑ p ∈ n.primeFactors, shtukaHeightShare n p) = 1 ∧
      Real.log (n : ℝ) / shtukaOrdinalf n =
        ∑ p ∈ n.primeFactors, shtukaHeightShare n p * ((p : ℝ) - 1) ∧
      (n.minFac : ℝ) - 1 ≤ Real.log (n : ℝ) / shtukaOrdinalf n ∧
      Real.log (n : ℝ) / shtukaOrdinalf n ≤ ((n.primeFactors.sup id : ℕ) : ℝ) - 1 ∧
      (2 ≤ n.primeFactors.card →
        (n.minFac : ℝ) - 1 < Real.log (n : ℝ) / shtukaOrdinalf n ∧
        Real.log (n : ℝ) / shtukaOrdinalf n < ((n.primeFactors.sup id : ℕ) : ℝ) - 1)) ∧
    (∀ {q₁ q₂ q₃ : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → Nat.Prime q₃ → q₁ < q₂ → q₂ < q₃ →
      let n : ℕ := q₁ * q₂ * q₃
      ((q₁ * q₂ : ℕ) : ℝ) * Real.log (n : ℝ) < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n ∧
      (1 + (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ)) * Real.log (n : ℝ) <
        ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n) := by
  have hpart1 : ∀ {n : ℕ}, 2 ≤ n →
      (∀ p ∈ n.primeFactors, 0 < shtukaHeightShare n p) ∧
      (∑ p ∈ n.primeFactors, shtukaHeightShare n p) = 1 ∧
      Real.log (n : ℝ) / shtukaOrdinalf n =
        ∑ p ∈ n.primeFactors, shtukaHeightShare n p * ((p : ℝ) - 1) ∧
      (n.minFac : ℝ) - 1 ≤ Real.log (n : ℝ) / shtukaOrdinalf n ∧
      Real.log (n : ℝ) / shtukaOrdinalf n ≤ ((n.primeFactors.sup id : ℕ) : ℝ) - 1 ∧
      (2 ≤ n.primeFactors.card →
        (n.minFac : ℝ) - 1 < Real.log (n : ℝ) / shtukaOrdinalf n ∧
        Real.log (n : ℝ) / shtukaOrdinalf n < ((n.primeFactors.sup id : ℕ) : ℝ) - 1) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn
    have hf_ne : shtukaOrdinalf n ≠ 0 := ne_of_gt hf_pos
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    have hpos : ∀ p ∈ n.primeFactors, 0 < shtukaHeightShare n p := by
      intro p hp
      unfold shtukaHeightShare
      have hp_pr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hvp_pos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hp))
      exact div_pos (mul_pos (Nat.cast_pos.mpr hvp_pos) (primeWeight_pos hp_pr.two_le)) hf_pos
    have hsum1 : (∑ p ∈ n.primeFactors, shtukaHeightShare n p) = 1 := by
      unfold shtukaHeightShare
      rw [← Finset.sum_div, ← hsupp]
      exact div_self hf_ne
    have hconv :
        Real.log (n : ℝ) / shtukaOrdinalf n =
          ∑ p ∈ n.primeFactors, shtukaHeightShare n p * ((p : ℝ) - 1) := by
      rw [log_nat_eq_factorization_sum hn0, hsupp, Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      unfold shtukaHeightShare primeWeight
      field_simp
    have hmin_le : ∀ p ∈ n.primeFactors, (n.minFac : ℝ) - 1 ≤ (p : ℝ) - 1 := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
      have hle_nat : n.minFac ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd
      have hle_r : (n.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle_nat
      linarith
    have hmax_ge : ∀ p ∈ n.primeFactors, (p : ℝ) - 1 ≤ ((n.primeFactors.sup id : ℕ) : ℝ) - 1 := by
      intro p hp
      have hle_nat : p ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hp
      have hle_r : (p : ℝ) ≤ ((n.primeFactors.sup id : ℕ) : ℝ) := by exact_mod_cast hle_nat
      linarith
    have hmin_sum :
        (n.minFac : ℝ) - 1 = ∑ p ∈ n.primeFactors, shtukaHeightShare n p * ((n.minFac : ℝ) - 1) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    have hmax_sum :
        ((n.primeFactors.sup id : ℕ) : ℝ) - 1 =
          ∑ p ∈ n.primeFactors, shtukaHeightShare n p * (((n.primeFactors.sup id : ℕ) : ℝ) - 1) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    have hlo : (n.minFac : ℝ) - 1 ≤ Real.log (n : ℝ) / shtukaOrdinalf n := by
      rw [hconv, hmin_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (hmin_le p hp) (le_of_lt (hpos p hp))
    have hhi : Real.log (n : ℝ) / shtukaOrdinalf n ≤ ((n.primeFactors.sup id : ℕ) : ℝ) - 1 := by
      rw [hconv, hmax_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (hmax_ge p hp) (le_of_lt (hpos p hp))
    refine ⟨hpos, hsum1, hconv, hlo, hhi, fun hcard2 => ?_⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
    refine ⟨?_, ?_⟩
    · -- Either `p₁ > n.minFac` or `p₂ > n.minFac`
      have hex_gt : ∃ q ∈ n.primeFactors, (n.minFac : ℝ) - 1 < (q : ℝ) - 1 := by
        by_cases h1 : p₁ = n.minFac
        · refine ⟨p₂, hp₂, ?_⟩
          have hp₂_pr : Nat.Prime p₂ := (Nat.mem_primeFactors.mp hp₂).1
          have hle2 : n.minFac ≤ p₂ :=
            Nat.minFac_le_of_dvd hp₂_pr.two_le (Nat.mem_primeFactors.mp hp₂).2.1
          have hlt2 : n.minFac < p₂ := lt_of_le_of_ne hle2 (fun h => hne12 (h1.trans h))
          have hlt_r : (n.minFac : ℝ) < (p₂ : ℝ) := by exact_mod_cast hlt2
          linarith
        · refine ⟨p₁, hp₁, ?_⟩
          have hp₁_pr : Nat.Prime p₁ := (Nat.mem_primeFactors.mp hp₁).1
          have hle1 : n.minFac ≤ p₁ :=
            Nat.minFac_le_of_dvd hp₁_pr.two_le (Nat.mem_primeFactors.mp hp₁).2.1
          have hlt1 : n.minFac < p₁ := lt_of_le_of_ne hle1 (Ne.symm h1)
          have hlt_r : (n.minFac : ℝ) < (p₁ : ℝ) := by exact_mod_cast hlt1
          linarith
      obtain ⟨q, hq, hq_gt⟩ := hex_gt
      rw [hconv, hmin_sum]
      exact Finset.sum_lt_sum
        (fun p hp => mul_le_mul_of_nonneg_left (hmin_le p hp) (le_of_lt (hpos p hp)))
        ⟨q, hq, mul_lt_mul_of_pos_left hq_gt (hpos q hq)⟩
    · -- `n.minFac < n.primeFactors.sup id` since `p₁ ≠ p₂`
      have hmin_mem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩
      have hmin_lt_sup : (n.minFac : ℝ) - 1 < ((n.primeFactors.sup id : ℕ) : ℝ) - 1 := by
        have hsup_gt : n.minFac < n.primeFactors.sup id := by
          by_cases h1 : p₁ = n.minFac
          · have hp₂_pr : Nat.Prime p₂ := (Nat.mem_primeFactors.mp hp₂).1
            have hle2 : n.minFac ≤ p₂ :=
              Nat.minFac_le_of_dvd hp₂_pr.two_le (Nat.mem_primeFactors.mp hp₂).2.1
            have hlt2 : n.minFac < p₂ := lt_of_le_of_ne hle2 (fun h => hne12 (h1.trans h))
            exact lt_of_lt_of_le hlt2 (Finset.le_sup (f := id) hp₂)
          · have hp₁_pr : Nat.Prime p₁ := (Nat.mem_primeFactors.mp hp₁).1
            have hle1 : n.minFac ≤ p₁ :=
              Nat.minFac_le_of_dvd hp₁_pr.two_le (Nat.mem_primeFactors.mp hp₁).2.1
            have hlt1 : n.minFac < p₁ := lt_of_le_of_ne hle1 (Ne.symm h1)
            exact lt_of_lt_of_le hlt1 (Finset.le_sup (f := id) hp₁)
        have hlt_r : (n.minFac : ℝ) < ((n.primeFactors.sup id : ℕ) : ℝ) := by exact_mod_cast hsup_gt
        linarith
      rw [hconv, hmax_sum]
      exact Finset.sum_lt_sum
        (fun p hp => mul_le_mul_of_nonneg_left (hmax_ge p hp) (le_of_lt (hpos p hp)))
        ⟨n.minFac, hmin_mem, mul_lt_mul_of_pos_left hmin_lt_sup (hpos n.minFac hmin_mem)⟩
  refine ⟨hpart1, ?_⟩
  intro q₁ q₂ q₃ hq₁ hq₂ hq₃ hlt12 hlt23 n
  have hn_ge2 : 2 ≤ n := by
    dsimp [n]
    calc 2 ≤ 2 * 2 * 2 := by norm_num
      _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul (Nat.mul_le_mul hq₁.two_le hq₂.two_le) hq₃.two_le
  have hcop12 : Nat.Coprime q₁ q₂ :=
    (hq₂.coprime_iff_not_dvd.mpr fun hdvd =>
      not_lt_of_ge (Nat.le_of_dvd hq₁.pos hdvd) hlt12).symm
  have hcop13 : Nat.Coprime q₁ q₃ :=
    (hq₃.coprime_iff_not_dvd.mpr fun hdvd =>
      not_lt_of_ge (Nat.le_of_dvd hq₁.pos hdvd) (lt_trans hlt12 hlt23)).symm
  have hcop23 : Nat.Coprime q₂ q₃ :=
    (hq₃.coprime_iff_not_dvd.mpr fun hdvd =>
      not_lt_of_ge (Nat.le_of_dvd hq₂.pos hdvd) hlt23).symm
  have hsf_n : Squarefree n := by
    dsimp [n]
    exact ((Nat.squarefree_mul (hcop12)).mpr ⟨hq₁.squarefree, hq₂.squarefree⟩ |>
      fun h12 => (Nat.squarefree_mul (hcop13.mul_left hcop23)).mpr ⟨h12, hq₃.squarefree⟩)
  have hom3 : primeOmega n = 3 := by
    dsimp [n]
    rw [primeOmega_mul (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero,
      primeOmega_mul hq₁.ne_zero hq₂.ne_zero,
      primeOmega_prime hq₁, primeOmega_prime hq₂, primeOmega_prime hq₃]
  have hjensen3 := (shtukaOrdinalf_semiprime_and_P3_jensen_floors.2 hn_ge2 hom3).2 hsf_n
  have hcard3 : 2 ≤ n.primeFactors.card := by
    have hc := primeOmega_eq_card_primeFactors_of_squarefree (by omega : 1 ≤ n) hsf_n
    omega
  have hhi_strict := ((hpart1 hn_ge2).2.2.2.2.2 hcard3).2
  -- Every prime factor of `q₁ * q₂ * q₃` is `≤ q₃`
  have hsup_le : n.primeFactors.sup id ≤ q₃ := by
    refine Finset.sup_le fun p hp => ?_
    dsimp only [id]
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
    dsimp [n] at hp_dvd
    rcases hp_pr.dvd_mul.mp hp_dvd with hd12 | hd3
    · rcases hp_pr.dvd_mul.mp hd12 with hd1 | hd2
      · have heq : q₁ = p := (hq₁.dvd_iff_eq hp_pr.ne_one).mp hd1
        omega
      · have heq : q₂ = p := (hq₂.dvd_iff_eq hp_pr.ne_one).mp hd2
        omega
    · have heq : q₃ = p := (hq₃.dvd_iff_eq hp_pr.ne_one).mp hd3
      omega
  have hsup_le_r : ((n.primeFactors.sup id : ℕ) : ℝ) - 1 ≤ (q₃ : ℝ) - 1 := by
    have hc : ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast hsup_le
    linarith
  have hlt_q₃ : Real.log (n : ℝ) / shtukaOrdinalf n < (q₃ : ℝ) - 1 :=
    lt_of_lt_of_le hhi_strict hsup_le_r
  have hf_pos : 0 < shtukaOrdinalf n := shtukaOrdinalf_pos hn_ge2
  have hlog_lt : Real.log (n : ℝ) < ((q₃ : ℝ) - 1) * shtukaOrdinalf n :=
    (div_lt_iff₀ hf_pos).mp hlt_q₃
  have hq₁q₂_ge4 : (4 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    have : 4 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁.two_le hq₂.two_le
    exact_mod_cast this
  have hq₃_ge2 : (2 : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast hq₃.two_le
  have hprod_lt :
      ((q₁ * q₂ : ℕ) : ℝ) * ((q₃ : ℝ) - 1) < ((n - 1 : ℕ) : ℝ) := by
    have hn_cast : ((n - 1 : ℕ) : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₃ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      dsimp [n]
      push_cast
      ring
    rw [hn_cast]
    nlinarith
  have hgap12 : ((q₁ * q₂ : ℕ) : ℝ) * Real.log (n : ℝ) < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n := by
    calc ((q₁ * q₂ : ℕ) : ℝ) * Real.log (n : ℝ)
        < ((q₁ * q₂ : ℕ) : ℝ) * (((q₃ : ℝ) - 1) * shtukaOrdinalf n) :=
          mul_lt_mul_of_pos_left hlog_lt (by linarith)
      _ = (((q₁ * q₂ : ℕ) : ℝ) * ((q₃ : ℝ) - 1)) * shtukaOrdinalf n := by ring
      _ < ((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n :=
          mul_lt_mul_of_pos_right hprod_lt hf_pos
  exact ⟨hgap12, hjensen3⟩

/-- **Jensen-Stratified Level-Half (`θ = 1 / 2`) Three-Branch Shtuka Graph Theorem**:
Upgrades `twoCurve_shtukaGraph_squarefree_P3_of_siegelWalfisz` under `SiegelWalfiszTheorem` alone:
infinitely many primes `p` (`(p - 1) f(p) = ln p`) have `Squarefree (p + 2)` and `(p + 2).minFac > p^(1 / 20)`
with `(p + 1) f(p + 2)` stratified strictly by fractional power `1 - 1 / r`:
1. **`P_1` Twin-Prime Rail (`r = 1`)**: `(p + 1) f(p + 2) = ln(p + 2)`;
2. **`P_2` Semiprime Curve (`r = 2`)**: `(1 + √(p + 2)) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)`;
3. **`P_3` Triple Curve (`r = 3`)**: `(1 + (p + 2)^(1 / 3) + (p + 2)^(2 / 3)) ln(p + 2) < (p + 1) f(p + 2)`. -/
theorem twoCurve_shtukaGraph_jensen_P3_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 20 : ℝ) < ((p + 2).minFac : ℝ) ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((TwinPrimePair p ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 2 ∧
          (1 + Real.sqrt ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) <
            (1 + ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 3 ∧
          (1 + ((p + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + ((p + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) *
              Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2))) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_rail, hbranch⟩ :=
    twoCurve_shtukaGraph_squarefree_P3_of_siegelWalfisz hSW N
  refine ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_rail, ?_⟩
  rcases hbranch with h1 | ⟨hnp, hom2, _⟩ | ⟨hnp, hom3, _⟩
  · exact Or.inl h1
  · right; left
    have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
    rcases (shtukaOrdinalf_roughnessFree_sqrt_mobius_locking hp_pr hp2_sf (by omega)).2.2 hnp with
      ⟨hlo, hhi⟩
    exact ⟨hnp, hom2, (lt_div_iff₀ hlog_pos).mp hlo, (div_lt_iff₀ hlog_pos).mp hhi⟩
  · right; right
    have hj3 := (shtukaOrdinalf_semiprime_and_P3_jensen_floors.2 (by omega : 2 ≤ p + 2) hom3).2 hp2_sf
    rw [show p + 2 - 1 = p + 1 by omega] at hj3
    exact ⟨hnp, hom3, hj3⟩

/-!
## 2. Exact Injectivity of `shtukaOrdinalf`, Pulled-Back Arithmetic Metric `d_f`, Prime-Power Density on `[0, ∞)`, & Algebraic Exponent `exp(f(n))`
-/

/-- The clearing exponent `D(n) = ∏_{p ∈ n.primeFactors} (p - 1) ∈ ℕ_{≥ 1}` that turns
`exp(shtukaOrdinalf n)^D(n)` into an exact positive integer. -/
def shtukaTotientDenom (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 1)

/-- The exact positive integer `(exp(shtukaOrdinalf n))^D(n) = ∏_{p ∣ n} p^(v_p(n) · D(n) / (p - 1))`. -/
def shtukaExpPowerNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p * (shtukaTotientDenom n / (p - 1)))

/-- Helper clearing `D = ∏_{p ∈ S} (p - 1)` for any finite set `S` of primes containing `n.primeFactors`:
`exp(D · shtukaOrdinalf n) = ∏_{p ∈ S} p^(v_p(n) · (D / (p - 1)))`. -/
lemma exp_mul_shtukaOrdinalf_eq_natProd {S : Finset ℕ} {n : ℕ}
    (hS_pr : ∀ p ∈ S, Nat.Prime p) (hsub : n.primeFactors ⊆ S) :
    let D : ℕ := ∏ p ∈ S, (p - 1)
    1 ≤ D ∧
    (D : ℝ) * shtukaOrdinalf n =
      Real.log ((∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) ∧
    Real.exp ((D : ℝ) * shtukaOrdinalf n) =
      ((∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) := by
  intro D
  have hD_pos : 1 ≤ D := by
    refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
    have := (hS_pr p hp).two_le
    omega
  have hprod_pos : 0 < ∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) :=
    Finset.prod_pos fun p hp => pow_pos (hS_pr p hp).pos _
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  have hf_on_S :
      shtukaOrdinalf n = ∑ p ∈ S, (n.factorization p : ℝ) * primeWeight p := by
    unfold shtukaOrdinalf Finsupp.sum
    rw [hsupp]
    refine Finset.sum_subset hsub fun p _ hp_not => ?_
    have hvp0 : n.factorization p = 0 := by
      by_contra hne
      exact hp_not (hsupp ▸ Finsupp.mem_support_iff.mpr hne)
    simp [hvp0]
  have hlog_eq :
      (D : ℝ) * shtukaOrdinalf n =
        Real.log ((∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) := by
    have hcast_prod :
        ((∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) =
          ∏ p ∈ S, ((p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) := Nat.cast_prod _ _
    rw [hf_on_S, Finset.mul_sum, hcast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : Nat.Prime p := hS_pr p hp
      have hdvd : (p - 1) ∣ D := Finset.dvd_prod_of_mem (fun q => q - 1) hp
      have hp1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
      have hdiv_cast : ((D / (p - 1) : ℕ) : ℝ) = (D : ℝ) / ((p : ℝ) - 1) := by
        have hmul_nat : (D / (p - 1)) * (p - 1) = D := Nat.div_mul_cancel hdvd
        have hmul_r : ((D / (p - 1) : ℕ) : ℝ) * ((p : ℝ) - 1) = (D : ℝ) := by
          have : ((D / (p - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) = (D : ℝ) := by
            exact_mod_cast hmul_nat
          rwa [Nat.cast_sub hp_pr.one_le, Nat.cast_one] at this
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          linarith
        exact eq_div_of_mul_eq hp1_ne hmul_r
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, hdiv_cast]
      unfold primeWeight
      ring
    · intro p hp
      exact Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos (hS_pr p hp).pos _))
  refine ⟨hD_pos, hlog_eq, ?_⟩
  rw [hlog_eq, Real.exp_log (Nat.cast_pos.mpr hprod_pos)]

/-- **Algebraic Exponent Theorem (`exp_shtukaOrdinalf_pow_nat_and_isAlgebraic`)**:
For every positive integer `n ≥ 1`:
1. `1 ≤ shtukaTotientDenom n` and `1 ≤ shtukaExpPowerNat n` (`2 ≤ shtukaExpPowerNat n` for `n ≥ 2`);
2. `(Real.exp (shtukaOrdinalf n)) ^ (shtukaTotientDenom n) = (shtukaExpPowerNat n : ℝ)`;
3. `IsAlgebraic ℚ (Real.exp (shtukaOrdinalf n))` (`exp(f(n))` is an exact radical algebraic integer!). -/
theorem exp_shtukaOrdinalf_pow_nat_and_isAlgebraic {n : ℕ} (_hn : 1 ≤ n) :
    1 ≤ shtukaTotientDenom n ∧
    1 ≤ shtukaExpPowerNat n ∧
    (2 ≤ n → 2 ≤ shtukaExpPowerNat n) ∧
    (Real.exp (shtukaOrdinalf n)) ^ (shtukaTotientDenom n) = (shtukaExpPowerNat n : ℝ) ∧
    IsAlgebraic ℚ (Real.exp (shtukaOrdinalf n)) := by
  have hpr : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  rcases exp_mul_shtukaOrdinalf_eq_natProd hpr ( Finset.Subset.refl n.primeFactors ) with
    ⟨hD1, _, hexp_eq⟩
  change 1 ≤ shtukaTotientDenom n at hD1
  have hpow_eq :
      (Real.exp (shtukaOrdinalf n)) ^ (shtukaTotientDenom n) = (shtukaExpPowerNat n : ℝ) := by
    rw [← Real.exp_nat_mul]
    exact hexp_eq
  have hA1 : 1 ≤ shtukaExpPowerNat n := by
    unfold shtukaExpPowerNat
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => pow_pos (hpr p hp).pos _)
  have hA2 : 2 ≤ n → 2 ≤ shtukaExpPowerNat n := by
    intro hn2
    have hgt1 : (1 : ℝ) < (shtukaExpPowerNat n : ℝ) := by
      rw [← hpow_eq]
      exact one_lt_pow₀ (by simpa using Real.exp_lt_exp.mpr (shtukaOrdinalf_pos hn2))
        (by omega : shtukaTotientDenom n ≠ 0)
    have hgt1_nat : 1 < shtukaExpPowerNat n := by exact_mod_cast hgt1
    omega
  have halg : IsAlgebraic ℚ (Real.exp (shtukaOrdinalf n)) := by
    let D := shtukaTotientDenom n
    let A := shtukaExpPowerNat n
    let P : Polynomial ℚ := Polynomial.X ^ D - Polynomial.C (A : ℚ)
    refine ⟨P, ?_, ?_⟩
    · intro hP0
      have hcoeff : P.coeff D = 1 := by
        dsimp [P]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
          Polynomial.coeff_C_ne_zero (by omega : D ≠ 0), sub_zero]
      rw [hP0, Polynomial.coeff_zero] at hcoeff
      exact zero_ne_one hcoeff
    · dsimp [P]
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      simp [hpow_eq, D, A]
  exact ⟨hD1, hA1, hA2, hpow_eq, halg⟩

/-- **Exact Injectivity of `shtukaOrdinalf` on `ℕ_{≥ 1}` (`shtukaOrdinalf_eq_iff`)**:
For all `m, n ≥ 1`, `shtukaOrdinalf m = shtukaOrdinalf n ↔ m = n`. -/
theorem shtukaOrdinalf_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    shtukaOrdinalf m = shtukaOrdinalf n ↔ m = n := by
  refine ⟨fun hfeq => ?_, fun hmn => hmn ▸ rfl⟩
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let S : Finset ℕ := (m * n).primeFactors
  have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hsub_m : m.primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_right m n) (mul_ne_zero hm0 hn0)
  have hsub_n : n.primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_left n m) (mul_ne_zero hm0 hn0)
  rcases exp_mul_shtukaOrdinalf_eq_natProd hS_pr hsub_m with ⟨hD1, _, hexp_m⟩
  rcases exp_mul_shtukaOrdinalf_eq_natProd hS_pr hsub_n with ⟨_, _, hexp_n⟩
  let D : ℕ := ∏ p ∈ S, (p - 1)
  have hnat_eq :
      (∏ p ∈ S, p ^ (m.factorization p * (D / (p - 1)))) =
        ∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) := by
    have hreal_eq :
        ((∏ p ∈ S, p ^ (m.factorization p * (D / (p - 1))) : ℕ) : ℝ) =
          ((∏ p ∈ S, p ^ (n.factorization p * (D / (p - 1))) : ℕ) : ℝ) := by
      rw [← hexp_m, ← hexp_n, hfeq]
    exact_mod_cast hreal_eq
  -- Factorization of a product of prime powers over `S`
  have hfact_prod : ∀ (e : ℕ → ℕ) (q : ℕ), q ∈ S →
      (∏ p ∈ S, p ^ e p).factorization q = e q := by
    intro e q hq
    have hnez : ∀ p ∈ S, p ^ e p ≠ 0 := fun p hp => pow_ne_zero _ (hS_pr p hp).ne_zero
    rw [Nat.factorization_prod hnez]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · rw [(hS_pr q hq).factorization_pow, Finsupp.single_eq_same]
    · intro p hp hne
      rw [(hS_pr p hp).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd hq hnot
  refine Nat.eq_of_factorization_eq hm0 hn0 fun q => ?_
  by_cases hqS : q ∈ S
  · have he_eq :
        m.factorization q * (D / (q - 1)) = n.factorization q * (D / (q - 1)) := by
      have h1 := hfact_prod (fun p => m.factorization p * (D / (p - 1))) q hqS
      have h2 := hfact_prod (fun p => n.factorization p * (D / (p - 1))) q hqS
      dsimp only at h1 h2
      rw [← h1, ← h2, hnat_eq]
    have hdvd : (q - 1) ∣ D := Finset.dvd_prod_of_mem (fun p => p - 1) hqS
    have hdiv_pos : 0 < D / (q - 1) := by
      have hq1_pos : 0 < q - 1 := by have := (hS_pr q hqS).two_le; omega
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq1_pos
    exact Nat.eq_of_mul_eq_mul_right hdiv_pos he_eq
  · have hm_q0 : m.factorization q = 0 := by
      by_contra hne
      exact hqS (hsub_m (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne))
    have hn_q0 : n.factorization q = 0 := by
      by_contra hne
      exact hqS (hsub_n (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne))
    rw [hm_q0, hn_q0]

/-- Pulled-back shtuka metric `d_f(m, n) = |shtukaOrdinalf m - shtukaOrdinalf n|` on `ℕ_{≥ 1}`. -/
def shtukaPulledMetric (m n : ℕ) : ℝ :=
  |shtukaOrdinalf m - shtukaOrdinalf n|

/-- **Metric & Multiplicative-Translation-Invariance Laws of `shtukaPulledMetric` on `ℕ_{≥ 1}`**:
1. `0 ≤ shtukaPulledMetric m n`, symmetry `d_f(m, n) = d_f(n, m)`, and triangle inequality;
2. Exact separation `shtukaPulledMetric m n = 0 ↔ m = n` (`m, n ≥ 1`);
3. Multiplicative translation invariance `shtukaPulledMetric (a * m) (a * n) = shtukaPulledMetric m n`
   for all `a ≥ 1`, `m ≥ 1`, `n ≥ 1`. -/
theorem shtukaPulledMetric_laws :
    (∀ m n : ℕ, 0 ≤ shtukaPulledMetric m n ∧ shtukaPulledMetric m n = shtukaPulledMetric n m) ∧
    (∀ k m n : ℕ, shtukaPulledMetric k n ≤ shtukaPulledMetric k m + shtukaPulledMetric m n) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (shtukaPulledMetric m n = 0 ↔ m = n)) ∧
    (∀ {a m n : ℕ}, 1 ≤ a → 1 ≤ m → 1 ≤ n →
      shtukaPulledMetric (a * m) (a * n) = shtukaPulledMetric m n) := by
  refine ⟨fun m n => ⟨abs_nonneg _, abs_sub_comm _ _⟩,
    fun k m n => abs_sub_le (shtukaOrdinalf k) (shtukaOrdinalf m) (shtukaOrdinalf n), ?_, ?_⟩
  · intro m n hm hn
    unfold shtukaPulledMetric
    rw [abs_eq_zero, sub_eq_zero]
    exact shtukaOrdinalf_eq_iff hm hn
  · intro a m n ha hm hn
    unfold shtukaPulledMetric
    rw [shtukaOrdinalf_mul (by omega) (by omega), shtukaOrdinalf_mul (by omega) (by omega)]
    congr 1
    ring

/-- **Constructive Prime-Power Density of `shtukaOrdinalf` Across `[0, ∞)` (`shtukaOrdinalf_primePow_dense_Ici_zero`)**:
For every target real `y ≥ 0` and tolerance `ε > 0`, there exist a prime `p` and exponent `k : ℕ`
such that `|shtukaOrdinalf (p ^ k) - y| < ε`. -/
theorem shtukaOrdinalf_primePow_dense_Ici_zero {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    ∃ p k : ℕ, Nat.Prime p ∧ |shtukaOrdinalf (p ^ k) - y| < ε := by
  -- Choose a prime `p ≥ max 4 (⌈(4 / ε)^2⌉₊ + 1)` so `primeWeight p ≤ 4 / √p < ε`
  let N : ℕ := max 4 (Nat.ceil ((4 / ε) ^ (2 : ℕ)) + 1)
  obtain ⟨p, hpN, hp_pr⟩ := Nat.exists_infinite_primes N
  have hp_ge4 : 4 ≤ p := le_trans (le_max_left _ _) hpN
  have hp_gt_sq : (4 / ε) ^ (2 : ℕ) < (p : ℝ) := by
    have h1 : Nat.ceil ((4 / ε) ^ (2 : ℕ)) < p :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hpN)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_gt : 4 / ε < Real.sqrt (p : ℝ) := by
    have hnn : 0 ≤ 4 / ε := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hp_gt_sq
  have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hsq_p : (p : ℝ) = (Real.sqrt (p : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt (le_of_lt hp_pos)).symm
    have hlog_sqrt : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_p_pos
      linarith
    calc Real.log (p : ℝ)
        = Real.log ((Real.sqrt (p : ℝ)) ^ (2 : ℕ)) := by rw [← hsq_p]
      _ = 2 * Real.log (Real.sqrt (p : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (p : ℝ) := by linarith
  have hpw_lt_ε : primeWeight p < ε := by
    unfold primeWeight
    have hp_r4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge4
    have hden_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    calc Real.log (p : ℝ) / ((p : ℝ) - 1)
        ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2) := by
          have h1 : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right hlog_le (by linarith)
          have h2 : (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) - 1) ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
          exact le_trans h1 h2
      _ = 4 / Real.sqrt (p : ℝ) := by
          have hsq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
            (Real.mul_self_sqrt (le_of_lt hp_pos)).symm
          rw [div_eq_div_iff (by linarith : (p : ℝ) / 2 ≠ 0) (ne_of_gt hsqrt_p_pos)]
          nlinarith [hsq]
      _ < ε := by
          rw [div_lt_iff₀ hsqrt_p_pos]
          have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
          linarith
  have hpw_pos : 0 < primeWeight p := primeWeight_pos hp_pr.two_le
  let k : ℕ := Nat.floor (y / primeWeight p)
  refine ⟨p, k, hp_pr, ?_⟩
  rw [shtukaOrdinalf_pow, shtukaOrdinalf_prime hp_pr]
  have hk_le : (k : ℝ) * primeWeight p ≤ y :=
    (le_div_iff₀ hpw_pos).mp (Nat.floor_le (div_nonneg hy (le_of_lt hpw_pos)))
  have hk_gt : y < ((k : ℝ) + 1) * primeWeight p :=
    (div_lt_iff₀ hpw_pos).mp (Nat.lt_floor_add_one _)
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-!
## 3. Complex Adelic Family `F_s : ℚ → ℂ`, Place-Cancellation Difference `H_{r, s}`, Shtuka–Mangoldt Möbius Inversion, Base-`p` Carry Calculus, Buium Jet Lowering, & Factorial FTC
-/

/-- Natural-number complex adelic shtuka family
`F_s(n) = ∑_{p ∣ n} v_p(n) · (ln p / (p - 1)^s)`. -/
def adelicShtukaFNat (s : ℂ) (n : ℕ) : ℂ :=
  n.factorization.sum (fun p e => (e : ℂ) * ((Real.log (p : ℝ) : ℂ) / (((p - 1 : ℕ) : ℂ) ^ s)))

/-- Rational complex adelic shtuka family `F_s : ℚ → ℂ` (`F_s(0) = 0`,
`F_s(a / b) = F_s(|a|) - F_s(b)`). -/
def adelicShtukaF (s : ℂ) (x : ℚ) : ℂ :=
  if x = 0 then 0 else adelicShtukaFNat s x.num.natAbs - adelicShtukaFNat s x.den

@[simp]
theorem adelicShtukaFNat_zero (s : ℂ) : adelicShtukaFNat s 0 = 0 := by
  simp [adelicShtukaFNat]

@[simp]
theorem adelicShtukaFNat_one (s : ℂ) : adelicShtukaFNat s 1 = 0 := by
  simp [adelicShtukaFNat]

theorem adelicShtukaFNat_prime (s : ℂ) {p : ℕ} (hp : Nat.Prime p) :
    adelicShtukaFNat s p = (Real.log (p : ℝ) : ℂ) / (((p - 1 : ℕ) : ℂ) ^ s) := by
  unfold adelicShtukaFNat
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  simp

theorem adelicShtukaFNat_mul (s : ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    adelicShtukaFNat s (m * n) = adelicShtukaFNat s m + adelicShtukaFNat s n := by
  unfold adelicShtukaFNat
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

/-- **Homomorphism, Adelic Product Formula (`s = 0`), & Shtuka-Ordinate (`s = 1`) Laws for `adelicShtukaF`**:
1. `adelicShtukaF s (n : ℚ) = adelicShtukaFNat s n` for all `n : ℕ`;
2. Complete additivity on `ℚ^\times`: `adelicShtukaF s (x * y) = adelicShtukaF s x + adelicShtukaF s y`
   (`x ≠ 0, y ≠ 0`), evenness `adelicShtukaF s (-x) = adelicShtukaF s x`, and inversion
   `adelicShtukaF s x⁻¹ = -adelicShtukaF s x`;
3. **`s = 0` Adelic Product Formula**: for every `x : ℚ` (`x ≠ 0`),
   `adelicShtukaF 0 x = (Real.log |(x : ℝ)| : ℂ)` (`∑_p v_p(x) ln p + ln |x|⁻¹ = 0`);
4. **`s = 1` Shtuka Ordinate Specialization**: for every `n : ℕ`,
   `adelicShtukaF 1 (n : ℚ) = (shtukaOrdinalf n : ℂ)`. -/
theorem adelicShtukaF_hom_and_special_values :
    (∀ (s : ℂ) (n : ℕ), adelicShtukaF s (n : ℚ) = adelicShtukaFNat s n) ∧
    (∀ (s : ℂ) {x y : ℚ}, x ≠ 0 → y ≠ 0 →
      adelicShtukaF s (x * y) = adelicShtukaF s x + adelicShtukaF s y) ∧
    (∀ (s : ℂ) (x : ℚ), adelicShtukaF s (-x) = adelicShtukaF s x) ∧
    (∀ (s : ℂ) (x : ℚ), adelicShtukaF s x⁻¹ = -adelicShtukaF s x) ∧
    (∀ {x : ℚ}, x ≠ 0 → adelicShtukaF 0 x = (Real.log |(x : ℝ)| : ℂ)) ∧
    (∀ n : ℕ, adelicShtukaF 1 (n : ℚ) = (shtukaOrdinalf n : ℂ)) := by
  have hnat : ∀ (s : ℂ) (n : ℕ), adelicShtukaF s (n : ℚ) = adelicShtukaFNat s n := by
    intro s n
    unfold adelicShtukaF
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hq_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [if_neg hq_ne]
      have hnum_den : ((n : ℚ).num.natAbs : ℕ) = n * (n : ℚ).den := by
        have hq_id : (((n : ℚ).num : ℤ) : ℚ) / (((n : ℚ).den : ℕ) : ℚ) = (n : ℚ) :=
          Rat.num_div_den (n : ℚ)
        have hden_ne : (((n : ℚ).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
        have hmul_q : (((n : ℚ).num : ℤ) : ℚ) = (n : ℚ) * (((n : ℚ).den : ℕ) : ℚ) :=
          (div_eq_iff hden_ne).mp hq_id
        have hmul_z : (n : ℚ).num = (n : ℤ) * ((n : ℚ).den : ℤ) := by exact_mod_cast hmul_q
        have habs := congrArg Int.natAbs hmul_z
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
        exact habs
      rw [hnum_den, adelicShtukaFNat_mul s hn0 (Rat.den_nz _)]
      ring
  have hmul : ∀ (s : ℂ) {x y : ℚ}, x ≠ 0 → y ≠ 0 →
      adelicShtukaF s (x * y) = adelicShtukaF s x + adelicShtukaF s y := by
    intro s x y hx hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    unfold adelicShtukaF
    rw [if_neg hxy, if_neg hx, if_neg hy]
    have hcross :
        (x * y).num.natAbs * (x.den * y.den) = (x.num.natAbs * y.num.natAbs) * (x * y).den := by
      have hx_eq : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
      have hy_eq : (y.num : ℚ) / (y.den : ℚ) = y := Rat.num_div_den y
      have hxy_eq : ((x * y).num : ℚ) / ((x * y).den : ℚ) = x * y := Rat.num_div_den (x * y)
      have hx_dne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz x)
      have hy_dne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz y)
      have hxy_dne : ((x * y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (x * y))
      have hq :
          ((x * y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
            ((x.num : ℚ) * (y.num : ℚ)) * ((x * y).den : ℚ) := by
        have h1 : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
            ((x.num : ℚ) * (y.num : ℚ)) / ((x.den : ℚ) * (y.den : ℚ)) := by
          calc ((x * y).num : ℚ) / ((x * y).den : ℚ)
              = x * y := hxy_eq
            _ = ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
                rw [hx_eq, hy_eq]
            _ = ((x.num : ℚ) * (y.num : ℚ)) / ((x.den : ℚ) * (y.den : ℚ)) :=
                div_mul_div_comm _ _ _ _
        exact (div_eq_div_iff hxy_dne (mul_ne_zero hx_dne hy_dne)).mp h1
      have hz :
          (x * y).num * ((x.den * y.den : ℕ) : ℤ) =
            (x.num * y.num) * ((x * y).den : ℤ) := by
        exact_mod_cast hq
      have habs := congrArg Int.natAbs hz
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
      exact habs
    have hnx : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
    have hny : y.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)
    have hnxy : (x * y).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hxy)
    have hf_cross := congrArg (adelicShtukaFNat s) hcross
    rw [adelicShtukaFNat_mul s hnxy (mul_ne_zero (Rat.den_nz x) (Rat.den_nz y)),
      adelicShtukaFNat_mul s (Rat.den_nz x) (Rat.den_nz y),
      adelicShtukaFNat_mul s (mul_ne_zero hnx hny) (Rat.den_nz (x * y)),
      adelicShtukaFNat_mul s hnx hny] at hf_cross
    linear_combination hf_cross
  have hneg : ∀ (s : ℂ) (x : ℚ), adelicShtukaF s (-x) = adelicShtukaF s x := by
    intro s x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [adelicShtukaF]
    · have h1 := hmul s (neg_ne_zero.mpr one_ne_zero : (-1 : ℚ) ≠ 0) hx
      have hneg1 : adelicShtukaF s (-1 : ℚ) = 0 := by
        have hsq := hmul s (neg_ne_zero.mpr one_ne_zero : (-1 : ℚ) ≠ 0)
          (neg_ne_zero.mpr one_ne_zero : (-1 : ℚ) ≠ 0)
        have hone : adelicShtukaF s (1 : ℚ) = 0 := by
          simpa using hnat s 1
        have hneg1_mul : (-1 : ℚ) * (-1 : ℚ) = 1 := by norm_num
        rw [hneg1_mul, hone] at hsq
        -- Also `-1` has `num = -1`, `den = 1`, `|-1| = 1`, so `adelicShtukaF s (-1) = 0` directly:
        unfold adelicShtukaF
        norm_num
      simpa [hneg1] using h1
  have hinv : ∀ (s : ℂ) (x : ℚ), adelicShtukaF s x⁻¹ = -adelicShtukaF s x := by
    intro s x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [adelicShtukaF]
    · have hprod := hmul s hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx] at hprod
      have hone : adelicShtukaF s (1 : ℚ) = 0 := by simpa using hnat s 1
      rw [hone] at hprod
      linear_combination -hprod
  have hs0 : ∀ {x : ℚ}, x ≠ 0 → adelicShtukaF 0 x = (Real.log |(x : ℝ)| : ℂ) := by
    have hnat0 : ∀ {m : ℕ}, m ≠ 0 → adelicShtukaFNat 0 m = (Real.log (m : ℝ) : ℂ) := by
      intro m hm0
      unfold adelicShtukaFNat Finsupp.sum
      rw [log_nat_eq_factorization_sum hm0, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp
    intro x hx
    unfold adelicShtukaF
    rw [if_neg hx, hnat0 (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)), hnat0 (Rat.den_nz x)]
    have hx_real : |(x : ℝ)| = (x.num.natAbs : ℝ) / (x.den : ℝ) := by
      have hq : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
        have h1 := congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den x)
        simpa using h1.symm
      have hden_pos : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Rat.den_nz x))
      have habs_num : |(x.num : ℝ)| = (x.num.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hq, abs_div, habs_num, abs_of_pos hden_pos]
    have hnum_pos : (0 : ℝ) < (x.num.natAbs : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)))
    have hden_pos : (0 : ℝ) < (x.den : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Rat.den_nz x))
    rw [hx_real, Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos), Complex.ofReal_sub]
  have hs1 : ∀ n : ℕ, adelicShtukaF 1 (n : ℚ) = (shtukaOrdinalf n : ℂ) := by
    intro n
    rw [hnat 1 n]
    unfold adelicShtukaFNat shtukaOrdinalf Finsupp.sum primeWeight
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only
    have hp_pr : Nat.Prime p :=
      (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
    rw [Complex.cpow_one, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    push_cast
    ring
  exact ⟨hnat, @hmul, hneg, hinv, @hs0, hs1⟩

/-- Place-cancellation difference operator
`H_{r, s}(x) = F_s(x) - (r - 1) · F_{s + 1}(x)`. -/
def placeCancelH (r : ℕ) (s : ℂ) (x : ℚ) : ℂ :=
  adelicShtukaF s x - ((r : ℂ) - 1) * adelicShtukaF (s + 1) x

/-- **Place-Cancellation Annihilation, Primality Ground-State Bridge, & Semiprime Sign-Flip Theorem**:
1. **Exact Place-`r` Annihilation**: for every prime `r` (`Nat.Prime r`), complex parameter `s : ℂ`,
   and nonzero rational `x ≠ 0`, **`placeCancelH r s (r * x) = placeCancelH r s x`**;
2. **Self-Evaluated `s = 0` Shtuka Gap**: for every integer `n ≥ 1`,
   `-placeCancelH n 0 (n : ℚ) = (((n - 1) * shtukaOrdinalf n - Real.log n : ℝ) : ℂ)`
   (vanishing at `n ≥ 2` **if and only if** `Nat.Prime n`);
3. **Semiprime Opposite-Sign Separation**: for any two primes `q₁ < q₂`,
   `(placeCancelH q₂ 0 (q₁ * q₂)).re < 0` and `0 < (placeCancelH q₁ 0 (q₁ * q₂)).re`. -/
theorem placeCancelH_annihilation_and_semiprime_signFlip :
    (∀ {r : ℕ}, Nat.Prime r → ∀ (s : ℂ) {x : ℚ}, x ≠ 0 →
      placeCancelH r s ((r : ℚ) * x) = placeCancelH r s x) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      -placeCancelH n 0 (n : ℚ) =
        ((((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n - Real.log (n : ℝ) : ℝ) : ℂ)) ∧
    (∀ {q₁ q₂ : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → q₁ < q₂ →
      (placeCancelH q₂ 0 ((q₁ * q₂ : ℕ) : ℚ)).re < 0 ∧
      0 < (placeCancelH q₁ 0 ((q₁ * q₂ : ℕ) : ℚ)).re) := by
  rcases adelicShtukaF_hom_and_special_values with ⟨hnat, hmul, _, _, hs0, hs1⟩
  have hann : ∀ {r : ℕ}, Nat.Prime r → ∀ (s : ℂ) {x : ℚ}, x ≠ 0 →
      placeCancelH r s ((r : ℚ) * x) = placeCancelH r s x := by
    intro r hr s x hx
    have hr_q_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
    unfold placeCancelH
    rw [hmul s hr_q_ne hx, hmul (s + 1) hr_q_ne hx, hnat s r, hnat (s + 1) r,
      adelicShtukaFNat_prime s hr, adelicShtukaFNat_prime (s + 1) hr]
    have hr1_pos : 0 < r - 1 := by have := hr.two_le; omega
    have hr1_c_ne : ((r - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr_sub : (r : ℂ) - 1 = ((r - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub hr.one_le, Nat.cast_one]
    have hcpow : (((r - 1 : ℕ) : ℂ) ^ (s + 1)) = (((r - 1 : ℕ) : ℂ) ^ s) * ((r - 1 : ℕ) : ℂ) := by
      rw [Complex.cpow_add _ _ hr1_c_ne, Complex.cpow_one]
    have hcancel :
        ((r : ℂ) - 1) * ((Real.log (r : ℝ) : ℂ) / (((r - 1 : ℕ) : ℂ) ^ (s + 1))) =
          (Real.log (r : ℝ) : ℂ) / (((r - 1 : ℕ) : ℂ) ^ s) := by
      rw [hr_sub, hcpow, mul_div_assoc', mul_comm (((r - 1 : ℕ) : ℂ)),
        mul_div_mul_right _ _ hr1_c_ne]
    linear_combination -hcancel
  have hself : ∀ {n : ℕ}, 1 ≤ n →
      -placeCancelH n 0 (n : ℚ) =
        ((((n - 1 : ℕ) : ℝ) * shtukaOrdinalf n - Real.log (n : ℝ) : ℝ) : ℂ) := by
    intro n hn1
    have hn_q_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold placeCancelH
    rw [zero_add, hs0 hn_q_ne, hs1 n]
    have habs_n : |((n : ℚ) : ℝ)| = (n : ℝ) := by
      rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [habs_n, Nat.cast_sub hn1, Nat.cast_one]
    push_cast
    ring
  refine ⟨@hann, @hself, ?_⟩
  intro q₁ q₂ hq₁ hq₂ hlt
  have hq₁_ne : (q₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne_zero
  have hq₂_ne : (q₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne_zero
  have hcast_mul : ((q₁ * q₂ : ℕ) : ℚ) = (q₁ : ℚ) * (q₂ : ℚ) := Nat.cast_mul q₁ q₂
  have h1 : placeCancelH q₂ 0 ((q₁ * q₂ : ℕ) : ℚ) = placeCancelH q₂ 0 (q₁ : ℚ) := by
    rw [hcast_mul, mul_comm, hann hq₂ 0 hq₁_ne]
  have h2 : placeCancelH q₁ 0 ((q₁ * q₂ : ℕ) : ℚ) = placeCancelH q₁ 0 (q₂ : ℚ) := by
    rw [hcast_mul, hann hq₁ 0 hq₂_ne]
  rw [h1, h2]
  have heval : ∀ {a b : ℕ}, Nat.Prime b →
      (placeCancelH a 0 (b : ℚ)).re =
        Real.log (b : ℝ) * (1 - ((a : ℝ) - 1) / ((b : ℝ) - 1)) := by
    intro a b hb
    unfold placeCancelH
    rw [zero_add, hs0 (Nat.cast_ne_zero.mpr hb.ne_zero), hs1 b, shtukaOrdinalf_prime hb]
    have habs : |((b : ℚ) : ℝ)| = (b : ℝ) := by
      rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b)]
    rw [habs]
    unfold primeWeight
    have hre :
        ((Real.log (b : ℝ) : ℂ) -
            ((a : ℂ) - 1) * ((Real.log (b : ℝ) / ((b : ℝ) - 1) : ℝ) : ℂ)).re =
          Real.log (b : ℝ) - ((a : ℝ) - 1) * (Real.log (b : ℝ) / ((b : ℝ) - 1)) := by
      have ha_c : (a : ℂ) - 1 = (((a : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [ha_c, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hre]
    ring
  rw [heval hq₁, heval hq₂]
  have hq₁_2 : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.two_le
  have hq₂_gt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hlt
  have hlog1 : 0 < Real.log (q₁ : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (q₂ : ℝ) := Real.log_pos (by linarith)
  have hfrac1 : 1 < ((q₂ : ℝ) - 1) / ((q₁ : ℝ) - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hfrac2 : ((q₁ : ℝ) - 1) / ((q₂ : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨mul_neg_of_pos_of_neg hlog1 (by linarith), mul_pos hlog2 (by linarith)⟩

/-- One-parameter Shtuka–Mangoldt function
`Λ_s(n) = (ln p) / (p - 1)^s` when `n = p^k` (`IsPrimePow n`, `p = n.minFac`) and `0` otherwise. -/
def shtukaMangoldt (s : ℂ) (n : ℕ) : ℂ :=
  if IsPrimePow n then (Real.log (n.minFac : ℝ) : ℂ) / (((n.minFac - 1 : ℕ) : ℂ) ^ s) else 0

/-- **Shtuka–Mangoldt Divisor Decomposition & Möbius Inversion (`shtukaMangoldt_sum_divisors_and_moebius_inversion`)**:
For every complex parameter `s : ℂ` and every positive integer `n ≥ 1`:
1. `∑ d ∈ n.divisors, shtukaMangoldt s d = adelicShtukaF s (n : ℚ)`;
2. `∑ d ∈ n.divisors, μ(d) · adelicShtukaF s ((n / d : ℕ) : ℚ) = shtukaMangoldt s n`. -/
theorem shtukaMangoldt_sum_divisors_and_moebius_inversion (s : ℂ) :
    (∀ {n : ℕ}, 1 ≤ n →
      (∑ d ∈ n.divisors, shtukaMangoldt s d) = adelicShtukaF s (n : ℚ)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (∑ d ∈ n.divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * adelicShtukaF s ((n / d : ℕ) : ℚ)) =
        shtukaMangoldt s n) := by
  have hnat := adelicShtukaF_hom_and_special_values.1 s
  have hminFac_pow : ∀ {p k : ℕ}, Nat.Prime p → 1 ≤ k → (p ^ k).minFac = p := by
    intro p k hp hk
    have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hq_pr : Nat.Prime (p ^ k).minFac := Nat.minFac_prime (ne_of_gt hgt1)
    have hq_dvd_p : (p ^ k).minFac ∣ p := hq_pr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact ((hp.dvd_iff_eq hq_pr.ne_one).mp hq_dvd_p).symm
  have hdiv_sum : ∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisors, shtukaMangoldt s d) = adelicShtukaF s (n : ℚ) := by
    intro n hn_pos
    have hn0 : n ≠ 0 := ne_of_gt hn_pos
    rw [hnat n]
    unfold shtukaMangoldt
    rw [← Finset.sum_filter]
    let S_sig : Finset (Σ _ : ℕ, ℕ) :=
      n.factorization.support.sigma (fun p => Finset.Icc 1 (n.factorization p))
    have hbij :
        (∑ x ∈ S_sig,
          (Real.log (x.1 : ℝ) : ℂ) / (((x.1 - 1 : ℕ) : ℂ) ^ s)) =
        ∑ d ∈ n.divisors.filter IsPrimePow,
          (Real.log (d.minFac : ℝ) : ℂ) / (((d.minFac - 1 : ℕ) : ℂ) ^ s) := by
      refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) (_ : x ∈ S_sig) => x.1 ^ x.2)
        (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ hpow_eq => ?_)
        (fun d hd => ?_)
        (fun x hx => ?_)
      · rcases Finset.mem_sigma.mp hx with ⟨hp_supp, hk_mem⟩
        rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hk_le⟩
        have hp_pr : Nat.Prime x.1 :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp_supp)).1
        have hdvd_n : x.1 ^ x.2 ∣ n :=
          dvd_trans (pow_dvd_pow x.1 hk_le) (Nat.ordProj_dvd n x.1)
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd_n, hn0⟩, hp_pr.isPrimePow.pow (by omega)⟩
      · rcases Finset.mem_sigma.mp hx₁ with ⟨hp₁_supp, hk₁_mem⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨hp₂_supp, hk₂_mem⟩
        have hp₁_pr : Nat.Prime x₁.1 :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp₁_supp)).1
        have hp₂_pr : Nat.Prime x₂.1 :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp₂_supp)).1
        have hk₁1 : 1 ≤ x₁.2 := (Finset.mem_Icc.mp hk₁_mem).1
        have hk₂1 : 1 ≤ x₂.2 := (Finset.mem_Icc.mp hk₂_mem).1
        have hp_eq : x₁.1 = x₂.1 := by
          have hm := congrArg Nat.minFac hpow_eq
          rwa [hminFac_pow hp₁_pr hk₁1, hminFac_pow hp₂_pr hk₂1] at hm
        have hk_eq : x₁.2 = x₂.2 := by
          have hf := congrArg (fun m : ℕ => m.factorization x₁.1) hpow_eq
          dsimp only at hf
          rw [hp₁_pr.factorization_pow, Finsupp.single_eq_same, ← hp_eq,
            hp₁_pr.factorization_pow, Finsupp.single_eq_same] at hf
          exact hf
        exact Sigma.ext hp_eq (heq_of_eq hk_eq)
      · rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_pp⟩
        rcases (isPrimePow_nat_iff d).mp hd_pp with ⟨p, k, hp_pr, hk_pos, rfl⟩
        have hdvd_n : p ^ k ∣ n := (Nat.mem_divisors.mp hd_div).1
        have hk_le : k ≤ n.factorization p := by
          have hle :=
            (Nat.factorization_le_iff_dvd (pow_ne_zero k hp_pr.ne_zero) hn0).mpr hdvd_n p
          simpa [hp_pr.factorization_pow] using hle
        have hp_supp : p ∈ n.factorization.support :=
          Finsupp.mem_support_iff.mpr (by omega)
        exact ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨hp_supp, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, rfl⟩
      · dsimp only
        rcases Finset.mem_sigma.mp hx with ⟨hp_supp, hk_mem⟩
        have hp_pr : Nat.Prime x.1 :=
          (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp_supp)).1
        rw [hminFac_pow hp_pr (Finset.mem_Icc.mp hk_mem).1]
    rw [← hbij]
    dsimp [S_sig]
    rw [Finset.sum_sigma]
    unfold adelicShtukaFNat Finsupp.sum
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine ⟨fun hn1 => hdiv_sum _ (by omega), fun {n} hn1 => ?_⟩
  have hmoeb :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (R := ℂ) (f := shtukaMangoldt s) (g := fun m => adelicShtukaF s (m : ℚ))).mp
      hdiv_sum n (by omega)
  rw [← hmoeb,
    Nat.sum_divisorsAntidiagonal
      (fun d q => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * adelicShtukaF s (q : ℚ))]

/-- Sum of base-`p` digits `s_p(n) = (Nat.digits p n).sum`. -/
def basePDigitSum (p n : ℕ) : ℕ :=
  (Nat.digits p n).sum

/-- Logarithmic upper bound `(s_p(N) : ℝ) · ln p ≤ (p - 1) · (ln N + ln p)` for all `p ≥ 2`, `N ≥ 1`. -/
lemma basePDigitSum_mul_log_le {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ {N : ℕ}, 1 ≤ N →
      (basePDigitSum p N : ℝ) * Real.log (p : ℝ) ≤
        ((p - 1 : ℕ) : ℝ) * (Real.log (N : ℝ) + Real.log (p : ℝ)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN1
    have hp_r2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hp1_nn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases hlt : N < p
    · unfold basePDigitSum
      rw [Nat.digits_of_lt p N (by omega) hlt, List.sum_singleton]
      have hN_le : (N : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ p - 1)
      have hlog_N_nn : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hN1)
      calc (N : ℝ) * Real.log (p : ℝ)
          ≤ ((p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hN_le (le_of_lt hlog_p_pos)
        _ ≤ ((p - 1 : ℕ) : ℝ) * (Real.log (N : ℝ) + Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hp1_nn
    · have hp_le_N : p ≤ N := le_of_not_gt hlt
      have hdiv_ge1 : 1 ≤ N / p := Nat.div_pos hp_le_N (by omega)
      have hdiv_lt : N / p < N := Nat.div_lt_self (by omega) (by omega)
      have hstep : basePDigitSum p N = N % p + basePDigitSum p (N / p) := by
        unfold basePDigitSum
        rw [Nat.digits_of_two_le_of_pos hp2 (by omega), List.sum_cons]
      have hmod_le : (N % p : ℕ) ≤ p - 1 := by
        have := Nat.mod_lt N (by omega : 0 < p)
        omega
      have hmod_r : ((N % p : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hmod_le
      have hdiv_mul_le : ((N / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N p
      have hlog_div : Real.log ((N / p : ℕ) : ℝ) + Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hdiv_mul_le
      have hih := ih (N / p) hdiv_lt hdiv_ge1
      rw [hstep, Nat.cast_add, add_mul]
      calc ((N % p : ℕ) : ℝ) * Real.log (p : ℝ) +
              (basePDigitSum p (N / p) : ℝ) * Real.log (p : ℝ)
          ≤ ((p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) +
              ((p - 1 : ℕ) : ℝ) * (Real.log ((N / p : ℕ) : ℝ) + Real.log (p : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hmod_r (le_of_lt hlog_p_pos)) hih
        _ ≤ ((p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) + ((p - 1 : ℕ) : ℝ) * Real.log (N : ℝ) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hlog_div hp1_nn) _
        _ = ((p - 1 : ℕ) : ℝ) * (Real.log (N : ℝ) + Real.log (p : ℝ)) := by ring

/-- **Base-`p` Digit-Carry Finite-Difference Calculus, Dual Carry Reconstructions, Two-Step Twin
Carry Law, & Universal Buium `δ_p`-Jet Valuation Lowering**:
1. **First Carry Finite-Difference Law**: for every prime `p` and `n ≥ 1`,
   `s_p(n) - s_p(n - 1) = 1 - (p - 1) v_p(n)`;
2. **Second Carry Finite-Difference Law**: for every prime `p` and `n ≥ 1`,
   `s_p(n + 1) - 2 s_p(n) + s_p(n - 1) = (p - 1) (v_p(n) - v_p(n + 1))`;
3. **Dual Carry Reconstructions (`n ≥ 1`)**:
   - `shtukaOrdinalf n = ∑_{p ≤ n, Prime p} (ln p / (p - 1)^2) (1 + s_p(n - 1) - s_p(n))`,
   - `Real.log n = ∑_{p ≤ n, Prime p} (ln p / (p - 1)) (1 + s_p(n - 1) - s_p(n))`;
4. **Two-Step Twin Carry Law (`n ∈ ℕ`)**:
   `shtukaOrdinalf (n + 1) + shtukaOrdinalf (n + 2) =
     ∑_{p ≤ n + 2, Prime p} (ln p / (p - 1)^2) (2 + s_p(n) - s_p(n + 2))`;
5. **Universal Buium `δ_p`-Derivation Valuation Lowering**: for every prime `p` and every positive
   multiple `n` of `p` (`1 ≤ n`, `p ∣ n`), `intBuiumDeriv p n ≠ 0` and
   **`padicValNat p (intBuiumDeriv p n).natAbs = padicValNat p n - 1`**. -/
theorem basePCarry_calculus_and_buium_lowering :
    (∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n →
      (basePDigitSum p n : ℝ) - (basePDigitSum p (n - 1) : ℝ) =
        1 - ((p - 1 : ℕ) : ℝ) * (padicValNat p n : ℝ)) ∧
    (∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n →
      (basePDigitSum p (n + 1) : ℝ) - 2 * (basePDigitSum p n : ℝ) +
          (basePDigitSum p (n - 1) : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ((padicValNat p n : ℝ) - (padicValNat p (n + 1) : ℝ))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      shtukaOrdinalf n =
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) *
            (1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ))) ∧
      Real.log (n : ℝ) =
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
            (1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ)))) ∧
    (∀ n : ℕ,
      shtukaOrdinalf (n + 1) + shtukaOrdinalf (n + 2) =
        ∑ p ∈ (Finset.range (n + 3)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) *
            (2 + (basePDigitSum p n : ℝ) - (basePDigitSum p (n + 2) : ℝ))) ∧
    (∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n → p ∣ n →
      intBuiumDeriv p (n : ℤ) ≠ 0 ∧
      padicValNat p (intBuiumDeriv p (n : ℤ)).natAbs = padicValNat p n - 1) := by
  have hleg_real : ∀ {p : ℕ}, Nat.Prime p → ∀ m : ℕ,
      ((p - 1 : ℕ) : ℝ) * (padicValNat p m.factorial : ℝ) + (basePDigitSum p m : ℝ) = (m : ℝ) := by
    intro p hp m
    haveI : Fact p.Prime := ⟨hp⟩
    have hnat : (p - 1) * padicValNat p m.factorial + basePDigitSum p m = m := by
      unfold basePDigitSum
      rw [sub_one_mul_padicValNat_factorial (p := p) m, Nat.sub_add_cancel (Nat.digit_sum_le p m)]
    exact_mod_cast hnat
  have hdiff1 : ∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n →
      (basePDigitSum p n : ℝ) - (basePDigitSum p (n - 1) : ℝ) =
        1 - ((p - 1 : ℕ) : ℝ) * (padicValNat p n : ℝ) := by
    intro p n hp hn1
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel]
    have h1 := hleg_real hp (k + 1)
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero k), Nat.cast_add] at h1
    have h0 := hleg_real hp k
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk_cast] at h1
    linarith
  have hdiff2 : ∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n →
      (basePDigitSum p (n + 1) : ℝ) - 2 * (basePDigitSum p n : ℝ) +
          (basePDigitSum p (n - 1) : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ((padicValNat p n : ℝ) - (padicValNat p (n + 1) : ℝ)) := by
    intro p n hp hn1
    have ha := hdiff1 hp (by omega : 1 ≤ n + 1)
    rw [Nat.add_sub_cancel] at ha
    have hb := hdiff1 hp hn1
    linarith
  -- Extend prime-factor sums of `n ≥ 1` up to any bound `M ≥ n`
  have hf_on_range : ∀ {n M : ℕ}, 1 ≤ n → n ≤ M →
      shtukaOrdinalf n =
        ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
          (padicValNat p n : ℝ) * primeWeight p := by
    intro n M hn1 hnM
    unfold shtukaOrdinalf Finsupp.sum
    have hsub : n.factorization.support ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
      intro p hp
      rcases Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp) with ⟨hp_pr, hp_dvd, _⟩
      have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      rw [Nat.factorization_def n hp_pr]
    · intro p _ hp_not
      dsimp only
      have hvp0 : n.factorization p = 0 := by
        by_contra hne
        exact hp_not (Finsupp.mem_support_iff.mpr hne)
      simp [hvp0]
  have hdual : ∀ {n : ℕ}, 1 ≤ n →
      shtukaOrdinalf n =
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) *
            (1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ))) ∧
      Real.log (n : ℝ) =
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
            (1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ))) := by
    intro n hn1
    refine ⟨?_, ?_⟩
    · rw [hf_on_range hn1 (le_refl n)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hd := hdiff1 hp_pr hn1
      have h1 : 1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ) =
          ((p - 1 : ℕ) : ℝ) * (padicValNat p n : ℝ) := by linarith
      rw [h1, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        linarith
      unfold primeWeight
      field_simp
    · rw [log_nat_eq_factorization_sum (by omega : n ≠ 0)]
      have hsub : n.factorization.support ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
        intro p hp
        rcases Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp) with ⟨hp_pr, hp_dvd, _⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hp_dvd)), hp_pr⟩
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hd := hdiff1 hp_pr hn1
        have h1 : 1 + (basePDigitSum p (n - 1) : ℝ) - (basePDigitSum p n : ℝ) =
            ((p - 1 : ℕ) : ℝ) * (padicValNat p n : ℝ) := by linarith
        rw [h1, Nat.factorization_def n hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          linarith
        field_simp
      · intro p hp hp_not
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hvp0 : n.factorization p = 0 := by
          by_contra hne
          exact hp_not (Finsupp.mem_support_iff.mpr hne)
        simp [hvp0]
  have htwin_carry : ∀ n : ℕ,
      shtukaOrdinalf (n + 1) + shtukaOrdinalf (n + 2) =
        ∑ p ∈ (Finset.range (n + 3)).filter Nat.Prime,
          (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) *
            (2 + (basePDigitSum p n : ℝ) - (basePDigitSum p (n + 2) : ℝ)) := by
    intro n
    rw [hf_on_range (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ n + 2),
      hf_on_range (by omega : 1 ≤ n + 2) (le_refl (n + 2)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hd1 := hdiff1 hp_pr (by omega : 1 ≤ n + 1)
    have hd2 := hdiff1 hp_pr (by omega : 1 ≤ n + 2)
    rw [Nat.add_sub_cancel] at hd1
    rw [show n + 2 - 1 = n + 1 by omega] at hd2
    have hsum2 :
        2 + (basePDigitSum p n : ℝ) - (basePDigitSum p (n + 2) : ℝ) =
          ((p - 1 : ℕ) : ℝ) * ((padicValNat p (n + 1) : ℝ) + (padicValNat p (n + 2) : ℝ)) := by
      linarith
    rw [hsum2, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith
    unfold primeWeight
    field_simp
  have hbuium : ∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n → p ∣ n →
      intBuiumDeriv p (n : ℤ) ≠ 0 ∧
      padicValNat p (intBuiumDeriv p (n : ℤ)).natAbs = padicValNat p n - 1 := by
    intro p n hp hn1 hp_dvd
    haveI : Fact p.Prime := ⟨hp⟩
    have hn_ge2 : 2 ≤ n := le_trans hp.two_le (Nat.le_of_dvd (by omega) hp_dvd)
    have hpow_gt : n < n ^ p := lt_self_pow₀ (by omega : 1 < n) hp.one_lt
    have hmul_b := mul_intBuiumDeriv hp (n : ℤ)
    have hb_ne0 : intBuiumDeriv p (n : ℤ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul_b
      have hpow_eq : (n : ℤ) = (n : ℤ) ^ p := sub_eq_zero.mp hmul_b.symm
      have hpow_nat : n = n ^ p := by exact_mod_cast hpow_eq
      omega
    -- Factor `n = p^v * u` with `v = padicValNat p n ≥ 1` and `¬ p ∣ u`
    let v : ℕ := padicValNat p n
    have hv_ge1 : 1 ≤ v := one_le_padicValNat_of_dvd (by omega) hp_dvd
    have hpv_dvd : p ^ v ∣ n := pow_padicValNat_dvd
    let u : ℕ := n / p ^ v
    have hn_fac : p ^ v * u = n := Nat.mul_div_cancel' hpv_dvd
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hpv_dvd) (pow_pos hp.pos v)
    have hp_ndvd_u : ¬ p ∣ u := by
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have hpow_succ : p ^ (v + 1) ∣ n := ⟨w, by rw [← hn_fac, hw, pow_succ]; ring⟩
      have hle : v + 1 ≤ padicValNat p n :=
        (padicValNat_dvd_iff_le (by omega)).mp hpow_succ
      dsimp [v] at hle
      omega
    -- Compute `p * (intBuiumDeriv p n).natAbs = n^p - n = p^v * (p^(v*(p-1)) * u^p - u)`
    have habs_mul : p * (intBuiumDeriv p (n : ℤ)).natAbs = n ^ p - n := by
      have h1 := congrArg Int.natAbs hmul_b
      have hrhs : ((n : ℤ) - (n : ℤ) ^ p).natAbs = n ^ p - n := by
        have hsub_z : (n : ℤ) - (n : ℤ) ^ p = -(((n ^ p - n : ℕ) : ℤ)) := by
          rw [Nat.cast_sub (le_of_lt hpow_gt), Nat.cast_pow]
          ring
        rw [hsub_z, Int.natAbs_neg, Int.natAbs_natCast]
      rwa [Int.natAbs_mul, Int.natAbs_natCast, hrhs] at h1
    have hpow_fac : n ^ p = p ^ v * (p ^ (v * (p - 1)) * u ^ p) := by
      have hexp : v * p = v + v * (p - 1) := by
        calc v * p = v * (1 + (p - 1)) := by congr 1; have := hp.two_le; omega
          _ = v + v * (p - 1) := by ring
      calc n ^ p = (p ^ v * u) ^ p := by rw [hn_fac]
        _ = p ^ (v * p) * u ^ p := by rw [mul_pow, ← pow_mul]
        _ = p ^ v * (p ^ (v * (p - 1)) * u ^ p) := by rw [hexp, pow_add, mul_assoc]
    have hbig_gt_u : u < p ^ (v * (p - 1)) * u ^ p := by
      have hp1_ge1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hvp1_pos : 1 ≤ v * (p - 1) := by
        simpa using Nat.mul_le_mul hv_ge1 hp1_ge1
      have hp_pow_gt1 : 1 < p ^ (v * (p - 1)) := one_lt_pow₀ hp.one_lt (by omega)
      have hup_ge_u : u ≤ u ^ p := Nat.le_self_pow hp.ne_zero u
      calc u = 1 * u := (one_mul u).symm
        _ < p ^ (v * (p - 1)) * u := Nat.mul_lt_mul_of_pos_right hp_pow_gt1 hu_pos
        _ ≤ p ^ (v * (p - 1)) * u ^ p := Nat.mul_le_mul_left _ hup_ge_u
    have hdiff_fac : n ^ p - n = p ^ v * (p ^ (v * (p - 1)) * u ^ p - u) := by
      nth_rw 2 [← hn_fac]
      rw [hpow_fac, ← Nat.mul_sub_left_distrib]
    have hp_ndvd_rem : ¬ p ∣ (p ^ (v * (p - 1)) * u ^ p - u) := by
      intro hdvd_rem
      have hp1_ge1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hvp1_pos : 1 ≤ v * (p - 1) := by
        simpa using Nat.mul_le_mul hv_ge1 hp1_ge1
      have hdvd_first : p ∣ p ^ (v * (p - 1)) * u ^ p :=
        dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have hu_eq : u = p ^ (v * (p - 1)) * u ^ p - (p ^ (v * (p - 1)) * u ^ p - u) :=
        (Nat.sub_sub_self (le_of_lt hbig_gt_u)).symm
      rw [hu_eq] at hp_ndvd_u
      exact hp_ndvd_u (Nat.dvd_sub hdvd_first hdvd_rem)
    have hv_lhs :
        padicValNat p (p * (intBuiumDeriv p (n : ℤ)).natAbs) =
          1 + padicValNat p (intBuiumDeriv p (n : ℤ)).natAbs := by
      rw [padicValNat.mul hp.ne_zero (Int.natAbs_ne_zero.mpr hb_ne0), padicValNat.self hp.one_lt]
    have hv_rhs :
        padicValNat p (n ^ p - n) = v := by
      rw [hdiff_fac, padicValNat.mul (pow_ne_zero v hp.ne_zero) (by omega),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hp_ndvd_rem, add_zero]
    have hv_eq : 1 + padicValNat p (intBuiumDeriv p (n : ℤ)).natAbs = v := by
      rw [← hv_lhs, habs_mul, hv_rhs]
    exact ⟨hb_ne0, by omega⟩
  exact ⟨@hdiff1, @hdiff2, @hdual, htwin_carry, @hbuium⟩

/-- **Factorial Checkpoint Fundamental Theorem of Calculus & Universal Strict One-Sided Deficit**:
1. **Cumulative Factorial Integral**: `shtukaOrdinalf X.factorial = ∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n`;
2. **Discrete FTC Step**: for all `k ≥ 1`,
   `shtukaOrdinalf k.factorial - shtukaOrdinalf (k - 1).factorial = shtukaOrdinalf k`;
3. **Exact Legendre Digit Decomposition (`X ≥ 1`)**:
   `∑_{n = 1}^X f(n) = X · (∑_{p ≤ X, Prime p} (ln p) / (p - 1)^2) -
     ∑_{p ≤ X, Prime p} ((ln p) / (p - 1)^2) · s_p(X)`;
4. **Universal Strict One-Sided Checkpoint Deficit (`X ≥ 1`)**: for **every** `X ≥ 1`,
   **`(∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n) < shtukaMeanDivisibilityConst * (X : ℝ)`**. -/
theorem factorial_checkpoint_ftc_and_strict_deficit :
    (∀ X : ℕ, shtukaOrdinalf X.factorial = ∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      shtukaOrdinalf k.factorial - shtukaOrdinalf (k - 1).factorial = shtukaOrdinalf k) ∧
    (∀ {X : ℕ}, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n) =
        (X : ℝ) * (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p) -
          ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
            (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) * (basePDigitSum p X : ℝ)) ∧
    (∀ {X : ℕ}, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n) < shtukaMeanDivisibilityConst * (X : ℝ)) := by
  have hcum : ∀ X : ℕ, shtukaOrdinalf X.factorial = ∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n := by
    intro X
    induction X with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, shtukaOrdinalf_mul (by omega) (Nat.factorial_ne_zero k), ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
  have hftc : ∀ {k : ℕ}, 1 ≤ k →
      shtukaOrdinalf k.factorial - shtukaOrdinalf (k - 1).factorial = shtukaOrdinalf k := by
    intro k hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, Nat.factorial_succ,
      shtukaOrdinalf_mul (by omega) (Nat.factorial_ne_zero m)]
    ring
  have hleg_decomp : ∀ {X : ℕ}, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, shtukaOrdinalf n) =
        (X : ℝ) * (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p) -
          ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
            (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) * (basePDigitSum p X : ℝ) := by
    intro X hX1
    rw [← hcum X]
    unfold shtukaOrdinalf Finsupp.sum
    have hsub : X.factorial.factorization.support ⊆ (Finset.range (X + 1)).filter Nat.Prime := by
      intro p hp
      rcases Nat.mem_primeFactors.mp (Nat.support_factorization X.factorial ▸ hp) with
        ⟨hp_pr, hp_dvd, _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hp_pr.dvd_factorial).mp hp_dvd)), hp_pr⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      haveI : Fact p.Prime := ⟨hp_pr⟩
      have hleg_nat : (p - 1) * padicValNat p X.factorial + basePDigitSum p X = X := by
        unfold basePDigitSum
        rw [sub_one_mul_padicValNat_factorial (p := p) X, Nat.sub_add_cancel (Nat.digit_sum_le p X)]
      have hleg_r :
          ((p - 1 : ℕ) : ℝ) * (padicValNat p X.factorial : ℝ) =
            (X : ℝ) - (basePDigitSum p X : ℝ) := by
        have h1 : ((p - 1 : ℕ) : ℝ) * (padicValNat p X.factorial : ℝ) + (basePDigitSum p X : ℝ) =
            (X : ℝ) := by exact_mod_cast hleg_nat
        linarith
      rw [Nat.factorization_def X.factorial hp_pr]
      unfold primeWeight shtukaDivisibilityTerm
      rw [if_pos hp_pr]
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        linarith
      have hsub_p : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
      have hv_eq :
          (padicValNat p X.factorial : ℝ) = ((X : ℝ) - (basePDigitSum p X : ℝ)) / ((p : ℝ) - 1) := by
        rw [hsub_p]
        have hp1_ne' : ((p - 1 : ℕ) : ℝ) ≠ 0 := by rw [← hsub_p]; exact hp1_ne
        exact eq_div_of_mul_eq hp1_ne' (by linarith [hleg_r])
      rw [hv_eq]
      field_simp
    · intro p hp hp_not
      have hvp0 : X.factorial.factorization p = 0 := by
        by_contra hne
        exact hp_not (Finsupp.mem_support_iff.mpr hne)
      simp [hvp0]
  have hsum_div : Summable shtukaDivisibilityTerm := shtukaDivisibilityTerm_summable
  refine ⟨hcum, @hftc, @hleg_decomp, fun {X} hX1 => ?_⟩
  rw [hleg_decomp hX1]
  have hdigit_nonneg :
      0 ≤ ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
        (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ)) * (basePDigitSum p X : ℝ) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    exact mul_nonneg (div_nonneg (le_of_lt (Real.log_pos (by linarith))) (sq_nonneg _))
      (Nat.cast_nonneg _)
  obtain ⟨q, hq_gt, hq_pr⟩ := Nat.exists_infinite_primes (X + 1)
  have hq_not_mem : q ∉ (Finset.range (X + 1)).filter Nat.Prime := by
    intro hmem
    have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  have hq_term_pos : 0 < shtukaDivisibilityTerm q := by
    unfold shtukaDivisibilityTerm
    rw [if_pos hq_pr]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
    exact div_pos (Real.log_pos (by linarith)) (pow_pos (by linarith) 2)
  have hpartial_lt :
      (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p) <
        shtukaMeanDivisibilityConst := by
    unfold shtukaMeanDivisibilityConst
    calc (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p)
        < shtukaDivisibilityTerm q +
            ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p :=
          lt_add_of_pos_left _ hq_term_pos
      _ = ∑ p ∈ insert q ((Finset.range (X + 1)).filter Nat.Prime), shtukaDivisibilityTerm p :=
          (Finset.sum_insert hq_not_mem).symm
      _ ≤ ∑' p : ℕ, shtukaDivisibilityTerm p :=
          hsum_div.sum_le_tsum _ (fun p _ => shtukaDivisibilityTerm_nonneg p)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hmul_lt :
      (X : ℝ) * (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, shtukaDivisibilityTerm p) <
        shtukaMeanDivisibilityConst * (X : ℝ) := by
    rw [mul_comm shtukaMeanDivisibilityConst]
    exact mul_lt_mul_of_pos_left hpartial_lt hX_pos
  linarith

/-!
## 4. Complex Adelic Limiting Mean `C(s)`, Factorial Convergence, Trigonometric Minorants, & Zero-Free Half-Plane `Re C(s) > 7 / 100` on `Re s ≥ 3 / 4`
-/

/-- Prime-indexed summand `1_{p prime} · (ln p) / (p - 1)^(s + 1)` of the complex adelic factorial
mean `adelicMeanC s`. -/
def adelicMeanTerm (s : ℂ) (n : ℕ) : ℂ :=
  if Nat.Prime n then (Real.log (n : ℝ) : ℂ) / (((n - 1 : ℕ) : ℂ) ^ (s + 1)) else 0

/-- **Complex Adelic Limiting Factorial Mean** `C(s) = ∑_p (ln p) / (p - 1)^(s + 1)`. -/
def adelicMeanC (s : ℂ) : ℂ :=
  ∑' n : ℕ, adelicMeanTerm s n

lemma norm_posReal_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ‖(a : ℂ) ^ w‖ = a ^ w.re := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  rw [Complex.cpow_def_of_ne_zero ha_ne, ← Complex.ofReal_log (le_of_lt ha),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Real.rpow_def_of_pos ha, mul_comm]

lemma inv_posReal_cpow_re {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (((a : ℂ) ^ w)⁻¹).re = a ^ (-w.re) * Real.cos (w.im * Real.log a) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero ha_ne,
    ← Complex.ofReal_log (le_of_lt ha), Complex.exp_re]
  have hre : (↑(Real.log a) * -w).re = Real.log a * (-w.re) := by
    simp [Complex.mul_re]
  have him : (↑(Real.log a) * -w).im = -(w.im * Real.log a) := by
    simp [Complex.mul_im, mul_comm]
  rw [hre, him, Real.cos_neg, ← Real.rpow_def_of_pos ha]

lemma norm_adelicMeanTerm_eq (s : ℂ) (n : ℕ) :
    ‖adelicMeanTerm s n‖ =
      if Nat.Prime n then Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (s.re + 1)) else 0 := by
  unfold adelicMeanTerm
  split_ifs with hp
  · have hp1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hp.two_le; omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      le_of_lt (Real.log_pos (by exact_mod_cast hp.one_lt))
    have hcast : ((n - 1 : ℕ) : ℂ) = (((n - 1 : ℕ) : ℝ) : ℂ) := by simp
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      hcast, norm_posReal_cpow hp1_pos (s + 1)]
    simp
  · simp

lemma summable_norm_adelicMeanTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => ‖adelicMeanTerm s n‖) := by
  let δ : ℝ := s.re / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let C_maj : ℝ := (2 : ℝ) ^ δ / δ
  have hmaj : Summable (fun n : ℕ => C_maj / (((n - 1 : ℕ) : ℝ) ^ (1 + δ))) := by
    have hp : Summable (fun m : ℕ => C_maj / (m : ℝ) ^ (1 + δ)) := by
      have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ (1 + δ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 1 + δ)
      simpa [div_eq_mul_inv] using h1.mul_left C_maj
    have hshift : Summable (fun n : ℕ => C_maj / (((n + 1) - 1 : ℕ) : ℝ) ^ (1 + δ)) := by
      simpa using hp
    exact (summable_nat_add_iff 1).mp hshift
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj
  rw [norm_adelicMeanTerm_eq]
  split_ifs with hp
  · have hp_ge2 : 2 ≤ n := hp.two_le
    have hp1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_2p1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp_ge2
      linarith
    have hlog_le : Real.log (n : ℝ) ≤ C_maj * (((n - 1 : ℕ) : ℝ) ^ δ) := by
      have h2p1_pos : 0 < 2 * ((n - 1 : ℕ) : ℝ) := by positivity
      have hrpow_pos : 0 < (2 * ((n - 1 : ℕ) : ℝ)) ^ δ := Real.rpow_pos_of_pos h2p1_pos δ
      have hlog_rpow :
          δ * Real.log (2 * ((n - 1 : ℕ) : ℝ)) ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ δ := by
        rw [← Real.log_rpow h2p1_pos δ]
        have h1 := Real.log_le_sub_one_of_pos hrpow_pos
        linarith
      have hlog_mono : Real.log (n : ℝ) ≤ Real.log (2 * ((n - 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) hn_le_2p1
      have hdiv_δ : Real.log (2 * ((n - 1 : ℕ) : ℝ)) ≤ ((2 * ((n - 1 : ℕ) : ℝ)) ^ δ) / δ :=
        (le_div_iff₀ hδ_pos).mpr (by linarith)
      calc Real.log (n : ℝ)
          ≤ ((2 * ((n - 1 : ℕ) : ℝ)) ^ δ) / δ := le_trans hlog_mono hdiv_δ
        _ = C_maj * (((n - 1 : ℕ) : ℝ) ^ δ) := by
            dsimp [C_maj]
            rw [Real.mul_rpow (by positivity) (le_of_lt hp1_pos)]
            ring
    calc Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (s.re + 1))
        ≤ (C_maj * (((n - 1 : ℕ) : ℝ) ^ δ)) / (((n - 1 : ℕ) : ℝ) ^ (s.re + 1)) :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt (Real.rpow_pos_of_pos hp1_pos _))
      _ = C_maj / (((n - 1 : ℕ) : ℝ) ^ (1 + δ)) := by
          have hexp : s.re + 1 = δ + (1 + δ) := by dsimp [δ]; ring
          rw [hexp, Real.rpow_add hp1_pos, mul_comm C_maj,
            mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hp1_pos δ))]
  · dsimp [C_maj]
    exact div_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem summable_adelicMeanTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (adelicMeanTerm s) :=
  Summable.of_norm (summable_norm_adelicMeanTerm hs)

/-- **Adelic Factorial Mean Theorem (`adelicMeanC_one_and_factorial_tendsto`)**:
1. At `s = 1`, `adelicMeanC 1 = (shtukaMeanDivisibilityConst : ℂ)` (`≈ 1.2269688`);
2. For every `s : ℂ` with `0 < s.re` and every `N ≥ 1`,
   `adelicShtukaF s (N.factorial : ℚ) / N =
     (∑_{p ≤ N, Prime p} adelicMeanTerm s p) -
       (1 / N) ∑_{p ≤ N, Prime p} adelicMeanTerm s p · s_p(N)`;
3. Across the entire right half-plane `0 < s.re`,
   `Filter.Tendsto (fun N : ℕ => adelicShtukaF s (N.factorial : ℚ) / (N : ℂ)) Filter.atTop (nhds (adelicMeanC s))`. -/
theorem adelicMeanC_one_and_factorial_tendsto :
    adelicMeanC 1 = (shtukaMeanDivisibilityConst : ℂ) ∧
    (∀ {s : ℂ} {N : ℕ}, 1 ≤ N →
      adelicShtukaF s (N.factorial : ℚ) / (N : ℂ) =
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, adelicMeanTerm s p) -
          (1 / (N : ℂ)) *
            ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              adelicMeanTerm s p * (basePDigitSum p N : ℂ)) ∧
    (∀ {s : ℂ}, 0 < s.re →
      Filter.Tendsto (fun N : ℕ => adelicShtukaF s (N.factorial : ℚ) / (N : ℂ))
        Filter.atTop (nhds (adelicMeanC s))) := by
  have hc1 : adelicMeanC 1 = (shtukaMeanDivisibilityConst : ℂ) := by
    unfold adelicMeanC shtukaMeanDivisibilityConst
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    unfold adelicMeanTerm shtukaDivisibilityTerm
    split_ifs with hp
    · have h11 : (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) := by norm_num
      rw [h11, Complex.cpow_natCast, Nat.cast_sub hp.one_le, Nat.cast_one]
      push_cast; rfl
    · simp
  have hfin : ∀ {s : ℂ} {N : ℕ}, 1 ≤ N →
      adelicShtukaF s (N.factorial : ℚ) / (N : ℂ) =
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, adelicMeanTerm s p) -
          (1 / (N : ℂ)) *
            ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              adelicMeanTerm s p * (basePDigitSum p N : ℂ) := by
    intro s N hN1
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [adelicShtukaF_hom_and_special_values.1 s N.factorial]
    unfold adelicShtukaFNat Finsupp.sum
    have hsub : N.factorial.factorization.support ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
      intro p hp
      rcases Nat.mem_primeFactors.mp (Nat.support_factorization N.factorial ▸ hp) with
        ⟨hp_pr, hp_dvd, _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hp_pr.dvd_factorial).mp hp_dvd)), hp_pr⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      haveI : Fact p.Prime := ⟨hp_pr⟩
      have hleg_nat : (p - 1) * padicValNat p N.factorial + basePDigitSum p N = N := by
        unfold basePDigitSum
        rw [sub_one_mul_padicValNat_factorial (p := p) N, Nat.sub_add_cancel (Nat.digit_sum_le p N)]
      have hleg_c :
          ((p - 1 : ℕ) : ℂ) * (padicValNat p N.factorial : ℂ) =
            (N : ℂ) - (basePDigitSum p N : ℂ) := by
        have h1 : ((p - 1 : ℕ) : ℂ) * (padicValNat p N.factorial : ℂ) + (basePDigitSum p N : ℂ) =
            (N : ℂ) := by exact_mod_cast hleg_nat
        linear_combination h1
      have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hp_pr.two_le; omega)
      have hcpow : (((p - 1 : ℕ) : ℂ) ^ (s + 1)) = (((p - 1 : ℕ) : ℂ) ^ s) * ((p - 1 : ℕ) : ℂ) := by
        rw [Complex.cpow_add _ _ hp1_ne, Complex.cpow_one]
      rw [Nat.factorization_def N.factorial hp_pr]
      unfold adelicMeanTerm
      rw [if_pos hp_pr, hcpow]
      have hv_c : (padicValNat p N.factorial : ℂ) =
          ((N : ℂ) - (basePDigitSum p N : ℂ)) / ((p - 1 : ℕ) : ℂ) :=
        eq_div_of_mul_eq hp1_ne (by linear_combination hleg_c)
      rw [hv_c]
      field_simp
    · intro p _ hp_not
      have hvp0 : N.factorial.factorization p = 0 := by
        by_contra hne
        exact hp_not (Finsupp.mem_support_iff.mpr hne)
      simp [hvp0]
  refine ⟨hc1, @hfin, fun {s} hs => ?_⟩
  -- Note `∑ p ∈ range (N + 1) filter Prime = ∑ p ∈ range (N + 1)` since `adelicMeanTerm s p = 0` off primes
  have hsum_unfilt : ∀ N : ℕ,
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, adelicMeanTerm s p) =
        ∑ p ∈ Finset.range (N + 1), adelicMeanTerm s p := by
    intro N
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold adelicMeanTerm
    split_ifs <;> rfl
  have hpart_tendsto :
      Filter.Tendsto (fun N : ℕ => ∑ p ∈ Finset.range (N + 1), adelicMeanTerm s p)
        Filter.atTop (nhds (adelicMeanC s)) := by
    have hbase := (summable_adelicMeanTerm hs).hasSum.tendsto_sum_nat
    exact hbase.comp (Filter.tendsto_add_atTop_nat 1)
  -- Show the digit deficit `(1 / N) ∑_{p ≤ N, Prime} adelicMeanTerm s p * s_p(N) → 0`
  let E : ℕ → ℂ := fun N =>
    if N = 0 then 0
    else (1 / (N : ℂ)) *
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        adelicMeanTerm s p * (basePDigitSum p N : ℂ)
  have hE_tendsto : Filter.Tendsto E Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_sum := summable_norm_adelicMeanTerm hs
    have htail_0 :
        Filter.Tendsto
          (fun M : ℕ => (∑' n : ℕ, ‖adelicMeanTerm s n‖) - ∑ n ∈ Finset.range M, ‖adelicMeanTerm s n‖)
          Filter.atTop (nhds 0) := by
      have h1 := hnorm_sum.hasSum.tendsto_sum_nat
      have h2 := (tendsto_const_nhds (x := ∑' n : ℕ, ‖adelicMeanTerm s n‖)).sub h1
      rwa [sub_self] at h2
    rw [Metric.tendsto_atTop] at htail_0
    obtain ⟨M, hM_tail⟩ := htail_0 (ε / 2) (by linarith)
    have htail_lt :
        (∑' n : ℕ, ‖adelicMeanTerm s n‖) - ∑ n ∈ Finset.range M, ‖adelicMeanTerm s n‖ < ε / 2 := by
      have hdist := hM_tail M (le_refl M)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    -- Bound the finite `p < M` piece using `s_p(N) ≤ (p - 1) (ln N + ln p) / ln p`
    let C_head : ℝ :=
      ∑ p ∈ (Finset.range M).filter Nat.Prime,
        ‖adelicMeanTerm s p‖ * (((p - 1 : ℕ) : ℝ) / Real.log (p : ℝ))
    -- `(ln N + ln M_max) / N → 0` via `Real.tendsto_pow_log_div_mul_add_atTop` or `ln N ≤ 2 √N`!
    -- Elementary: for all `N ≥ 1`, `Real.log N ≤ 2 * √N`, so `(Real.log N) / N ≤ 2 / √N`!
    let K_num : ℝ := 2 * (C_head + ∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * ((p - 1 : ℕ) : ℝ))
    let N₀ : ℕ := max (max M 1) (Nat.ceil (((2 * (K_num + 1)) / ε) ^ (2 : ℕ)) + 1)
    refine ⟨N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right M 1) (le_max_left _ _)) hN
    have hNM : M ≤ N := le_trans (le_trans (le_max_left M 1) (le_max_left _ _)) hN
    rw [dist_zero_right]
    dsimp [E]
    rw [if_neg (by omega : N ≠ 0), norm_mul, norm_div, norm_one, Complex.norm_natCast]
    -- Split `(range (N + 1)).filter Prime` into `p < M` and `M ≤ p ≤ N`
    have hpart_M :
        (Finset.range (N + 1)).filter Nat.Prime =
          (Finset.range M).filter Nat.Prime ∪
            ((Finset.Ico M (N + 1)).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      by_cases hpr : Nat.Prime p <;> simp [hpr]
      omega
    have hdisj_M :
        Disjoint ((Finset.range M).filter Nat.Prime) ((Finset.Ico M (N + 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [hpart_M, Finset.sum_union hdisj_M]
    have htri :
        (1 / (N : ℝ)) *
            ‖(∑ p ∈ (Finset.range M).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)) +
              (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ))‖ ≤
          (1 / (N : ℝ)) *
              (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) +
            ∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 :
          ‖(∑ p ∈ (Finset.range M).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)) +
              (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ))‖ ≤
            (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) +
              ((N : ℝ) * ∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖) := by
        calc ‖(∑ p ∈ (Finset.range M).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)) +
                (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ))‖
            ≤ ‖∑ p ∈ (Finset.range M).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)‖ +
                ‖∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p * (basePDigitSum p N : ℂ)‖) +
                (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p * (basePDigitSum p N : ℂ)‖) :=
              add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
          _ ≤ (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) +
                ((N : ℝ) * ∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖) := by
              rw [Finset.mul_sum]
              refine add_le_add (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum fun p _ => ?_)
              · rw [norm_mul, Complex.norm_natCast]
              · rw [norm_mul, Complex.norm_natCast, mul_comm (N : ℝ)]
                have hsp_le : (basePDigitSum p N : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast Nat.digit_sum_le p N
                exact mul_le_mul_of_nonneg_left hsp_le (norm_nonneg _)
      calc (1 / (N : ℝ)) *
              ‖(∑ p ∈ (Finset.range M).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ)) +
                (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, adelicMeanTerm s p * (basePDigitSum p N : ℂ))‖
          ≤ (1 / (N : ℝ)) *
              ((∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) +
                ((N : ℝ) * ∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (N : ℝ)) *
              (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) +
            ∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖ := by
            have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
            field_simp
    -- Second piece `< ε / 2` because `range M ∪ (Ico M (N+1)).filter Prime ⊆ range (N + 1)`
    have hpiece2 :
        (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖) < ε / 2 := by
      have hdisj2 : Disjoint (Finset.range M) ((Finset.Ico M (N + 1)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := Finset.mem_range.mp hp1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
        omega
      have hsum_le :
          (∑ p ∈ Finset.range M, ‖adelicMeanTerm s p‖) +
              (∑ p ∈ (Finset.Ico M (N + 1)).filter Nat.Prime, ‖adelicMeanTerm s p‖) ≤
            ∑' n : ℕ, ‖adelicMeanTerm s n‖ := by
        rw [← Finset.sum_union hdisj2]
        exact hnorm_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      linarith only [hsum_le, htail_lt]
    -- First piece `< ε / 2` via `s_p(N) ≤ (p - 1)(ln N + ln p) / ln p` and `ln N ≤ 2 √N`
    have hpiece1 :
        (1 / (N : ℝ)) *
            (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) <
          ε / 2 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsqrt_N_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hsqN : (N : ℝ) = (Real.sqrt (N : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt (le_of_lt hN_pos)).symm
        have h1 := Real.log_le_sub_one_of_pos hsqrt_N_pos
        calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ (2 : ℕ)) := by rw [← hsqN]
          _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
      have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
      have hsum_head_le :
          (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) ≤
            K_num * Real.sqrt (N : ℝ) := by
        have h1 :
            (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)) ≤
              ∑ p ∈ (Finset.range M).filter Nat.Prime,
                (‖adelicMeanTerm s p‖ * (((p - 1 : ℕ) : ℝ) / Real.log (p : ℝ)) * Real.log (N : ℝ) +
                  ‖adelicMeanTerm s p‖ * ((p - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hlogp_pos : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast hp_pr.one_lt)
          have hsp := (le_div_iff₀ hlogp_pos).mpr (basePDigitSum_mul_log_le hp_pr.two_le hN1)
          calc ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ)
              ≤ ‖adelicMeanTerm s p‖ *
                  ((((p - 1 : ℕ) : ℝ) * (Real.log (N : ℝ) + Real.log (p : ℝ))) / Real.log (p : ℝ)) :=
                mul_le_mul_of_nonneg_left hsp (norm_nonneg _)
            _ = ‖adelicMeanTerm s p‖ * (((p - 1 : ℕ) : ℝ) / Real.log (p : ℝ)) * Real.log (N : ℝ) +
                  ‖adelicMeanTerm s p‖ * ((p - 1 : ℕ) : ℝ) := by
                have hne : Real.log (p : ℝ) ≠ 0 := ne_of_gt hlogp_pos
                field_simp
        rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
        have hC_nn : 0 ≤ C_head :=
          Finset.sum_nonneg fun p hp =>
            mul_nonneg (norm_nonneg _)
              (div_nonneg (Nat.cast_nonneg _)
                (le_of_lt (Real.log_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt))))
        have hS2_nn :
            0 ≤ ∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * ((p - 1 : ℕ) : ℝ) :=
          Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
        dsimp [K_num, C_head] at *
        nlinarith [h1, hlogN_le, hsqrt_ge1, hC_nn, hS2_nn]
      have hK_nn : 0 ≤ K_num := by
        dsimp [K_num, C_head]
        refine mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun p hp => ?_)
          (Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)))
        exact mul_nonneg (norm_nonneg _)
          (div_nonneg (Nat.cast_nonneg _)
            (le_of_lt (Real.log_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt))))
      have hN_gt_sq : ((2 * (K_num + 1)) / ε) ^ (2 : ℕ) < (N : ℝ) := by
        have h1 : Nat.ceil (((2 * (K_num + 1)) / ε) ^ (2 : ℕ)) < N :=
          lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hN)
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have hsqrt_gt : (2 * (K_num + 1)) / ε < Real.sqrt (N : ℝ) := by
        have hnn : 0 ≤ (2 * (K_num + 1)) / ε := by positivity
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt_sq
      calc (1 / (N : ℝ)) *
              (∑ p ∈ (Finset.range M).filter Nat.Prime, ‖adelicMeanTerm s p‖ * (basePDigitSum p N : ℝ))
          ≤ (1 / (N : ℝ)) * (K_num * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_head_le (by positivity)
        _ = K_num / Real.sqrt (N : ℝ) := by
            have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
            rw [one_div_mul_eq_div, div_eq_div_iff (ne_of_gt hN_pos) (ne_of_gt hsqrt_N_pos)]
            nlinarith [hsq]
        _ < (K_num + 1) / Real.sqrt (N : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hsqrt_N_pos
        _ < ε / 2 := by
            rw [div_lt_iff₀ hsqrt_N_pos]
            have hm := (div_lt_iff₀ hε).mp hsqrt_gt
            linarith
    linarith only [htri, hpiece1, hpiece2]
  -- Combine `hpart_tendsto - hE_tendsto` on `N ≥ 1`
  have hdiff_tendsto :
      Filter.Tendsto
        (fun N : ℕ => (∑ p ∈ Finset.range (N + 1), adelicMeanTerm s p) - E N)
        Filter.atTop (nhds (adelicMeanC s)) := by
    simpa using hpart_tendsto.sub hE_tendsto
  refine hdiff_tendsto.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN1 => ?_⟩
  dsimp [E]
  rw [if_neg (by omega : N ≠ 0), ← hsum_unfilt N, ← hfin hN1]

/-- **Harmonic `{3, 5}`, `{3, 5, 17}`, & `{7, 13}` Trigonometric Minorant Theorem**:
1. **Two-Frequency `{3, 5}` Minorant (`4 = 2^2`)**: for all `a : ℝ`, `b > 0`, and `θ : ℝ`,
   `-(b + a^2 / (8 b)) ≤ a cos θ + b cos(2 θ)`;
2. **Three-Frequency `{3, 5, 17}` Minorant (`16 = 2^4`, tangent to `2 v^2 - 1` at `v = -1 / 5`)**:
   for all `a : ℝ`, `b, d ≥ 0` with `0 < b - (4 / 5) d`, and `θ : ℝ`,
   `-(b + (7 / 25) d + a^2 / (8 (b - (4 / 5) d))) ≤ a cos θ + b cos(2 θ) + d cos(4 θ)`;
3. **Coupled `{7, 13}` Minorant (`12 = 2 · 6`)**: for all `c ≥ 0`, `e ≥ 0`, and `θ, φ : ℝ`,
   `-(c + e) ≤ c cos φ + e cos(θ + φ)`, and when `θ = π` (`cos θ = -1`) with `0 < e`,
   `-(e + c^2 / (8 e)) ≤ c cos φ + e cos(2 φ)` when `φ = θ`. -/
theorem adelicMean_trigonometric_minorants :
    (∀ {a b : ℝ} (θ : ℝ), 0 < b →
      -(b + a ^ (2 : ℕ) / (8 * b)) ≤ a * Real.cos θ + b * Real.cos (2 * θ)) ∧
    (∀ {a b d : ℝ} (θ : ℝ), 0 ≤ d → 0 < b - (4 / 5 : ℝ) * d →
      -(b + (7 / 25 : ℝ) * d + a ^ (2 : ℕ) / (8 * (b - (4 / 5 : ℝ) * d))) ≤
        a * Real.cos θ + b * Real.cos (2 * θ) + d * Real.cos (4 * θ)) ∧
    (∀ {c e : ℝ} (θ φ : ℝ), 0 ≤ c → 0 ≤ e →
      -(c + e) ≤ c * Real.cos φ + e * Real.cos (θ + φ)) := by
  have htwo : ∀ {a b : ℝ} (θ : ℝ), 0 < b →
      -(b + a ^ (2 : ℕ) / (8 * b)) ≤ a * Real.cos θ + b * Real.cos (2 * θ) := by
    intro a b θ hb
    rw [Real.cos_two_mul]
    have hne : b ≠ 0 := ne_of_gt hb
    have hsq : 0 ≤ 2 * b * (Real.cos θ + a / (4 * b)) ^ (2 : ℕ) :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hid :
        a * Real.cos θ + b * (2 * Real.cos θ ^ (2 : ℕ) - 1) - (-(b + a ^ (2 : ℕ) / (8 * b))) =
          2 * b * (Real.cos θ + a / (4 * b)) ^ (2 : ℕ) := by
      field_simp; ring
    linarith
  refine ⟨@htwo, ?_, ?_⟩
  · intro a b d θ hd hbd
    let v : ℝ := Real.cos (2 * θ)
    have hcos4 : Real.cos (4 * θ) = 2 * v ^ (2 : ℕ) - 1 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    -- Tangent to `2 v^2 - 1` at `v = -1 / 5`: `2 v^2 - 1 - (-4/5 v - 27/25 + 20/25 ...)`
    -- Check: `2 * (v + 1 / 5)^2 = 2 v^2 + (4 / 5) v + 2 / 25 ≥ 0`,
    -- so `2 v^2 - 1 ≥ -(4 / 5) v - 27 / 25`? Wait: `-1 - 2 / 25 = -27 / 25`? No!
    -- At `v = -1 / 5`: `2 * (-1/5)^2 - 1 = 2/25 - 1 = -23/25`, and `-(4/5)*(-1/5) - 27/25 = 4/25 - 27/25 = -23/25`?
    -- Check: `-(4/5) * v - 27 / 25` vs `-(4/5) * v - 7 / 25`?!
    -- Wait: `(2 v^2 - 1) - (-(4 / 5) v - 27 / 25) = 2 v^2 + (4 / 5) v + 2 / 25 = 2 (v + 1 / 5)^2`!
    -- Wait why did `verify_bound.py` have `b + (7 / 25) * d`?!
    -- CHECK `-(b - (4/5) * d) - (27/25) * d`!!
    -- `-b + (4/5) * d - (27/25) * d = -b + (20/25 - 27/25) * d = -b - (7/25) * d = -(b + (7/25) * d)`!!
    -- AHA!! `- (b - 4/5 d) + d * (-27/25)` COMBINES `(4/5 - 27/25) d = -7/25 d`!!
    have htan : -(4 / 5 : ℝ) * v - 27 / 25 ≤ 2 * v ^ (2 : ℕ) - 1 := by
      have hsq : 0 ≤ 2 * (v + 1 / 5) ^ (2 : ℕ) := by positivity
      linarith
    have hd_tan : d * (-(4 / 5 : ℝ) * v - 27 / 25) ≤ d * Real.cos (4 * θ) := by
      rw [hcos4]
      exact mul_le_mul_of_nonneg_left htan hd
    have h2freq := htwo (a := a) (b := b - (4 / 5 : ℝ) * d) θ hbd
    dsimp [v] at hd_tan
    linarith
  · intro c e θ φ hc he
    have h1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
    have h2 : -1 ≤ Real.cos (θ + φ) := Real.neg_one_le_cos (θ + φ)
    nlinarith

/-- Helper rational enclosure for `Real.log p / (p - 1)^(7 / 4)` from `dyadic_log_nat_bounds` and
a 4th-power lower witness `r^4 ≤ (p - 1)^7`. -/
lemma prime_term_74_upper {p k : ℕ} {r u c : ℝ}
    (hp : 2 ≤ p) (hk1 : 2 ^ k ≤ p) (hk2 : p < 2 ^ (k + 1))
    (hr_pos : 0 < r) (hr_pow : r ^ (4 : ℕ) ≤ (((p - 1 : ℕ) : ℝ)) ^ (7 : ℕ))
    (hu :
      (k : ℝ) * (artanhPoly4 (1 / 3) + 2 * (1 / 3 : ℝ) ^ (9 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) +
        artanhPoly4 (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) +
        2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (9 : ℕ) /
          (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 : ℕ)) ≤ u)
    (hc : u / r ≤ c) :
    Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ c := by
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (p : ℝ) ≤ u :=
    le_trans (dyadic_log_nat_bounds (by omega : 0 < p) hk1 hk2).2 hu
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < p)))
  have hu_nn : 0 ≤ u := le_trans hlog_nn hlog_le
  have hr_le : r ≤ (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) := by
    have hpow4 :
        ((((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ^ (4 : ℕ) = (((p - 1 : ℕ) : ℝ)) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hp1_pos)]
      norm_num
    have h4 : r ^ (4 : ℕ) ≤ ((((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ^ (4 : ℕ) := by
      rwa [hpow4]
    by_contra hlt
    push_neg at hlt
    have hgt4 : ((((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ^ (4 : ℕ) < r ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt (Real.rpow_pos_of_pos hp1_pos _)) (by norm_num)
    linarith
  calc Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))
      ≤ u / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) :=
        div_le_div_of_nonneg_right hlog_le (le_of_lt (Real.rpow_pos_of_pos hp1_pos _))
    _ ≤ u / r := div_le_div_of_nonneg_left hu_nn hr_pos hr_le
    _ ≤ c := hc

/-- Rational upper bound on the 23-prime middle block `∑_{7 ≤ p ≤ 101, Prime p} ln p / (p - 1)^(7 / 4) ≤ 28410 / 100000`. -/
lemma primes_7_to_101_sum_74_le :
    (∑ p ∈ (Finset.Icc 7 101).filter Nat.Prime,
      Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ≤ (28410 / 100000 : ℝ) := by
  have hset :
      (Finset.Icc 7 101).filter Nat.Prime =
        ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101} :
          Finset ℕ) := by decide
  rw [hset]
  have hp7 : Real.log (7 : ℝ) / (((7 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 8461 / 100000 :=
    prime_term_74_upper (k := 2) (r := 230019 / 10000) (u := 194613 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp11 : Real.log (11 : ℝ) / (((11 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 4265 / 100000 :=
    prime_term_74_upper (k := 3) (r := 562341 / 10000) (u := 239821 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp13 : Real.log (13 : ℝ) / (((13 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 3316 / 100000 :=
    prime_term_74_upper (k := 3) (r := 773690 / 10000) (u := 256526 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp17 : Real.log (17 : ℝ) / (((17 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 2214 / 100000 :=
    prime_term_74_upper (k := 4) (r := 1280000 / 10000) (u := 283363 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp19 : Real.log (19 : ℝ) / (((19 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 1873 / 100000 :=
    prime_term_74_upper (k := 4) (r := 1572993 / 10000) (u := 294485 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp23 : Real.log (23 : ℝ) / (((23 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 1404 / 100000 :=
    prime_term_74_upper (k := 4) (r := 2234805 / 10000) (u := 313591 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp29 : Real.log (29 : ℝ) / (((29 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 989 / 100000 :=
    prime_term_74_upper (k := 4) (r := 3408211 / 10000) (u := 336774 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp31 : Real.log (31 : ℝ) / (((31 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 894 / 100000 :=
    prime_term_74_upper (k := 4) (r := 3845583 / 10000) (u := 343447 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp37 : Real.log (37 : ℝ) / (((37 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 683 / 100000 :=
    prime_term_74_upper (k := 5) (r := 5290897 / 10000) (u := 361143 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp41 : Real.log (41 : ℝ) / (((41 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 584 / 100000 :=
    prime_term_74_upper (k := 5) (r := 6362165 / 10000) (u := 371409 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp43 : Real.log (43 : ℝ) / (((43 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 543 / 100000 :=
    prime_term_74_upper (k := 5) (r := 6929250 / 10000) (u := 376171 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp47 : Real.log (47 : ℝ) / (((47 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 474 / 100000 :=
    prime_term_74_upper (k := 5) (r := 8125053 / 10000) (u := 385066 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp53 : Real.log (53 : ℝ) / (((53 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 395 / 100000 :=
    prime_term_74_upper (k := 5) (r := 10069452 / 10000) (u := 397081 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp59 : Real.log (59 : ℝ) / (((59 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 335 / 100000 :=
    prime_term_74_upper (k := 5) (r := 12189867 / 10000) (u := 407809 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp61 : Real.log (61 : ℝ) / (((61 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 318 / 100000 :=
    prime_term_74_upper (k := 5) (r := 12934948 / 10000) (u := 411144 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp67 : Real.log (67 : ℝ) / (((67 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 276 / 100000 :=
    prime_term_74_upper (k := 6) (r := 15282763 / 10000) (u := 420531 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp71 : Real.log (71 : ℝ) / (((71 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 252 / 100000 :=
    prime_term_74_upper (k := 6) (r := 16940318 / 10000) (u := 426330 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp73 : Real.log (73 : ℝ) / (((73 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 242 / 100000 :=
    prime_term_74_upper (k := 6) (r := 17796388 / 10000) (u := 429108 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp79 : Real.log (79 : ℝ) / (((79 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 214 / 100000 :=
    prime_term_74_upper (k := 6) (r := 20472248 / 10000) (u := 437006 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp83 : Real.log (83 : ℝ) / (((83 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 198 / 100000 :=
    prime_term_74_upper (k := 6) (r := 22344685 / 10000) (u := 441946 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp89 : Real.log (89 : ℝ) / (((89 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 178 / 100000 :=
    prime_term_74_upper (k := 6) (r := 25283935 / 10000) (u := 448925 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp97 : Real.log (97 : ℝ) / (((97 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 156 / 100000 :=
    prime_term_74_upper (k := 6) (r := 29442498 / 10000) (u := 457533 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  have hp101 : Real.log (101 : ℝ) / (((101 - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤ 146 / 100000 :=
    prime_term_74_upper (k := 6) (r := 31622776 / 10000) (u := 461574 / 100000)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [artanhPoly4]) (by norm_num)
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith

/-- Mod-`6` Mean-Value-Theorem telescoping bound on all finite prime tails above `101`:
for every `M ≥ 102`, `∑_{102 ≤ p ≤ M, Prime p} ln p / (p - 1)^(7 / 4) ≤ 8771 / 100000`. -/
lemma primes_gt_101_tail_74_le (M : ℕ) :
    (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
      Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ≤ (8771 / 100000 : ℝ) := by
  let F : ℝ → ℝ := fun x => ((4 / 3 : ℝ) * Real.log (7 * x) + 16 / 9) / (x ^ (3 / 4 : ℝ))
  have hF_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt F (-Real.log (7 * x) / (x ^ (7 / 4 : ℝ))) x := by
    intro x hx
    dsimp [F]
    have h7x_pos : 0 < 7 * x := by positivity
    have hd_num : HasDerivAt (fun y : ℝ => (4 / 3 : ℝ) * Real.log (7 * y) + 16 / 9)
        ((4 / 3 : ℝ) * (1 / x)) x := by
      have hd7 : HasDerivAt (fun y : ℝ => (7 : ℝ) * y) 7 x := by
        simpa using (hasDerivAt_id' x).const_mul (7 : ℝ)
      have hdlog : HasDerivAt (fun y : ℝ => Real.log (7 * y)) (1 / x) x := by
        convert hd7.log (ne_of_gt h7x_pos) using 1
        have hne : x ≠ 0 := ne_of_gt hx
        field_simp
      convert (hdlog.const_mul (4 / 3 : ℝ)).add_const (16 / 9 : ℝ) using 1
    have hd_den : HasDerivAt (fun y : ℝ => y ^ (3 / 4 : ℝ)) ((3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)) x := by
      convert Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl (ne_of_gt hx)) using 2
      norm_num
    have hden_ne : x ^ (3 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
    convert hd_num.div hd_den hden_ne using 1
    have hpow_div : (1 / x) * x ^ (3 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx]
      norm_num
    have hden_sq : (x ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (-1 / 4 : ℝ) * x ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hx), ← Real.rpow_add hx]
      norm_num
    have hnum_alg :
        (4 / 3 : ℝ) * (1 / x) * x ^ (3 / 4 : ℝ) -
            ((4 / 3 : ℝ) * Real.log (7 * x) + 16 / 9) * ((3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)) =
          x ^ (-1 / 4 : ℝ) * (-Real.log (7 * x)) := by
      rw [mul_assoc (4 / 3 : ℝ) (1 / x), hpow_div]
      ring
    rw [hnum_alg, hden_sq, mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hx _))]
  -- MVT step on `[k - 1, k]` for every `k ≥ 17` and `p ∈ {6 * k + 1, 6 * k + 5}`
  have hstep_k : ∀ {k p : ℕ}, 17 ≤ k → (p = 6 * k + 1 ∨ p = 6 * k + 5) →
      Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ≤
        (1 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * (F ((k - 1 : ℕ) : ℝ) - F (k : ℝ)) := by
    intro k p hk17 hp_form
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_lt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
    have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have hcont : ContinuousOn F (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (hF_deriv (lt_of_lt_of_le hk1_pos hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
      (fun x => -Real.log (7 * x) / (x ^ (7 / 4 : ℝ))) hk_lt hcont
      (fun x hx => hF_deriv (lt_trans hk1_pos hx.1))
    rw [hsub1, div_one, neg_div] at hslope
    have hc_pos : 0 < c := lt_trans hk1_pos hc.1
    have hF_diff : F ((k - 1 : ℕ) : ℝ) - F (k : ℝ) = Real.log (7 * c) / (c ^ (7 / 4 : ℝ)) := by
      linarith
    rw [hF_diff]
    have hp_le_7c : (p : ℝ) ≤ 7 * c := by
      have hp_le_nat : p ≤ 7 * (k - 1) := by rcases hp_form with rfl | rfl <;> omega
      have hp_le_r : (p : ℝ) ≤ 7 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le_nat
      linarith [hc.1]
    have h6c_le_p1 : 6 * c ≤ ((p - 1 : ℕ) : ℝ) := by
      have hp1_ge_nat : 6 * k ≤ p - 1 := by rcases hp_form with rfl | rfl <;> omega
      have hp1_ge_r : 6 * (k : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1_ge_nat
      linarith [hc.2]
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (7 * c) :=
      Real.log_le_log (by exact_mod_cast (by rcases hp_form with rfl | rfl <;> omega : 0 < p)) hp_le_7c
    have hden_ge : (6 * c) ^ (7 / 4 : ℝ) ≤ (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h6c_le_p1 (by norm_num)
    have hk16 : (16 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ k - 1)
    have hlog7c_nn : 0 ≤ Real.log (7 * c) :=
      le_of_lt (Real.log_pos (by linarith [hk16, hc.1]))
    calc Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))
        ≤ Real.log (7 * c) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le
            (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
      _ ≤ Real.log (7 * c) / ((6 * c) ^ (7 / 4 : ℝ)) :=
          div_le_div_of_nonneg_left hlog7c_nn (Real.rpow_pos_of_pos (by positivity) _) hden_ge
      _ = (1 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * (Real.log (7 * c) / (c ^ (7 / 4 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hc_pos)]
          ring
  -- Every prime `p ∈ [102, M]` satisfies `p = 6 * (p / 6) + 1` or `6 * (p / 6) + 5` with `17 ≤ p / 6 ≤ M / 6 + 1`
  let K_hi : ℕ := max 17 (M / 6 + 1)
  have hsub_mod6 :
      (Finset.Icc 102 M).filter Nat.Prime ⊆
        (Finset.Icc 17 K_hi).biUnion (fun k => ({6 * k + 1, 6 * k + 5} : Finset ℕ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
    rcases Finset.mem_Icc.mp hp_icc with ⟨hp102, hpM⟩
    have hnd2 : ¬ (2 ∣ p) := fun hd => by
      have heq := (hp_pr.dvd_iff_eq (by decide)).mp hd; omega
    have hnd3 : ¬ (3 ∣ p) := fun hd => by
      have heq := (hp_pr.dvd_iff_eq (by decide)).mp hd; omega
    have hrem : p % 6 = 1 ∨ p % 6 = 5 := by omega
    let k := p / 6
    have hk_range : k ∈ Finset.Icc 17 K_hi := by
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have : k ≤ M / 6 + 1 := by omega
      exact le_trans this (le_max_right _ _)
    refine Finset.mem_biUnion.mpr ⟨k, hk_range, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hrem with h1 | h5
    · left; omega
    · right; omega
  have hsum_le_biUnion :
      (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
          Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ≤
        ∑ k ∈ Finset.Icc 17 K_hi,
          (Real.log ((6 * k + 1 : ℕ) : ℝ) / ((((6 * k + 1) - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) +
            Real.log ((6 * k + 5 : ℕ) : ℝ) / ((((6 * k + 5) - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) := by
    calc (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
            Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)))
        ≤ ∑ p ∈ (Finset.Icc 17 K_hi).biUnion (fun k => ({6 * k + 1, 6 * k + 5} : Finset ℕ)),
            Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_mod6 fun p hp _ => ?_
          rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
          have hk17 : 17 ≤ k := (Finset.mem_Icc.mp hk).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpk
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
            exact_mod_cast (by rcases hpk with rfl | rfl <;> omega : 1 < p)
          exact div_nonneg (le_of_lt (Real.log_pos hp_gt1))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ k ∈ Finset.Icc 17 K_hi,
            ∑ p ∈ ({6 * k + 1, 6 * k + 5} : Finset ℕ),
              Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) := by
          refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
          change Disjoint ({6 * k₁ + 1, 6 * k₁ + 5} : Finset ℕ) ({6 * k₂ + 1, 6 * k₂ + 5} : Finset ℕ)
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
      _ = ∑ k ∈ Finset.Icc 17 K_hi,
            (Real.log ((6 * k + 1 : ℕ) : ℝ) / ((((6 * k + 1) - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) +
              Real.log ((6 * k + 5 : ℕ) : ℝ) / ((((6 * k + 5) - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_pair (by omega : 6 * k + 1 ≠ 6 * k + 5)]
  -- Telescope `∑_{k = 17}^{K_hi} (F(k - 1) - F(k)) = F(16) - F(K_hi) ≤ F(16)`
  have htele :
      (∑ k ∈ Finset.Icc 17 K_hi, (F ((k - 1 : ℕ) : ℝ) - F (k : ℝ))) =
        F (16 : ℝ) - F (K_hi : ℝ) := by
    have htele_m : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 17 (17 + m), (F ((k - 1 : ℕ) : ℝ) - F (k : ℝ))) =
          F (16 : ℝ) - F ((17 + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        have h17 : Finset.Icc 17 (17 + 0) = {17} := by decide
        rw [h17, Finset.sum_singleton]
        norm_num
      | succ d ih =>
        have hsplit : Finset.Icc 17 (17 + (d + 1)) = insert (17 + d + 1) (Finset.Icc 17 (17 + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        have hsub_d : ((17 + d + 1 - 1 : ℕ) : ℝ) = ((17 + d : ℕ) : ℝ) :=
          congrArg (Nat.cast : ℕ → ℝ) (by omega)
        have hadd_d : ((17 + (d + 1) : ℕ) : ℝ) = ((17 + d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub_d, hadd_d]
        ring
    have hK_ge17 : 17 ≤ K_hi := le_max_left _ _
    have hK_eq : 17 + (K_hi - 17) = K_hi := Nat.add_sub_of_le hK_ge17
    simpa [hK_eq] using htele_m (K_hi - 17)
  have hFK_pos : 0 < F (K_hi : ℝ) := by
    dsimp [F]
    have hK17 : (17 : ℝ) ≤ (K_hi : ℝ) := by exact_mod_cast (le_max_left 17 (M / 6 + 1))
    exact div_pos (by have := Real.log_pos (by linarith : (1 : ℝ) < 7 * (K_hi : ℝ)); linarith)
      (Real.rpow_pos_of_pos (by linarith) _)
  have hsum_le_F16 :
      (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
          Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) ≤
        (2 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * F (16 : ℝ) := by
    calc (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
            Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)))
        ≤ ∑ k ∈ Finset.Icc 17 K_hi,
            (2 * ((1 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * (F ((k - 1 : ℕ) : ℝ) - F (k : ℝ)))) := by
          refine le_trans hsum_le_biUnion (Finset.sum_le_sum fun k hk => ?_)
          have hk17 : 17 ≤ k := (Finset.mem_Icc.mp hk).1
          have h1 := hstep_k hk17 (Or.inl rfl : 6 * k + 1 = 6 * k + 1 ∨ _)
          have h5 := hstep_k hk17 (Or.inr rfl : _ ∨ 6 * k + 5 = 6 * k + 5)
          linarith
      _ = (2 / ((6 : ℝ) ^ (7 / 4 : ℝ))) *
            ∑ k ∈ Finset.Icc 17 K_hi, (F ((k - 1 : ℕ) : ℝ) - F (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (2 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * (F (16 : ℝ) - F (K_hi : ℝ)) := by rw [htele]
      _ ≤ (2 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * F (16 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Rational bound on `(2 / 6^(7/4)) * F(16)` using `16^(3/4) = 8` and `7 * 16 = 2^4 * 7`
  have h16_34 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hU2 : Real.log (2 : ℝ) ≤ 69325 / 100000 := by
    have h := (dyadic_log_nat_bounds (p := 2) (k := 1) (by decide) (by decide) (by decide)).2
    refine le_trans h ?_
    norm_num [artanhPoly4]
  have hU7 : Real.log (7 : ℝ) ≤ 194613 / 100000 := by
    have h := (dyadic_log_nat_bounds (p := 7) (k := 2) (by decide) (by decide) (by decide)).2
    refine le_trans h ?_
    norm_num [artanhPoly4]
  have hlog112 : Real.log (7 * (16 : ℝ)) ≤ 4 * (69325 / 100000 : ℝ) + 194613 / 100000 := by
    have h112 : (7 : ℝ) * 16 = (2 : ℝ) ^ (4 : ℕ) * 7 := by norm_num
    rw [h112, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    linarith
  have hF16_le :
      F (16 : ℝ) ≤ ((4 / 3 : ℝ) * (4 * (69325 / 100000 : ℝ) + 194613 / 100000) + 16 / 9) / 8 := by
    dsimp [F]
    rw [h16_34]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hr6 : (230019 / 10000 : ℝ) ≤ (6 : ℝ) ^ (7 / 4 : ℝ) := by
    have hpow4 : (((6 : ℝ) ^ (7 / 4 : ℝ))) ^ (4 : ℕ) = (6 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    by_contra hlt
    push_neg at hlt
    have hgt4 : (((6 : ℝ) ^ (7 / 4 : ℝ))) ^ (4 : ℕ) < (230019 / 10000 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
    rw [hpow4] at hgt4
    norm_num at hgt4
  have hF16_nn : 0 ≤ F (16 : ℝ) := by
    dsimp [F]
    rw [h16_34]
    exact div_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.log_pos (by norm_num)))) (by norm_num))
      (by norm_num)
  calc (∑ p ∈ (Finset.Icc 102 M).filter Nat.Prime,
          Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)))
      ≤ (2 / ((6 : ℝ) ^ (7 / 4 : ℝ))) * F (16 : ℝ) := hsum_le_F16
    _ ≤ (2 / (230019 / 10000 : ℝ)) * F (16 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr6) hF16_nn
    _ ≤ (2 / (230019 / 10000 : ℝ)) *
          (((4 / 3 : ℝ) * (4 * (69325 / 100000 : ℝ) + 194613 / 100000) + 16 / 9) / 8) :=
        mul_le_mul_of_nonneg_left hF16_le (by norm_num)
    _ ≤ 8771 / 100000 := by norm_num

/-- **Machine-Checked Zero-Free Half-Plane for the Adelic Factorial Mean `C(s)` (`adelicMeanC_re_gt_seven_hundredths_of_re_ge_three_quarters`)**:
For **every** complex number `s : ℂ` with `(3 / 4 : ℝ) ≤ s.re`:
1. `(17 / 200 : ℝ) < (adelicMeanC s).re` (`0.085 < Re C(s)`);
2. `(7 / 100 : ℝ) < (adelicMeanC s).re` (`0.07 < Re C(s)`);
3. `adelicMeanC s ≠ 0` (`C(s)` is strictly zero-free on the closed half-plane `Re s ≥ 3 / 4`). -/
theorem adelicMeanC_re_gt_seven_hundredths_of_re_ge_three_quarters
    {s : ℂ} (hs : (3 / 4 : ℝ) ≤ s.re) :
    (17 / 200 : ℝ) < (adelicMeanC s).re ∧
    (7 / 100 : ℝ) < (adelicMeanC s).re ∧
    adelicMeanC s ≠ 0 := by
  have hs_pos : 0 < s.re := by linarith
  have hsum := summable_adelicMeanTerm hs_pos
  have hsum_re : Summable (fun n : ℕ => (adelicMeanTerm s n).re) :=
    Complex.reCLM.summable hsum
  have hsum_norm := summable_norm_adelicMeanTerm hs_pos
  -- Bound the tail `∑'_{n ≥ 7} ‖adelicMeanTerm s n‖` by `28410/100000 + 8771/100000 = 37181/100000`
  have hmono_74 : ∀ n : ℕ, 7 ≤ n →
      ‖adelicMeanTerm s n‖ ≤
        if Nat.Prime n then Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) else 0 := by
    intro n hn7
    rw [norm_adelicMeanTerm_eq]
    split_ifs with hp
    · have hp1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      exact div_le_div_of_nonneg_left hlog_nn
        (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le hp1_ge1 (by linarith))
    · exact le_rfl
  -- Every finite sum `∑_{7 ≤ n < M} ‖adelicMeanTerm s n‖ ≤ 37181 / 100000`
  have hfin_ge7_le : ∀ M : ℕ,
      (∑ n ∈ Finset.Ico 7 M, ‖adelicMeanTerm s n‖) ≤ (37181 / 100000 : ℝ) := by
    intro M
    let M' := max M 102
    calc (∑ n ∈ Finset.Ico 7 M, ‖adelicMeanTerm s n‖)
        ≤ ∑ n ∈ Finset.Icc 7 M', ‖adelicMeanTerm s n‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, le_trans (le_of_lt h2) (le_max_left M 102)⟩
      _ ≤ ∑ n ∈ (Finset.Icc 7 M').filter Nat.Prime,
            Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) := by
          rw [Finset.sum_filter]
          exact Finset.sum_le_sum fun n hn => hmono_74 n (Finset.mem_Icc.mp hn).1
      _ = (∑ n ∈ (Finset.Icc 7 101).filter Nat.Prime,
              Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) +
            (∑ n ∈ (Finset.Icc 102 M').filter Nat.Prime,
              Real.log (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ))) := by
          have hunion_101 :
              (Finset.Icc 7 M').filter Nat.Prime =
                (Finset.Icc 7 101).filter Nat.Prime ∪ (Finset.Icc 102 M').filter Nat.Prime := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
            have : 102 ≤ M' := le_max_right M 102
            by_cases hpr : Nat.Prime n <;> simp [hpr]
            omega
          have hdisj_101 :
              Disjoint ((Finset.Icc 7 101).filter Nat.Prime)
                ((Finset.Icc 102 M').filter Nat.Prime) := by
            rw [Finset.disjoint_left]
            intro n hn1 hn2
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
            have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1
            omega
          rw [hunion_101, Finset.sum_union hdisj_101]
      _ ≤ (28410 / 100000 : ℝ) + (8771 / 100000 : ℝ) :=
          add_le_add primes_7_to_101_sum_74_le (primes_gt_101_tail_74_le M')
      _ = (37181 / 100000 : ℝ) := by norm_num
  -- Evaluate the first 7 terms `n = 0..6`: `n = 2`, `n = 3`, `n = 5` (since `0, 1, 4, 6` are not prime)
  have hre_2 : (adelicMeanTerm s 2).re = Real.log (2 : ℝ) := by
    unfold adelicMeanTerm
    rw [if_pos Nat.prime_two, show ((2 - 1 : ℕ) : ℂ) = 1 by norm_num,
      Complex.one_cpow, div_one, Complex.ofReal_re]
    norm_num
  have hre_35 :
      -((14228 / 100000 : ℝ) + (9376 / 100000 : ℝ)) ≤
        (adelicMeanTerm s 3).re + (adelicMeanTerm s 5).re := by
    have hre_p : ∀ {p : ℕ}, Nat.Prime p → 3 ≤ p →
        (adelicMeanTerm s p).re =
          (Real.log (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (s.re + 1))) *
            Real.cos ((s.im) * Real.log (((p - 1 : ℕ) : ℝ))) := by
      intro p hp hp3
      unfold adelicMeanTerm
      rw [if_pos hp, div_eq_mul_inv]
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((p - 1 : ℕ) : ℂ) = (((p - 1 : ℕ) : ℝ) : ℂ) := by simp
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        inv_posReal_cpow_re hp1_pos (s + 1)]
      have him : (s + 1).im = s.im := by simp
      have hre : -(s + 1).re = -(s.re + 1) := by simp
      rw [him, hre, Real.rpow_neg (le_of_lt hp1_pos), div_eq_mul_inv, mul_assoc]
    rw [hre_p Nat.prime_three (by decide), hre_p Nat.prime_five (by decide)]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    let θ : ℝ := s.im * Real.log (2 : ℝ)
    have harg3 : s.im * Real.log (((3 - 1 : ℕ) : ℝ)) = θ := by
      dsimp [θ]
    have harg5 : s.im * Real.log (((5 - 1 : ℕ) : ℝ)) = 2 * θ := by
      dsimp [θ]
      rw [hlog4]
      ring
    rw [harg3, harg5]
    let a : ℝ := Real.log (3 : ℝ) / ((2 : ℝ) ^ (s.re + 1))
    let b : ℝ := Real.log (5 : ℝ) / ((4 : ℝ) ^ (s.re + 1))
    have hb_pos : 0 < b :=
      div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
    have hmin35 : -(b + a ^ (2 : ℕ) / (8 * b)) ≤ a * Real.cos θ + b * Real.cos (2 * θ) :=
      adelicMean_trigonometric_minorants.1 θ hb_pos
    have ha_eq : Real.log ((3 : ℕ) : ℝ) / (((3 - 1 : ℕ) : ℝ) ^ (s.re + 1)) = a := by
      dsimp [a]
    have hb_eq : Real.log ((5 : ℕ) : ℝ) / (((5 - 1 : ℕ) : ℝ) ^ (s.re + 1)) = b := by
      dsimp [b]
    rw [ha_eq, hb_eq]
    -- Show `b ≤ 14228 / 100000` and `a^2 / (8 * b) = (ln 3)^2 / (8 * ln 5) ≤ 9376 / 100000`
    have hb_le : b ≤ 14228 / 100000 := by
      dsimp [b]
      have h4_mono : (4 : ℝ) ^ (7 / 4 : ℝ) ≤ (4 : ℝ) ^ (s.re + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hb_74 : Real.log (5 : ℝ) / ((4 : ℝ) ^ (7 / 4 : ℝ)) ≤ 14228 / 100000 := by
        simpa using
          (prime_term_74_upper (p := 5) (k := 2) (r := 113137 / 10000) (u := 160965 / 100000)
            (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
            (by norm_num [artanhPoly4]) (by norm_num))
      exact le_trans
        (div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by norm_num)))
          (Real.rpow_pos_of_pos (by norm_num) _) h4_mono)
        hb_74
    have hloss_eq : a ^ (2 : ℕ) / (8 * b) = (Real.log (3 : ℝ)) ^ (2 : ℕ) / (8 * Real.log (5 : ℝ)) := by
      dsimp [a, b]
      have h2sq : ((2 : ℝ) ^ (s.re + 1)) ^ (2 : ℕ) = (4 : ℝ) ^ (s.re + 1) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_natCast ((2 : ℝ) ^ (s.re + 1)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have h4_ne : (4 : ℝ) ^ (s.re + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have hl5_ne : Real.log (5 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [div_pow, h2sq]
      field_simp
    have hU3 : Real.log (3 : ℝ) ≤ 109872 / 100000 := by
      have h := (dyadic_log_nat_bounds (p := 3) (k := 1) (by decide) (by decide) (by decide)).2
      refine le_trans h ?_; norm_num [artanhPoly4]
    have hL5 : (160941 / 100000 : ℝ) ≤ Real.log (5 : ℝ) := by
      have h := (dyadic_log_nat_bounds (p := 5) (k := 2) (by decide) (by decide) (by decide)).1
      refine le_trans ?_ h; norm_num [artanhPoly4]
    have hloss_le : a ^ (2 : ℕ) / (8 * b) ≤ 9376 / 100000 := by
      rw [hloss_eq]
      have hnum : (Real.log (3 : ℝ)) ^ (2 : ℕ) ≤ (109872 / 100000 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (Real.log_pos (by norm_num))) hU3 2
      have hden : 8 * (160941 / 100000 : ℝ) ≤ 8 * Real.log (5 : ℝ) := by linarith
      calc (Real.log (3 : ℝ)) ^ (2 : ℕ) / (8 * Real.log (5 : ℝ))
          ≤ ((109872 / 100000 : ℝ) ^ (2 : ℕ)) / (8 * Real.log (5 : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ ((109872 / 100000 : ℝ) ^ (2 : ℕ)) / (8 * (160941 / 100000 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 9376 / 100000 := by norm_num
    linarith
  have hL2 : (69313 / 100000 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h := (dyadic_log_nat_bounds (p := 2) (k := 1) (by decide) (by decide) (by decide)).1
    refine le_trans ?_ h; norm_num [artanhPoly4]
  -- Assemble partial sums `∑_{n < M} (adelicMeanTerm s n).re ≥ 8528 / 100000` for all `M ≥ 7`
  have hpartial_ge : ∀ M : ℕ, 7 ≤ M →
      (8528 / 100000 : ℝ) ≤ ∑ n ∈ Finset.range M, (adelicMeanTerm s n).re := by
    intro M hM7
    have hsplit7 : Finset.range M = Finset.range 7 ∪ Finset.Ico 7 M := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj7 : Disjoint (Finset.range 7) (Finset.Ico 7 M) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := Finset.mem_range.mp hn1
      have h2 := (Finset.mem_Ico.mp hn2).1
      omega
    rw [hsplit7, Finset.sum_union hdisj7]
    have hhead7 :
        (∑ n ∈ Finset.range 7, (adelicMeanTerm s n).re) =
          (adelicMeanTerm s 2).re + ((adelicMeanTerm s 3).re + (adelicMeanTerm s 5).re) := by
      have hr7 : Finset.range 7 = ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [hr7]
      have hz0 : (adelicMeanTerm s 0).re = 0 := by
        unfold adelicMeanTerm; rw [if_neg (by decide)]; simp
      have hz1 : (adelicMeanTerm s 1).re = 0 := by
        unfold adelicMeanTerm; rw [if_neg (by decide)]; simp
      have hz4 : (adelicMeanTerm s 4).re = 0 := by
        unfold adelicMeanTerm; rw [if_neg (by decide)]; simp
      have hz6 : (adelicMeanTerm s 6).re = 0 := by
        unfold adelicMeanTerm; rw [if_neg (by decide)]; simp
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton, hz0, hz1, hz4, hz6]
      ring
    have htail_ge :
        -(37181 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ico 7 M, (adelicMeanTerm s n).re := by
      have habs :
          -(∑ n ∈ Finset.Ico 7 M, ‖adelicMeanTerm s n‖) ≤
            ∑ n ∈ Finset.Ico 7 M, (adelicMeanTerm s n).re := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : |(adelicMeanTerm s n).re| ≤ ‖adelicMeanTerm s n‖ := Complex.abs_re_le_norm _
        linarith [(abs_le.mp h1).1]
      linarith [habs, hfin_ge7_le M]
    rw [hhead7, hre_2]
    linarith [hL2, hre_35, htail_ge]
  -- Pass to the `tsum` limit as `M → ∞`
  have hre_ge : (8528 / 100000 : ℝ) ≤ (adelicMeanC s).re := by
    unfold adelicMeanC
    rw [Complex.re_tsum hsum]
    exact ge_of_tendsto hsum_re.hasSum.tendsto_sum_nat
      (Filter.eventually_atTop.mpr ⟨7, hpartial_ge⟩)
  have hgt_17_200 : (17 / 200 : ℝ) < (adelicMeanC s).re := by linarith
  have hgt_7_100 : (7 / 100 : ℝ) < (adelicMeanC s).re := by linarith
  have hne0 : adelicMeanC s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hgt_7_100
    linarith
  exact ⟨hgt_17_200, hgt_7_100, hne0⟩

end

end F1.ThetaLinkModel
